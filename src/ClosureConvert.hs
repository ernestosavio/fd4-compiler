{-# LANGUAGE FlexibleInstances #-}
{-# LANGUAGE FlexibleContexts #-}
{-# OPTIONS_GHC -Wno-name-shadowing #-}
{-# OPTIONS_GHC -Wno-unrecognised-pragmas #-}
{-# HLINT ignore "Use <$>" #-}

-- | Completar según el apunte de conversión de clausuras.
module ClosureConvert (runCC) where

import Lang
import IR
import Subst

import Common (abort)
import                 Data.List.Extra                ( nubSort )

import Control.Monad.State
import Control.Monad.Writer
import qualified       Data.Map.Strict          as M

newtype CCEnv = CCEnv { freshVarCont :: Int }

class (MonadState CCEnv m, MonadWriter [IrDecl] m) => MonadCC m where


--  freshLocalVar hace falta? O no la estamos usando y deberíamos hacerlo?

-- Mantenemos dos generadores de variables: Uno local y uno global para no
-- perder la distinción en el AST.
freshLocalVar :: MonadCC m => m Ir
freshLocalVar = do
  env <- get
  let n = freshVarCont env
  put env { freshVarCont = n + 1}
  return (IrVar ("_l" ++ show n))

freshLocalName :: MonadCC m => m Name
freshLocalName = do
  env <- get
  let n = freshVarCont env
  put env { freshVarCont = n + 1}
  return ("_l" ++ show n)

addDecl :: MonadCC m => IrDecl -> m ()
addDecl decl = do
 tell [decl]

type2irTy :: Type -> IrTy
type2irTy NatTy = IrInt
type2irTy UnitTy = IrUnitTy
type2irTy (TupleTy _ _) = IrPairTy
type2irTy (VarTy _) = IrValue
type2irTy (SynTy _ ty) = type2irTy ty
type2irTy (FunTy _ _) = IrClo


{-
  Uno de los grandes problemas que tuvimos, es manejar las substituciones
  de las variables libres. Quisimos llevar una lista para poder 
  "reconstruir" nuestro EnvCC, pero el problema es que esta lista puede 
  contener FV que ya no tenemos que capturar, y como la lista se pasa 
  recursivamente no sabemos determinar cuales de estos elementos no debemos 
  capturar (deberíamos recorrer todo el TTerm que termina siendo lo mismo 
  que hacemos ahora)
  La otra idea era llevar una EnvEntry similar a cómo lo hacemos ahora. 
  La misma tenía un Ir y un IrTy. El problema es que queríamos modificar
  los accesos y terminabamos rompiendo todo. Algunos de los problemas con 
  esta idea fueron:

   o Aumentabamos en 'n' unidades el índice de acceso y cambiamos el 
   valor de la clausura a la cual pertenecemos. El problema de esto es que 
   la lista de capturas del MkClosure puede no respetar estos índices, por lo que 
   se nos rompe (ya que pueden haber casteos a fd4_value en los mk_closure que no deben estar 
   y faltar otros).
   
   o Además tuvimos problemas lidiando con el fix, ya que los dos entran al entorno como un 
   IrVar, pero después hay que cambiar los índices en 2 unidades y que los reemplazos de los IrVar 
   sean correctos. Esto es muy complicado ya que tendríamos que llevar: la cantidad de IrVars 
   en el entorno para que los IrAccess se modifiquen correctamente (se desplazen 2 unidades) y 
   debemos marcar de alguna forma la diferencia entre los dos IrVar presentes para saber cual entra 
   con IrAccess 1/2 en el próximo desplazamiento.

  El problema 2 era más o menos sencillo de solucionar (aunque engorroso). El problema 1 era muy 
  complicado, y eso nos llevó a otra idea.

  Cuando vimos que esto era muy complejo, pensamos en la posibilidad de recrear el entorno en 
  cada paso a partir de las capturas dentro del cuerpo de un FIX/LAMBDA. Al empezar con esto, nos trabamos 
  mucho porque si bien encontrar las variables libres locales para una función es fácil, esto implica que:

    o Debemos recorrer todo un TTerm cada vez que encontramos un Lambda o un Fix.

  Tratamos de buscale la vuelta, pero la verdad no pudimos. Así que lo implementamos a costa de la eficiencia.
  Para nosotros esto tiene sentido, ya que no sabemos qué forma tiene el conjunto de FV locales respecto a una función
  a partir del conjunto de FV locales respecto al llamado recursivo anterior. Puede que no necesitemos capturar todos el 
  conjunto y para averiguarlo deberíamos recorrer todo el TTerm así que creemos que no queda de otra.
  Otra opción que descartamos era usar el mismo env para tratar de calcular este entorno, pero estamos en la misma (de hecho
  representan el mismo conjunto).
-}

-- Realmente quiero el IrTy? Lo uso?
captureLocalVar :: TTerm -> EnvCC -> [Name] -> [(Name, IrTy)]
captureLocalVar tm env localNames =
  let
    names = freeLocalVars tm localNames
  in
    map captureLocalVar' names

  where
    captureLocalVar' :: Name -> (Name, IrTy)
    captureLocalVar' name = 
      case M.lookup name env of
        Just (EnvEntry _ irTy _) -> (name, irTy)
        Nothing -> abort "captureLocalVar' error: variable libre fuera del entorno"
                    

-- | Obtiene los nombres de variables libres locales de un término.
freeLocalVars :: TTerm -> [Name] ->  [Name]
freeLocalVars tm excluded = filter (`notElem` excluded) (nubSort (go tm []))
  where
    go (V _ (Free v))           xs = v : xs
    go (V _ _)                  xs = xs
    go (Lam _ _ _ (Sc1 t))      xs = go t xs
    go (Fix _ _ _ _ _ (Sc2 t))  xs = go t xs
    go (App _ l r)              xs = go l $ go r xs
    go (Print _ _ t)            xs = go t xs
    go (BinaryOp _ _ t u)       xs = go t $ go u xs
    go (IfZ _ c t e)            xs = go c $ go t $ go e xs
    go (Const _ _)              xs = xs
    go (Let _ _ _ e (Sc1 t))    xs = go e (go t xs)
    go (Tuple _ t1 t2)          xs = go t1 $ go t2 xs
    go (UnaryOp _ _ t)          xs = go t xs


reIndex :: [Name] -> EnvCC -> Name -> EnvCC
reIndex [] env _ = env
reIndex names env cloName = M.fromList
  [ (n, EnvEntry (IrAccess (IrVar cloName) IrValue k) (ty n) True)
  | (n, k) <- zip names [1..] ]
  where
    ty name = 
      case M.lookup name env of
        Nothing -> abort "reIndex error: Variable libre fuera del entorno"
        Just (EnvEntry _ irTy _) -> irTy

unpackEnvEntry :: EnvEntry -> Ir
unpackEnvEntry (EnvEntry ir _ False) = ir
unpackEnvEntry (EnvEntry ir IrValue True) = ir
unpackEnvEntry (EnvEntry ir irTy True) = IrUnpack irTy ir

captureIr :: EnvCC -> Name -> Ir
captureIr env n = case M.lookup n env of
  Nothing                          -> abort ("captureIr: variable fuera del entorno: " ++ n)
  Just (EnvEntry loc _       True) -> loc           
  Just (EnvEntry loc IrValue _   ) -> loc
  Just (EnvEntry loc ty      False)-> IrPack ty loc 

pack :: Ir -> IrTy -> Ir 
pack ir IrValue = ir
pack ir irTy = IrPack irTy ir

-- Entrada propuesta por Claude. Nosotros llevamos (Ir, IrTy). No deja de 
-- ser implementable, pero esto es más prolijo
-- Ir: Declaración en el lenguaje intermedio
-- IrTy: El tipo con el que debe ser interpretado, en caso de que 
-- sea un valor uniforme
-- Bool: Nos dice si es o nó un valor uniforme
data EnvEntry = EnvEntry Ir IrTy Bool


{-
  La idea detrás de este entorno, es poder buscar un nombre y reemplazarlo por el Ir que va (para las variables Free).
  Primero probamos un entorno del tipo Name -> Int para poder realizar correctamente los accesos, pero nos dimos 
  cuenta que:

    o Por más que tengamos el índice, necesitamos saber el nombre de la clausura a la que debo ir a consultarle 
    el valor dentro del entorno.

  Esto lo charlamos el martes con Mauro y Guido, para que nos tiren un centro y surgió esta propuesto (medio que estábamos escuchando 
  una consulta que hicieron unos compañeros a Guido, nos surgió la idea de llevar un entorno Name -> Ir. Le preguntamos a Mauro y nos dio
  el visto bueno para darle para adelante). 

  Como se aclaró más arriba, luego transformamos el entorno Name -> Ir a algo del tipo Name -> (Ir, IrTy) y finalmente derivamos en 
  Name -> EnvEntry como se puede apreciar abajo.
-}

type EnvCC = M.Map Name EnvEntry


-- Hace falta la lista de Ir?
closureConvert :: MonadCC m => TTerm -> EnvCC -> [Ir] -> m Ir
closureConvert (V _ (Global name)) _ _ = return $ IrGlobal name
closureConvert (V _ (Free name)) env _ = do 
  let ir = case M.lookup name env of
             Nothing -> abort "closureConvert error: Variable libre fuera del entorno"
             Just e  -> unpackEnvEntry e
  return ir

closureConvert (V _ _) _ _ =
  abort "closureConvert Error: No hay variables ligadas dentro del TTerm"
                -- Si está Bound lanzamos error.
                -- Siempre abrimos los terminos al convertirlos

-- Es necesario hacer el pattern matchin porque en C.hs toma el valor 
-- como IrUnit. Nosotros no distinguíamos y por eso llegaba al último 
-- caso de'emit'
closureConvert (Const _ CUnit) _ _ = 
  return IrUnit

closureConvert (Const _ const) _ _ = 
  return $ IrConst const

closureConvert (Print _ str tm) env irs = do
  ccTm <- closureConvert tm env irs
  return $ IrPrint str ccTm

closureConvert (BinaryOp _ op tm1 tm2) env irs = do
  ccTm1 <- closureConvert tm1 env irs
  ccTm2 <- closureConvert tm2 env irs
  return $ IrBinaryOp op ccTm1 ccTm2

closureConvert (Tuple _ tm1 tm2) env irs = do
  let tyTm1 = getTy tm1
  let tyTm2 = getTy tm2
  ccTm1 <- closureConvert tm1 env irs
  ccTm2 <- closureConvert tm2 env irs
  let uniformTm1 = IrPack (type2irTy tyTm1) ccTm1
  let uniformTm2 = IrPack (type2irTy tyTm2) ccTm2
  return $ IrPair uniformTm1 uniformTm2

closureConvert (UnaryOp (_,ty) op tm) env irs = do
  ccTm <- closureConvert tm env irs

  case op of
    -- Es necesario desempaquetar, ya que no son variables 
    -- y por ende no se va a desempaquetar solo (debemos chequear si 
    -- el tipo de salida es o no polimórfico)
    Fst -> return $ case ty of 
      VarTy _ -> IrFst ccTm
      _       -> IrUnpack (type2irTy ty) (IrFst ccTm) 
    Snd -> return $ case ty of 
      VarTy _ -> IrSnd ccTm
      _       -> IrUnpack (type2irTy ty) (IrSnd ccTm) 

closureConvert (IfZ (_, ty) tm1 tm2 tm3) env irs = do
  ccTm1 <- closureConvert tm1 env irs
  ccTm2 <- closureConvert tm2 env irs
  ccTm3 <- closureConvert tm3 env irs
  return $ IrIfZ ccTm1 ccTm2 ccTm3 (type2irTy ty)

closureConvert (Lam _ _ xTy tm) env irs = do
  -- Generamos nombres frescos para el nombre la función y la variable
  closName <- freshLocalName   
  localVarName <- freshLocalName  

  -- Armamos la clausura
  let openTm = open localVarName tm

      -- Obtenemos las variables libres locales al cuerpo
      capturedVars = captureLocalVar openTm env [localVarName]

      -- Reconstruimos el entorno para reemplazar en el cuerpo del Lambda
      env' = reIndex (map fst capturedVars) env closName

      -- Creamos la clausura
      clos = MkClosure closName (map (captureIr env . fst) capturedVars)

      -- Creamos la nueva entrada al entorno, la misma entra como un IrVar ya que es un 
      -- argumento de la función
      envEntry = EnvEntry (IrVar localVarName) (type2irTy xTy) True

      -- Agregamos la nueva variable al entorno
      env'' = M.insert localVarName envEntry env' 

  -- Armamos el código para hacerle hoisting
  ccTm <- closureConvert openTm env'' irs

  let packedBody = case getTy openTm of
                   VarTy _ -> ccTm
                   ty -> IrPack (type2irTy ty) ccTm
      args = [(closName, IrClo), (localVarName, IrValue)]
      code = IrFun closName IrValue args packedBody
  
  -- Hoisteamos
  addDecl code

  -- Retornamos
  return clos

closureConvert (Let _ _ headTy headTm bodyTm) env irs = do
  ccHeadTm <- closureConvert headTm env irs
  localVarName <- freshLocalName

  let openBodyTm = open localVarName bodyTm
      envEntry = EnvEntry (IrVar localVarName) (type2irTy headTy) True
      env' = M.insert localVarName envEntry env

  ccBodyTm <- closureConvert openBodyTm env' irs

  -- Necesitamos empaquetar el ccHeadTm ya que puede que el mismo no sea de tipo IrValue
  return $ IrLet localVarName IrValue (pack ccHeadTm (type2irTy headTy)) ccBodyTm 


closureConvert (App (_, ty) tm1 tm2) env irs = do
  bodyCC <- closureConvert tm1 env irs
  arg <- closureConvert tm2 env irs
  localVarName <- freshLocalName
  let retIrType = case ty of
                    VarTy _ -> IrValue
                    _       -> type2irTy ty
      var       = case getTy tm2 of
                    VarTy _ -> arg
                    _       -> IrPack (type2irTy (getTy tm2)) arg
      irArg = IrCall (IrAccess (IrVar localVarName) IrFunTy 0) [IrVar localVarName, var] retIrType
      ir = IrLet localVarName IrClo bodyCC irArg

  return ir

closureConvert (Fix _ _ fTy _ xTy tm) env irs = do
  -- Generamos nombres frescos para el nombre la función y la variable
  closName <- freshLocalName
  localVarName <- freshLocalName

  let openTm = open2 closName localVarName tm

      -- Obtenemos las variables libres locales al cuerpo
      capturedVars = captureLocalVar openTm env [localVarName, closName]

      -- Reconstruimos el entorno para reemplazar en el cuerpo del Lambda      
      env' = reIndex (map fst capturedVars) env closName

      -- Creamos la clausura
      clos = MkClosure closName (map (captureIr env . fst) capturedVars)

      -- Creamos la nueva entrada al entorno, la misma entra como un IrVar ya que es un 
      -- argumento de la función
      envEntry = EnvEntry (IrVar localVarName) (type2irTy xTy) True

      -- Hacemos lo mismo para la entrada de la misma función del fix.
      envEntry' = EnvEntry (IrVar closName) (type2irTy fTy) False

      env'' = M.insert closName envEntry' (M.insert localVarName envEntry env')

  -- Armamos el código para hacerle hoisting
  ccTm <- closureConvert openTm env'' irs

  let packedBody = case getTy openTm of
                   VarTy _ -> ccTm
                   ty -> IrPack (type2irTy ty) ccTm
      args = [(closName, IrClo), (localVarName, IrValue)]
      code = IrFun closName IrValue args packedBody
  
  -- Hoisteamos
  addDecl code

  -- Retornamos
  return clos


-- Implementamos un tipo para la mónada
type CC = StateT CCEnv (Writer [IrDecl])

instance MonadCC CC

runCC :: Module -> IrDecls
runCC decls = 
  let 
    result = runWriter $ runStateT (runCC' decls) (CCEnv 0)
    hoistFun = fst $ fst result
    globalFun = snd result 
  in
    IrDecls $ hoistFun ++ globalFun

runCC' :: Module -> CC [IrDecl]
runCC' [] = return []
runCC' ((DeclTerm _ name (Forall _ ty) body) : decls) = do
  ccBody <- closureConvert body M.empty []
  let irDecl = IrVal name (type2irTy ty) ccBody
  irDecls <- runCC' decls
  return $ irDecl : irDecls
runCC' _ = abort "Error al handlear una declaracion runCC"
