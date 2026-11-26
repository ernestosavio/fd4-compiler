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
import Control.Monad.RWS (MonadReader(local))
import qualified       Data.Map.Strict          as M

newtype CCEnv = CCEnv { freshVarCont :: Int }

class (MonadState CCEnv m, MonadWriter [IrDecl] m) => MonadCC m where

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

data EnvEntry = EnvEntry Ir IrTy Bool

type EnvCC = M.Map Name EnvEntry

closureConvert :: MonadCC m => TTerm -> EnvCC -> [Ir] -> m Ir
closureConvert (V _ (Global name)) _ _ = return $ IrGlobal name
closureConvert (V _ (Free name)) env _ = return $ getIr env name
  where
    getIr :: EnvCC -> Name -> Ir
    getIr env name = 
      case M.lookup name env of 
        Nothing -> abort "closureConvert error: Variable libre fuera del entorno"
        Just e  -> unpackEnvEntry e
closureConvert (V _ _) _ _ =
  abort "closureConvert Error: No hay variables ligadas dentro del TTerm"
                -- Si está Bound lanzamos error.
                -- Siempre abrimos los terminos al convertirlos

closureConvert (Const _ CUnit) _ _ = 
  return $ IrUnit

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

      env' = reIndex (map fst capturedVars) env closName

      -- Creamos la clausura
      clos = MkClosure closName (map (captureIr env . fst) capturedVars)

      varEntry = EnvEntry (IrVar localVarName) (type2irTy xTy) True

      env'' = M.insert localVarName varEntry env' -- Agregamos la nueva variable al entorno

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

      env' = reIndex (map fst capturedVars) env closName

      clos = MkClosure closName (map (captureIr env . fst) capturedVars)

      varEntry = EnvEntry (IrVar localVarName) (type2irTy xTy) True

      varEntry' = EnvEntry (IrVar closName) (type2irTy fTy) False

      env'' = M.insert closName varEntry' (M.insert localVarName varEntry env')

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
