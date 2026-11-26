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

envFun :: Name -> EnvValue -> EnvValue
envFun name (EnvValue (IrVar _) irTy)        = 
  let 
    ir' = IrAccess (IrVar name) IrValue 1
  in
    EnvValue ir' irTy 
envFun name (EnvValue (IrAccess _ _ n) irTy) = 
  let 
    ir' = IrAccess(IrVar name) IrValue (n+1)
  in
    EnvValue ir' irTy
envFun _ envVal@(EnvValueR _) = envVal
envFun _ _ = abort "envFun error: caso ir no soportada"

packVars :: EnvCC -> Name -> Ir
packVars env name =
  case M.lookup name env of
    Nothing -> abort "packVars error: lookup igual a Nothing"
    Just (EnvValue _ _)    -> IrVar name
    Just (EnvValueR irTy)  -> 
      case irTy of
        IrValue -> IrVar name
        _       -> IrPack irTy (IrVar name)

-- | Obtiene los nombres de variables (abiertas o globales) de un término.
captureLocalVar :: EnvCC -> TTerm -> Name -> Name -> [Ir]
captureLocalVar env tm argVarName funName = map (packVars env) (nubSort $ go tm []) where
  go (V _ (Free   v)          ) xs = if (v == argVarName || (v == funName))
                                       then xs
                                       else v : xs
  go (V _ (Global v)          ) xs = xs
  go (V _ _                   ) xs = xs
  go (Lam _ _ _ (Sc1 t)       ) xs = xs
  go (App   _ l r             ) xs = go l $ go r xs
  go (Print _ _ t             ) xs = go t xs
  go (BinaryOp _ _ t u        ) xs = go t $ go u xs
  go (Fix _ _ _ _ _ (Sc2 t)   ) xs = go t xs
  go (IfZ _ c t e             ) xs = go c $ go t $ go e xs
  go (Const _ _               ) xs = xs
  go (Let _ _ _ e (Sc1 t)     ) xs = go e (go t xs)
  go (Tuple _ t1 t2           ) xs = go t1 $ go t2 xs
  go (UnaryOp _ _ t           ) xs = go t xs


data EnvValue = EnvValue Ir IrTy | EnvValueR IrTy

type EnvCC = M.Map Name EnvValue

closureConvert :: MonadCC m => TTerm -> EnvCC -> m Ir
closureConvert (V _ (Global name)) _ = return $ IrGlobal name

closureConvert (V (_, ty) (Free name)) env = do  
  let ir = case M.lookup name env of
             Nothing               -> case ty of 
                                        VarTy _ -> IrVar name
                                        _       -> IrUnpack (type2irTy ty) (IrVar name) 
             Just (EnvValueR irTy) -> case irTy of
                                        IrValue -> IrVar name
                                        irTy'   -> IrUnpack irTy' (IrVar name)
             Just (EnvValue ir' irTy) -> case irTy of
                                           IrValue -> ir'
                                           irTy'   -> IrUnpack irTy' ir'
  
  return ir

closureConvert (V _ _) _ =
  abort "closureConvert Error: No hay variables ligadas dentro del TTerm"
                -- Si está Bound lanzamos error.
                -- Siempre abrimos los terminos al convertirlos

closureConvert (Const _ const) _ = 
  return $ IrConst const

closureConvert (Print _ str tm) env = do
  ccTm <- closureConvert tm env
  return $ IrPrint str ccTm

closureConvert (BinaryOp _ op tm1 tm2) env = do
  ccTm1 <- closureConvert tm1 env
  ccTm2 <- closureConvert tm2 env
  return $ IrBinaryOp op ccTm1 ccTm2

closureConvert (Tuple _ tm1 tm2) env = do
  let tyTm1 = getTy tm1
  let tyTm2 = getTy tm2
  ccTm1 <- closureConvert tm1 env
  ccTm2 <- closureConvert tm2 env
  let uniformTm1 = IrPack (type2irTy tyTm1) ccTm1
  let uniformTm2 = IrPack (type2irTy tyTm2) ccTm2
  return $ IrPair uniformTm1 uniformTm2

closureConvert (UnaryOp _ op tm) env = do
  ccTm <- closureConvert tm env
  case op of
    Fst -> return $ IrFst ccTm
    Snd -> return $ IrSnd ccTm

closureConvert (IfZ (_, ty) tm1 tm2 tm3) env = do
  ccTm1 <- closureConvert tm1 env
  ccTm2 <- closureConvert tm2 env
  ccTm3 <- closureConvert tm3 env
  return $ IrIfZ ccTm1 ccTm2 ccTm3 (type2irTy ty)

closureConvert (Lam _ _ xTy tm) env = do
  -- Generamos nombres frescos para el nombre la función y la variable
  closName <- freshLocalName   
  localVarName <- freshLocalName  

  -- Armamos la clausura
  let openTm = open localVarName tm
      captureVars = captureLocalVar env openTm localVarName ""

      clos = MkClosure closName captureVars

      varEnv = EnvValue (IrVar localVarName) (type2irTy xTy)

      env' = M.insert localVarName varEnv (M.map (envFun closName) env) -- Agregamos la nueva variable al entorno

  -- Armamos el código para hacerle hoisting
  ccTm <- closureConvert openTm env'

  let packedBody = case getTy openTm of
                   VarTy _ -> ccTm
                   ty -> IrPack (type2irTy ty) ccTm
      args = [(closName, IrClo), (localVarName, IrValue)]
      code = IrFun closName IrValue args packedBody
  
  -- Hoisteamos
  addDecl code

  -- Retornamos
  return clos



closureConvert (Let _ _ headTy headTm bodyTm) env = do
  ccHeadTm <- closureConvert headTm env

  localVarName <- freshLocalName   
  let openBodyTm = open localVarName bodyTm

  ccBodyTm <- closureConvert openBodyTm env

  -- Necesitamos empaquetar el ccHeadTm ya que puede que el mismo no sea de tipo IrValue
  return $ IrLet localVarName IrValue (IrPack (type2irTy headTy) ccHeadTm) ccBodyTm 


closureConvert (App (_, ty) tm1 tm2) env = do
  bodyCC <- closureConvert tm1 env
  arg <- closureConvert tm2 env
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

closureConvert (Fix _ _ fTy _ xTy tm) env = do
  -- Nombre fresco para la clausura y los dos argumentos
  closName <- freshLocalName
  localVarName <- freshLocalName  

  -- Armamos la clausura
  let openTm = open2 closName localVarName tm

      captureVars = captureLocalVar env openTm localVarName closName

      clos = MkClosure closName captureVars

      env' = M.map (envFun closName) env

      varEnv = EnvValue (IrVar localVarName) (type2irTy xTy)
      varEnv' = EnvValueR (type2irTy fTy)

      env'' = M.insert closName varEnv' (M.insert localVarName varEnv env') -- Agregamos la nueva variable al entorno

  -- Armamos el código para hacerle hoisting
  ccTm <- closureConvert openTm env''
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
  ccBody <- closureConvert body M.empty
  let irDecl = IrVal name (type2irTy ty) ccBody
  irDecls <- runCC' decls
  return $ irDecl : irDecls
runCC' _ = abort "Error al handlear una declaracion runCC"
