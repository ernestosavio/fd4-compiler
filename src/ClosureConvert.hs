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

freshGlobalVar :: MonadCC m => m Ir
freshGlobalVar = do
  env <- get
  let n = freshVarCont env
  put env { freshVarCont = n + 1}
  return (IrVar ("_g" ++ show n))

addDecl :: MonadCC m => IrDecl -> m ()
addDecl decl = do
 tell [decl]

type2irTy :: Type -> IrTy
type2irTy NatTy = IrInt
type2irTy UnitTy = IrUnitTy
type2irTy (TupleTy _ _) = IrPairTy
type2irTy (VarTy _) = IrValue
type2irTy (SynTy _ ty) = type2irTy ty
type2irTy (FunTy _ _) = IrFunTy


-- | Obtiene los nombres de variables (abiertas o globales) de un término.
captureLocalVar :: Tm info Var -> Name -> Name -> [Ir]
captureLocalVar tm argVarName funName = map (\n -> IrVar n) (nubSort $ go tm []) where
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

closureConvert :: MonadCC m => TTerm -> m Ir
closureConvert (V (_, ty) (Global name)) =
  return $ IrGlobal name
  --case ty of
  --  VarTy _ -> return $ IrGlobal name
  --  _       -> return $ IrUnpack (type2irTy ty) (IrGlobal name)          

closureConvert (V (_, ty) (Free name)) = 
  case ty of
    VarTy _ -> return $ IrVar name
    _       -> return $ IrUnpack (type2irTy ty) (IrVar name)

closureConvert (V _ (Bound _)) =
  abort "Error" -- Si está Bound lanzamos error.
                -- Siempre abrimos los terminos al convertirlos

closureConvert (Const _ const) = 
  return $ IrConst const

closureConvert (Print i str tm) = do
  ccTm <- closureConvert tm
  return $ IrPrint str ccTm

closureConvert (BinaryOp i op tm1 tm2) = do
  ccTm1 <- closureConvert tm1
  ccTm2 <- closureConvert tm2
  return $ IrBinaryOp op ccTm1 ccTm2

closureConvert (Tuple i tm1 tm2) = do
  let tyTm1 = getTy tm1
  let tyTm2 = getTy tm2
  ccTm1 <- closureConvert tm1
  ccTm2 <- closureConvert tm2
  let uniformTm1 = IrPack (type2irTy tyTm1) ccTm1
  let uniformTm2 = IrPack (type2irTy tyTm2) ccTm2
  return $ IrPair uniformTm1 uniformTm2

closureConvert (UnaryOp (_, ty) op tm) = do
  ccTm <- closureConvert tm
  case op of
    Fst -> return $ IrFst ccTm
    Snd -> return $ IrSnd ccTm

closureConvert (IfZ (_, ty) tm1 tm2 tm3) = do
  ccTm1 <- closureConvert tm1
  ccTm2 <- closureConvert tm2
  ccTm3 <- closureConvert tm3
  return $ IrIfZ ccTm1 ccTm2 ccTm3 (type2irTy ty)

closureConvert (Lam i name xTy tm) = do
  -- Generamos nombres frescos
  closName <- freshLocalName   
  localVarName <- freshLocalName   
  -- Armamos la clausura
  let openTm = open localVarName tm
  let captureVars = captureLocalVar openTm localVarName name
  let clos = MkClosure closName captureVars
  -- Armamos el código para hacerle hoisting
  ccTm <- closureConvert openTm
  let packedBody = case getTy openTm of
                   VarTy _ -> ccTm
                   ty -> IrPack (type2irTy ty) ccTm
  let args = [(closName, IrClo), (localVarName, IrValue)]
  let code = IrFun closName IrValue args packedBody
  addDecl code
  return clos

closureConvert (Let i name headTy headTm bodyTm) = do
  localVarName <- freshLocalName   
  let openBodyTm = open localVarName bodyTm
  ccHeadTm <- closureConvert headTm
  ccBodyTm <- closureConvert openBodyTm
  return $ IrLet localVarName IrValue (IrPack (type2irTy headTy) ccHeadTm) ccBodyTm 
closureConvert (App (_, ty) tm1 tm2) = do
  bodyCC <- closureConvert tm1
  arg <- closureConvert tm2
  localVarName <- freshLocalName
  let retIrType = case ty of
                    VarTy _ -> IrValue
                    _       -> type2irTy ty
      var       = case getTy tm2 of
                    VarTy _ -> arg
                    _       -> IrPack (type2irTy ty) arg
      irArg = IrCall (IrAccess (IrVar localVarName) IrFunTy 0) [IrVar localVarName, var] retIrType
      ir = IrLet localVarName IrClo bodyCC irArg

  return ir
{-

  val <- cc tm2
  valTy <- obtenerTipo val

  funClos <- cc tm1

  funClosReturnTy <-

  Armar irler para varClosName
  IrCall (IrAccess varClosName IrFunTy 0) [varClosName, IrPack valTy val] funClosReturnTy

-}



--closureConvert (Fix i fName fTy xName xTy tm) = undefined
closureConvert _ = undefined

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
  ccBody <- closureConvert body
  let irDecl = IrVal name (type2irTy ty) ccBody
  irDecls <- runCC' decls
  return $ irDecl : irDecls
runCC' _ = abort "Error al handlear una declaracion runCC"
