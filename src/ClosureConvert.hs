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

import Control.Monad.State
import Control.Monad.Writer

data CCEnv = CCEnv { freshVarCont :: Int }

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
type2irTy _ = undefined

closureConvert :: MonadCC m => TTerm -> m Ir
closureConvert (V (p, ty) (Global name)) = 
  case ty of
    VarTy _ -> return $ IrGlobal name
    _ -> return $ IrUnpack (type2irTy ty) (IrGlobal name)
closureConvert (V (p, ty) (Free name)) = 
  case ty of
    VarTy _ -> return $ IrVar name
    _ -> return $ IrUnpack (type2irTy ty) (IrVar name)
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
  let uniformTm1 = IrPack tyTm1 ccTm1
  let uniformTm2 = IrPack tyTm2 ccTm2
  return $ IrPair uniformTm1 uniformTm2
closureConvert (UnaryOp (_, ty) op tm) = do
  ccTm <- closureConvert tm
  case op of
    Fst -> IrFst ccTm
    Snd -> IrSnd ccTm
    _                -> abort "closureConvert: Type error"
closureConvert (IfZ (_, ty) tm1 tm2 tm3) = do
  ccTm1 <- closureConvert tm1
  ccTm2 <- closureConvert tm2
  ccTm3 <- closureConvert tm3
  return $ IrIfZ ccTm1 ccTm2 ccTm3 (type2irTy ty)
  



closureConvert (Lam i name ty tm) = do
{-
  openTm <- open newVarName tm
  tmCC <- cc openTm
  freeVars <- freeVarsNOglobalNOrecursivoNOArg(buscar hasta un lambda) tmCC
  clos <- MkClosure newNameFun freeVars

  tmCCTy <- obtenerTyopo tmCC
  
  hoisting(addDecl) $ 
    IrFun newFunName IrValue [(self + newVarName, IrClo), (newVarName, IrValue)] 
    (IrPack tmCCTy tmCC)

  return clos
-}

closureConvert (App i tm1 tm2) = undefined
{-

  val <- cc tm2
  valTy <- obtenerTipo val

  funClos <- cc tm1

  funClosReturnTy <-

  Armar irler para varClosName
  IrCall (IrAccess varClosName IrFunTy 0) [varClosName, IrPack valTy val] funClosReturnTy

-}



closureConvert (Fix i fName fTy xName xTy tm) = undefined

closureConvert (Let i name headTy headTm bodyTm) = undefined


closureConvert _ = undefined

runCC :: Module -> IrDecls
runCC _ = error "runCC: implementar conversión de clausuras y hoisting"
