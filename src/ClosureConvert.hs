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

closureConvert :: MonadCC m => TTerm -> m Ir
closureConvert (V _ (Global name)) = 
  return $ IrGlobal name
closureConvert (V _ (Free name)) = 
  return $ IrVar name
closureConvert (V _ (Bound _)) =
  abort "Error" -- Si está Bound lanzamos error.
                -- Siempre abrimos los terminos al convertirlos
closureConvert (Const _ const) = 
  return $ IrConst const
closureConvert (Lam i name ty tm) = do
  varName <- freshLocalName
  closName <- freshLocalName
  let (FunTy varTy _) = ty
  let openTm = open varName tm
  let var = IrVar varName
  let clos = MkClosure closName [(IrPack IrValue var)]  -- Ver el IrValue
  return ()
  
closureConvert (App i tm1 tm2) = undefined
closureConvert (Print i str tm) = undefined
closureConvert (BinaryOp i op tm1 tm2) = undefined
closureConvert (Fix i fName fTy xName xTy tm) = undefined
closureConvert (IfZ i tm1 tm2 tm3) = undefined
closureConvert (Let i name headTy headTm bodyTm) = undefined
closureConvert (Tuple i tm1 tm2) = undefined
closureConvert (UnaryOp i op tm) = undefined
closureConvert _ = undefined

runCC :: Module -> IrDecls
runCC _ = error "runCC: implementar conversión de clausuras y hoisting"
