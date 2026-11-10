{-# LANGUAGE FlexibleInstances #-}
{-# LANGUAGE FlexibleContexts #-}
{-# OPTIONS_GHC -Wno-name-shadowing #-}
{-# OPTIONS_GHC -Wno-unrecognised-pragmas #-}
{-# HLINT ignore "Use <$>" #-}

{-|
Module      : MonadFD4
Description : Mónada con soporte para estado, errores, e IO.
Copyright   : (c) Mauro Jaskelioff, Guido Martínez, 2020.
License     : GPL-3
Maintainer  : mauro@fceia.unr.edu.ar
Stability   : experimental

Definimos la clase de mónadas 'MonadFD4' que abstrae las mónadas con soporte para estado, errores e IO,
y la mónada 'FD4' que provee una instancia de esta clase.
-}

module MonadFD4 (
  FD4,
  runFD4,
  lookupTermDecl,
  lookupTy,
  lookupTySyn,
  printnFD4,
  printFD4,
  getMode,
  getOpt,
  failPosFD4,
  failFD4,
  addDecl,
  addCont,
  freshTy,
  catchErrors,
  addTransCont,
  getTransCont,
  modifyKCont,
  getKMax,
  getKCont,
  modifyStackCont,
  getStackMax,
  getStackCont,
  MonadFD4,
  module Control.Monad.Except,
  module Control.Monad.State)
 where

import Common
import Lang
import Global
import qualified       Data.Map.Strict          as M
import Errors ( Error(..) )
import Control.Monad.State
import Control.Monad.Except
import Control.Monad.Reader
import System.IO
import Data.Maybe (Maybe(Nothing))
import Control.Monad (Monad(return))


-- * La clase 'MonadFD4'

{-| La clase de mónadas 'MonadFD4' clasifica a las mónadas con soporte para una configuración Global 'Global.Conf', 
    para operaciones @IO@, estado de tipo 'Global.GlEnv', y errores de tipo 'Errors.Error'.

Las mónadas @m@ de esta clase cuentan con las operaciones:
   - @ask :: m Conf@
   - @get :: m GlEnv@
   - @put :: GlEnv -> m ()@
   - @throwError :: Error -> m a@
   - @catchError :: m a -> (Error -> m a) -> m a@
   - @liftIO :: IO a -> m a@

y otras operaciones derivadas de ellas, como por ejemplo
   - @modify :: (GlEnv -> GlEnv) -> m ()@
   - @gets :: (GlEnv -> a) -> m a@  
-}
class (MonadIO m, MonadState GlEnv m, MonadError Error m, MonadReader Conf m) => MonadFD4 m where

freshTy  :: MonadFD4 m => m Type
freshTy = do 
  n <- gets glbCont
  addCont 
  return (VarTy ("_" ++ show n))

addCont :: MonadFD4 m => m ()
addCont = modify (\s -> (s { glbCont = 1 + glbCont s }))

addTransCont :: MonadFD4 m => m ()
addTransCont = modify (\s -> (s { glbTransCont = 1 + glbTransCont s }))

getTransCont :: MonadFD4 m => m Int
getTransCont = gets glbTransCont

modifyStackCont :: MonadFD4 m => Int -> m ()
modifyStackCont n = do
  cont <- getStackCont
  let newStackCont = cont + n
  m <- getStackMax
  if newStackCont > m 
    then modify (\s -> (s { glbStackMax = newStackCont, glbStackCont = newStackCont }))
    else modify (\s -> (s { glbStackCont = newStackCont }))

getStackCont :: MonadFD4 m => m Int
getStackCont = gets glbStackCont

getStackMax:: MonadFD4 m => m Int
getStackMax = gets glbStackMax

modifyKCont :: MonadFD4 m => Int -> m ()
modifyKCont n = do
  cont <- getKCont
  let newKCont = cont + n
  m <- getKMax
  if newKCont > m 
    then modify (\s -> (s { glbKMax = newKCont, glbKCont = newKCont }))
    else modify (\s -> (s { glbKCont = newKCont }))

getKCont :: MonadFD4 m => m Int
getKCont = gets glbKCont

getKMax:: MonadFD4 m => m Int
getKMax = gets glbKMax

getOpt :: MonadFD4 m => m Bool
getOpt = asks opt

getMode :: MonadFD4 m => m Mode
getMode = asks modo

printnFD4 :: MonadFD4 m => String -> m ()
printnFD4 = liftIO . putStrLn

printFD4 :: MonadFD4 m => String -> m ()
printFD4 = liftIO . putStr

-- Añadimos una declaración al entorno.
addDecl :: MonadFD4 m => Decl TTerm -> m ()
addDecl d@(DeclTerm _ _ _ _) = addTermDecl d
   where 
      -- Añadimos una declaración de un término global al entorno. Llamarla con una declaración
      -- de un sinónimo no tiene efecto 
      addTermDecl :: MonadFD4 m => Decl TTerm -> m ()
      addTermDecl d@(DeclTerm _ _ _ _) = modify (\s -> s { glbTerms = d : glbTerms s })
      addTermDecl _                    = return ()
addDecl d@(DeclType _ _ _)   = addSynDecl d
   where 
      -- Añadimos una declaración de un sinónimo al entorno. Llamarla con una declaración
      -- de un término no tiene efecto
      addSynDecl :: MonadFD4 m => Decl TTerm -> m ()
      addSynDecl (DeclType _ name ty) = 
        let
          ty' = baseType ty
        in
          modify (\s -> s { glbTypes = M.insert name ty' (glbTypes s) })
      addSynDecl _                  = return ()
      baseType :: Type -> Type
      baseType (FunTy t1 t2) = FunTy (baseType t1) (baseType t2)
      baseType (TupleTy t1 t2) = TupleTy (baseType t1) (baseType t2)
      baseType (SynTy _ t) = baseType t
      baseType ty = ty

-- lookup de un término global
lookupTermDecl :: MonadFD4 m => Name -> m (Maybe TTerm)
lookupTermDecl nm = do
     s <- get
     case filter (hasName nm) (glbTerms s) of
       (DeclTerm { declBody=e }):_ -> return (Just e)
       (DeclType _ _ _):_ -> return Nothing
       [] -> return Nothing
   where 
      hasName :: Name -> Decl a -> Bool
      hasName nm (DeclTerm { declName = nm' }) = nm == nm'
      hasName _ _                              = False

lookupTy :: MonadFD4 m => Name -> m (Maybe TyScheme)
lookupTy nm = do
      s <- get
      return $ lookup nm (tyEnv s)

lookupTySyn :: MonadFD4 m => Name -> m (Maybe Type)
lookupTySyn nm = do
      s <- get
      return $ M.lookup nm (synEnv s)

failPosFD4 :: MonadFD4 m => Pos -> String -> m a
failPosFD4 p s = throwError (ErrPos p s)

failFD4 :: MonadFD4 m => String -> m a
failFD4 = failPosFD4 NoPos

catchErrors  :: MonadFD4 m => m a -> m (Maybe a)
catchErrors c = catchError (Just <$> c)
                           (\e -> liftIO $ hPrint stderr e
                              >> return Nothing)

----
-- Importante, no eta-expandir porque GHC no hace una
-- eta-contracción de sinónimos de tipos
-- y Main no va a compilar al escribir `InputT FD4 ()`

-- | El tipo @FD4@ es un sinónimo de tipo para una mónada construida usando dos transformadores de mónada sobre la mónada @IO@.
-- El transformador de mónad @ExcepT Error@ agrega a la mónada IO la posibilidad de manejar errores de tipo 'Errors.Error'.
-- El transformador de mónadas @StateT GlEnv@ agrega la mónada @ExcepT Error IO@ la posibilidad de manejar un estado de tipo 'Global.GlEnv'.
type FD4 = ReaderT Conf (StateT GlEnv (ExceptT Error IO))

-- | Esta es una instancia vacía, ya que 'MonadFD4' no tiene funciones miembro.
instance MonadFD4 FD4

-- 'runFD4\'' corre una computación de la mónad 'FD4' en el estado inicial 'Global.initialEnv' 
runFD4' :: FD4 a -> Conf -> IO (Either Error (a, GlEnv))
runFD4' c conf =  runExceptT $ runStateT (runReaderT c conf)  initialEnv

runFD4:: FD4 a -> Conf -> IO (Either Error a)
runFD4 c conf = fmap fst <$> runFD4' c conf
