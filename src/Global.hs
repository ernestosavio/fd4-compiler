{-|
Module      : Global
Description : Define el estado global del compilador
Copyright   : (c) Mauro Jaskelioff, Guido Martínez, 2020.
License     : GPL-3
Maintainer  : mauro@fceia.unr.edu.ar
Stability   : experimental

-}
module Global where

import Lang

-- Modificamos el tipo para incluir un entorno para los sinónimos de tipos
-- TP4 Cek: Modificamos para agregar contador de transiciones y profundidad 
-- maxima de la continuación.
data GlEnv = GlEnv {glbTerms :: [Decl TTerm], 
                    glbTypes :: [Decl TTerm],
                    glbCont :: Int,
                    glbKMax :: Int,
                    glbKCont :: Int,
                    glbTransCont :: Int}

-- ^ Entorno de tipado de declaraciones globales
tyEnv :: GlEnv ->  [(Name, TyScheme)]
tyEnv g = map (\d -> (declName d, declTy d)) (glbTerms g)

-- ^ Entorno de tipado de declaraciones globales
synEnv :: GlEnv ->  [(Name,Type)]
synEnv g = map (\d -> (declName d, declBodyTy d)) (glbTypes g)

{-
 Tipo para representar las banderas disponibles en línea de comando.
-}
data Mode =
    Typecheck
  | Eval
  | Cek Bool
  | ByteComp
  | RunVM

data Conf = Conf {
    opt :: Bool,          --  ^ True, si estan habilitadas las optimizaciones.
    modo :: Mode
}

-- | Valor del estado inicial
initialEnv :: GlEnv
initialEnv = GlEnv  [] [] 0 0 0 0
