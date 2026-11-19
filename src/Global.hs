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
import qualified       Data.Map.Strict          as M

type SynMap = M.Map Name Type

-- Modificamos el tipo para incluir un entorno para los sinónimos de tipos
-- TP4 Cek: Modificamos para agregar contador de transiciones y profundidad 
-- maxima de la continuación.
data GlEnv = GlEnv {glbTerms :: [Decl TTerm], 
                    glbTypes :: SynMap,
                    glbCont :: Int,
                    glbKMax :: Int,
                    glbKCont :: Int,
                    glbStackMax :: Int,
                    glbStackCont :: Int,
                    glbTransCont :: Int}

-- ^ Entorno de tipado de declaraciones globales
tyEnv :: GlEnv ->  [(Name, TyScheme)]
tyEnv g = map (\d -> (declName d, declTy d)) (glbTerms g)

-- ^ Entorno de tipado de declaraciones globales
synEnv :: GlEnv ->  SynMap
synEnv g = glbTypes g

{-
 Tipo para representar las banderas disponibles en línea de comando.
-}
data Mode =
    Typecheck
  | Eval
  | Cek Bool
  | ByteComp Bool
  | RunVM
  | CC

data Conf = Conf {
    opt :: Bool,          --  ^ True, si estan habilitadas las optimizaciones.
    modo :: Mode
}

-- | Valor del estado inicial
initialEnv :: GlEnv
initialEnv = GlEnv  [] M.empty 0 0 0 0 0 0
