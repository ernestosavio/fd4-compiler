{-|
Module      : Eval
Description : Evalúa un término siguiendo la semántica big-step
Copyright   : (c) Mauro Jaskelioff, Guido Martínez, 2020.
License     : GPL-3
Maintainer  : mauro@fceia.unr.edu.ar
Stability   : experimental

Este módulo evaluá términos siguiendo la semántica big-step (estrategia CBV)
-}

module Eval where

import Common ( abort )
import Lang
import Subst ( subst2, subst )
import MonadFD4 ( MonadFD4, lookupTermDecl, failFD4, printnFD4 )
import PPrint ( ppName, pp )

-- | Semántica de operadores binarios
semBinOp :: BinaryOp -> Int -> Int -> Int
semBinOp Add x y=  x + y
semBinOp Sub x y = max 0 (x - y)

semUnOp :: UnaryOp -> Tm info var -> Tm info var
semUnOp Fst (Tuple _ t1 _) = t1
semUnOp Snd (Tuple _ _ t2) = t2
semUnOp _ _ = abort $ "Error de tipo en runtime!: UnaryOp "

-- | Evaluador de términos CBV
eval ::  MonadFD4 m => TTerm -> m TTerm
eval (V _ (Global nm)) = do
  -- unfold and keep going
  mtm <- lookupTermDecl nm
  case mtm of
    Nothing -> failFD4 $ "Error de ejecución: variable no declarada: " ++ ppName nm
    Just t -> eval t

eval (App _p l r) = do
     le <- eval l
     re <- eval r
     case (le, re) of
        (Lam _ _y _ m, n) ->
           eval (subst n m)
        (ff@(Fix _ _f _ _ _ t), n) ->
           eval (subst2 ff n t)
        _ ->
           abort("Error de tipo en runtime " ++ show (le, re))
eval (Print _p str t) = do
        te <- eval t
        case te of
          Const _ (CNat n) -> do printnFD4 (str++show n)
                                 return te
          _                -> do pt <- pp te 
                                 abort $ "Error de tipo en runtime! : Print " ++ pt

eval (BinaryOp p op t u) = do
        te <- eval t
        ue <- eval u
        case (te,ue) of
          (Const _ (CNat n), Const _ (CNat m)) -> return $ Const p (CNat (semBinOp op n m))
          _       -> do pt <- pp te
                        abort $ "Error de tipo en runtime!: BinaryOp "++ pt
eval (IfZ _p c t e) = do
     ce <- eval c
     case ce of
       Const _ (CNat 0) -> eval t
       Const _ (CNat _) -> eval e
       _c' -> abort "Error de tipo en runtime!: IfZ"
eval (Let _ _ _ m n) = do
    v <- eval m
    eval (subst v n)
eval (Tuple p t1 t2) = do
        tt1 <- eval t1
        tt2 <- eval t2
        return (Tuple p tt1 tt2)
eval (UnaryOp _p op t) = do
        tt <- eval t
        return (semUnOp op tt)

-- nada más para reducir
eval t = return t
