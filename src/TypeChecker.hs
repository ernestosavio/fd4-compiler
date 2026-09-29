{-|
Module      : Typechecker
Description : Chequeo de tipos de términos y declaraciones.
Copyright   : (c) Mauro Jaskelioff, Guido Martínez, 2020.
License     : GPL-3
Maintainer  : mauro@fceia.unr.edu.ar
Stability   : experimental

-}
module TypeChecker (
   tcDecl 
   ) where

import Lang
import Global
import MonadFD4
import PPrint
import Subst
import Common
import Control.Monad ( when )
import Foreign (allocaArray0)
import Data.Maybe (Maybe(Nothing))
import                     Data.List.Extra                ((\\))
import qualified           Data.Map.Strict          as M
import GHC.Base (TyCon(TyCon))

----------------------------- Sustituciones ---------------------------------
applyTy :: TySubst -> Type -> Type
applyTy _ NatTy           = NatTy
applyTy _ UnitTy          = UnitTy
applyTy s (FunTy t1 t2)   = FunTy (applyTy s t1) (applyTy s t2)
applyTy s (TupleTy t1 t2) = TupleTy  (applyTy s t1) (applyTy s t2)
applyTy s (SynTy name ty) = SynTy name (applyTy s ty)
applyTy s ty@(VarTy name) = 
  case (M.lookup) name s of
    Nothing  -> ty
    Just ty' -> ty'

compose :: TySubst -> TySubst -> TySubst
compose s2 s1 = 
  let
    s1' = M.mapWithKey (aux s2) s1
  in
    M.union s1' s2
  where
  aux :: TySubst -> Name -> Type -> Type
  aux s name t1 =
    case M.lookup name s of
      Nothing -> t1
      Just t2 -> t2

applyScheme :: TySubst -> TyScheme -> TyScheme
applyScheme s (Forall btv ty) = 
  let 
    s' = M.filterWithKey (\n _ -> notElem n btv) s
  in 
    Forall btv (applyTy s' ty)
                 
applyEnv :: TySubst -> [(Name, TyScheme)] -> [(Name, TyScheme)]
applyEnv _ [] = []
applyEnv s ((name, sch) : rest) = 
  let 
    sch' = applyScheme s sch 
  in
    (name, sch') : (applyEnv s rest)

------------ Generalización, instanciación y unificación.  -----------------
generalize :: [(Name, TyScheme)] -> Type -> TyScheme
generalize env ty = 
  let
    ftvTy        = freeVarsTy ty
    ftvEnv       = freeVarsEnv env
    boundVars    = (ftvTy \\ ftvEnv)
  in
    Forall boundVars ty

substVarTy :: Name -> Name -> Type -> Type
substVarTy oldName newName ty@(VarTy name)   = 
  if (name == oldName) then (VarTy newName) else ty
substVarTy oldName newName (FunTy ty1 ty2)   =
  let
    ty1' = substVarTy oldName newName ty1
    ty2' = substVarTy oldName newName ty2
  in
    FunTy ty1' ty2'
substVarTy oldName newName (TupleTy ty1 ty2) =
  let
    ty1' = substVarTy oldName newName ty1
    ty2' = substVarTy oldName newName ty2
  in
    TupleTy ty1' ty2'
substVarTy oldName newName (SynTy name ty)   =
  let 
    ty' = substVarTy oldName newName ty
  in
    SynTy name ty'
substVarTy _ _ ty                            = ty

instantiate :: MonadFD4 m => TyScheme -> m Type
instantiate (Forall [] ty)               = return ty
instantiate (Forall (name : restBtv) ty) = do
    ty' <- instantiateTy name ty
    instantiate (Forall restBtv ty')
  where
  instantiateTy :: MonadFD4 m => Name -> Type -> m Type
  instantiateTy n t = do
    var <- freshTy
    case var of
      (VarTy varName) -> return (substVarTy n varName t)
      _               -> failFD4 "instantiate: freshTy does not return VarTy"

mgu :: Type -> Type -> Either UnifyErr TySubst
mgu (SynTy _ type1) type2 = mgu type1 type2
mgu type1 (SynTy _ type2) = mgu type1 type2
mgu type1 type2           = mgu' type1 type2
  where
  mgu' :: Type -> Type -> Either UnifyErr TySubst
  mgu' (FunTy ty1 ty2) (FunTy ty1' ty2')     = do
    s1 <- mgu ty1 ty1'
    s2 <- mgu (applyTy s1 ty2) (applyTy s1 ty2')
    return (compose s2 s1)
  mgu' (TupleTy ty1 ty2) (TupleTy ty1' ty2') = do
    s1 <- mgu ty1 ty1'
    s2 <- mgu (applyTy s1 ty2) (applyTy s1 ty2')
    return (compose s2 s1)
  mgu' (VarTy varName1) ty@(VarTy varName2)  = 
    if (varName1 == varName2)
      then Right (M.empty) 
      else Right (M.singleton varName1 ty)
  mgu' (VarTy varName) ty                    = checkOccursCheck varName ty
  mgu' ty (VarTy varName)                    = checkOccursCheck varName ty
  mgu' ty1 ty2                               =
    if equivalentTypes ty1 ty2 
      then Right (M.empty) 
      else Left (Mismatch ty1 ty2)

unifyExpect :: MonadFD4 m => Pos -> Type -> Type -> m TySubst
unifyExpect p ty1 ty2 =
  case mgu ty1 ty2 of
    Left (Mismatch ty1' ty2') ->
      failPosFD4 p $ "unify: Mismatch with types" ++
                       ppTy (transType ty1) ++ "and" ++ ppTy (transType ty2) ++ 
                       ". Mismatch in: " ++ ppTy (transType ty1') ++ "=" ++ ppTy (transType ty2')
    Left (Occurs name ty)     -> 
      failPosFD4 p $ "unify: OccursCheck with types" ++
                       ppTy (transType ty1) ++ "and" ++ ppTy (transType ty2) ++
                       ". OccursCheck in" ++ ppName name ++ "with" ++ ppTy (transType ty)
    Right s                   -> return s

------------------------------- Inferidor.  --------------------------------

infer :: MonadFD4 m => [(Name, TyScheme)] -> Term -> m (TySubst, TTerm)
infer _ (Const p tm@(CNat _)) = return (M.empty, (Const (p, NatTy) tm))
infer _ (Const p CUnit) = return (M.empty, (Const (p, UnitTy) CUnit))
infer _ (V p (Bound _)) = failPosFD4 p "inferidor: No deberia haber variables Bound"
infer env (V p tm@(Free n)) =
  case lookup n env of
    Nothing  -> failPosFD4 p $ "inferidor: Variable Free no declarada "++ppName n
    Just sch -> do
      ty <- instantiate sch
      return (M.empty, (V (p, ty) tm))
infer env (V p tm@(Global n)) =
  case lookup n env of
    Nothing  -> failPosFD4 p $ "inferidor: Variable Global no declarada "++ppName n
    Just sch -> do
      ty <- instantiate sch
      return (M.empty, (V (p, ty) tm))
infer env (Lam p x xTy tm) = do
  let newEnv     = (x, monoTy xTy) : env
      tmOpen     = open x tm
  (s, tm')      <- infer newEnv tmOpen
  let alpha      = (applyTy s xTy)
      inferTy    = FunTy alpha (getTy tm')
      inferTTerm = Lam (p, inferTy) x alpha (close x tm')
  return (s, inferTTerm)
infer env (App p tm1 tm2) = do
  (s1, tm1')    <- infer env tm1
  let newEnv     = applyEnv s1 env
  (s2, tm2')    <- infer newEnv tm2
  beta          <- freshTy
  let ty1        = getTy tm1'
      ty2        = getTy tm2'
      unifyTy    = applyTy s2 ty1
      unifyTy'   = FunTy ty2 beta
  s3            <- unifyExpect p unifyTy unifyTy' 
  let inferTy    = applyTy s3 beta
      inferTTerm = App (p, inferTy) tm1' tm2'
      s          = compose s3 (compose s2 s1)
  return (s, inferTTerm)
infer env (Tuple p tm1 tm2) = do
  (s1, tm1')    <- infer env tm1
  let newEnv     = applyEnv s1 env
  (s2, tm2')    <- infer newEnv tm2
  let ty1        = getTy tm1'
      ty2        = getTy tm2'
      ty1'       = applyTy s2 ty1
      inferTy    = TupleTy ty1' ty2
      inferTTerm = Tuple (p, inferTy) tm1' tm2'
      s          = compose s2 s1
  return (s, inferTTerm)
infer env (UnaryOp p Fst tm) = do
  (s1, tm')     <- infer env tm 
  alpha         <- freshTy
  beta          <- freshTy
  let unifyTy    = TupleTy alpha beta
      unifyTy'   = getTy tm'
  s2            <- unifyExpect p unifyTy unifyTy'
  let inferTy    = applyTy s2 alpha
      inferTTerm = UnaryOp (p, inferTy) Fst tm'
      s          = compose s2 s1
  return (s, inferTTerm)
infer env (UnaryOp p Snd tm) = do
  (s1, tm')     <- infer env tm 
  alpha         <- freshTy
  beta          <- freshTy
  let unifyTy    = TupleTy alpha beta
      unifyTy'   = getTy tm'
  s2            <- unifyExpect p unifyTy unifyTy'
  let inferTy    = applyTy s2 beta
      inferTTerm = UnaryOp (p, inferTy) Snd tm'
      s          = compose s2 s1
  return (s, inferTTerm)
infer env (BinaryOp p op tm1 tm2) = do
  (s1, tm1')    <- infer env tm1
  let newEnv     = applyEnv s1 env
  (s2, tm2')    <- infer newEnv tm2
  let ty1        = getTy tm1'
      ty2        = getTy tm2'
      ty1'       = applyTy s2 ty1
  s3            <- unifyExpect p NatTy ty1'
  let ty2'       = applyTy s3 ty2
  s4            <- unifyExpect p NatTy ty2'
  let s          = compose s4 (compose s3 (compose s2 s1))
      inferTTerm = BinaryOp (p, NatTy) op tm1' tm2'
  return (s, inferTTerm)
infer env (IfZ p tm1 tm2 tm3) = do
  (s1, tm1')    <- infer env tm1
  let ty1        = getTy tm1'
  s1Unify       <- unifyExpect p NatTy ty1
  let s1'        = compose s1Unify s1
  let newEnv     = applyEnv s1' env
  (s2, tm2')    <- infer newEnv tm2
  let s2'        = compose s2 s1'
  let newEnv'    = applyEnv s2' newEnv
  (s3, tm3')    <- infer newEnv' tm3
  let   ty2      = getTy tm2'
        ty3      = getTy tm3'
        ty2'     = applyTy s3 ty2 
  s4            <- unifyExpect p ty2' ty3
  let s          = compose s4 (compose s3 s2')
      inferTy    = applyTy s ty3
      inferTTerm = IfZ (p, inferTy) tm1' tm2' tm3'
  return (s, inferTTerm)
infer env (Print p str tm) = do
  (s1, tm')     <- infer env tm
  let ty         = getTy tm'
  s2            <- unifyExpect p NatTy ty
  let s          = compose s2 s1
      inferTy    = applyTy s2 ty
      inferTTerm = Print (p, inferTy) str tm'
  return (s, inferTTerm)
infer env (Fix p f fTy x xTy tm) = do
  beta          <- freshTy
  let unifyTy    = FunTy xTy beta
  s1            <- unifyExpect p fTy unifyTy
  let fTy'       = applyTy s1 fTy
      xTy'       = applyTy s1 xTy
  let newEnv     = (f, monoTy fTy') : (x, monoTy xTy') : env
      openTm     = open2 f x tm
  (s2, openTm') <- infer newEnv openTm
  let ty         = getTy openTm'
      beta'      = applyTy s2 beta
  s3            <- unifyExpect p ty beta'
  let s          = compose s3 (compose s2 s1)
      xTy''      = applyTy s xTy'
      ty'        = applyTy s3 ty
      fTy''      = FunTy xTy'' ty'
      inferTTerm = Fix (p, fTy'') f fTy'' x xTy'' (close2 f x openTm')
  return (s, inferTTerm)
infer env (Let p x xTy headTm bodyTm) = do
  (s1, headTm')     <- infer env headTm
  let headTy         = getTy headTm'
  s1Unify           <- unifyExpect p xTy headTy
  let s1'            = compose s1Unify s1
      newEnv         = applyEnv s1' env
      headTy'        = applyTy s1' headTy
      tyGenSch       = generalize newEnv headTy'
      newEnv'        = (x, tyGenSch) : newEnv
      openBodyTm     = open x bodyTm
  (s2, openBodyTm') <- infer newEnv' openBodyTm
  let s              = compose s2 s1'
      xTy'           = applyTy s xTy
      bodyTy         = getTy openBodyTm'
      inferTTerm     = Let (p, bodyTy) x xTy' headTm' (close x openBodyTm')
  return (s, inferTTerm)
  
-------------------------------- zonking ----------------------------------

zonkTm :: TySubst -> TTerm -> TTerm
zonkTm s (V (p, ty) var)                         = V (p, applyTy s ty) var
zonkTm s (Const (p, ty) c)                       = Const (p, applyTy s ty) c
zonkTm s (Lam (p, ty) x xTy (Sc1 tm))            =
  let
    ty'  = applyTy s ty
    xTy' = applyTy s xTy
    tm'  = zonkTm s tm
  in
    Lam (p, ty') x xTy' (Sc1 tm')
zonkTm s (App (p, ty) tm1 tm2)                   =
  let
    ty'  = applyTy s ty
    tm1' = zonkTm s tm1
    tm2' = zonkTm s tm2
  in
    App (p, ty') tm1' tm2'
zonkTm s (Print (p, ty) str tm)                  =
  let
    ty' = applyTy s ty
    tm' = zonkTm s tm
  in
    Print (p, ty') str tm'
zonkTm s (BinaryOp (p, ty) op tm1 tm2)           =
  let
    ty'  = applyTy s ty
    tm1' = zonkTm s tm1
    tm2' = zonkTm s tm2
  in
    BinaryOp (p, ty') op tm1' tm2'
zonkTm s (Fix (p, ty) f fTy x xTy (Sc2 tm))      =
  let
    ty'  = applyTy s ty
    xTy' = applyTy s xTy
    fTy' = applyTy s fTy
    tm'  = zonkTm s tm
  in
    Fix (p, ty') f fTy' x xTy' (Sc2 tm')
zonkTm s (IfZ (p, ty) tm1 tm2 tm3)               =
  let
    ty'  = applyTy s ty
    tm1' = zonkTm s tm1
    tm2' = zonkTm s tm2
    tm3' = zonkTm s tm3
  in
    IfZ (p, ty') tm1' tm2' tm3'
zonkTm s (Let (p, ty) x xTy headTm (Sc1 bodyTm)) =
  let
    ty'     = applyTy s ty
    xTy'    = applyTy s xTy
    headTm' = zonkTm s headTm
    bodyTm' = zonkTm s bodyTm
  in
    Let (p, ty') x xTy' headTm' (Sc1 bodyTm')
zonkTm s (Tuple (p, ty) tm1 tm2)                 =
  let
    ty'  = applyTy s ty
    tm1' = zonkTm s tm1
    tm2' = zonkTm s tm2
  in
    Tuple (p, ty') tm1' tm2'
zonkTm s (UnaryOp (p, ty) op tm)                 =
  let
    ty' = applyTy s ty
    tm' = zonkTm s tm
  in
    UnaryOp (p, ty') op tm'

-- | 'tcDecl' chequea el tipo de una declaración contra el tipo declarado
-- y la agrega al entorno de tipado de declaraciones globales
tcDecl :: MonadFD4 m  => Decl Term -> m (Decl TTerm)
tcDecl (DeclTerm p n (Forall _ ty) t) = do
    --chequear si el nombre ya está declarado
    mty <- lookupTy n
    case mty of
        Nothing -> do  --no está declarado
          s          <- get
          (sust, tt) <- infer (tyEnv s) t
          let inferTy = getTy tt
          sust'      <- unifyExpect p inferTy ty
          let tt'     = zonkTm (compose sust' sust) tt
              ty'     = getTy tt'
              sch     = generalize (tyEnv s) ty'
          return (DeclTerm p n sch tt')
        Just _  -> failPosFD4 p $ n ++" ya está declarado"
tcDecl (DeclType p n ty) = do
    --chequear si el nombre ya está declarado
    sty <- lookupTySyn n
    case sty of
        Nothing -> return (DeclType p n ty)
        Just _  -> failPosFD4 p $ n ++" ya está declarado"
