{-|
Module      : Typechecker
Description : Chequeo de tipos de términos y declaraciones.
Copyright   : (c) Mauro Jaskelioff, Guido Martínez, 2020.
License     : GPL-3
Maintainer  : mauro@fceia.unr.edu.ar
Stability   : experimental

-}
module TypeChecker (
   tc,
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
applyTy _ NatTy = NatTy
applyTy _ UnitTy = UnitTy
applyTy s (FunTy t1 t2) = FunTy (applyTy s t1) (applyTy s t2)
applyTy s (TupleTy t1 t2) = TupleTy  (applyTy s t1) (applyTy s t2)
applyTy s (SynTy name ty) = SynTy name (applyTy s ty)
applyTy s ty@(VarTy name) = case (M.lookup) name s of
                              Nothing  -> ty
                              Just ty' -> ty'

compose :: TySubst -> TySubst -> TySubst
-- compose s2 s1 = M.union (M.map (applyTy s2) s1) s2
compose s2 s1 = 
  let
    s1' = M.mapWithKey (aux s2) s1
  in
    M.union s1' s2
  where
  aux :: TySubst -> Name -> Type -> Type
  aux s name t1 = case M.lookup name s of
                  Nothing -> t1
                  (Just t2) -> t2

applyScheme :: TySubst -> TyScheme -> TyScheme
applyScheme s (Forall ns ty) = 
  let 
    s' = M.filterWithKey (\x _ -> notElem x ns) s
  in 
    Forall ns (applyTy s' ty)
                 
applyEnv :: TySubst -> [(Name, TyScheme)] -> [(Name, TyScheme)]
applyEnv _ [] = []
applyEnv s ((name, tysch) : rest) = 
  let 
    tysch' = applyScheme s tysch 
  in
    (name, tysch') : (applyEnv s rest)

------------ Generalización, instanciación y unificación.  -----------------
generalize :: [(Name, TyScheme)] -> Type -> TyScheme
generalize env ty = 
  let
    xs = freeVarsTy ty
    ys = freeVarsEnv env
    boundVars = (xs \\ ys)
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
instantiate (Forall [] ty)            = return ty
instantiate (Forall (name : rest) ty) = do
    ty' <- instantiateTy name ty
    instantiate (Forall rest ty')
  where
  instantiateTy :: MonadFD4 m => Name -> Type -> m Type
  instantiateTy n t = do
    var <- freshTy
    case var of
      (VarTy varName) -> return (substVarTy n varName t)
      _ -> failFD4 "instantiate: freshTy does not return VarTy"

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
  mgu' (VarTy name1) ty@(VarTy name2) = 
    if (name1 == name2)
      then Right (M.empty) 
      else Right (M.singleton name1 ty)
  mgu' (VarTy name) ty = checkOccursCheck name ty
  mgu' ty (VarTy name) = checkOccursCheck name ty
  mgu' ty1 ty2 =
    if equivalentTypes ty1 ty2 then Right (M.empty) else Left (Mismatch ty1 ty2)

unifyExpect :: MonadFD4 m => Pos -> Type -> Type -> m TySubst
unifyExpect pos ty1 ty2 =
  case mgu ty1 ty2 of
    Left (Mismatch ty1' ty2') ->
      failPosFD4 pos $ "unify: Mismatch with types" ++
                       ppTy (transType ty1) ++ "and" ++ ppTy (transType ty2) ++ 
                       ". Mismatch in: " ++ ppTy (transType ty1') ++ "=" ++ ppTy (transType ty2')
    Left (Occurs name ty) -> 
      failPosFD4 pos $ "unify: OccursCheck with types" ++
                       ppTy (transType ty1) ++ "and" ++ ppTy (transType ty2) ++
                       ". OccursCheck in" ++ ppName name ++ "with" ++ ppTy (transType ty)
    Right s -> return s

------------------------------- Inferidor.  --------------------------------
infer :: MonadFD4 m => [(Name, TyScheme)] -> Term -> m (TySubst, TTerm)
infer _ (Const p tm@(CNat n)) = return (M.empty, (Const (p, NatTy) tm))
infer _ (Const p CUnit) = return (M.empty, (Const (p, UnitTy) CUnit))
infer _ (V p (Bound _)) = failPosFD4 p "inferidor: No deberia haber variables Bound"
infer env (V p tm@(Free n)) =
  case lookup n env of
    Nothing -> failPosFD4 p $ "inferidor: Variable no declarada "++ppName n
    Just sch -> do
      ty <- instantiate sch
      return (M.empty, (V (p, ty) tm))
infer env (V p tm@(Global n)) =
  case lookup n env of
    Nothing -> failPosFD4 p $ "inferidor: Variable no declarada "++ppName n
    Just sch -> do
      ty <- instantiate sch
      return (M.empty, (V (p, ty) tm))
infer env (Lam p n ty (Sc1 tm)) = do
  let newEnv = (n, monoTy ty) : env
      tmOpen = open n (Sc1 tm)
  (s, tm') <- infer newEnv tmOpen
  let newTyVar = (applyTy s ty)
      ty'' = FunTy newTyVar (getTy tm')
  return (s, Lam (p, ty'') n newTyVar (close n tm'))
infer env (App p tm1 tm2) = do
  (s1, tm1')    <- infer env tm1
  let newEnv     = applyEnv s1 env
  (s2, tm2')    <- infer newEnv tm2
  newTyVar      <- freshTy
  let ty1        = getTy tm1'
      ty2        = getTy tm2'
      unifyTy    = applyTy s2 ty1
      unifyTy'   = FunTy ty2 newTyVar
  s3            <- unifyExpect p unifyTy unifyTy' 
  let inferTy    = applyTy s3 newTyVar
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
  s4            <- unifyExpect p NatTy (applyTy s3 ty2)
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
  let s = compose s4 (compose s3 s2') -- Hay que componer con s1?
      inferTy    = applyTy s ty3
      inferTTerm = IfZ (p, inferTy) tm1' tm2' tm3'
  return (s, inferTTerm)
infer env (Print p str tm) = do
  (s1, tm')     <- infer env tm
  let         ty = getTy tm'
  s2            <- unifyExpect p NatTy ty
  let s          = compose s2 s1
      inferTy    = applyTy s2 ty
      inferTTerm = Print (p, inferTy) str tm'
  return (s, inferTTerm)
infer env (Fix p f fTy x xTy tm) = do
  beta <- freshTy
  s1 <- unifyExpect p fTy (FunTy xTy beta)
  let fTy' = applyTy s1 fTy
      xTy' = applyTy s1 xTy
  let newEnv = (f, monoTy fTy') : (x, monoTy xTy') : env
      openTm = open2 f x tm
  (s2, openTm') <- infer newEnv openTm
  let ty = getTy openTm'
      beta' = applyTy s2 beta
  s3 <- unifyExpect p ty beta'
  let s = compose s3 (compose s2 s1) -- Hay que componer con s1 ?
      alpha' = applyTy s xTy'
      beta'' = applyTy s3 ty
      fTy'' = FunTy alpha' beta''
      inferTTerm = Fix (p, fTy'') f fTy'' x alpha' (close2 f x openTm')
  return (s, inferTTerm)
infer env (Let p name ty headTm bodyTm) = do
  (s1, headTm') <- infer env headTm
  s1Unify <- unifyExpect  p ty (getTy headTm')
  let s1' = compose s1Unify s1
      newEnv = applyEnv s1' env
      tyGenSch = generalize newEnv (applyTy s1' (getTy headTm')) -- aca habia ty en vez del getTy headTm', pero no andaba
      newEnv' = (name, tyGenSch) : newEnv
      openBodyTm = open name bodyTm
  (s2, openBodyTm') <- infer newEnv' openBodyTm
  let s = compose s2 s1'
      ty' = applyTy s ty -- ??? porque con esta linea no andaba
      --ty' = applyTy s (getTy headTm') -- y con esta si
      bodyTy = getTy openBodyTm'
      inferTTerm = Let (p, bodyTy) name ty' headTm' (close name openBodyTm')
  return (s, inferTTerm) 
  

-------------------------------- zoonking ----------------------------------

zonkTm :: TySubst -> TTerm -> TTerm
zonkTm s (V (p, ty) var) = V (p, applyTy s ty) var
zonkTm s (Const (p, ty) c) = Const (p, applyTy s ty) c
zonkTm s (Lam (p, ty) x xTy (Sc1 tm)) = 
  let
    ty' = applyTy s ty
    xTy' = applyTy s xTy
    tm' = zonkTm s tm
  in
    Lam (p, ty') x xTy' (Sc1 tm')
zonkTm s (App (p, ty) tm1 tm2) = 
  let
    ty' = applyTy s ty
    tm1' = zonkTm s tm1
    tm2' = zonkTm s tm2
  in
    App (p, ty') tm1' tm2'
zonkTm s (Print (p, ty) str tm) =
  let
    ty' = applyTy s ty
    tm' = zonkTm s tm
  in
    Print (p, ty') str tm'
zonkTm s (BinaryOp (p, ty) op tm1 tm2) =
  let
    ty' = applyTy s ty
    tm1' = zonkTm s tm1
    tm2' = zonkTm s tm2
  in
    BinaryOp (p, ty') op tm1' tm2'
zonkTm s (Fix (p, ty) f fTy x xTy (Sc2 tm)) =
  let
    ty' = applyTy s ty
    xTy' = applyTy s xTy
    fTy' = applyTy s fTy
    tm' = zonkTm s tm
  in
    Fix (p, ty') f fTy' x xTy' (Sc2 tm')
zonkTm s (IfZ (p, ty) tm1 tm2 tm3) =
  let
    ty' = applyTy s ty
    tm1' = zonkTm s tm1
    tm2' = zonkTm s tm2
    tm3' = zonkTm s tm3
  in
    IfZ (p, ty') tm1' tm2' tm3'
zonkTm s (Let (p, ty) x xTy headTm (Sc1 bodyTm)) =
  let
    ty' = applyTy s ty
    xTy' = applyTy s xTy
    headTm' = zonkTm s headTm
    bodyTm' = zonkTm s bodyTm
  in
    Let (p, ty') x xTy' headTm' (Sc1 bodyTm')
zonkTm s (Tuple (p, ty) tm1 tm2) =
  let
    ty' = applyTy s ty
    tm1' = zonkTm s tm1
    tm2' = zonkTm s tm2
  in
    Tuple (p, ty') tm1' tm2'
zonkTm s (UnaryOp (p, ty) op tm) =
  let
    ty' = applyTy s ty
    tm' = zonkTm s tm
  in
    UnaryOp (p, ty') op tm'

------------------------------------ typeChecker -----------------------------

-- | 'tc' chequea y devuelve el tipo de un término 
-- Si el término no está bien tipado, lanza un error
-- usando la interfaz de las mónadas @MonadFD4@.
tc :: MonadFD4 m => Term           -- ^ término a chequear
                 -> [(Name,Type)]  -- ^ entorno de tipado (términos)
                 -> m TTerm        -- ^ tipo del término
tc (V p (Bound _)) _ = failPosFD4 p "typecheck: No deberia haber variables Bound"
tc (V p (Free n)) bs = case lookup n bs of
                           Nothing -> failPosFD4 p $ "Variable no declarada "++ppName n
                           Just ty -> return (V (p,ty) (Free n)) 
tc (V p (Global n)) bs = case lookup n bs of
                           Nothing -> failPosFD4 p $ "Variable no declarada "++ppName n
                           Just ty -> return (V (p,ty) (Global n))
tc (Const p (CNat n)) _ = return (Const (p,NatTy) (CNat n))
tc (Const p CUnit) _ = return (Const (p, UnitTy) CUnit)
tc (Print p str t) bs = do 
      tt <- tc t bs
      _ <- expect NatTy tt
      return (Print (p, NatTy) str tt)
tc (IfZ p c t t') bs = do
       ttc  <- tc c bs
       _ <- expect NatTy ttc
       tt  <- tc t bs
       tt' <- tc t' bs
       let ty = getTy tt
       _ <- expect ty tt'
       return (IfZ (p,ty) ttc tt tt')
tc (Lam p v ty t) bs = do
         tt <- tc (open v t) ((v,ty):bs)
         return (Lam (p, FunTy ty (getTy tt)) v ty (close v tt))
tc (App p t u) bs = do
         tt <- tc t bs
         (dom,cod) <- domCod tt
         tu <- tc u bs
         _ <- expect dom tu
         return (App (p,cod) tt tu)
tc (Fix p f fty x xty t) bs = do
         (dom, cod) <- domCod (V (p,fty) (Free f))
         when (not (equivalentTypes dom xty)) $ do
           failPosFD4 p "El tipo del argumento de un fixpoint debe coincidir con el \
                        \dominio del tipo de la función"
         let t' = open2 f x t
         tt' <- tc t' ((x,xty):(f,fty):bs)
         _ <- expect cod tt'
         return (Fix (p,fty) f fty x xty (close2 f x tt'))
tc (Let p v ty def t) bs = do
         tdef <- tc def bs
         _ <- expect ty tdef
         tt <- tc (open v t) ((v,ty):bs)
         return (Let (p,getTy tt) v ty tdef (close v tt))
tc (BinaryOp p op t u) bs = do
         tt <- tc t bs
         _ <- expect NatTy tt
         tu <- tc u bs
         _ <- expect NatTy tu
         return (BinaryOp (p,NatTy) op tt tu)
tc (UnaryOp p op t) bs = do
         tt <- tc t bs
         ty <- case op of
                 Fst -> do
                          (t1, _) <- tyTuple tt
                          return t1
                 Snd -> do
                          (_, t2) <- tyTuple tt 
                          return t2
         return (UnaryOp (p,ty) op tt)
tc (Tuple p t1 t2) bs = do
         tt1 <- tc t1 bs
         tt2 <- tc t2 bs
         let typeFirst = getTy tt1
         let typeSnd = getTy tt2
         return (Tuple (p, TupleTy typeFirst typeSnd) tt1 tt2)

-- | @'typeError' t s@ lanza un error de tipo para el término @t@ 
typeError :: MonadFD4 m => TTerm   -- ^ término que se está chequeando  
                        -> String -- ^ mensaje de error
                        -> m a
typeError t s = do 
   ppt <- pp t
   failPosFD4 (getPos t) $ "Error de tipo en "++ppt++"\n"++s
 
-- | 'expect' chequea que el tipo esperado sea igual al que se obtuvo
-- y lanza un error si no lo es.
expect :: MonadFD4 m => Type  -- ^ tipo esperado
                     -> TTerm
                     -> m TTerm
expect ty tt = let 
                ty' = getTy tt
               in 
                if equivalentTypes ty ty'
                then return tt 
                else typeError tt $ "Tipo esperado: "++ ppTy (transType ty) ++"\npero se obtuvo: "++ ppTy (transType ty')

-- | 'domCod chequea que un tipo sea función
-- | devuelve un par con el tipo del dominio y el codominio de la función
domCod :: MonadFD4 m => TTerm -> m (Type, Type)
domCod tt = case getTy tt of
    FunTy d c     -> return (d, c)
    SynTy _ ty    -> case domCod' ty of
                       Nothing       -> typeError tt $ "Se esperaba un tipo función, pero se obtuvo: " ++ ppTy (transType (getTy tt))
                       Just (t1, t2) -> return (t1, t2)
    _             -> typeError tt $ "Se esperaba un tipo función, pero se obtuvo: " ++ ppTy (transType (getTy tt))
  where
    domCod' :: Type -> Maybe (Type, Type)
    domCod' (FunTy ty1 ty2)  = Just (ty1, ty2)
    domCod' (SynTy _ ty1)    = domCod' ty1
    domCod' _                = Nothing

-- | 'tyTuple' chequea que un tipo sea tupla
-- | devuelve una tupla con los tipos de la tupla
tyTuple :: MonadFD4 m => TTerm -> m (Type, Type)
tyTuple tt = case getTy tt of
    TupleTy t1 t2 -> return (t1, t2)
    SynTy _ ty    -> case tyTuple' ty of
                       Nothing       -> typeError tt $ "Se esperaba un tipo tupla, pero se obtuvo: " ++ ppTy (transType (getTy tt))
                       Just (t1, t2) -> return (t1, t2)
    _             -> typeError tt $ "Se esperaba un tipo tupla, pero se obtuvo: " ++ ppTy (transType (getTy tt))
  where
    tyTuple' :: Type -> Maybe (Type, Type)
    tyTuple' (TupleTy ty1 ty2) = Just (ty1, ty2)
    tyTuple' (SynTy _ ty1)     = tyTuple' ty1
    tyTuple' _                 = Nothing

-- | 'tcDecl' chequea el tipo de una declaración contra el tipo declarado
-- y la agrega al entorno de tipado de declaraciones globales
tcDecl :: MonadFD4 m  => Decl Term -> m (Decl TTerm)
tcDecl (DeclTerm p n (Forall _ ty) t) = do
    --chequear si el nombre ya está declarado
    mty <- lookupTy n
    case mty of
        Nothing -> do  --no está declarado
                  s <- get
                  (sust, tt) <- infer (tyEnv s) t
                  let inferTy = getTy tt
                  sust' <- unifyExpect p inferTy ty
                  let tt' = zonkTm (compose sust' sust) tt
                      ty' = getTy tt'
                      --ty' = applyTy (compose sust sust') ty
                      sch = generalize (tyEnv s) ty'
                  return (DeclTerm p n sch tt')
        Just _  -> failPosFD4 p $ n ++" ya está declarado"
tcDecl (DeclType p n ty) = do
    --chequear si el nombre ya está declarado
    sty <- lookupTySyn n
    case sty of
        Nothing -> return (DeclType p n ty)
        Just _  -> failPosFD4 p $ n ++" ya está declarado"
