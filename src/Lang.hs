{-# LANGUAGE DeriveFunctor #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE EmptyDataDeriving #-}

{-|
Module      : Lang
Description : AST de términos, declaraciones y tipos
Copyright   : (c) Mauro Jaskelioff, Guido Martínez, 2020.
License     : GPL-3
Maintainer  : mauro@fceia.unr.edu.ar
Stability   : experimental

Definiciones de distintos tipos de datos:
  - AST de términos
  - Declaraciones
  - Tipos
  - Variables

-}

module Lang where

import                 Common                         ( Pos )
import                 Data.List.Extra                ( nubSort, (\\), isPrefixOf )
import qualified       Data.Map.Strict          as M

-- | AST de términos superficiales.
--   Los ligadores se agrupan en multibinders: @(x y z : τ)@ se representa
--   como @([x,y,z], τ)@. Un ligador simple @(x : τ)@ es el caso @([x], τ)@.
data STm info ty var =
    SV info var
  | SConst info Const
  | SLam info [([var], ty)] (STm info ty var)
  | SApp info (STm info ty var) (STm info ty var)
  | SPrint info String (Maybe (STm info ty var))
    -- ^ 'Nothing' si el print no está aplicado: @print "msg"@ (se η-expande al elaborar)
  | SBinaryOp info BinaryOp (STm info ty var) (STm info ty var)
  | SFix info (var, ty) [([var], ty)] (STm info ty var)
  | SIfZ info (STm info ty var) (STm info ty var) (STm info ty var)
  | SLet info Bool (var, ty) [([var], ty)] (STm info ty var) (STm info ty var)
    -- ^ @SLet i rec (f, τ) binders def cuerpo@. El Bool indica si es @let rec@.
    --   Si @binders@ no es vacío, τ es el tipo de *retorno*: @let f (x:σ) : τ = def in cuerpo@.
  | STuple info (STm info ty var) (STm info ty var)
  | SUnaryOp info UnaryOp (STm info ty var)
  deriving (Show, Functor)

-- | AST de Tipos superficiales
data STy name = 
      SNatTy  
    | SFunTy (STy name) (STy name)
    | SUnitTy 
    | STupleTy (STy name) (STy name)
    | SVarTy (Maybe name)
    | SSynTy name
    deriving (Show,Eq)

-- | AST de Tipos
data Ty name =
      NatTy
    | FunTy (Ty name) (Ty name)
    | UnitTy
    | TupleTy (Ty name) (Ty name)
    | VarTy name
    | SynTy name (Ty name)
    deriving Show

type Name = String

type SType = STy Name

type Type = Ty Name

type STerm = STm Pos SType Name -- ^ 'STm' tiene 'Name's como variables ligadas y libres y globales, guarda posición  

data Const = 
      CNat Int 
    | CUnit
  deriving Show

data BinaryOp = Add | Sub
  deriving Show

data UnaryOp = Fst | Snd
  deriving Show

data TyScheme' name ty = Forall [name] ty
  deriving Show

type TyScheme = TyScheme' Name Type 

type TySubst = M.Map Name Type                 -- Data.Map.Strict 

data UnifyErr = Mismatch Type Type | Occurs Name Type | FlexibleRigid Name Name

monoTy :: Type -> TyScheme
monoTy = Forall []


-- | Declaraciones superficiales. A diferencia de 'Decl' guardan si la
--   declaración es recursiva, la lista de binders y el tipo de retorno declarado.
data SDecl = SDeclTerm
  { sdeclPos     :: Pos
  , sdeclRec     :: Bool             -- ^ ¿es un @let rec@?
  , sdeclName    :: Name
  , sdeclBinders :: [([Name], SType)]   -- ^ multibinders (vacío si no es una función)
  , sdeclTy      :: SType               -- ^ tipo de retorno declarado
  , sdeclBody    :: STerm
  } | SDeclType 
  { sdeclPos     :: Pos
  , sdeclName    :: Name
  , sdeclBodyTy  :: SType 
  }
  deriving Show

-- | tipo de datos de declaraciones, parametrizado por el tipo del cuerpo de la declaración
data Decl a = DeclTerm
  { declPos  :: Pos
  , declName :: Name
  , declTy   :: TyScheme
  , declBody :: a
  } | DeclType
  { declPos  :: Pos
  , declName :: Name
  , declBodyTy :: Type
  }
  deriving (Show, Functor)

-- | AST de los términos. 
--   - info es información extra que puede llevar cada nodo. 
--       Por ahora solo la usamos para guardar posiciones en el código fuente.
--   - var es el tipo de la variables. Es 'Name' para fully named y 'Var' para locally closed. 
data Tm info var =
    V info var
  | Const info Const
  | Lam info Name Type (Scope info var)
  | App info (Tm info var) (Tm info var)
  | Print info String (Tm info var)
  | BinaryOp info BinaryOp (Tm info var) (Tm info var)
  | Fix info Name Type Name Type (Scope2 info var)
  | IfZ info (Tm info var) (Tm info var) (Tm info var)
  | Let info Name Type (Tm info var)  (Scope info var)
  | Tuple info (Tm info var) (Tm info var)
  | UnaryOp info UnaryOp (Tm info var)
  deriving (Show, Functor)


type Term = Tm Pos Var       -- ^ 'Tm' con índices de De Bruijn como variables ligadas, y nombres para libres y globales, guarda posición
type TTerm = Tm (Pos,Type) Var -- ^ 'Tm' con índices de De Bruijn como variables ligadas, y nombres para libres y globales, guarda posición y tipo

type Module = [Decl TTerm]
data Var =
    Bound !Int
  | Free Name
  | Global Name
  deriving Show

-- Scope es un término con una o dos variables que escapan.
newtype Scope info var = Sc1 (Tm info var)
  deriving Functor
newtype Scope2 info var = Sc2 (Tm info var)
  deriving Functor
    
instance (Show info, Show var) => Show (Scope info var) where
    show (Sc1 t) = "{"++show t++"}"

instance (Show info, Show var) => Show (Scope2 info var) where
    show (Sc2 t) = "{{"++show t++"}}"

-- | Obtiene la info en la raíz del término.
getInfo :: Tm info var -> info
getInfo (V     i _       ) = i
getInfo (Const i _       ) = i
getInfo (Lam i _ _ _     ) = i
getInfo (App   i _ _     ) = i
getInfo (Print i _ _     ) = i
getInfo (Fix i _ _ _ _ _ ) = i
getInfo (IfZ i _ _ _     ) = i
getInfo (Let i _ _ _ _   ) = i
getInfo (BinaryOp i _ _ _) = i
getInfo (Tuple i _ _) = i
getInfo (UnaryOp i _ _) = i

getTy :: TTerm -> Type
getTy = snd . getInfo

getPos :: TTerm -> Pos
getPos = fst . getInfo

-- | map para la info de un término
mapInfo :: (a -> b) -> Tm a var -> Tm b var
mapInfo f (V i x) = V (f i) x
mapInfo f (Const i x) = Const (f i) x
mapInfo f (Lam i x ty (Sc1 y)) = Lam (f i) x ty (Sc1 $ mapInfo f y)
mapInfo f (App i x y ) = App (f i) (mapInfo f x) (mapInfo f y)
mapInfo f (Print i msg y) = Print (f i) msg (mapInfo f y)
mapInfo f (BinaryOp i x y z ) = BinaryOp (f i) x (mapInfo f y) (mapInfo f z)
mapInfo f (Fix i x xty y yty (Sc2 z)) = Fix (f i) x xty y yty (Sc2 $ mapInfo f z)
mapInfo f (IfZ i x y z) = IfZ (f i) (mapInfo f x) (mapInfo f y) (mapInfo f z)
mapInfo f (Let i x xty y (Sc1 z)) = Let (f i) x xty (mapInfo f y) (Sc1 $ mapInfo f z)
mapInfo f (Tuple i t1 t2) = Tuple (f i) (mapInfo f t1) (mapInfo f t2)
mapInfo f (UnaryOp i x t) = UnaryOp (f i) x (mapInfo f t)

-- | Obtiene los nombres de variables (abiertas o globales) de un término.
freeVars :: Tm info Var -> [Name]
freeVars tm = nubSort $ go tm [] where
  go (V _ (Free   v)          ) xs = v : xs
  go (V _ (Global v)          ) xs = v : xs
  go (V _ _                   ) xs = xs
  go (Lam _ _ _ (Sc1 t)       ) xs = go t xs
  go (App   _ l r             ) xs = go l $ go r xs
  go (Print _ _ t             ) xs = go t xs
  go (BinaryOp _ _ t u        ) xs = go t $ go u xs
  go (Fix _ _ _ _ _ (Sc2 t)   ) xs = go t xs
  go (IfZ _ c t e             ) xs = go c $ go t $ go e xs
  go (Const _ _               ) xs = xs
  go (Let _ _ _ e (Sc1 t)     ) xs = go e (go t xs)
  go (Tuple _ t1 t2           ) xs = go t1 $ go t2 xs
  go (UnaryOp _ _ t           ) xs = go t xs


-- | Obtiene los nombres de variables libres dentro de un tipo.
freeVarsTy :: Type -> [Name]
freeVarsTy ty = nubSort $ go ty 
  where
  go :: Type -> [Name]
  go (VarTy name)      = [name]
  go (FunTy ty1 ty2)   =  
    let
      ftv1 = go ty1
      ftv2 = go ty2
    in
      ftv1 ++ ftv2 
  go (TupleTy ty1 ty2) =
    let
      ftv1 = go ty1
      ftv2 = go ty2
    in
      ftv1 ++ ftv2 
  go (SynTy _ t)       = go t
  go _                 = []

freeVarsScheme :: TyScheme -> [Name]
freeVarsScheme (Forall btv ty) =
  let
    ftv = freeVarsTy ty
  in
    ftv \\ btv

freeVarsEnv :: [(Name, TyScheme)] -> [Name]
freeVarsEnv []                = []
freeVarsEnv ((_, sch) : rest) =
  let
    ftv = freeVarsScheme sch
  in
    ftv ++ (freeVarsEnv rest)

checkOccursCheck :: Name -> Type -> Either UnifyErr TySubst
checkOccursCheck name ty =
  let
    ftv = freeVarsTy ty
  in
    if elem name ftv
      then Left (Occurs name ty)
      else Right (M.singleton name ty)

checkFlexibleRigid :: Name -> Name -> Either UnifyErr TySubst
checkFlexibleRigid varName1 varName2 = 
  if (varName1 == varName2)
    then Right (M.empty)
    else case ((flexible varName1), (flexible varName2)) of
           (True, _) -> Right (M.singleton varName1 (VarTy varName2))
           (_, True) -> Right (M.singleton varName2 (VarTy varName1))
           (_, _) -> Left (FlexibleRigid varName1 varName2)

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

equivalentTypes :: Type -> Type -> Bool
equivalentTypes (SynTy _ ty) ty'           = equivalentTypes ty ty'
equivalentTypes ty' (SynTy _ ty)           = equivalentTypes ty ty'
equivalentTypes ty ty'                     = equivalentTypes' ty ty'
  where 
    equivalentTypes' :: Type -> Type -> Bool
    equivalentTypes' NatTy NatTy                           = True
    equivalentTypes' NatTy _                               = False
    equivalentTypes' UnitTy UnitTy                         = True 
    equivalentTypes' UnitTy _                              = False
    equivalentTypes' (FunTy ty1 ty2) (FunTy ty1' ty2')     = (equivalentTypes ty1 ty1') && (equivalentTypes ty2 ty2')
    equivalentTypes' (FunTy _ _) _                         = False
    equivalentTypes' (TupleTy ty1 ty2) (TupleTy ty1' ty2') = (equivalentTypes ty1 ty1') && (equivalentTypes ty2 ty2')
    equivalentTypes' (TupleTy _ _) _                       = False
    equivalentTypes' (VarTy name1) (VarTy name2)           = name1 == name2
    equivalentTypes' (VarTy _) _                           = False
    equivalentTypes' _ _                                   = False

transType :: Type -> SType
transType (VarTy name)     = SVarTy (Just name)
transType NatTy             = SNatTy
transType UnitTy            = SUnitTy
transType (FunTy ty1 ty2)   = SFunTy (transType ty1) (transType ty2)
transType (TupleTy ty1 ty2) = STupleTy (transType ty1) (transType ty2)
transType (SynTy name _)    = SSynTy name

-- Una variable flexible es una variable de tipo fresca. Dada
-- internamente por freshTy.
flexible :: Name -> Bool
flexible name = isPrefixOf "_" name
