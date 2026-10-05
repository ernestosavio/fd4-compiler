{-# OPTIONS_GHC -Wno-unrecognised-pragmas #-}
{-# HLINT ignore "Use record patterns" #-}
{-|
Module      : PPrint
Description : Pretty printer para FD4.
Copyright   : (c) Mauro Jaskelioff, Guido Martínez, 2020.
License     : GPL-3
Maintainer  : mauro@fceia.unr.edu.ar
Stability   : experimental

-}

module PPrint (
    pp,
    ppTy,
    ppName,
    ppDecl
    ) where

import Lang
import Subst ( open, open2 )
import Common ( Pos )

import Data.Text ( unpack )
import Prettyprinter.Render.Terminal
  ( renderStrict, italicized, color, colorDull, Color (..), AnsiStyle )
import Prettyprinter
    ( (<+>),
      annotate,
      defaultLayoutOptions,
      layoutPretty,
      nest,
      sep,
      parens,
      Doc,
      Pretty(pretty) )
import MonadFD4 ( gets, MonadFD4 )
import Global ( GlEnv, glbTerms )


freshen :: [Name] -> Name -> Name
freshen ns n = let cands = n : map (\i -> n ++ show i) [(0 :: Int)..] 
               in case filter (`notElem` ns) cands of
                  (fresh : _) -> fresh
                  []          -> error "freshen: raro... todos los nombres están usados."


-- | 'openAll' convierte términos locally nameless
-- a términos fully named abriendo todos las variables de ligadura que va encontrando
-- Debe tener cuidado de no abrir términos con nombres que ya fueron abiertos.
-- Estos nombres se encuentran en la lista ns (primer argumento).
openAll :: (i -> Pos) -> [Name] -> Tm i Var -> STerm
openAll gp _ns (V p v) = case v of
      Bound i ->  SV (gp p) $ "(Bound "++show i++")" --este caso no debería aparecer
                                               --si el término es localmente cerrado
      Free x -> SV (gp p) x
      Global x -> SV (gp p) x
openAll gp _ns (Const p c) = SConst (gp p) c
openAll gp ns (Lam p x ty t) =
  let 
    x'  = freshen ns x
    ty' = transType ty
  in case openAll gp (x':ns) (open x' t) of
       -- resugaring: fusionamos lambdas anidadas en una lista de binders
       SLam _ bs t' -> SLam (gp p) (mergeBinders ([x'],ty') bs) t'
       t'           -> SLam (gp p) [([x'],ty')] t'
openAll gp ns (App p t u) = SApp (gp p) (openAll gp ns t) (openAll gp ns u)
openAll gp ns (Fix p f fty x xty t) =
  let
    x'   = freshen ns x
    f'   = freshen (x':ns) f
    fty' = transType fty
    xty' = transType xty
  in case openAll gp (x':f':ns) (open2 f' x' t) of
       -- resugaring: fix (f:τ) (x:σ) -> fun (y:ρ) -> t  se muestra  fix (f:τ) (x:σ) (y:ρ) -> t
       SLam _ bs t' -> SFix (gp p) (f',fty') (mergeBinders ([x'],xty') bs) t'
       t'           -> SFix (gp p) (f',fty') [([x'],xty')] t'
openAll gp ns (IfZ p c t e) = SIfZ (gp p) (openAll gp ns c) (openAll gp ns t) (openAll gp ns e)
openAll gp ns (Print p str t) = SPrint (gp p) str (Just (openAll gp ns t))
openAll gp ns (BinaryOp p op t u) = SBinaryOp (gp p) op (openAll gp ns t) (openAll gp ns u)
openAll gp ns (Let p v ty m n) =
    let 
      v'= freshen ns v
      body = openAll gp (v':ns) (open v' n)
      ty' = transType ty
    in  case resugarDef gp (v':ns) v' ty m of
          Just (isRec, bs, rty, def) -> SLet (gp p) isRec (v',rty) bs def body
          Nothing -> SLet (gp p) False (v',ty') [] (openAll gp ns m) body
openAll gp ns (Tuple p t1 t2) = STuple (gp p) (openAll gp ns t1) (openAll gp ns t2)
openAll gp ns (UnaryOp p op t) = SUnaryOp (gp p) op (openAll gp ns t)


-- | Agrega un binder al frente de una lista de binders, fusionándolo con el
-- primer grupo si comparten el tipo: @(x:Nat) (y z:Nat)@ pasa a @(x y z:Nat)@.
mergeBinders :: ([Name],SType) -> [([Name],SType)] -> [([Name],SType)]
mergeBinders (xs,ty) ((ys,ty'):bs) | ty == ty' = (xs++ys,ty) : bs
mergeBinders b bs = b : bs

-- | Reconoce en la definición de un let (o de una declaración top-level) la
-- forma que deja la elaboración del azúcar de funciones, y reconstruye la
-- cabeza azucarada:
--
-- @let v : σ -> τ = fun (x:σ) -> t@    se muestra   @let v (x:σ) : τ = t@
-- @let v : τ = fix (f:τ) (x:σ) -> t@   se muestra   @let rec v (x:σ) : ρ = t@
--
-- Devuelve (¿es rec?, binders, tipo de retorno, definición ya abierta).
-- El binder del fix se abre con el nombre del propio let, para que las
-- llamadas recursivas se muestren con ese nombre.
resugarDef :: (i -> Pos) -> [Name] -> Name -> Type -> Tm i Var
           -> Maybe (Bool, [([Name],SType)], SType, STerm)
resugarDef gp ns v ty (Fix _ _ fty x xty t) | (equivalentTypes fty ty) =
  let x' = freshen ns x
      ty'  = transType ty
      xty' = transType xty
      (bs, def) = case openAll gp (x':ns) (open2 v x' t) of
                    SLam _ bs' d -> (mergeBinders ([x'], xty') bs', d)
                    d            -> ([([x'], xty')], d)
  in Just (True, bs, peelTy bs ty', def) 
resugarDef gp ns _ ty t@(Lam {}) =
  let ty' = transType ty
  in case openAll gp ns t of
        SLam _ bs def -> Just (False, bs, peelTy bs ty', def)
        _             -> Nothing
resugarDef _ _ _ _ _ = Nothing

-- | Tipo de retorno que queda al mover binders a la cabeza de un let:
-- quita del tipo una flecha por cada nombre ligado.
peelTy :: [([Name],SType)] -> SType -> SType
peelTy bs ty = go (sum (map (length . fst) bs)) ty
  where go 0 t            = t
        go k (SFunTy _ c) = go (k-1) c
        go _ t            = t  -- no debería pasar: la elaboración construye
                               -- el tipo del let a partir de sus binders

--Colores
constColor :: Doc AnsiStyle -> Doc AnsiStyle
constColor = annotate (color Red)
opColor :: Doc AnsiStyle -> Doc AnsiStyle
opColor = annotate (colorDull Green)
keywordColor :: Doc AnsiStyle -> Doc AnsiStyle
keywordColor = annotate (colorDull Green) -- <> bold)
typeColor :: Doc AnsiStyle -> Doc AnsiStyle
typeColor = annotate (color Blue <> italicized)
typeOpColor :: Doc AnsiStyle -> Doc AnsiStyle
typeOpColor = annotate (colorDull Blue)
defColor :: Doc AnsiStyle -> Doc AnsiStyle
defColor = annotate (colorDull Magenta <> italicized)
nameColor :: Doc AnsiStyle -> Doc AnsiStyle
nameColor = id

-- | Pretty printer de nombres (Doc)
name2doc :: Name -> Doc AnsiStyle
name2doc n = nameColor (pretty n)

-- |  Pretty printer de nombres (String)
ppName :: Name -> String
ppName = id

-- | Pretty printer para tipos (Doc)
ty2doc :: SType -> Doc AnsiStyle
ty2doc (SVarTy mName)                 = 
  case mName of 
    Nothing   -> name2doc "_N"
    Just name -> name2doc name
ty2doc SNatTy                        = typeColor (pretty "Nat")
ty2doc (SFunTy x@(SFunTy _ _) y)     = sep [parens (ty2doc x), typeOpColor (pretty "->"), ty2doc y]
ty2doc (SFunTy x y)                  = sep [ty2doc x, typeOpColor (pretty "->"), ty2doc y] 
ty2doc SUnitTy                       = typeColor (pretty "Unit")
ty2doc (STupleTy x@(STupleTy _ _) y) = sep [parens (ty2doc x), typeOpColor (pretty "*"), ty2doc y]
ty2doc (STupleTy x@(SFunTy _ _) y)   = sep [parens (ty2doc x), typeOpColor (pretty "*"), ty2doc y]
ty2doc (STupleTy x y)                = sep [ty2doc x, typeOpColor (pretty "*"), ty2doc y]
ty2doc (SSynTy name)                 = name2doc name

-- | Pretty printer para tipos (String)
ppTy :: SType -> String
ppTy = render . ty2doc

prettyScheme :: TyScheme -> [(Name, Name)] -> TyScheme
prettyScheme (Forall _ ty) prettyBtvMap = 
  let
    prettyBtv = map snd prettyBtvMap
    prettyTy = prettyType prettyBtvMap ty
  in (Forall prettyBtv prettyTy)

prettyType :: [(Name, Name)] -> Type -> Type
prettyType [] ty = ty
prettyType ((oldName, newName) : rest) ty =
  let
    ty' = substVarTy oldName newName ty
  in
    prettyType rest ty'

prettyTTerm :: TTerm -> (Type -> Type) -> TTerm
prettyTTerm (V i x) f =
  let 
    (p, t) = i
    newInfo = (p, f t)
  in (V newInfo x)
prettyTTerm (Const i x) f = 
  let 
    (p, t) = i
    newInfo = (p, f t)
  in (Const newInfo x)
prettyTTerm (Lam i x ty (Sc1 y)) f =
  let 
    (p, t) = i
    newInfo = (p, f t)
    ty' = f ty
    y' = prettyTTerm y f
  in (Lam newInfo x ty' (Sc1 y'))
prettyTTerm (App i x y) f  = 
  let 
    (p, t) = i
    newInfo = (p, f t)
    x' = prettyTTerm x f
    y' = prettyTTerm y f
  in (App newInfo x' y')
prettyTTerm (Print i msg y) f  = 
  let 
    (p, t) = i
    newInfo = (p, f t)
    y' = prettyTTerm y f
  in (Print newInfo msg y')
prettyTTerm (BinaryOp i op x y) f  = 
  let 
    (p, t) = i
    newInfo = (p, f t)
    x' = prettyTTerm x f
    y' = prettyTTerm y f
  in (BinaryOp newInfo op x' y')
prettyTTerm (Fix i x xTy y yTy (Sc2 z)) f =
  let 
    (p, t) = i
    newInfo = (p, f t)
    xTy' = f xTy
    yTy' = f yTy
    z' = prettyTTerm z f
  in
    (Fix newInfo x xTy' y yTy' (Sc2 z'))
prettyTTerm (IfZ i x y z) f =
  let 
    (p, t) = i
    newInfo = (p, f t)
    x' = prettyTTerm x f
    y' = prettyTTerm y f
    z' = prettyTTerm z f
  in
    (IfZ newInfo x' y' z')
prettyTTerm (Let i x xTy y (Sc1 z)) f =
  let 
    (p, t) = i
    newInfo = (p, f t)
    xTy' = f xTy
    y' = prettyTTerm y f
    z' = prettyTTerm z f
  in
    (Let newInfo x xTy' y' (Sc1 z'))
prettyTTerm (Tuple i x y) f  =
  let 
    (p, t) = i
    newInfo = (p, f t)
    x' = prettyTTerm x f
    y' = prettyTTerm y f
  in
    (Tuple newInfo x' y')
prettyTTerm (UnaryOp i op x) f  =
  let 
    (p, t) = i
    newInfo = (p, f t)
    x' = prettyTTerm x f
  in
    (UnaryOp newInfo op x')

scheme2doc :: TyScheme -> Doc AnsiStyle
scheme2doc (Forall [] ty)  = ty2doc (transType ty)
scheme2doc (Forall btv ty) = sep ([keywordColor (pretty "forall")] ++
                                map name2doc btv ++
                                [pretty ".", ty2doc (transType ty)])

prettyDecl :: Decl TTerm -> Decl TTerm
prettyDecl (DeclTerm p x sch@(Forall btv ty) t) = 
  let
    prettySch = prettyScheme sch prettyBtvMap
    prettyTT = prettyTTerm t aux
  in
    (DeclTerm p x prettySch prettyTT)
  where
    prettyVarNames :: [Name]
    prettyVarNames = map (:[]) ['a'..'z'] ++ [ c : show i | i <- [(1::Int)..], c <- ['a'..'z'] ]
    aux :: Type -> Type
    aux = prettyType prettyBtvMap
    prettyBtvMap :: [(Name, Name)]
    prettyBtvMap = zip btv prettyVarNames
prettyDecl decl@(DeclType _ _ _)  = decl

c2doc :: Const -> Doc AnsiStyle
c2doc (CNat n) = constColor (pretty (show n))
c2doc CUnit = constColor (pretty "UNIT")

binary2doc :: BinaryOp -> Doc AnsiStyle
binary2doc Add = opColor (pretty "+")
binary2doc Sub = opColor (pretty "-")

unary2doc :: UnaryOp -> Doc AnsiStyle
unary2doc Fst = opColor (pretty "fst")
unary2doc Snd = opColor (pretty "snd")

collectApp :: STerm -> (STerm, [STerm])
collectApp = go [] where
  go ts (SApp _ h tt) = go (tt:ts) h
  go ts h = (h, ts)

parenIf :: Bool -> Doc a -> Doc a
parenIf True = parens
parenIf _ = id

-- t2doc at t :: Doc
-- at: debe ser un átomo
-- | Pretty printing de términos (Doc)
t2doc :: Bool     -- Debe ser un átomo? 
      -> STerm    -- término a mostrar
      -> Doc AnsiStyle
-- Uncomment to use the Show instance for STerm
{- t2doc at x = text (show x) -}
t2doc _at (SV _ x) = name2doc x
t2doc _at (SConst _ c) = c2doc c
t2doc at (SLam _ bs t) =
  parenIf at $
  sep [sep ([ keywordColor (pretty "fun") ]
            ++ map multibinding2doc bs
            ++ [ opColor(pretty "->") ])
      , nest 2 (t2doc False t)]

t2doc at t@(SApp _ _ _) =
  let (h, ts) = collectApp t in
  parenIf at $
  t2doc True h <+> sep (map (t2doc True) ts)

t2doc at (SFix _ (f,fty) bs m) =
  parenIf at $
  sep [ sep ([ keywordColor (pretty "fix")
             , binding2doc (f, fty) ]
             ++ map multibinding2doc bs
             ++ [ opColor (pretty "->") ])
      , nest 2 (t2doc False m)
      ]
t2doc at (SIfZ _ c t e) =
  parenIf at $
  sep [keywordColor (pretty "ifz"), nest 2 (t2doc False c)
     , keywordColor (pretty "then"), nest 2 (t2doc False t)
     , keywordColor (pretty "else"), nest 2 (t2doc False e) ]

t2doc at (SPrint _ str Nothing) =
  parenIf at $
  sep [keywordColor (pretty "print"), pretty (show str)]

t2doc at (SPrint _ str (Just t)) =
  parenIf at $
  sep [keywordColor (pretty "print"), pretty (show str), t2doc True t]

t2doc at (SLet _ isRec (v,ty) bs t t') =
  parenIf at $
  sep [
    sep ([keywordColor (pretty "let")]
       ++ [keywordColor (pretty "rec") | isRec]
       ++ letBinding2doc (v,ty) bs
       ++ [opColor (pretty "=") ])
  , nest 2 (t2doc False t)
  , keywordColor (pretty "in")
  , nest 2 (t2doc False t') ]

t2doc at (SBinaryOp _ o a b) =
  parenIf at $
  t2doc True a <+> binary2doc o <+> t2doc True b

t2doc at (STuple _ x y) =
  parens (sep [t2doc at x, pretty ",", t2doc at y ])

t2doc at (SUnaryOp _ op t) =
  parenIf at $
  unary2doc op <+> t2doc True t

binding2doc :: (Name, SType) -> Doc AnsiStyle
binding2doc (x, ty) =
  parens (sep [name2doc x, pretty ":", ty2doc ty])

-- | Un multibinder: (x y z : τ)
multibinding2doc :: ([Name], SType) -> Doc AnsiStyle
multibinding2doc (xs, ty) =
  parens (sep (map name2doc xs ++ [pretty ":", ty2doc ty]))

-- | La cabeza de un let: la forma núcleo @(x : τ)@ si no hay binders,
-- o @f (x y : σ) : τ@ si los hay.
letBinding2doc :: (Name, SType) -> [([Name], SType)] -> [Doc AnsiStyle]
letBinding2doc (v, ty) [] = [binding2doc (v, ty)]
letBinding2doc (v, ty) bs =
  [name2doc v] ++ map multibinding2doc bs ++ [pretty ":", ty2doc ty]

-- | Pretty printing de términos (String)
pp :: MonadFD4 m => TTerm -> m String
-- Uncomment to use the Show instance for Term
{- pp = show -}
pp t = do
       s <- gets glbTerms
       return (render . t2doc False $ openAll fst (map declName s) t)

render :: Doc AnsiStyle -> String
render = unpack . renderStrict . layoutPretty defaultLayoutOptions


-- | Pretty printing de declaraciones
ppDecl :: MonadFD4 m => Decl TTerm -> m String
ppDecl decl@(DeclTerm _ x sch t) = do
  s <- gets glbTerms
  let ns                                   = map declName s
      (DeclTerm _ x' prettySch prettyTerm) = prettyDecl decl
      (Forall xs prettyTy)                 = prettySch
      (isRec, bs, rty, def) = case resugarDef fst ns x prettyTy prettyTerm of
        Just r  -> r
        Nothing -> (False, [], transType prettyTy, openAll fst ns t)

  return (render $ sep ([defColor (pretty "let")]
                        ++ [defColor (pretty "rec") | isRec]
                        ++ [name2doc x]
                        ++ map multibinding2doc bs
                        ++ [pretty ":", scheme2doc prettySch, defColor (pretty "=")])
                   <+> nest 2 (t2doc False def))
ppDecl (DeclType _ name body) = do
  let ty' = transType body
  return (render $ sep ([defColor (pretty "type"),
                         name2doc name,
                         defColor (pretty "="),
                         ty2doc ty']))

