{-# OPTIONS_GHC -Wno-unrecognised-pragmas #-}
{-# HLINT ignore "Use <$>" #-}
{-|
Module      : Parse
Description : Define un parser de términos FD40 a términos fully named.
Copyright   : (c) Mauro Jaskelioff, Guido Martínez, 2020.
License     : GPL-3
Maintainer  : mauro@fceia.unr.edu.ar
Stability   : experimental

-}

module Parse (tm, Parse.parse, decl, runP, P, program, tyIdentifier) where

import Prelude hiding ( const )
import Lang hiding (getPos)
import Common
import Text.Parsec hiding (runP,parse)
--import Data.Char ( isNumber, ord )
import qualified Text.Parsec.Token as Tok
import Text.ParserCombinators.Parsec.Language --( GenLanguageDef(..), emptyDef )
import qualified Text.Parsec.Expr as Ex
import Text.Parsec.Expr (Operator, Assoc)
import Control.Monad.Identity (Identity)

type P = Parsec String ()

-----------------------
-- Lexer
-----------------------
-- | Analizador de Tokens
lexer :: Tok.TokenParser u
lexer = Tok.makeTokenParser langDef

langDef :: LanguageDef u
langDef = emptyDef {
         commentLine    = "#",
         reservedNames = ["let", "rec","fun", "fix", "then", "else","in",
                           "ifz", "print","Nat","type", "Unit", "fst", "snd", "'"],
         reservedOpNames = ["->",":","=","+","-", "*"]
        }

whiteSpace :: P ()
whiteSpace = Tok.whiteSpace lexer

natural :: P Integer 
natural = Tok.natural lexer

stringLiteral :: P String
stringLiteral = Tok.stringLiteral lexer

parens :: P a -> P a
parens = Tok.parens lexer

symbol :: String -> P String 
symbol = Tok.symbol lexer

identifier :: P String
identifier = Tok.identifier lexer

reserved :: String -> P ()
reserved = Tok.reserved lexer

reservedOp :: String -> P ()
reservedOp = Tok.reservedOp lexer

tyIdentifier :: P String
tyIdentifier = Tok.lexeme lexer $ do
  c  <- upper
  cs <- many (identLetter langDef)
  return (c:cs)

-----------------------
-- Parsers
-----------------------

num :: P Int
num = fromInteger <$> natural

var :: P Name
var = identifier

getPos :: P Pos
getPos = do pos <- getPosition
            return $ Pos (sourceLine pos) (sourceColumn pos)

rigidVar :: P SType
rigidVar = do
  _ <- char '\''
  tyId <- identifier
  let ty = '\'' : tyId
  return (SVarTy (Just ty))

tyatom :: P SType
tyatom = (reserved "Nat" >> return SNatTy)
         <|> (reserved "Unit" >> return SUnitTy)
         <|> (SSynTy <$> tyIdentifier)
         <|> rigidVar
         <|> parens typeP

typeP' :: P SType
typeP' = try (do x <- tyatom
                 reservedOp "*"
                 y <- typeP'
                 return (STupleTy x y))
         <|> tyatom

typeP :: P SType
typeP = try (do x <- typeP'
                reservedOp "->"
                y <- typeP
                return (SFunTy x y))
        <|> typeP' 

annot :: P SType
annot = do 
          (reservedOp ":" *> typeP)
          <|>
          return (SVarTy Nothing)

const :: P Const
const = CNat <$> num

-- La etiqueta y el argumento son opcionales: un @print "msg"@ (o un @print@
-- pelado) sin aplicar es azúcar para @fun (x:Nat) -> print "msg" x@ (se
-- η-expande en la elaboración). El argumento debe ser atómico, y print no
-- es un átomo: dentro de otra expresión va entre paréntesis, p. ej.
-- @print "a" (print "b" 3)@ o @g (print)@.
printOp :: P STerm
printOp = do
  i <- getPos
  reserved "print"
  str <- option "" stringLiteral
  a <- optionMaybe atom
  return (SPrint i str a)

binary :: String -> BinaryOp -> Assoc -> Operator String () Identity STerm
binary s f = Ex.Infix (reservedOp s >> return (SBinaryOp NoPos f))

table :: [[Operator String () Identity STerm]]
table = [[binary "+" Add Ex.AssocLeft, 
          binary "-" Sub Ex.AssocLeft]
        ]

expr :: P STerm
expr = Ex.buildExpressionParser table tm

atomParens :: P STerm
atomParens = do
               i <- getPos
               _ <- symbol "("
               f <- atomParens'
               _ <- symbol ")"
               return (f i)
  where
    atomParens' :: P (Pos -> STerm)
    atomParens' = do t1 <- expr
                     (do _  <- symbol "," 
                         t2 <- expr 
                         return (\p -> STuple p t1 t2)
                      <|> return (\_ -> t1))
                  <|> return (\p -> SConst p CUnit)

atom :: P STerm
atom =     (flip SConst <$> const <*> getPos)
       <|> flip SV <$> var <*> getPos
       -- <|> parens expr
       <|> atomParens
       -- <|> printOp

tupleProyection :: P STerm
tupleProyection = do i   <- getPos
                     pOp <- proyectOp
                     t   <- atom
                     return (SUnaryOp i pOp t)
  where 
    pFst :: P UnaryOp
    pFst = do reserved "fst"
              return Fst

    pSnd :: P UnaryOp
    pSnd = do reserved "snd"
              return Snd

    proyectOp :: P UnaryOp
    proyectOp = pFst <|> pSnd 


preAtom :: P STerm
preAtom = tupleProyection <|> atom

-- parsea un par (variable : tipo)
binding :: P (Name, SType)
binding = do v <- var
             ty <- annot
             return (v, ty)

-- parsea un multibinder entre paréntesis: (x y z : tipo)
multibinding :: P ([Name], SType)
multibinding = parens $
  do vs <- many1 var
     ty <- annot
     return (vs, ty)

-- parsea una lista (posiblemente vacía) de multibinders
binders :: P [([Name], SType)]
binders = many multibinding

lam :: P STerm
lam = do i <- getPos
         reserved "fun"
         bs <- many1 multibinding
         reservedOp "->"
         t <- expr
         return (SLam i bs t)

-- Nota el parser app también parsea un solo atom.
app :: P STerm
app = do i <- getPos
         f <- preAtom
         args <- many preAtom
         return (foldl (SApp i) f args)



ifz :: P STerm
ifz = do i <- getPos
         reserved "ifz"
         c <- expr
         reserved "then"
         t <- expr
         reserved "else"
         e <- expr
         return (SIfZ i c t e)

fix :: P STerm
fix = do i <- getPos
         reserved "fix"
         (f, fty) <- parens binding
         bs <- many1 multibinding
         reservedOp "->"
         t <- expr
         return (SFix i (f,fty) bs t)

-- Parsea la "cabeza" de un let (término o declaración):
-- el flag rec, el nombre con su tipo, y los binders si es una función.
--   let (x : τ) = ...            (forma núcleo)
--   let [rec] x : τ = ...
--   let [rec] f (x y : σ) (z : σ') : τ = ...
letHead :: P (Bool, (Name, SType), [([Name], SType)])
letHead = do
  isRec <- option False (True <$ reserved "rec")
  core isRec <|> sugared isRec
  where
    core isRec = do (v, ty) <- parens binding
                    return (isRec, (v, ty), [])
    sugared isRec = do v <- var
                       bs <- binders
                       ty <- annot
                       return (isRec, (v, ty), bs)

letexp :: P STerm
letexp = do
  i <- getPos
  reserved "let"
  (isRec, vty, bs) <- letHead
  reservedOp "="
  def <- expr
  reserved "in"
  body <- expr
  return (SLet i isRec vty bs def body)

-- | Parser de términos
tm :: P STerm
tm = app <|> lam <|> ifz <|> printOp <|> fix <|> letexp

-- | Parser de declaraciones. El tipo declarado es obligatorio:
-- no se aceptan declaraciones sin tipo (@let x = t@).
declTerm :: P SDecl
declTerm = do
     i <- getPos
     reserved "let"
     (isRec, (v, ty), bs) <- letHead
     reservedOp "="
     t <- expr
     return (SDeclTerm i isRec v bs ty t)

declType :: P SDecl
declType = do
    i <- getPos
    reserved "type"
    name <- parseSynName
    reservedOp "="
    ty <- typeP
    return (SDeclType i name ty)

  where 
    parseSynName :: P String 
    parseSynName = do 
      nm <- tyIdentifier
      case nm of
        "Nat"  -> parserFail "definición de un sinónimo con nombre 'Nat'"
        "Unit" -> parserFail "definición de un sinónimo con nombre 'Unit'"
        _      -> return nm

decl :: P SDecl
decl = declType <|> declTerm


-- | Parser de programas (listas de declaraciones)
program :: P [SDecl]
program = many decl

-- Corre un parser, chequeando que se pueda consumir toda la entrada
runP :: P a -> String -> String -> Either ParseError a
runP p s filename = runParser (whiteSpace *> p <* eof) () filename s

--para debugging en uso interactivo (ghci)
parse :: String -> STerm
parse s = case runP expr s "" of
            Right t -> t
            Left _e -> error ("no parse: " ++ show s)
