module Runtime where

import Lang


-- Representación del los términos runtime
data RTm =
    RV Int                   -- índice de de Bruijn
  | RNat Int
  | RUnit
  | RLam RTm                 -- cuerpo bajo un índice
  | RApp RTm RTm
  | RPrint String RTm
  | RBinOp BinaryOp RTm RTm
  | RFix RTm                 -- cuerpo bajo dos índices
  | RIfZ RTm RTm RTm
  | RLet RTm RTm             -- cuerpo bajo un índice
  | RPair RTm RTm
  | RUnaryOp UnaryOp RTm

data RValue = RVNat Int | RVUnit | RVTuple RValue RValue | RVClos Clos
data Clos = ClosFun REnv RTm | ClosFix REnv RTm

type REnv = [RValue]

data Frame = KArgs REnv RTm
           | KClos Clos
           | KIfZ REnv RTm 
           | KBinOp REnv RTm
           | KVBinOp RTm
           | KPrint String RTm

type Kont = [Frame]

-- Siempre llegara una lista de declaraciones no vacia. Si es vacia, 
-- terminamos en main.
lower :: Module -> RTm
lower (decl@(DeclTerm _ n _ bodyTerm):decls) =
  let
    closedDecl = close n bodyTerm
    rTm = _ closedDecl
    decls' = map (close n) decls
    
  in
    RLet closedDecl ...
  

