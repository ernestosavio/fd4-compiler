module Runtime where

import Lang
import qualified       Data.Map.Strict          as M


-- Representación del los términos runtime
data RTm =
    RV !Int                   -- índice de de Bruijn
  | RNat Int
  | RUnit
  | RLam RTm                 -- cuerpo bajo un índice
  | RApp RTm RTm
  | RPrint String RTm
  | RBinaryOp BinaryOp RTm RTm
  | RFix RTm                 -- cuerpo bajo dos índices
  | RIfZ RTm RTm RTm
  | RLet RTm RTm             -- cuerpo bajo un índice
  | RTuple RTm RTm
  | RUnaryOp UnaryOp RTm

data RVal = RVNat Int | RVUnit | RVTuple RVal RVal | RVClos Clos
data Clos = ClosFun REnv RTm | ClosFix REnv RTm

type REnv = [RVal]

data Frame = KArgs REnv RTm
           | KClos Clos
           | KIfZ REnv RTm RTm
           | KBinOp BinaryOp REnv RTm
           | KVBinOp BinaryOp RVal
           | KPrint String
           | KLet REnv RTm
           | KTuple REnv RTm
           | KVTuple RVal
           | KUnaryOp UnaryOp

type Kont = [Frame]

tterm2rtm :: TTerm -> M.Map Name Int -> RTm
tterm2rtm (V _ (Global name)) env = 
  case M.lookup name env of
    Nothing -> 
      error ("Las variables globales deben haber estado definidas antes")
    Just i  -> RV i
tterm2rtm (V _ (Free name)) _ = 
  error ("Ver (no deberian llegar terminos abiertos a tterm2rtm" ++ name)
tterm2rtm (V _ (Bound i)) _ = RV i
tterm2rtm (Const _ (CNat i)) _ = RNat i
tterm2rtm (Const _ CUnit) _ = RUnit
tterm2rtm (Lam _ _ _ (Sc1 tm)) env = 
  RLam $ tterm2rtm tm (M.map (\i -> i + 1) env)
tterm2rtm (App _ tm1 tm2) env = 
  let
    rtm1 = tterm2rtm tm1 env 
    rtm2 = tterm2rtm tm2 env
  in
    RApp rtm1 rtm2
tterm2rtm (Print _ str tm) env = RPrint str $ tterm2rtm tm env
tterm2rtm (BinaryOp _ op tm1 tm2) env = 
  let
    rtm1 = tterm2rtm tm1 env 
    rtm2 = tterm2rtm tm2 env
  in
    RBinaryOp op rtm1 rtm2
tterm2rtm (Fix _ _ _ _ _ (Sc2 tm)) env = 
  RFix $ tterm2rtm tm (M.map (\i -> i + 1) env)
tterm2rtm (IfZ _ tm1 tm2 tm3) env =
  let
    rtm1 = tterm2rtm tm1 env 
    rtm2 = tterm2rtm tm2 env
    rtm3 = tterm2rtm tm3 env
  in
    RIfZ rtm1 rtm2 rtm3
tterm2rtm (Let _ _ _ tm1 (Sc1 tm2)) env =
  let
    rtm1 = tterm2rtm tm1 env 
    rtm2 = tterm2rtm tm2 (M.map (\i -> i + 1) env)
  in
    RLet rtm1 rtm2
tterm2rtm (Tuple _ tm1 tm2) env =
  let
    rtm1 = tterm2rtm tm1 env 
    rtm2 = tterm2rtm tm2 env
  in
    RTuple rtm1 rtm2
tterm2rtm (UnaryOp _ op tm) env = RUnaryOp op $ tterm2rtm tm env


-- Siempre llegara una lista de declaraciones no vacia. Si es vacia, 
-- terminamos en main. Ademas, lower recibe una lista de declaraciones
-- únicamente de términos.
lower :: Module -> RTm
lower decls = lower' decls M.empty
  where
  lower' :: Module -> M.Map Name Int -> RTm
  lower' [(DeclTerm _ _ _ bodyTerm)] env = tterm2rtm bodyTerm env -- No tenemos declaraciones recursivas
  lower' ((DeclTerm _ name _ bodyTerm) : ds) env =
    let
      rtmBody = tterm2rtm bodyTerm env -- No tenemos declaraciones recursivas
      newEnv = M.insert name 0 (M.map (\i -> i + 1) env)
      rtmDecls = lower' ds newEnv
    in
      RLet rtmBody rtmDecls
  lower' _ _ = error "No recibe lista vacia, ni declaraciones de tipos"
