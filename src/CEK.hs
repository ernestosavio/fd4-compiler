module CEK ( seek ) where

import Common
import Lang
import Runtime
import MonadFD4 ( MonadFD4, printFD4, failFD4, addTransCont, modifyKCont,  )
import PPrint
import                 Data.List.Extra                ( (!?) )
import qualified       Data.Map.Strict          as M

checkCekNat :: MonadFD4 m => RVal -> m Int
checkCekNat (RVNat i) = return i
checkCekNat _ = abort $ "Error de tipo en runtime (CEK -> RVnat)!"

checkCekClos :: MonadFD4 m => RVal -> m Clos
checkCekClos (RVClos clos) = return clos
checkCekClos _ = abort $ "Error de tipo en runtime (CEK -> RVClos)!"

checkCekTuple :: MonadFD4 m => RVal -> m (RVal, RVal)
checkCekTuple (RVTuple v1 v2) = return (v1, v2)
checkCekTuple _ = abort  "Error de tipo en runtime! (CEK -> RVTuple)!"

destroy :: MonadFD4 m => RVal -> Kont -> m RVal
destroy v k = do
  addTransCont 
  destroy' v k

destroy' :: MonadFD4 m => RVal -> Kont -> m RVal
destroy' v [] = return v
destroy' v ((KPrint str) : krest) = do
  i <- checkCekNat v
  printFD4 (str++show i)
  modifyKCont $ -1
  destroy v krest
destroy' v ((KBinOp op env rtm) : krest) = do
  let newFrame = KVBinOp op v
      newK = newFrame : krest
  seek rtm env newK
destroy' v2 ((KVBinOp op v1) : krest) = do
  n1 <- checkCekNat v1
  n2 <- checkCekNat v2
  let n = case op of
            Add -> n1 + n2
            Sub -> max 0 (n1 - n2)
      v = RVNat n
  modifyKCont $ -1
  destroy v krest
destroy' c ((KIfZ env rtm1 rtm2) : krest) = do
  n <- checkCekNat c
  modifyKCont $ -1
  case n of
    0 -> seek rtm1 env krest
    _ -> seek rtm2 env krest
destroy' v ((KArgs env rtm) : krest) = do
  clos <- checkCekClos v
  let newFrame = KClos clos
      newK = newFrame : krest
  seek rtm env newK
destroy' v ((KClos clos) : krest) =
  case clos of
    ClosFun env rtm -> 
      let
        newEnv = v : env
      in
        do
          modifyKCont $ -1
          seek rtm newEnv krest
    ClosFix env rtm ->
      let
        newEnv  = RVClos clos : env
        newEnv' = v : newEnv
      in 
        do
          modifyKCont $ -1
          seek rtm newEnv' krest
destroy' v ((KLet env rtm) : krest) =
  let 
    newEnv = v : env
  in
    do
      modifyKCont $ -1
      seek rtm newEnv krest 
destroy' v ((KTuple env rtm) : krest) =
  let 
    newFrame = KVTuple v
    newK = newFrame : krest
  in
    seek rtm env newK 
destroy' v2 ((KVTuple v1) : krest) =
    let 
      v = RVTuple v1 v2
    in 
      do
        modifyKCont $ -1
        destroy v krest
destroy' v ((KUnaryOp op) : krest) = do
  (v1, v2) <- checkCekTuple v
  modifyKCont $ -1
  case op of
    Fst -> destroy v1 krest
    Snd -> destroy v2 krest

seek :: MonadFD4 m => RTm -> REnv -> Kont -> m RVal
seek rtm env k = do
  addTransCont 
  seek' rtm env k

seek' :: MonadFD4 m => RTm -> REnv -> Kont -> m RVal
seek' (RV i) env k = 
  case env !? i of
    Nothing -> failFD4 "Bruijn index out of environment range"
    Just v  -> destroy v k
seek' (RNat n) _ k = destroy (RVNat n) k
seek' RUnit _ k = destroy RVUnit k
seek' (RLam rtm) env k = 
  let
    closFun = ClosFun env rtm
  in
    destroy (RVClos closFun) k
seek' (RApp rtm1 rtm2) env k =
  let
    newFrame = KArgs env rtm2
    newK = newFrame : k
  in
    do
      modifyKCont 1
      seek rtm1 env newK
seek' (RPrint str rtm) env k =
  let
    newFrame = KPrint str
    newK = newFrame : k
  in 
    do
      modifyKCont 1
      seek rtm env newK
seek' (RBinaryOp op rtm1 rtm2) env k =
  let
    newFrame = KBinOp op env rtm2
    newK = newFrame : k
  in
    do
      modifyKCont 1
      seek rtm1 env newK
seek' (RFix rtm) env k =
  let
    closFix = ClosFix env rtm
  in
    destroy (RVClos closFix) k
seek' (RIfZ rtm1 rtm2 rtm3) env k =
  let
    newFrame = KIfZ env rtm2 rtm3
    newK = newFrame : k
  in
    do
      modifyKCont 1
      seek rtm1 env newK
seek' (RLet rtm1 rtm2) env k =
  let
    newFrame = KLet env rtm2
    newK = newFrame : k
  in
    do
      modifyKCont 1
      seek rtm1 env newK
seek' (RTuple rtm1 rtm2) env k =
  let
    newFrame = KTuple env rtm2
    newK = newFrame : k
  in
    do
      modifyKCont 1
      seek rtm1 env newK
seek' (RUnaryOp op rtm) env k =
  let
    newFrame = KUnaryOp op
    newK = newFrame : k
  in
    do
      modifyKCont 1
      seek rtm env newK
