{-# LANGUAGE PatternSynonyms #-}
{-# LANGUAGE RecordWildCards #-}
{-|
Module      : Bytecompile
Description : Compila a bytecode. Ejecuta bytecode.
Copyright   : (c) Mauro Jaskelioff, Guido Martínez, 2020.
License     : GPL-3
Maintainer  : mauro@fceia.unr.edu.ar
Stability   : experimental

Este módulo permite compilar módulos a la Macchina. También provee
una implementación de la Macchina para ejecutar el bytecode.
-}
module Bytecompile
  (Bytecode, runBC, bcWrite, bcRead, bytecompileModule, showBC)
 where

import Lang
import Runtime (RTm(..), lower)
import MonadFD4

import qualified Data.ByteString.Lazy as BS
import Data.Binary ( Word32, Binary(put, get), decode, encode )
import Data.Binary.Put ( putWord32le )
import Data.Binary.Get ( getWord32le, isEmpty )

import                 Data.List.Extra                ( (!?) )
import Data.List (intercalate)
import Data.Char
import Common (abort)

data Val = 
           I Int 
         | VUnit 
         | VPair Val Val
         | Fun Env Bytecode 
         | RA Env Bytecode
  deriving (Show)

type Env = [Val]

type Stack = [Val]

type Opcode = Int
type Bytecode = [Int]

newtype Bytecode32 = BC { un32 :: [Word32] }

{- Esta instancia explica como codificar y decodificar Bytecode de 32 bits -}
{-
  EXPLICACIÓN CLASE BINARY

    Binary a es la clase de la librería binary (módulo Data.Binary) para los tipos 
    que se pueden serializar a bytes y reconstruir desde bytes.

  EXPLICACIÓN MÉTODOS:

    put: cómo escribir un valor como bytes
    get: cómo leerlo de vuelta
-}
instance Binary Bytecode32 where
  put (BC bs) = mapM_ putWord32le bs
  get = go
    where go =
           do
            empty <- isEmpty
            if empty
              then return $ BC []
              else do x <- getWord32le
                      BC xs <- go
                      return $ BC (x:xs)

{- Estos sinónimos de patrón nos permiten escribir y hacer
pattern-matching sobre el nombre de la operación en lugar del código
entero, por ejemplo:

   f (CALL : cs) = ...

 Notar que si hubieramos escrito algo como
   call = 5
 no podríamos hacer pattern-matching con `call`.

 En lo posible, usar estos códigos exactos para poder ejecutar un
 mismo bytecode compilado en distintas implementaciones de la máquina.
-}
pattern NULL :: Opcode
-- pattern NULL     = 0
pattern NULL     = 268435456

pattern RETURN :: Opcode
pattern RETURN   = 1

pattern CONST :: Opcode
pattern CONST    = 2

pattern ACCESS :: Opcode
pattern ACCESS   = 3

pattern FUNCTION :: Opcode
pattern FUNCTION = 4

pattern CALL :: Opcode
pattern CALL     = 5

pattern ADD :: Opcode
pattern ADD      = 6

pattern SUB :: Opcode
pattern SUB      = 7

pattern FIX :: Opcode
pattern FIX      = 9

pattern STOP :: Opcode
pattern STOP     = 10

pattern SHIFT :: Opcode
pattern SHIFT    = 11

pattern DROP :: Opcode
pattern DROP     = 12

pattern PRINT :: Opcode
pattern PRINT    = 13

pattern PRINTN :: Opcode
pattern PRINTN   = 14

pattern JUMP :: Opcode
pattern JUMP     = 15

pattern IFZ :: Opcode
pattern IFZ      = 16

pattern PAIR :: Opcode
pattern PAIR     = 17

pattern FST :: Opcode
pattern FST      = 18

pattern SND :: Opcode
pattern SND      = 19

pattern UNIT :: Opcode
pattern UNIT     = 20

pattern TAILCALL :: Opcode
pattern TAILCALL = 21


--función util para debugging: muestra el Bytecode de forma más legible.
showOps :: Bytecode -> [String]
showOps [] = []
showOps (CONST:n:cs) = ("CONST " ++ show n) : showOps cs
showOps (ACCESS:i:cs) = ("ACCESS " ++ show i) : showOps cs
showOps (FUNCTION:n:cs) = ("FUNCTION len=" ++ show n) : showOps cs
showOps (JUMP:n:cs) = ("JUMP off=" ++ show n) : showOps cs
showOps (IFZ:n:cs) = ("IFZ off=" ++ show n) : showOps cs
showOps (PRINT:cs) = case break (== NULL) cs of
  (msg, _:rest) -> ("PRINT " ++ show (bc2string msg)) : showOps rest
  _ -> ["PRINT sin terminador"]
showOps (op:cs) = name op : showOps cs
  where
    name RETURN = "RETURN"
    name CALL = "CALL"
    name ADD = "ADD"
    name SUB = "SUB"
    name FIX = "FIX"
    name STOP = "STOP"
    name SHIFT = "SHIFT"
    name DROP = "DROP"
    name PRINTN = "PRINTN"
    name PAIR = "PAIR"
    name FST = "FST"
    name SND = "SND"
    name UNIT = "UNIT"
    name TAILCALL = "TAILCALL"
    name n = show n

showBC :: Bytecode -> String
showBC = intercalate "; " . showOps

bcc :: MonadFD4 m => Bool -> RTm -> m Bytecode
bcc tc rtm = if tc then bccTC rtm else bccWTC rtm

-- Compilar el termino cerrado, sin consultar las declaraciones globales.
-- Incluir todos los constructores de RTm: nucleo, Unit y pares.
bccWTC :: MonadFD4 m => RTm -> m Bytecode
bccWTC (RV i)     = return [ACCESS,i]
bccWTC (RNat n)   = return [CONST,n]
bccWTC RUnit      = return [UNIT]
bccWTC (RLam rtm) = do
  bc <- bccWTC rtm
  let longBc = length bc + 1
  return ([FUNCTION, longBc] ++ bc ++ [RETURN])
bccWTC (RApp rtm1 rtm2) = do
  bc1 <- bccWTC rtm1 
  bc2 <- bccWTC rtm2
  return (bc1 ++ (bc2 ++ [CALL]))
bccWTC (RPrint str rtm) = do
  let strBc = string2bc str
  bc <- bccWTC rtm
  return (bc ++ [PRINT] ++ strBc ++ [NULL,PRINTN])
bccWTC (RBinaryOp op rtm1 rtm2) = do 
  bc1 <- bccWTC rtm1
  bc2 <- bccWTC rtm2
  case op of
    Add -> return (bc1 ++ bc2 ++ [ADD])
    Sub -> return (bc1 ++ bc2 ++ [SUB])
bccWTC (RFix rtm) = do
  bc <- bccWTC rtm
  --return (bc ++ [FIX])
  let longBc = length bc + 1
  return ([FUNCTION, longBc] ++ bc ++ [RETURN, FIX])
bccWTC (RIfZ rtm1 rtm2 rtm3) = do 
  bc1 <- bccWTC rtm1
  bc2 <- bccWTC rtm2
  bc3 <- bccWTC rtm3
  let (l2,l3) = (length bc2, length bc3)
  return (bc1 ++ [IFZ, l2+2] ++ bc2 ++ [JUMP, l3] ++ bc3)
bccWTC (RLet rtm1 rtm2) = do 
  bc1 <- bccWTC rtm1 
  bc2 <- bccWTC rtm2
  return (bc1 ++ [SHIFT] ++ bc2 ++ [DROP]) 
bccWTC (RTuple rtm1 rtm2) = do
  bc1 <- bccWTC rtm1 
  bc2 <- bccWTC rtm2
  return (bc1 ++ bc2 ++ [PAIR])
bccWTC (RUnaryOp op rtm) = do
  bc <- bccWTC rtm
  case op of
    Fst -> return (bc ++ [FST])
    Snd -> return (bc ++ [SND])

-- Compilación con tailcall 
bccTC :: MonadFD4 m => RTm -> m Bytecode
bccTC (RV i)     = return [ACCESS,i]
bccTC (RNat n)   = return [CONST,n]
bccTC RUnit      = return [UNIT]
bccTC (RLam rtm) = do
  bc <- tailcall rtm
  let longBc = length bc
  return ([FUNCTION, longBc] ++ bc)
bccTC (RApp rtm1 rtm2) = do
  bc1 <- bccTC rtm1 
  bc2 <- bccTC rtm2
  return (bc1 ++ (bc2 ++ [CALL]))
bccTC (RPrint str rtm) = do
  let strBc = string2bc str
  bc <- bccTC rtm
  return (bc ++ [PRINT] ++ strBc ++ [NULL,PRINTN])
bccTC (RBinaryOp op rtm1 rtm2) = do 
  bc1 <- bccTC rtm1
  bc2 <- bccTC rtm2
  case op of
    Add -> return (bc1 ++ bc2 ++ [ADD])
    Sub -> return (bc1 ++ bc2 ++ [SUB])
bccTC (RFix rtm) = do
  bc <- tailcall rtm
  --return (bc ++ [FIX])
  let longBc = length bc
  return ([FUNCTION, longBc] ++ bc ++ [FIX])
bccTC (RIfZ rtm1 rtm2 rtm3) = do 
  bc1 <- bccTC rtm1
  bc2 <- bccTC rtm2
  bc3 <- bccTC rtm3
  let (l2,l3) = (length bc2, length bc3)
  return (bc1 ++ [IFZ, l2+2] ++ bc2 ++ [JUMP, l3] ++ bc3)
bccTC (RLet rtm1 rtm2) = do 
  bc1 <- bccTC rtm1 
  bc2 <- bccTC rtm2
  return (bc1 ++ [SHIFT] ++ bc2 ++ [DROP]) 
bccTC (RTuple rtm1 rtm2) = do
  bc1 <- bccTC rtm1 
  bc2 <- bccTC rtm2
  return (bc1 ++ bc2 ++ [PAIR])
bccTC (RUnaryOp op rtm) = do
  bc <- bccTC rtm
  case op of
    Fst -> return (bc ++ [FST])
    Snd -> return (bc ++ [SND])

tailcall :: MonadFD4 m => RTm -> m Bytecode
tailcall (RApp rtm1 rtm2) = do
  bc1 <- bccTC rtm1 
  bc2 <- bccTC rtm2
  return (bc1 ++ (bc2 ++ [TAILCALL]))
tailcall (RLet rtm1 rtm2) = do 
  bc1 <- bccTC rtm1 
  bc2 <- tailcall rtm2
  return (bc1 ++ [SHIFT] ++ bc2) 
tailcall (RIfZ rtm1 rtm2 rtm3) = do 
  bc1 <- bccTC rtm1
  bc2 <- tailcall rtm2
  bc3 <- tailcall rtm3
  let l2 = length bc2
  return (bc1 ++ [IFZ, l2] ++ bc2 ++ bc3)
tailcall t = do
  bc <- bccTC t
  return (bc ++ [RETURN])


-- ord/chr devuelven los codepoints unicode, o en otras palabras
-- la codificación UTF-32 del caracter.
string2bc :: String -> Bytecode
string2bc = map ord

bc2string :: Bytecode -> String
bc2string = map chr

bytecompileModule :: MonadFD4 m => Bool -> Module -> m Bytecode
bytecompileModule tc m = do
  code <- bcc tc (lower m)
  pure (code ++ [STOP])
-- No evaluar las declaraciones antes de compilar: duplicaria sus efectos.

-- | Toma un bytecode, lo codifica y lo escribe un archivo
bcWrite :: Bytecode -> FilePath -> IO ()
bcWrite bs filename
  | all fits bs = BS.writeFile filename (encode $ BC $ fromIntegral <$> bs)
  | otherwise = ioError (userError "Bytecode fuera del rango de 32 bits")
  where fits n = n >= 0 && toInteger n <= toInteger (maxBound :: Word32)

---------------------------
-- * Ejecución de bytecode
---------------------------

-- | Lee de un archivo y lo decodifica a bytecode
bcRead :: FilePath -> IO Bytecode
bcRead filename = do
  bytes <- BS.readFile filename
  if BS.null bytes || BS.length bytes `mod` 4 /= 0
    then ioError (userError "El archivo debe contener palabras de 32 bits completas")
    else let ws = un32 (decode bytes)
         in if any ((> toInteger (maxBound :: Int)) . toInteger) ws
              then ioError (userError "Esta VM requiere Int de al menos 64 bits")
              else pure (map fromIntegral ws)

runBC :: MonadFD4 m => Bytecode -> m ()
runBC bc = runBC' bc [] [] 

runBC' :: MonadFD4 m => Bytecode -> Env -> Stack -> m ()
runBC' [] _ _                       = abort "runBC' must not receive an empty bytecode list"
runBC' (STOP:_) _ _                 = return () 
runBC' (NULL:bcs) env stack         = runBC' bcs env stack
runBC' (CONST:n:bcs) env stack      = do
  let newVal = I n
  modifyStackCont 1
  runBC' bcs env (newVal:stack) 
runBC' (ADD:bcs) env (v2:v1:stack)  = do
  modifyStackCont (-1)
  case (v1,v2) of 
    (I i, I j) -> 
      let 
        newVal = I (i + j)
      in
        runBC' bcs env (newVal:stack)
    _ -> abort "Error de tipo en runtime!: ADD "
runBC' (SUB:bcs) env (v2:v1:stack)  = do
  modifyStackCont (-1)
  case (v1,v2) of 
    (I i, I j) ->
      let 
        newVal = I (if (i - j) < 0 then 0 else i-j)
      in
        runBC' bcs env (newVal:stack)
    _ -> abort "Error de tipo en runtime!: SUB "
runBC' (ACCESS:i:bcs) env stack     = 
  case env !? i of
    Nothing -> failFD4 ("Bruijn index out of environment range " ++ show env)
    Just v  -> do
      modifyStackCont 1
      runBC' bcs env (v:stack)
runBC' (CALL:bcs) env (v1:v2:stack) = do
  modifyStackCont (-1)
  case v2 of
    Fun env' bcs' ->
      let
        newVal = RA env bcs
      in
        runBC' bcs' (v1 : env') (newVal : stack)
    _ ->  abort "Error de tipo en runtime!: CALL "   
runBC' (FUNCTION:l:bcs) env stack   = do
  let (cf, c) = splitAt l bcs
      newVal = Fun env cf
  modifyStackCont 1
  runBC' c env (newVal:stack)
runBC' (RETURN:_) _ (v1:v2:stack)   = do
  modifyStackCont (-1)
  case v2 of 
    RA env bcs -> runBC' bcs env (v1:stack)
    _ ->  abort "Error de tipo en runtime!: RETURN "
runBC' (SHIFT:bcs) env (v:stack)    = do
  modifyStackCont (-1)
  runBC' bcs (v:env) stack 
runBC' (DROP:bcs) (_:env) stack     = 
  runBC' bcs env stack
runBC' (PAIR:bcs) env (v2:v1:stack) = do
  let newVal = VPair v1 v2
  modifyStackCont (-1)
  runBC' bcs env (newVal:stack)
runBC' (FST:bcs) env (v:stack)      = 
  case v of 
    VPair v1 _ -> runBC' bcs env (v1:stack)
    _ -> abort "Error de tipo en runtime!: FST "
runBC' (SND:bcs) env (v:stack)      = 
  case v of 
    VPair _ v2 -> runBC' bcs env (v2:stack)
    _ -> abort "Error de tipo en runtime!: SND "
runBC' (UNIT:bcs) env stack         = do
  let newVal = VUnit
  modifyStackCont 1
  runBC' bcs env (newVal:stack)
runBC' (PRINTN:bcs) env (v:stack)   = 
  case v of
    I i -> do 
      printnFD4 (show i) 
      runBC' bcs env (v:stack)
    _ -> abort "Error de tipo en runtime!: PRINTN "
runBC' (PRINT:bcs) env stack        = 
  case break (== NULL) bcs of
    (strBC, _:bcs') -> 
      let 
        str = bc2string strBC
      in 
        do
          printFD4 str                
          runBC' bcs' env stack
    _ -> abort "PRINT sin terminador"
runBC' (FIX:bcs) env (v:stack)      = 
  case v of 
    Fun env' cf -> 
      let 
        efix = Fun efix cf : env' 
        newVal = Fun efix cf
      in
        runBC' bcs env (newVal:stack)
    _ -> abort "Error de tipo en runtime!: FIX "
runBC' (IFZ:l:bcs) env (n:stack) = do
  modifyStackCont (-1)
  case n of
    I 0 -> runBC' bcs env stack 
    I _ -> 
      let 
        (_, bcs') = splitAt l bcs
      in
        runBC' bcs' env stack
    _ -> abort "Error de tipo en runtime!: IFZ"
runBC' (JUMP:l:bcs) env stack =
  let 
    (_,bcs') = splitAt l bcs
  in
    runBC' bcs' env stack
runBC' (TAILCALL:_) _ (v2:v1:stack) = do
  modifyStackCont (-2)
  case v1 of
    Fun env' bcs' -> runBC' bcs' (v2 : env') stack
    _ -> abort "Error de tipo en runtime!: TAILCALL"
runBC' bcs _ _ =
  abort ("Patrón inválido en runBC' " ++ concat (showOps bcs))

{- ERRORES A COMENTAR:

  o Problema en el ADD/SUB: Argumentos al revés y no chequeamos la resta menor a 0.
  o Problema en el PRINTN: borraba el tope del stack.
  o Problema en el FUNCTION: No incluiamos el OpCode 'RETURN' en el largo.
  o Problema en el 'print str t' (función C): Primer error, poníamos el PRINTN antes de 
  calcular C(t). Después nos dimos cuenta que habíamos hecho mal la estructura, primero 
  imprimiamos str y luego el resultado. Pero debíamos calcular, imprimir str y luego PRINTN del 
  resultado de t.
  o Problema en el IFZ: Calculabamos mal los largos. Usabamos (l1, l2) en vez de (l3,l4).
  o Problema en el IFZ: Cambiamos los largos. Antes teníamos un +2 en el splitAt dentro de runVM 
  en el IFZ, ahora lo agregamos dentro bccWTC así mantemos la misma definición de runVM. El largo de
  la primer rama dentro del caso bccTC se mantiene igual (antes restabamos -2 para que sea consistente,
  ya que no está más el JUMP;l3).
-}
