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

  