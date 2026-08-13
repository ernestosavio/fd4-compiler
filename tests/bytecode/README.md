# Tests de bytecode

Casos que apuntan a errores típicos de la compilación a bytecode (manejo de
las declaraciones top-level, código muerto al final del programa). Corren
con `BACKENDS += bc` (VM en C) y/o `bc_h` (VM en Haskell) una vez
implementada esa entrega; la salida esperada es la misma que la de `--eval`.
