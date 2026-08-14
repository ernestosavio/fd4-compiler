# Changelog for compiladores

## Unreleased changes

- El azúcar sintáctico viene implementado en la base: `let`/`let rec` con
  argumentos, funciones de varios argumentos, multibinders `(x y : Nat)`,
  `print` sin aplicar (η-expansión) y `let x : τ = t` sin paréntesis.
  El desugaring vive en `Elab.hs`; la sintaxis núcleo (`Tm`) no cambia.
- El tipo declarado pasa a ser obligatorio en las declaraciones top-level
  (`let x = t` deja de ser válido) y se chequea contra el cuerpo (`declTy`).
- Los tests de `00-basicos` (anotados) y de `11-multibinders` se
  unificaron en `10-sugar`. Los sinónimos de tipos (`20-tysym`)
  quedan como ejercicio opcional.
- Reorganización completa de la suite de tests: casi todo vive en
  `tests/base/{good,fail}` y corre siempre (la numeración marca a qué módulo
  apunta cada test); las carpetas separadas quedan para sintaxis que la base
  no parsea (`tests/tysym`). Nombres descriptivos, un comentario de
  propósito en cada test, tests de programas que deben ser rechazados
  (familia `check_err`) y `testing.mk` parametrizado por `TESTDIRS` y
  `BACKENDS`. Ver `tests/README.md`.
