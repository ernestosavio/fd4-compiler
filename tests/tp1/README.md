# Tests del TP1: tuplas y unit

Tests para la extensión del TP1: el tipo producto `τ * σ` con pares
`(t1, t2)` y proyecciones `fst`/`snd`, y el tipo `Unit` con su valor `()`.
La base no parsea esta sintaxis, así que la carpeta está desactivada por
defecto; al implementar el TP1 se activa con `TESTDIRS += tests/tp1`.

`good/` cubre proyecciones, anidamiento, precedencia de `*` sobre `->`,
tuplas que contienen funciones, orden de evaluación CBV y el uso de `()`;
`fail/` exige rechazar los programas mal tipados (proyectar algo que no es
tupla, anotaciones que no coinciden, operar o imprimir lo que no es `Nat`).
