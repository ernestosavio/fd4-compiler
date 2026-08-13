# Tests del lenguaje base

Sintaxis (incluida la azúcar), tipado y semántica de evaluación del
lenguaje base. Es la única carpeta activa desde el día cero; todo lo que
está acá debe pasar con el compilador base sin modificar.

## `good/` — numeración por tema

| Rango | Tema |
|-------|------|
| 0xx   | básicos: declaraciones, print |
| 1xx   | aritmética: sumas, resta truncada, asociatividad |
| 2xx   | funciones: lambdas, letfun, aplicación parcial, orden superior |
| 3xx   | recursión: fix, let rec y variantes (390 no se corre: diverge) |
| 4xx   | orden de evaluación y efectos: CBV, prints, ramas del ifz |
| 5xx   | azúcar: multibinders, variantes de escritura, resugarado |
| 6xx   | binding: shadowing, toplevels encadenados |
| 9xx   | programas completos: algoritmos enteros que combinan todo lo anterior y hacen de stress (gcd, fibonacci, ackermann, la familia de "listas" 95x) |

Los 0xx–6xx son tests chicos que apuntan a una cosa específica cada uno;
ante una regresión, el nombre y el comentario dicen qué se rompió. Los 9xx
son programas grandes: fallan más "en bloque", pero ejercitan combinaciones
que los tests chicos no alcanzan.

## `fail/`

Programas que el compilador debe **rechazar**: errores de tipo, formas
inválidas del let rec, la anotación top-level obligatoria (regla 2026),
variables no ligadas. Ninguno lleva `.out`.
