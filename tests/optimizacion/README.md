# Tests de optimizaciones (extra)

Programas con oportunidades concretas de optimización: inlining, constant
folding, dead code elimination, subexpresiones comunes. Cada archivo dice
en su comentario qué optimización lo motiva.

El `.fd4.out` es la **semántica de referencia**: el programa optimizado
tiene que producir exactamente la misma salida que sin optimizar (en
particular, sin duplicar, perder ni reordenar `print`s). Se activan con
`BACKENDS += eval_opt` (y `opt` para comparar el código optimizado impreso,
que requiere aceptar los `.opt_out`).
