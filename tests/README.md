# Tests

Los tests están organizados **por entrega**, y cada entrega separa los
programas que deben andar de los que deben ser rechazados:

```
tests/
├── base/                lenguaje base: sintaxis, tipado y evaluación
├── tysym/               sinónimos de tipos (ejercicio opcional)
├── optimizacion/        optimizaciones (extra)
├── bytecode/            compilación a bytecode
└── closure-conversion/  closure conversion / backend C
    ├── good/            programas correctos, comparados contra su .fd4.out
    └── fail/            programas inválidos: el compilador DEBE rechazarlos
```

Las entregas se **activan** en `testing.mk` (variables `TESTDIRS` y
`BACKENDS`) a medida que se implementan. Los tests de una entrega futura
pueden pasar hoy con `--eval`, pero su razón de ser es la entrega a la que
pertenecen; la cobertura del lenguaje base que también tocan está replicada
con tests propios en `base/`.

## Convenciones

- Nombre: `NNN-descripcion.fd4`. El número ordena y agrupa por tema (ver el
  README de cada carpeta); la descripción dice qué se testea.
- **Todo test lleva un comentario** al principio: qué cubre, qué regresión
  evita y, si hace falta, cómo se corre. Ver
  `base/good/390-divergente.fd4` como ejemplo del formato.
- Los `good/` llevan un `.fd4.out` dorado con la salida esperada de
  `--eval`; todos los demás backends deben coincidir con ella.
- Los `fail/` no llevan `.out`: solo se exige `--typecheck` con exit ≠ 0.
  El texto del mensaje es de cada implementación (pero que sea un error con
  posición, no un crash de Haskell).

## Correr y aceptar

```sh
make test                                        # entregas/backends activos
make -f testing.mk BACKENDS="eval cek" test_all  # elegir backends
make -f testing.mk tests/base/good/920-gcd.fd4.accept   # regenerar UN .out
```

Para agregar un test: escribir el `.fd4` (con su comentario), correr el
`accept` de ese archivo para generar el `.out`, y **revisar a mano** que la
salida sea la esperada antes de commitear.
