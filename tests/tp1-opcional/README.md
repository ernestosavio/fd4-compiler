# Tests de sinónimos de tipos (ejercicio opcional del TP1)

Para el ejercicio opcional del TP1: sinónimos de tipos (`type N = ...`).
La base no los implementa, así que la carpeta está desactivada por defecto;
quien haga el ejercicio la activa con `TESTDIRS += tests/tp1-opcional`.

`good/` cubre expansión de sinónimos (directa, en cadena y en posiciones
azucaradas); `fail/` exige rechazar la redeclaración de un sinónimo.
