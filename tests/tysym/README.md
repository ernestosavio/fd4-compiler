# Tests de sinónimos de tipos (ejercicio opcional)

Para el ejercicio opcional de sinónimos de tipos (`type N = ...`). La base
no los implementa, así que la carpeta está desactivada por defecto; quien
haga el ejercicio la activa con `TESTDIRS += tests/tysym`.

`good/` cubre expansión de sinónimos (directa, en cadena y en posiciones
azucaradas); `fail/` exige rechazar la redeclaración de un sinónimo.
