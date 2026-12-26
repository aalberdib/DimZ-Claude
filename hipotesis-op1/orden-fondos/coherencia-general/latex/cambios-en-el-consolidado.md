# Cambios para integrar «No todo modelo admite una separación coherente» en el consolidado

`inserta-en-copia.py consolidado.tex salida.tex` hace los siete cambios de texto sobre una copia, sin tocar el
original. Probado con la versión de 145 páginas del 24-12-2026: la copia queda en 149 páginas, sin errores ni
referencias indefinidas. Páginas nuevas en `vista-previa-sin-coherente.pdf`.

1. **Sección «Orden entre fondos» (`sec.ordenfondos`)**: subsección nueva `subseccion-sin-coherente.tex`, antes de la
   Observación `EF.O balance`, que pasa a una subsección propia, «Balance». Rótulos nuevos: `EF.D racional`,
   `EF.P racional`, `EF.P compatible`, `EF.D giro`, `EF.T giro`, `EF.L extension`, `EF.P existe`,
   `EF.C sin coherente`, `EF.E giro negativo`.
2. **`EF.O balance` e)**: «Qué no se decide» se reemplaza por `balance-item-e.tex` («Cuándo hay una coherente»).
3. **Introducción de la sección**: una frase con el resultado nuevo.
4. **Apéndice C (`ap.abiertos`)**: se quita el primer ítem, «Coherencia entre niveles». Queda resuelto y no deja otro abierto.
5. **Tabla de Lean (`ap.lean`)**: cuatro filas de `apendice-lean-filas.tex`, después de la del Ejemplo `EF.E q2`.
6. **Presentación, Parte II**: se completa la frase sobre la coherencia entre niveles.
7. **Modelos (`ap.modelos`)**: en el Modelo `M.witt`, la geometría local racional como tercer ejemplo y lo que muestra;
   una fila en la tabla resumen, después de «Completación libre».
8. **Lean**: copiar los once archivos de `lean/OrdenFondos/` a `lean_publico/OrdenFondos/`. La biblioteca ya existe y su
   `globs` los incluye: `lakefile.toml` no cambia. Si el texto da el número de módulos, suma once.

Los axiomas del sistema no cambian. Tampoco cambian los teoremas que suponen una separación coherente: siguen valiendo con esa
hipótesis, que ahora se sabe que no siempre se puede cumplir.
