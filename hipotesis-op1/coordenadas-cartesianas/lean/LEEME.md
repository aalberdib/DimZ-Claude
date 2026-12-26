# Lean de los ejes y las coordenadas

Lean 4.37.0 con Mathlib. La carpeta `CoordCart` se copia dentro de `consolidado/lean_publico` y se compila, después de
`lake exe cache get`, con `python3 deps.py CoordCart.Modelos` (archivo por archivo, en orden de dependencias; `env.sh` pone
las rutas y hay que ajustarlo). `logs/axiomas-coordenadas.log`: 41 resultados, sin `sorry`, solo con los axiomas
estándar de Lean (`propext`, `Classical.choice`, `Quot.sound`).

* `Bloques`: independencia, marco, teorema de las coordenadas y su dual.
* `Prolonga`: un eje más y un nivel más abajo; equivalencias con el Ax3.b y el Ax3.a.
* `Completo`: el sistema indexado por ℤ.
* `Ejes`: de los ejes al marco, cambio de eje, coordenadas en Kⁿ como conjunto.
* `Puente`: los enunciados en un conglomerado de la opción 1.
* `Modelos`: ejemplos y contraejemplos.
