# Biblioteca Incidencia

- `Incidencia`: teorema de incidencia para toda familia finita, tenga o no cota inferior común (representante del ínfimo,
  equivalencia con el Ax4, límites); error exacto de la inclusión-exclusión; suma de capas como cota y como criterio de
  ausencia de rombos; en todo nivel.

Se compila dentro del proyecto Lean del consolidado (`lean_publico`), con la misma versión de Mathlib.

| Archivo | Contenido |
|---|---|
| TresObjetos | con solo el Ax2, el teorema ⟺ Ax4, y basta con tres objetos |
| Ideal | representante del ínfimo, valor único con envolvente modular, teorema general |
| ModelosLin | existencia en Lin K, afín, DosH y Klein; un modelo sin representante |
| ModelosOtros | existencia en LibreP; el valor no es único en el modelo de Witt × Lin ℚ |
| ErrorIE | fórmula exacta: nivel del supremo = inclusión-exclusión − error |
| Capas | suma de capas: siempre es cota superior; hay igualdad ⟺ no hay rombos |
| Ejemplos | cuatro rectas de un plano, en todo nivel |
| Aplicacion | las capas en la opción 1 y con envolvente modular |
| Axiomas | registro de axiomas de los 40 resultados |

Ningún `sorry`. Los 40 resultados usan solo `propext`, `Classical.choice` y `Quot.sound` (`logs/axiomas-incidencia.log`).
