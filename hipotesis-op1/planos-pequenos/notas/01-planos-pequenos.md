# Planos pequeños: el anillo de coordenadas con tres puntos por recta (23 dic 2026, UTC)

Lean en `planos-pequenos/lean/HilbertIIIV`. Sin `sorry`; `lean/logs/axiomas-pequenos.log`: solo
`propext, Classical.choice, Quot.sound`. Se compila con `lean/compila.sh`.

## Resultado
El teorema del anillo de división vale para **todo orden q ≥ 2**, también 2, 3, 4 y 5, en cualquier
nivel. La hipótesis de 8 puntos por recta desaparece: queda «tres puntos por recta», que es el mínimo
de un plano proyectivo y ya era hipótesis de las ventanas (`TresPuntos`). No hay axiomas nuevos.

| Plano | Hipótesis que quedan | Lean |
|---|---|---|
| en una ventana generada de altura ≥ 4 con tres puntos por recta | ninguna más | `anillo_en_ventana_tres`, `plano_K2_en_ventana_tres` |
| suelto, orden 2 | ninguna más | `desPl_orden2`, `anillo_orden2` |
| suelto, orden ≥ 3 | Desargues | `Carta.de_tres`, `Carta.anillo` |
| cualquiera de `Lin K`, K cuerpo | ninguna | `lin_anillo`, `lin_card`, `planos_en_todo_nivel` |

## Dónde estaban los 8 puntos y cómo se quitaron
La elección libre (punto afín fuera de hasta 6 objetos) se usaba en 18 lugares. En 9 la lista tenía
una sola recta y bastan 3 puntos (`libre1`). Los otros:

- `tr_dos_pares` y `hm_dos_pares` (4 rectas): el auxiliar solo cubría el caso de tres puntos
  alineados, y ahí las dos construcciones cortan con la misma recta. Prueba directa.
- `T_spec`, `T_cambio`, `Hm_spec`, `Hm_cambio` (2 y 3 rectas): por casos, usando como auxiliar uno de
  los puntos dados.
- `T_rep` (4 rectas): si los dos auxiliares están en paralelas distintas, directo. Si están en la
  misma y las imágenes fueran distintas, la recta tendría tres puntos afines y entonces hay una
  tercera paralela (`tercera_paralela`). En orden 2 no la hay, pero tampoco hace falta.
- `Hm_rep` (4 rectas): por `O` pasan al menos tres rectas (`libre_por_O`).
- `T_comp_nc` (6 rectas, el peor caso): con cinco direcciones (orden ≥ 4) hay auxiliar
  (`base_libre`). En orden 3 **no lo hay**: las seis rectas pueden cubrir el plano. Se cambió el
  orden de la prueba: primero la conmutatividad `T_conm`, y de ella la composición `T_comp`. En una
  recta con exactamente tres puntos afines `O, X, Y` la conmutatividad se prueba contando.

## Lo que se agrega
- Rectas finitas: el anillo es un cuerpo conmutativo (Wedderburn, de Mathlib) y su número de
  elementos es potencia de un primo.
- `Lin K` cumple las hipótesis para todo cuerpo K y todo nivel; el plano tiene orden |K|.
- `EsAnillo` enuncia el anillo con sus operaciones (cero O, uno E, suma por traslaciones, producto por
  homotecias). Los enunciados anteriores en ventanas decían `Nonempty (DivisionRing …)`, que para una
  recta finita dice poco; el contenido estaba en `anillo`.

## Compatibilidad
Los nombres y enunciados de `Traslaciones`, `Homotecias` y `Anillo` se conservan. Cambia la
estructura `Carta`: el campo `libre` se reemplaza por `punto` y `tres`. Quien use `H.libre` puede usar
`H.libre1` (una recta) o `H.libre_de_ocho h8`. `Plano`, `OrdenAnillo`, `Continuidad` y
`ContinuidadAnillo` compilan sin cambios encima.

## Citado, no formalizado
- El plano de cada orden 3, 4 y 5 es único, luego cumple Desargues sin suponerlo. Solo importa para
  planos sueltos y no se usa en ningún teorema.
- Que hay planos no desarguesianos desde el orden 9 (nota 08 de `hilbert-III-V`).
