# Orden y congruencia en el espacio Kⁿ

Pregunta (Apéndice C del consolidado): el orden y la congruencia se leían en coordenadas plano por plano;
faltaba llevarlos al espacio Kⁿ. Respuesta: los dos pasan, sin axiomas nuevos y en todo nivel. Todo está en
Lean, sin `sorry` (`lean/OrdenCongruenciaKn`, 41 resultados revisados en `lean/logs/axiomas.log`: solo
`propext`, `Classical.choice` y `Quot.sound`).

## Hipótesis comunes

- Ventana generada [o, Ω] con tres puntos por recta, sobre un fondo de cualquier nivel (δo ∈ ℤ), de altura
  n + 1 con n ≥ 2, y un hiperplano impropio I. Con n = 2 se pide Desargues; con n ≥ 3 es un teorema.
- Una separación con (O1) y (O2), que es el dato adicional de siempre.
- La coherencia entre niveles se usa en un solo resultado: el paso a otros fondos.

## Resultados

| Resultado | Nombre en Lean |
|---|---|
| Un solo orden de K da «entre» en todo el espacio: B = A + t(D − A), 0 < t < 1 | `EspAf.orden_espacio` |
| Un objeto y separa en exactamente dos lados al objeto z que lo contiene con un nivel más (Pasch en toda dimensión) | `EspAf.coordenada_lado`, `EspAf.dos_lados_objeto` |
| Dos separaciones con los mismos positivos coinciden en toda la ventana | `EspAf.separacion_unica` |
| Todo orden de K, conmutativo o no, da una separación en la ventana | `EspAf.exists_separacion` |
| El espacio admite el grupo III ⟺ K es conmutativo y pitagórico | `EspAf.espacio_III` |
| El espacio lo admite ⟺ lo admite un plano ⟺ lo admiten todos | `EspAf.espacio_III_plano` |
| Con Arquímedes basta pitagórico; con Dedekind siempre hay | `EspAf.espacio_III_arq`, `EspAf.espacio_III_completa` |
| Toda congruencia es la de una base ortonormal (sumas de n cuadrados) | `EspAf.congruencia_en_coordenadas` |
| No es única | `EspAf.espacio_no_unica` |
| Con n ≥ 3, III.4 solo ya obliga a que K sea pitagórico (en el plano no) | `EspAf.III4_en_espacio` |
| El dato que queda es una ortocomplementación τ de [o, I], y determina la congruencia | `EspAf.ortocomplemento_de_III`, `EspAf.ortocomplemento_determina` |
| Las congruencias de todos los planos salen de una sola | `EspAf.restringe_plano`, `EspAf.restringe_objeto` |
| Con separación coherente entre niveles, una congruencia sobre o da una sobre cada fondo o' con o ≤ o' ≤ I, con dato d ↦ τd ↑ o' | `EspAf.congruencia_fondo` |
| Lin K: hay congruencia ⟺ K pitagórico; Lin ℝ siempre; Lin ℚ nunca | `lin_congruencia`, `lin_real`, `lin_racional` |
| En Lin ℝ, para todo nivel m ∈ ℤ y toda altura N ≥ 4 | `lin_real_todo_nivel` |

## Precisiones

- El grupo III es el de Hilbert con III.4 leído en el plano que se da, y con la transitividad de la igualdad
  de ángulos incluida en III.4, como ya se hacía en el plano. Compara segmentos y ángulos de planos
  distintos.
- La existencia de una separación para cada orden de K se afirma para las rectas y los planos de la ventana
  sobre su fondo o. Un solo teorema no la extiende a los demás fondos; en Lin K lo hace la separación usual.
- En el paso a otros fondos, la unicidad de la congruencia con dato d ↦ τd ↑ o' se deduce en el texto del
  teorema del dato, y no tiene un enunciado propio en Lean.
- No se afirma que toda ortocomplementación venga de una congruencia. Para n = 2 es falso, porque hay
  involuciones sin puntos fijos de la recta impropia que no vienen de ninguna forma.

## Qué queda abierto

- Del problema 2 del Apéndice C: elegir compatibles las congruencias de los fondos que no están en I y de
  ventanas que no comparten el hiperplano impropio, hasta cubrir todo el modelo.
- El problema 3 (anillos de fondos distintos) no se decide aquí.
- El problema 1 (si todo modelo con separación compatible tiene una coherente entre niveles) tampoco.
