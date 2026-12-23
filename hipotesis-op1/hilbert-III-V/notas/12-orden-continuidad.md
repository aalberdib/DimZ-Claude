# 12 · Orden y continuidad del anillo de coordenadas (22 dic 2026)

Fuente Lean: `lean/HilbertIIIV/{OrdenAnillo,Continuidad,ContinuidadAnillo}.lean` (compilan tras
`Anillo`). Sin `sorry`. `#print axioms` en `lean/logs/axiomas-orden-anillo.log` y
`lean/logs/axiomas-continuidad.log`: solo `propext, Classical.choice, Quot.sound`.
Todo es relativo al fondo `o`: vale en cualquier nivel, también negativo. No se agregó ningún axioma:
AxO1 y AxO2 son los del orden ya presentes; Arquímedes y Dedekind entran como hipótesis de teoremas.

## Orden (Hilbert II en coordenadas) · OrdenAnillo.lean
- `Lados`: en una recta con separación, el par `O, X∞` parte los puntos en dos lados
  (`dos_lados`, `mismo_lado`, `cambia_lado`); «entre» es transitivo (`entre_trans`).
- `persp2`, `suma_persp`, `mul_persp`: sumar `c` y multiplicar por `c ≠ O`, restringidos a
  `L = O ⊔ E`, son la composición de dos perspectividades `L → h → L` (centros afines fuera de `L`).
  Por AxO2, `sep_suma` y `sep_mul`: conservan la separación; además fijan el punto impropio.
- Positivos (`Pos`): `r ≠ O` y `O, X∞` no separan `E` de `r` (el lado de `E`).
- `uno_mas_uno`: característica ≠ 2. `sep_neg`: `O` separa `r` de `−r`. `pos_tri`: tricotomía.
  `pos_add`, `pos_mul`: cerrado por suma y producto. `anillo_ordenado`: orden lineal de Mathlib
  con `IsStrictOrderedRing` y `0 < r ⇔ Pos r`.
- `infinitos`, `infinitas_de_orden`: con AxO1 y tres puntos por recta, las rectas son infinitas.
  Por eso, con orden, **sobra la hipótesis de 8 puntos por recta** de la nota 11.
- `anillo_ordenado_en_ventana`: ventana generada de altura ≥ 4, tres puntos por recta, AxO1, AxO2
  ⇒ cada recta afín de cada plano es un anillo de división ordenado.

## Continuidad (Hilbert V en coordenadas) · Continuidad.lean, ContinuidadAnillo.lean
- `Arq` (Arquímedes en la recta): para `a` positivo y cualquier `b`, llevando `O a` `n` veces por
  traslaciones desde `O` se llega más allá de `b`. Es una propiedad, no un axioma.
- `Completa` (Dedekind en la recta): todo conjunto no vacío de puntos de `L` acotado hacia el lado
  de `E` tiene menor cota.
- `conm_de_arq` (**teorema de Hilbert**): anillo de división ordenado arquimediano ⇒ conmutativo.
  Prueba: los racionales `k/N` son centrales y densos; `xy − yx = uv − vu` con `|u|, |v| < 1/N`.
- `campo_de_arq`: con Arquímedes el anillo de la recta es un cuerpo y se sumerge en `ℝ`
  conservando suma, producto y orden.
- `arq_de_completo`: Dedekind ⇒ Arquímedes. `real_de_completa`: con Dedekind el anillo es
  conmutativo e **isomorfo a `ℝ`** como cuerpo ordenado.
- `continuidad_en_ventana`: lo anterior en ventanas, en todo nivel.

## Lectura para la teoría
- II (orden) se traduce exactamente en «el anillo de coordenadas es ordenado».
- V.1 (Arquímedes) da un cuerpo dentro de `ℝ`; V completo (Dedekind) da `ℝ`.
- Clásico y citado (no formalizado): con cuerpo conmutativo vale Pappus en el plano.
- III (congruencia) no entra en esta etapa: sigue como «igualdad métrica como dato» (nota 03).

## Sin formalizar
- Que en el modelo `Lin ℝ` (ℝⁿ) el anillo de coordenadas sea ℝ: requiere identificar el plano con
  `K²` (la parte final de Veblen–Young).
