# 13 · El plano es K² (Veblen–Young, parte final) (22 dic 2026)

Fuente Lean: `lean/HilbertIIIV/Plano.lean` (compila tras `Anillo`). Sin `sorry`.
`#print axioms` en `lean/logs/axiomas-plano.log`: solo `propext, Classical.choice, Quot.sound`.
Todo es relativo al fondo `o`: vale en cualquier nivel, también negativo. Sin axiomas nuevos.

## Resultados
- `T_dir`: las traslaciones son dilataciones (llevan cada recta a una paralela).
- `resta_val`, `dif_O`: `P − X` es la traslación `X ↦ O` aplicada a `P`; `Z ∈ X ⊔ P` si y solo si
  `Z − X` está en la recta por `O` y `P − X`.
- `modulo`: los puntos afines son un **espacio vectorial a izquierda sobre `K`** (el anillo de
  `L = O ⊔ E`): suma por traslaciones, `a • P` = homotecia de centro `O` que lleva `E` a `a`.
  Los axiomas de módulo salen de los ya probados (`mul_asoc`, `mul_suma`, `suma_mul`, `uno_mul`).
- `linea_O`: los puntos de la recta `O ⊔ R` son los múltiplos `a • R`.
- `rectas`: para `X ≠ P`, `Z ∈ X ⊔ P` ⇔ `Z = X + a • (P − X)` para algún `a ∈ K`.
- `base`: `E` y cualquier `E'` fuera de `L` son una base (dimensión 2). La coordenada sobre `E`
  de un punto `P` es la proyección de `P` sobre `L` paralela a `O ⊔ E'`.
- `plano_K2`: hay una biyección lineal `Φ : puntos ≃ K²` con `Φ O = 0`, `Φ E = (1,0)`,
  `Φ E' = (0,1)`, que lleva las rectas del plano exactamente a las rectas afines `u + K·(w − u)`.
- `plano_K2_en_ventana`: lo mismo en una ventana generada de altura ≥ 4 con tres puntos por recta,
  si las rectas del plano tienen al menos 8 puntos (con orden esto es automático, nota 12).

## Con las notas 11 y 12
- Con AxO1 y AxO2, `K` es ordenado; con Arquímedes es un subcuerpo de `ℝ` y el plano es `K²`
  dentro de `ℝ²`; con Dedekind, `K ≅ ℝ` y el plano es `ℝ²` con sus rectas.

## Sin formalizar
- Que en el modelo concreto `Lin ℝ` (ℝⁿ) el anillo de coordenadas sea ℝ. Hace falta calcular
  suma y producto de la carta en ese modelo (con `T_rep`, `Hm_rep`, que permiten usar cualquier
  punto auxiliar) y compararlos con los de ℝ. El modelo vive en otro proyecto Lean (orden-linK).
- El paso del plano al espacio (ventanas de altura mayor: `Kⁿ`).
