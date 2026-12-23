# 14 · El anillo de coordenadas de Lin K es K (ℝⁿ da ℝ) (23 dic 2026)

Fuente Lean: `lean/HilbertIIIV/AnilloLin.lean` (531 líneas, sin `sorry`).
`#print axioms` en `lean/logs/axiomas-anillo-lin.log`: solo `propext, Classical.choice, Quot.sound`.
**Compila sobre el árbol Lean de `planos-pequenos/lean`** (sus `Traslaciones`, `Homotecias`,
`Anillo` con tres puntos por recta, y `PequenosLin`, que da la instancia `Valuado` de `Lin K`):
se agrega `HilbertIIIV/AnilloLin` al final de `compila.sh`. No modifica ningún archivo existente.

## Resultado
- `anillo_lin_K`: para **cualquier cuerpo `K`**, en `Lin K`, todo fondo `o` de cualquier nivel
  (positivo o negativo), todo plano `π` sobre `o`, toda recta impropia `h ≤ π` y todo par `O ≠ E`
  de puntos afines: el plano tiene carta y el anillo de división de la recta `O ⊔ E` es
  **isomorfo a `K`** como anillo.
- `anillo_lin_real`: el caso `K = ℝ` (el modelo ℝⁿ): el anillo de coordenadas es ℝ.
- Con `plano_K2` (nota 13): cada plano de `Lin K` es `K²` con sus rectas afines, en todo nivel.

## Prueba (cálculo con vectores, `LinK`)
- `vec_existe`: vectores `x` (para `O`), `z` (para la dirección de `L`, con `x + z` en `E`) y `u`
  (otra dirección de `h`). `indep`: `x, z, u` son independientes sobre el fondo.
- Los puntos de `L` son `x + k z` (`psi k`); `psi` es biyectiva (`psi_biy`), `psi 0 = O`, `psi 1 = E`.
- `suma_vec`: la suma de la carta, calculada con el punto auxiliar `W = x + u` (`T_rep` permite
  elegirlo), pasa por `W' = x + k z + u` y da `x + (k + k') z`.
- `mul_vec`: el producto, con el mismo `W` (`Hm_rep`), pasa por `x + k u` y da `x + k k' z`.
- Cada paso identifica un punto por un vector que está en las dos rectas cuyo corte es un punto
  (`corte_vec`).

## Lectura
- Cierra lo que prometía «plano igual a K²»: en ℝⁿ el anillo de coordenadas es ℝ, y el plano es ℝ².
- Consistente con la nota 12: en ℝⁿ el anillo es arquimediano y completo, como debe ser.
