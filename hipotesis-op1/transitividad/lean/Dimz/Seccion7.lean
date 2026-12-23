import Dimz.Obs65

/-!
# Dimensiones en ℤ, Sección 7: axiomas de incidencia de Hilbert

Formalización de la Sección 7 (líneas 1527 a 1716 del .tex). Puntos, rectas y planos son los
objetos de `[0]`, `[1]` y `[2]`.

## Hallazgos que no dependen de ninguna decisión

* `sin_nivel_cuatro_imposible`: el supuesto «no se consideran objetos en [4]» (l. 1542)
  contradice D1 / la Prop. 4: todo nivel tiene objetos.
* `puntos_con_supremo_alto`: con Ax2 y Ax3, para cada punto `B` y cada `k ≥ 1` hay otro punto
  `D ≇ B` con `δ(B ↑ D) = k`. En particular la interpretación «si existe m(A,B) para puntos
  distintos, m(A,B) = −1» (l. 1564) es **incompatible con Ax3**, y Hilbert I1 («dos puntos
  distintos determinan una recta») no puede valer para todos los puntos.
-/

set_option linter.style.show false

namespace Dimz

namespace EstructuraConglomerado

open Conglomerado

variable {𝒞 : Type*} [EstructuraConglomerado 𝒞]

/-- **P7.1.** Ningún nivel está vacío; en particular `[4]` tiene objetos. -/
theorem sin_nivel_cuatro_imposible : ∃ X : 𝒞, δ X = 4 :=
  prop4_delta_sobreyectiva 4

/-- **P7.2.** Con Ax2 y Ax3, dado un punto `B` y `k ≥ 1`, hay un punto `D ≇ B` con
`m(B,D) = −k` y `δ(B ↑ D) = k`. -/
theorem puntos_con_supremo_alto [Ax2 𝒞] [Ax3 𝒞] (B : 𝒞) (hB : δ B = 0) {k : ℤ} (hk : 1 ≤ k) :
    ∃ D : 𝒞, δ D = 0 ∧ ¬ B ≅ₜ D ∧ mVal B D = -k ∧ δ (B ↟ D) = k := by
  obtain ⟨C, hC, hCB⟩ := prop16b B (z := -k) (by omega)
  obtain ⟨D, hD, hm, hcong⟩ := Ax3.ax3b C B (by omega) hCB 0 (by omega)
  have hmv : mVal B D = -k := by rw [← (abajo_spec hm).1, ← hcong.1, hC]
  refine ⟨D, hD, fun h => ?_, hmv, ?_⟩
  · have := (obs4_6 h).2.1; omega
  · rw [(arriba_spec B D).1, prop20b hm, hmv, hB, hD]; ring

/-- **P7.2, forma negativa.** Con Ax2 y Ax3 no es cierto que dos puntos distintos estén
siempre bajo una recta: hay puntos `B ≇ D` con `B ↑ D` en el nivel 2 (un plano). -/
theorem no_hilbert_I1 [Ax2 𝒞] [Ax3 𝒞] :
    ¬ ∀ A B : 𝒞, δ A = 0 → δ B = 0 → ¬ A ≅ₜ B → δ (A ↟ B) = 1 := by
  intro h
  obtain ⟨B, hB⟩ := prop4_delta_sobreyectiva (𝒞 := 𝒞) 0
  obtain ⟨D, hD, hn, -, h2⟩ := puntos_con_supremo_alto B hB (k := 2) (by norm_num)
  have := h B D hB hD hn
  omega

end EstructuraConglomerado

end Dimz
