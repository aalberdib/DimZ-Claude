import Secciones.S11_14
import Dimz.ModeloLibreP

/-!
# Contraejemplos en `LibreP` (modelo de la opción 1 con paralelas y niveles negativos)

`LibreP`: exponentes `ℕ →₀ ℤ` (subconjunto de `ℚ₊`), con las coordenadas `0` y `1` en `{0,1}`
y no ambas `0`; el nivel es la suma de exponentes (cualquier entero). Cumple Ax1, Ax2O, Ax3O,
Ax4 y Ax5 (`consistencia_sistema_opcion1_con_paralelas`) y tiene parejas sin `m`.

* 77.d sin la hipótesis `BuA`: `up_*(2,3)_1 ∋ 2`, no es vacío.
* 78.c del texto: con `B = 2/5 t 2`, `cp_*(2, 2/5)_1 ∋ 3`, no es vacío.
* 113 vale en `LibreP`: `t_*(A)` contiene las clases `A/p` para infinitos primos `p`.
-/

namespace Dimz

open Conglomerado EstructuraConglomerado LibreP

namespace Contraejemplos

/-- `2/5` en `ℚ₊`: `2` con un exponente `-1` en la coordenada libre `2`. -/
noncomputable def B25 : LibreP := mov P2 2 le_rfl (-1)

theorem B25_t_P2 : t B25 P2 := by
  refine (t_iff _ _).2 ⟨2, ?_⟩
  simp only [B25, mov]
  rw [add_neg_add]

theorem delta_P2 : δ P2 = 1 := by simp [delta_eq, P2, degP_single]

theorem delta_P3 : δ P3 = 1 := by simp [delta_eq, P3, degP_single]

theorem no_m_B25_P3 : ¬ mExiste B25 P3 := by
  rw [mExiste_iff]
  simp only [okP, infAp, B25, mov, P2, P3, FunLike.coe_add, Pi.add_apply, Finsupp.single_apply]
  norm_num

theorem no_m_P3_P2 : ¬ mExiste P3 P2 := by
  rw [mExiste_iff]
  simp only [okP, infAp, P2, P3, Finsupp.single_apply]
  norm_num

/-- **77.d sin hipótesis: falla.** `u_*(2)_1 ∩ p(3)_1` contiene a `2`. -/
theorem prop77d_texto_falla : (uInf P2 (δ P2) ∩ pSet P3 (δ P2)).Nonempty :=
  ⟨P2, ⟨rfl, prop15a P2⟩, ⟨rfl, no_m_P3_P2⟩⟩

/-- **78.c del texto: falla.** Con `2/5 t 2`, `cp_*(2, 2/5)_1 ≠ ∅` (contiene a `3`). -/
theorem prop78c_texto_falla : t B25 P2 ∧ (cpInf P2 B25 (δ P2)).Nonempty := by
  refine ⟨B25_t_P2, ?_⟩
  rw [prop78c (prop13a B25_t_P2)]
  exact ⟨P3, by rw [delta_P3, delta_P2], no_m_B25_P3⟩

/-- **78.f del texto: falla** (mismo ejemplo con `u^*`). -/
theorem prop78f_texto_falla : (cpSup P2 B25 (δ P2)).Nonempty := by
  rw [prop78f (prop13a B25_t_P2)]
  exact ⟨P3, by rw [delta_P3, delta_P2], no_m_B25_P3⟩

/-- **Proposición 113 en `LibreP`**: todo `A` tiene infinitas clases en `t_*(A)`
(`A/p` para cada coordenada libre `p ≥ 2`). -/
theorem prop113_libreP (A : LibreP) :
    ∃ f : ℕ → LibreP, (∀ n, f n ∈ tInf A) ∧ ∀ i j, f i ≅ₜ f j → i = j := by
  refine ⟨fun n => mov A (n + 2) (by omega) (-1), fun n => ⟨?_, ?_⟩, fun i j h => ?_⟩
  · simp only [delta_eq, degP_mov]; ring
  · refine (t_iff _ _).2 ⟨n + 2, ?_⟩
    simp only [mov]
    rw [add_neg_add]
  · have h' := congrArg (fun w : LibreP => w.v (i + 2)) ((cong_iff _ _).1 h)
    simp only [mov, FunLike.coe_add, Pi.add_apply, Finsupp.single_apply] at h'
    by_contra hij
    simp at h'
    exact hij h'

end Contraejemplos

end Dimz
