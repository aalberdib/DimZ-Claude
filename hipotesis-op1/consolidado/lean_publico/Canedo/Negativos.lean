import Canedo.Ortante

/-!
# Contraejemplos del documento en niveles negativos

Los contraejemplos de `Revision.lean` que usaban objetos de nivel `≥ 0` (`abajo_sup_falla`,
`cor_falla`) valen igual en **todo nivel negativo**: se suman `k` generadores de `X₋`.
-/

namespace Dimz

namespace CMC

open Conglomerado EstructuraConglomerado

variable {P N : Type*} [Nonempty P] [Nontrivial N]

/-- Objeto base de nivel `-k`: `k` veces un generador de `X₋`. -/
noncomputable def base (n : N) (k : ℕ) : Obj P N := ⟨Finsupp.single (Sum.inr n) k⟩

theorem vec_base (n : N) (k : ℕ) : vec (base (P := P) n k) = -Finsupp.single (Sum.inr n) (k : ℤ) := by
  simp [base]

theorem delta_base (n : N) (k : ℕ) : δ (base (P := P) n k) = -k := by
  rw [delta_eq_deg, vec_base, map_neg, Libre.deg_single]

/-- `base + x₊`, de nivel `1 - k`. -/
noncomputable def baseMas (p : P) (n : N) (k : ℕ) : Obj P N :=
  ⟨Finsupp.single (Sum.inl p) 1 + Finsupp.single (Sum.inr n) k⟩

theorem vec_baseMas (p : P) (n : N) (k : ℕ) :
    vec (baseMas p n k) = Finsupp.single (Sum.inl p) 1 - Finsupp.single (Sum.inr n) (k : ℤ) := by
  simp [baseMas, sub_eq_add_neg]

theorem delta_baseMas (p : P) (n : N) (k : ℕ) : δ (baseMas p n k) = 1 - k := by
  rw [delta_eq_deg, vec_baseMas, map_sub, Libre.deg_single, Libre.deg_single]

theorem t_base_baseMas (p : P) (n : N) (k : ℕ) : t (base n k) (baseMas p n k) := by
  rw [t_iff_vec]; refine ⟨Sum.inl p, ?_⟩; rw [vec_base, vec_baseMas]; abel

/-- **`↓(x ∨ x') ≠ ↓x ∩ ↓x'` en todo nivel negativo**: `x = base + x₊` (nivel `1 − k`),
`x' = base` (nivel `−k`). -/
theorem abajo_sup_falla_neg (k : ℕ) :
    ∃ A B X : Obj P N, δ A = 1 - k ∧ δ B = -k ∧ X ≤ᵤ canSup A B ∧ ¬ (X ≤ᵤ A ∧ X ≤ᵤ B) := by
  obtain ⟨p⟩ := ‹Nonempty P›
  obtain ⟨n⟩ := (inferInstance : Nonempty N)
  refine ⟨baseMas p n k, base n k, canSup (baseMas p n k) (base n k), delta_baseMas p n k,
    delta_base n k, (u_iff _ _).2 le_rfl, ?_⟩
  rintro ⟨-, h⟩
  rw [u_iff, vec_canSup, vec_baseMas, vec_base] at h
  have := Finsupp.le_def.1 h (Sum.inl p)
  simp [Finsupp.single_apply] at this

/-- **`z ≺ x`, `y ≺ x ⇒ x = y ∨ z` falla en todo nivel negativo** (`y = z = base`). -/
theorem cor_falla_neg (k : ℕ) :
    ∃ x y z : Obj P N, δ x = 1 - k ∧ δ y = -k ∧ t z x ∧ t y x ∧ x ≠ canSup y z := by
  obtain ⟨p⟩ := ‹Nonempty P›
  obtain ⟨n⟩ := (inferInstance : Nonempty N)
  refine ⟨baseMas p n k, base n k, base n k, delta_baseMas p n k, delta_base n k,
    t_base_baseMas p n k, t_base_baseMas p n k, ?_⟩
  intro h
  have := congrArg (fun X => vec X (Sum.inl p)) h
  simp [vec_canSup, vec_baseMas, vec_base, Finsupp.single_apply] at this

end CMC

end Dimz
