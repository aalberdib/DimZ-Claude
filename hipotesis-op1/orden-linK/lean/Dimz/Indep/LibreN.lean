import Mathlib

/-!
# Vectores de exponentes `ℕ →₀ ℤ` y su grado

Lemas de grado, con los mismos enunciados que en `ModeloLibreP.lean` y otro nombre, para no
depender de ese archivo.
-/

set_option linter.style.show false
set_option linter.style.numericProjections false

namespace Dimz

namespace LibreN

/-- Grado: la suma de las coordenadas. -/
noncomputable def deg : (ℕ →₀ ℤ) →+ ℤ := Finsupp.liftAddHom fun _ => AddMonoidHom.id ℤ

theorem deg_apply (v : ℕ →₀ ℤ) : deg v = v.sum fun _ a => a := by
  show Finsupp.liftAddHom _ v = _
  rw [Finsupp.liftAddHom_apply]
  rfl

theorem deg_single (i : ℕ) (a : ℤ) : deg (Finsupp.single i a) = a := by
  simp [deg]

theorem deg_mono {v w : ℕ →₀ ℤ} (h : v ≤ w) : deg v ≤ deg w := by
  have h0 : 0 ≤ deg (w - v) := by
    rw [deg_apply]
    exact Finsupp.sum_nonneg fun i _ => by
      simp only [Finsupp.sub_apply, sub_nonneg]
      exact Finsupp.le_def.1 h i
  rw [map_sub] at h0
  omega

theorem le_add_single {v w : ℕ →₀ ℤ} {i : ℕ} (h : v ≤ w) (hi : v i < w i) :
    v + Finsupp.single i 1 ≤ w := by
  rw [Finsupp.le_def]
  intro j
  simp only [Finsupp.add_apply, Finsupp.single_apply]
  split_ifs with hij
  · subst hij; omega
  · have := Finsupp.le_def.1 h j; omega

theorem exists_lt_of_le_of_ne {v w : ℕ →₀ ℤ} (h : v ≤ w) (hne : v ≠ w) : ∃ i, v i < w i := by
  by_contra hc
  push Not at hc
  exact hne (Finsupp.ext fun i => le_antisymm (Finsupp.le_def.1 h i) (hc i))

theorem eq_of_le_of_deg {v w : ℕ →₀ ℤ} (h : v ≤ w) (hd : deg v = deg w) : v = w := by
  by_contra hne
  obtain ⟨i, hi⟩ := exists_lt_of_le_of_ne h hne
  have := deg_mono (le_add_single h hi)
  rw [map_add, deg_single] at this
  omega

theorem deg_lt {v w : ℕ →₀ ℤ} (h : v < w) : deg v < deg w :=
  lt_of_le_of_ne (deg_mono h.le) fun e => h.ne (eq_of_le_of_deg h.le e)

theorem deg_sup_add_inf (v w : ℕ →₀ ℤ) : deg (v ⊔ w) + deg (v ⊓ w) = deg v + deg w := by
  rw [← map_add, ← map_add]
  congr 1
  ext i
  simp [Finsupp.inf_apply, Finsupp.sup_apply]

theorem infAp (v w : ℕ →₀ ℤ) (i : ℕ) : (v ⊓ w) i = min (v i) (w i) := Finsupp.inf_apply _ _ _

theorem supAp (v w : ℕ →₀ ℤ) (i : ℕ) : (v ⊔ w) i = max (v i) (w i) := Finsupp.sup_apply _ _ _

/-- Vector básico. -/
noncomputable abbrev e (i : ℕ) : ℕ →₀ ℤ := Finsupp.single i 1

theorem single_ap (i j : ℕ) (a : ℤ) : (Finsupp.single i a) j = if j = i then a else 0 :=
  Finsupp.single_apply

/-- Coordenada libre (distinta de `0` y `1`) donde `v` y `w` valen `0`. -/
theorem fresco (v w : ℕ →₀ ℤ) : ∃ p : ℕ, 2 ≤ p ∧ v p = 0 ∧ w p = 0 := by
  obtain ⟨p, hp⟩ := Infinite.exists_notMem_finset (v.support ∪ w.support ∪ {0, 1})
  simp only [Finset.mem_union, Finsupp.mem_support_iff, Finset.mem_insert,
    Finset.mem_singleton, not_or, not_not] at hp
  exact ⟨p, by omega, hp.1.1, hp.1.2⟩

theorem le_iff (v w : ℕ →₀ ℤ) : v ≤ w ↔ ∀ i, v i ≤ w i := Finsupp.le_def

/-- Los cuatro vecinos que no dependen del orden extra: subir y bajar en `0`, y moverse en `0, 1`. -/
theorem le_add_e (v : ℕ →₀ ℤ) (i : ℕ) : v ≤ v + e i := by
  rw [le_iff]; intro j; simp only [Finsupp.add_apply, e, single_ap]; split_ifs <;> omega

theorem sub_e_le (v : ℕ →₀ ℤ) (i : ℕ) : v - e i ≤ v := by
  rw [le_iff]; intro j; simp only [Finsupp.sub_apply, e, single_ap]; split_ifs <;> omega

theorem deg_add_e (v : ℕ →₀ ℤ) (i : ℕ) : deg (v + e i) = deg v + 1 := by
  rw [map_add, deg_single]

theorem deg_sub_e (v : ℕ →₀ ℤ) (i : ℕ) : deg (v - e i) = deg v - 1 := by
  rw [map_sub, deg_single]

/-- `sep` en ℤ^(ℕ): si `v - e 0 ≤ w` y `v - e 1 ≤ w`, entonces `v ≤ w`. -/
theorem sep01 {v w : ℕ →₀ ℤ} (h0 : v - e 0 ≤ w) (h1 : v - e 1 ≤ w) : v ≤ w := by
  rw [le_iff] at h0 h1 ⊢
  intro j
  have a := h0 j; have b := h1 j
  simp only [Finsupp.sub_apply, e, single_ap] at a b
  by_cases hj : j = 0
  · subst hj; simpa using b
  · simp only [hj, ite_false] at a; omega

/-- Vecino de rango `+1` que no está arriba: `v - e 0 + 2 e 1`. -/
theorem noarriba_v (v : ℕ →₀ ℤ) :
    deg (v - e 0 + Finsupp.single 1 2) = deg v + 1 ∧ ¬ v ≤ v - e 0 + Finsupp.single 1 2 := by
  refine ⟨by rw [map_add, map_sub, deg_single, deg_single]; ring, fun h => ?_⟩
  have := (le_iff _ _).1 h 0
  simp [e, single_ap] at this

/-- Vecino de rango `-1` que no está abajo: `v + e 0 - 2 e 1`. -/
theorem noabajo_v (v : ℕ →₀ ℤ) :
    deg (v + e 0 - Finsupp.single 1 2) = deg v - 1 ∧ ¬ v + e 0 - Finsupp.single 1 2 ≤ v := by
  refine ⟨by rw [map_sub, map_add, deg_single, deg_single]; ring, fun h => ?_⟩
  have := (le_iff _ _).1 h 0
  simp [e, single_ap] at this

end LibreN

end Dimz
