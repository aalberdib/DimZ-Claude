import OrdenFondos.LinK

/-!
# `ℚ(√2)`: dos órdenes, y una separación compatible que no es coherente

* `Q2 = ℚ(√2)`, `ordMas` (`√2 > 0`) y `ordMenos` (`√2 < 0`).
* `sepNiveles τ`: en cada nivel `n ∈ ℤ` se usa el orden `τ n`.
* `q2_compatible`, `q2_coherente_iff`: es compatible para toda `τ : ℤ → OrdenDe Q2`, y coherente
  solo si `τ` es constante.
* `q2_salto`: para todo `n ∈ ℤ`, con `√2 > 0` hasta el nivel `n` y `√2 < 0` desde `n + 1`, hay
  cuatro puntos sobre `S n` no separados cuyas proyecciones sobre un fondo `Z` de nivel `n + 1`
  están separadas.
* `coherencia_no_se_deduce`: la coherencia no se deduce del sistema, (O1) y (O2).
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace OrdenFondos

open Orden OrdenFinal Resto Resto.Valuado Dimz Dimz.Sato Finsupp Polynomial

/-- Orden de `K` heredado de `ℝ` por un homomorfismo de cuerpos. -/
noncomputable def ordenPor {K : Type*} [Field K] (φ : K →+* ℝ) : OrdenDe K where
  ord := LinearOrder.lift' φ φ.injective
  comp := by
    let _ : LinearOrder K := LinearOrder.lift' φ φ.injective
    exact Function.Injective.isStrictOrderedRing φ (map_zero φ) (map_one φ) (map_add φ) (map_mul φ)
      Iff.rfl Iff.rfl

theorem ordenPor_neg {K : Type*} [Field K] (φ : K →+* ℝ) (t : K) :
    (ordenPor φ).Neg t ↔ φ t < 0 := by
  show φ t < φ 0 ↔ _
  rw [map_zero]

theorem irr2 : Irreducible (X ^ 2 - C 2 : ℚ[X]) := by
  refine irreducible_X_pow_sub_C_of_prime Nat.prime_two fun b hb => ?_
  have h : Irrational (√2) := irrational_sqrt_two
  apply h
  refine ⟨|b|, ?_⟩
  have h2 : ((b : ℝ)) ^ 2 = 2 := by exact_mod_cast hb
  rw [Rat.cast_abs, ← h2, Real.sqrt_sq_eq_abs]

instance : Fact (Irreducible (X ^ 2 - C 2 : ℚ[X])) := ⟨irr2⟩

/-- El cuerpo `ℚ(√2)`. -/
abbrev Q2 : Type := AdjoinRoot (X ^ 2 - C 2 : ℚ[X])

/-- `√2` en `ℚ(√2)`. -/
noncomputable def r2 : Q2 := AdjoinRoot.root _

theorem r2_sq : r2 ^ 2 = 2 := by
  have h := AdjoinRoot.eval₂_root (X ^ 2 - C 2 : ℚ[X])
  rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C] at h
  have := sub_eq_zero.1 h
  exact this.trans (map_ofNat _ 2)

/-- `√2 ↦ s`, con `s² = 2`. -/
noncomputable def encaje (s : ℝ) (hs : s ^ 2 = 2) : Q2 →+* ℝ :=
  AdjoinRoot.lift (algebraMap ℚ ℝ) s (by
    rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, hs, map_ofNat, sub_self])

theorem encaje_r2 (s : ℝ) (hs : s ^ 2 = 2) : encaje s hs r2 = s := AdjoinRoot.lift_root _

/-- El orden con `√2 > 0`. -/
noncomputable def ordMas : OrdenDe Q2 := ordenPor (encaje (√2) (by norm_num))

/-- El orden con `√2 < 0`. -/
noncomputable def ordMenos : OrdenDe Q2 := ordenPor (encaje (-√2) (by norm_num))

theorem ordMas_r2 : ¬ ordMas.Neg r2 := by
  unfold ordMas; rw [ordenPor_neg, encaje_r2]; exact not_lt.2 (Real.sqrt_nonneg _)

theorem ordMenos_r2 : ordMenos.Neg r2 := by
  unfold ordMenos; rw [ordenPor_neg, encaje_r2]
  exact neg_lt_zero.2 (Real.sqrt_pos.2 (by norm_num))

theorem ordMas_ne_ordMenos : ordMas ≠ ordMenos := fun h => ordMas_r2 (h ▸ ordMenos_r2)

/-- En cada nivel `n`, el orden `τ n`. -/
def sepNiveles {K : Type*} [Field K] (τ : ℤ → OrdenDe K) : Lin K → Lin K → Lin K → Lin K → Prop :=
  sepMixta fun o => τ (v o)

/-- **Un orden por nivel, elegido sin restricción, da una separación compatible.** -/
theorem sepNiveles_compatible {K : Type*} [Field K] (τ : ℤ → OrdenDe K) :
    AxO1 (sepNiveles τ) ∧ AxO2 (sepNiveles τ) := sepMixta_compatible _

/-- **... y es coherente si y solo si el orden es el mismo en todos los niveles.** -/
theorem sepNiveles_coherente_iff {K : Type*} [Field K] (τ : ℤ → OrdenDe K) :
    Coherente (sepNiveles τ) ↔ ∀ n m : ℤ, τ n = τ m := by
  unfold sepNiveles
  rw [sepMixta_coherente_iff]
  constructor
  · intro h n m
    have := h (pisoN n) (pisoN m)
    simpa only [v_pisoN] using this
  · intro h o o'; exact h _ _

/-- `√2 > 0` hasta el nivel `n` y `√2 < 0` desde el nivel `n + 1`. -/
noncomputable def salto (n k : ℤ) : OrdenDe Q2 := by
  classical exact if k ≤ n then ordMas else ordMenos

/-- **El salto se ve en cuatro puntos**, en todo nivel `n ∈ ℤ`: sobre el fondo `S n` no están
separados, y al proyectarlos sobre un fondo `Z` de nivel `n + 1` sí lo están. -/
theorem q2_salto (n : ℤ) :
    (AxO1 (sepNiveles (salto n)) ∧ AxO2 (sepNiveles (salto n))) ∧
    ¬ Coherente (sepNiveles (salto n)) ∧
    ∃ Z P ℓ A B C D : Lin Q2, Pto (pisoN n) Z ∧ v (pisoN (K := Q2) n) = n ∧ v Z = n + 1 ∧
      Pla (pisoN n) P ∧ Rec (pisoN n) ℓ ∧ ℓ ≤ P ∧ Z ≤ P ∧ ¬ Z ≤ ℓ ∧
      A ∈ Ptos (pisoN n) ℓ ∧ B ∈ Ptos (pisoN n) ℓ ∧ C ∈ Ptos (pisoN n) ℓ ∧ D ∈ Ptos (pisoN n) ℓ ∧
      ¬ SepEn (sepNiveles (salto n)) (pisoN n) ℓ A B C D ∧
      SepEn (sepNiveles (salto n)) Z P (Z ⊔ A) (Z ⊔ B) (Z ⊔ C) (Z ⊔ D) := by
  classical
  refine ⟨sepNiveles_compatible _, ?_, ?_⟩
  · rw [sepNiveles_coherente_iff]
    intro h
    have := h n (n + 1)
    rw [salto, salto, ite_eq_left le_rfl, ite_eq_right (by omega)] at this
    exact ordMas_ne_ordMenos this
  · obtain ⟨W, e, _f, hoW, he, -, hi⟩ := dos_vectores (pisoN (K := Q2) n)
    have heo : e ∉ (pisoN (K := Q2) n).1 := fun h => one_ne_zero (hi 1 0 (by simpa using h)).1
    obtain ⟨Z, hZ, -, -⟩ := OK.pto_of_vec hoW he heo
    have hvZ : v Z = n + 1 := by rw [hZ.2, v_pisoN]
    obtain ⟨P, ℓ, A, B, C, D, hP, hℓ, hℓP, hZP, hZℓ, hA, hB, hC, hD, hw⟩ := testigo hZ r2
    obtain ⟨h1, h2⟩ := hw fun o => salto n (v o)
    refine ⟨Z, P, ℓ, A, B, C, D, hZ, v_pisoN n, hvZ, hP, hℓ, hℓP, hZP, hZℓ, hA, hB, hC, hD, ?_, ?_⟩
    · intro hs
      have := h1.1 hs
      rw [v_pisoN, salto, ite_eq_left le_rfl] at this
      exact ordMas_r2 this
    · refine h2.2 ?_
      rw [hvZ, salto, ite_eq_right (by omega)]
      exact ordMenos_r2

/-- **La coherencia entre niveles no se deduce de lo que ya hay**: `Lin ℚ(√2)` es un modelo del
sistema con una separación que cumple (O1) y (O2) y no es coherente. También tiene una coherente. -/
theorem coherencia_no_se_deduce :
    (∃ S : Lin Q2 → Lin Q2 → Lin Q2 → Lin Q2 → Prop, AxO1 S ∧ AxO2 S ∧ ¬ Coherente S) ∧
    (∃ S : Lin Q2 → Lin Q2 → Lin Q2 → Lin Q2 → Prop, AxO1 S ∧ AxO2 S ∧ Coherente S) :=
  ⟨⟨_, (q2_salto 0).1.1, (q2_salto 0).1.2, (q2_salto 0).2.1⟩,
    ⟨_, sepOrd_AxO1 ordMas, sepOrd_AxO2 ordMas, sepOrd_coherente ordMas⟩⟩

end OrdenFondos
