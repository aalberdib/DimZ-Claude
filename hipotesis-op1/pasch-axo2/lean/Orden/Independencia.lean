import Orden.ModeloLin
import Orden.LinNivel

/-!
# Por qué AxO1 no sale del sistema, y que el orden de `Lin ℚ` no es vacío en ningún nivel

* `sep_cuatro`: una recta con a lo sumo cuatro puntos (y al menos tres) no admite separación.
* `F3_sin_separacion`: en `Lin 𝔽₃` (que cumple el sistema completo de la opción 1, por
  `sistema_lineal`), sobre el fondo `S n` de **cualquier** nivel `n`, la recta `S (n+2)` tiene
  exactamente los cuatro puntos de `𝔽₃ℙ¹`. Por eso **ninguna** relación cumple AxO1: AxO1 no se
  deduce del sistema.
* `lin_entre_no_vacio`: en `Lin ℚ`, sobre el fondo `S n` de todo nivel `n ∈ ℤ`, hay tres puntos
  afines con uno entre los otros dos.
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace Orden

open Resto Resto.Valuado Dimz Dimz.Sato Finsupp Conglomerado EstructuraConglomerado

/-- **Una recta con tres puntos distintos y a lo sumo cuatro no admite separación.** -/
theorem sep_cuatro {P : Type*} {L : Set P} {S : P → P → P → P → Prop} (h : Sep L S)
    {a b c d : P} (ha : a ∈ L) (hb : b ∈ L) (hc : c ∈ L) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (hL : ∀ x ∈ L, x = a ∨ x = b ∨ x = c ∨ x = d) : False := by
  obtain ⟨x, hx⟩ := h.ext ha hb hc hab hac hbc
  obtain ⟨y, hy⟩ := h.ext ha hc hb hac hab hbc.symm
  have hxd : x = d := by
    obtain ⟨-, -, -, hxL⟩ := h.mem hx
    obtain ⟨-, -, h3, -, h5, h6⟩ := h.dist hx
    rcases hL x hxL with e | e | e | e
    · exact absurd e.symm h3
    · exact absurd e.symm h5
    · exact absurd e.symm h6
    · exact e
  have hyd : y = d := by
    obtain ⟨-, -, -, hyL⟩ := h.mem hy
    obtain ⟨-, -, h3, -, h5, h6⟩ := h.dist hy
    rcases hL y hyL with e | e | e | e
    · exact absurd e.symm h3
    · exact absurd e.symm h6
    · exact absurd e.symm h5
    · exact e
  subst hxd hyd
  exact h.excl hx hy

section Recta

variable {K : Type*} [Field K]

/-- El vector `p e_n + q e_{n+1}`. -/
noncomputable def vec (n : ℤ) (p q : K) : ℤ →₀ K := p • e n + q • e (n + 1)

theorem vec_n (n : ℤ) (p q : K) : vec n p q n = p := by simp [vec, e]

theorem vec_n1 (n : ℤ) (p q : K) : vec n p q (n + 1) = q := by simp [vec, e]

theorem vec_mem (n : ℤ) (p q : K) : vec n p q ∈ (techoN (K := K) n).1 :=
  Wd_le_S n (n + 2) (by
    have := eTN_mem2 (K := K) n 1
    exact Submodule.add_mem _ (Submodule.smul_mem _ p (single_mem_supported K _ ⟨le_rfl, by omega⟩))
      (Submodule.smul_mem _ q (single_mem_supported K _ ⟨by omega, by omega⟩)))

/-- Un vector de `S (n+2)` con coordenadas `n` y `n+1` nulas está en `S n`. -/
theorem mem_S_of {n : ℤ} {x : ℤ →₀ K} (hx : x ∈ S K (n + 2)) (h0 : x n = 0) (h1 : x (n + 1) = 0) :
    x ∈ S K n := by
  rw [S, mem_supported'] at hx ⊢
  intro i hi
  simp only [Set.mem_Iio, not_lt] at hi
  by_cases h : i = n
  · rw [h]; exact h0
  by_cases h' : i = n + 1
  · rw [h']; exact h1
  exact hx i (by simp only [Set.mem_Iio, not_lt]; omega)

theorem vec_nm {n : ℤ} {p q : K} (h : ¬ (p = 0 ∧ q = 0)) : vec n p q ∉ (pisoN (K := K) n).1 := by
  intro hm
  apply h
  exact ⟨by rw [← vec_n n p q]; exact apply_eq_zero_of_mem_S hm le_rfl,
    by rw [← vec_n1 n p q]; exact apply_eq_zero_of_mem_S hm (by omega)⟩

/-- Punto `S n + ⟨p e_n + q e_{n+1}⟩` de la recta `S (n+2)`. -/
noncomputable def ptoV (n : ℤ) (p q : K) : Lin K :=
  spanL (pisoN n) (techoN n) (pisoN_le_techoN n) (vec n p q) (vec_mem n p q)

theorem ptoV_mem {n : ℤ} {p q : K} (h : ¬ (p = 0 ∧ q = 0)) :
    ptoV n p q ∈ Ptos (pisoN (K := K) n) (techoN n) :=
  ⟨spanL_pto _ _ (vec_nm h), spanL_le _ _ _ _ _⟩

theorem rec_techoN (n : ℤ) : Rec (pisoN (K := K) n) (techoN n) :=
  ⟨pisoN_le_techoN n, by rw [v_techoN, v_pisoN]⟩

/-- Si `X` es un punto de la recta `S (n+2)` sobre `S n` y `(p, q)` son las coordenadas `n, n+1`
de un vector suyo fuera de `S n`, `X = ptoV n p q`. -/
theorem pto_eq_ptoV {n : ℤ} {X : Lin K} (hX : X ∈ Ptos (pisoN n) (techoN n)) {x : ℤ →₀ K}
    (hx : x ∈ X.1) (hxo : x ∉ (pisoN (K := K) n).1) (s : K) (hs : s ≠ 0) :
    X = ptoV n (s * x n) (s * x (n + 1)) := by
  have hxT : x ∈ S K (n + 2) := lin_le.1 hX.2 hx
  have hd : x - vec n (x n) (x (n + 1)) ∈ S K n := by
    refine mem_S_of (Submodule.sub_mem _ hxT (vec_mem n _ _)) ?_ ?_
    · simp [vec_n]
    · simp [vec_n1]
  have hv : vec n (s * x n) (s * x (n + 1)) ∈ X.1 := by
    have : vec n (s * x n) (s * x (n + 1)) = s • (x - (x - vec n (x n) (x (n + 1)))) := by
      simp only [vec, sub_sub_cancel, smul_add, smul_smul]
    rw [this]
    exact X.1.smul_mem _ (X.1.sub_mem hx (lin_le.1 hX.1.1 hd))
  have hpq : ¬ (s * x n = 0 ∧ s * x (n + 1) = 0) := by
    rintro ⟨h0, h1⟩
    apply hxo
    exact mem_S_of hxT ((mul_eq_zero.1 h0).resolve_left hs) ((mul_eq_zero.1 h1).resolve_left hs)
  apply Subtype.ext
  exact pto_span hX.1 hv (vec_nm hpq)

end Recta

/-! ## `Lin 𝔽₃`: cada recta tiene cuatro puntos, y AxO1 es imposible -/

theorem F3_dir : ∀ p q : ZMod 3, ¬ (p = 0 ∧ q = 0) → ∃ s : ZMod 3, s ≠ 0 ∧
    ((s * p = 1 ∧ s * q = 0) ∨ (s * p = 0 ∧ s * q = 1) ∨ (s * p = 1 ∧ s * q = 1) ∨
      (s * p = 1 ∧ s * q = 2)) := by decide

theorem F3_cuatro_puntos (n : ℤ) : ∀ X ∈ Ptos (pisoN (K := ZMod 3) n) (techoN n),
    X = ptoV n 1 0 ∨ X = ptoV n 0 1 ∨ X = ptoV n 1 1 ∨ X = ptoV n 1 2 := by
  intro X hX
  obtain ⟨x, hx, hxo⟩ := rep_exists hX.1
  have hpq : ¬ (x n = 0 ∧ x (n + 1) = 0) := fun h => hxo (mem_S_of (lin_le.1 hX.2 hx) h.1 h.2)
  obtain ⟨s, hs, h⟩ := F3_dir _ _ hpq
  have e := pto_eq_ptoV hX hx hxo s hs
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] at e
  · exact Or.inl e
  · exact Or.inr (Or.inl e)
  · exact Or.inr (Or.inr (Or.inl e))
  · exact Or.inr (Or.inr (Or.inr e))

theorem ptoV_ne {n : ℤ} {p q p' q' : ZMod 3}
    (h : ∀ t : ZMod 3, ¬ (p' = t * p ∧ q' = t * q)) : ptoV n p q ≠ ptoV n p' q' := by
  intro e
  have hm : vec n p' q' ∈ (ptoV n p q).1 := by rw [e]; exact mem_spanL _ _ _ _ _
  obtain ⟨t, h1, h2⟩ := coordN n hm
  rw [vec_n, vec_n] at h1; rw [vec_n1, vec_n1] at h2
  exact h t ⟨h1, h2⟩

/-- **AxO1 no se deduce del sistema**: `Lin 𝔽₃` cumple el sistema completo de la opción 1 y, sobre
el fondo `S n` de cualquier nivel `n` (también negativo), ninguna relación cumple AxO1. -/
theorem AxO1_no_se_deduce (n : ℤ) :
    (Ax1 (Lin (ZMod 3)) ∧ Ax2O (Lin (ZMod 3)) ∧ Ax3O (Lin (ZMod 3)) ∧ ModularO (Lin (ZMod 3)) ∧
      AxDireccion (Lin (ZMod 3))) ∧
    v (pisoN (K := ZMod 3) n) = n ∧
    ∀ S : Lin (ZMod 3) → Lin (ZMod 3) → Lin (ZMod 3) → Lin (ZMod 3) → Prop, ¬ AxO1 S := by
  refine ⟨(sistema_lineal (K := ZMod 3)).1, v_pisoN n, fun S h => ?_⟩
  have hS := h _ _ (rec_techoN (K := ZMod 3) n)
  refine sep_cuatro hS (ptoV_mem (by decide)) (ptoV_mem (by decide)) (ptoV_mem (by decide))
    (ptoV_ne (by decide)) (ptoV_ne (by decide)) (ptoV_ne (by decide)) (F3_cuatro_puntos n)

/-! ## El orden de `Lin ℚ` no es vacío en ningún nivel -/

/-- El plano `S (n+3)`. -/
def planoN (n : ℤ) : Lin ℚ := ⟨S ℚ (n + 3), n, n + 3, ventN n (n + 3) (by omega) le_rfl⟩

/-- **En `Lin ℚ`, sobre el fondo `S n` de todo nivel `n ∈ ℤ`, hay tres puntos afines distintos con
uno entre los otros dos** (carta del plano `S (n+3)` con recta impropia `S (n+2)`). -/
theorem lin_entre_no_vacio (n : ℤ) :
    v (pisoN (K := ℚ) n) = n ∧ Pla (pisoN (K := ℚ) n) (planoN n) ∧ techoN n ≤ planoN n ∧
    ∃ A B C : Lin ℚ, Afin (pisoN n) (planoN n) (techoN n) A ∧
      Afin (pisoN n) (planoN n) (techoN n) B ∧ Afin (pisoN n) (planoN n) (techoN n) C ∧
      EntreAf linSep (pisoN n) (techoN n) A B C := by
  have hoP : pisoN (K := ℚ) n ≤ planoN n := lin_le.2 (S_mono (by omega))
  have hP : Pla (pisoN (K := ℚ) n) (planoN n) :=
    ⟨hoP, by rw [v_pisoN]; exact dimRel_S (n + 3)⟩
  have hhP : techoN (K := ℚ) n ≤ planoN n := lin_le.2 (S_mono (by omega))
  have he2 : e (K := ℚ) (n + 2) ∈ (planoN n).1 := single_mem_supported ℚ _ (by simp)
  have he0 : e (K := ℚ) n ∈ (planoN n).1 := single_mem_supported ℚ _ (by simp)
  have hw : e (K := ℚ) (n + 2) + e n ∈ (planoN n).1 := Submodule.add_mem _ he2 he0
  have nT : ∀ x : ℤ →₀ ℚ, x (n + 2) ≠ 0 → x ∉ S ℚ (n + 2) :=
    fun x hx hm => hx (apply_eq_zero_of_mem_S hm le_rfl)
  have nO : ∀ x : ℤ →₀ ℚ, x (n + 2) ≠ 0 → x ∉ (pisoN (K := ℚ) n).1 :=
    fun x hx hm => hx (apply_eq_zero_of_mem_S hm (by omega))
  have c1 : (e (K := ℚ) (n + 2)) (n + 2) ≠ 0 := by simp [e]
  have c2 : (e (K := ℚ) (n + 2) + e (K := ℚ) n : ℤ →₀ ℚ) (n + 2) ≠ 0 := by
    simp [e, Finsupp.single_apply]
  set A := spanL (pisoN n) (planoN n) hoP _ he2
  set C := spanL (pisoN n) (planoN n) hoP _ hw
  have hA : Afin (pisoN n) (planoN n) (techoN n) A :=
    ⟨spanL_pto hoP he2 (nO _ c1), spanL_le _ _ _ _ _,
      fun h => nT _ c1 (lin_le.1 h (mem_spanL _ _ _ _ _))⟩
  have hC : Afin (pisoN n) (planoN n) (techoN n) C :=
    ⟨spanL_pto hoP hw (nO _ c2), spanL_le _ _ _ _ _,
      fun h => nT _ c2 (lin_le.1 h (mem_spanL _ _ _ _ _))⟩
  have hAC : A ≠ C := by
    intro h
    have hm : e (K := ℚ) (n + 2) + e n ∈ A.1 := by rw [h]; exact mem_spanL _ _ _ _ _
    obtain ⟨t, h1, -⟩ := coordN n hm
    simp [e] at h1
  obtain ⟨B, hB, hE⟩ := hilbert_densidad lin_AxO1 hP (rec_techoN n) hhP hA hC hAC
  exact ⟨v_pisoN n, hP, hhP, A, B, C, hA, hB, hC, hE⟩

end Orden
