import Transitividad.Modelo

/-!
# Ax5 no implica la transitividad del paralelismo

En el modelo `DosH K` (subespacios conmensurables fuera de `H₀` y de `H₁`), que cumple el sistema
completo de la opción 1, construimos en **todo nivel `k ∈ ℤ`** (también negativo):

* un «plano» `Pl` de nivel `k + 1`,
* tres «rectas» `ℓ₁, ℓ₂, ℓ₃ ≤ Pl` de nivel `k`,
* un «punto» `R ≤ ℓ₁, ℓ₃` de nivel `k − 1`,

con `ℓ₁ ∥ ℓ₂`, `ℓ₂ ∥ ℓ₃` y `ℓ₁ ∦ ℓ₃` (`ℓ₁ ≠ ℓ₃` y tienen a `R` debajo). Por `R` pasan dos
paralelas distintas a `ℓ₂`: falla también la unicidad de Playfair.

Construcción: `Z` de dimensión relativa `k − 2` que se anula en las coordenadas `0, 1, 2`
(`base`), y
* `ℓ₁ = Z + ⟨e₁, e₀ + e₂⟩` (sus vectores cumplen `g₀ = g₂`),
* `ℓ₂ = Z + ⟨e₀, e₁⟩`        (sus vectores cumplen `g₂ = 0`),
* `ℓ₃ = Z + ⟨e₀, e₁ + e₂⟩` (sus vectores cumplen `g₁ = g₂`),
* `R = Z + ⟨e₀ + e₁ + e₂⟩`, `Pl = ℓ₂ + ⟨e₂⟩`.
-/

set_option linter.style.show false
set_option linter.deprecated false
set_option linter.style.numericProjections false
set_option linter.style.longLine false

namespace Dimz

namespace Sato

open Finsupp Module Conglomerado EstructuraConglomerado

variable {K : Type*} [Field K]

/-! ## Bases de todos los niveles -/

/-- `Z` se anula en las coordenadas `0`, `1` y `2`. -/
def Nula (Z : Submodule K (ℤ →₀ K)) : Prop := ∀ g ∈ Z, g 0 = 0 ∧ g 1 = 0 ∧ g 2 = 0

theorem nula_S {n : ℤ} (hn : n ≤ 0) : Nula (S K n) := fun _ hg =>
  ⟨apply_eq_zero_of_mem_S hg hn, apply_eq_zero_of_mem_S hg (by omega),
    apply_eq_zero_of_mem_S hg (by omega)⟩

theorem base_nat : ∀ n : ℕ, ∃ Z : Submodule K (ℤ →₀ K),
    Ventana Z 0 (3 + n) ∧ Nula Z ∧ dimRel Z = n
  | 0 => ⟨S K 0, ⟨by norm_num, le_rfl, S_mono (by norm_num)⟩, nula_S le_rfl, by simp [dimRel_S]⟩
  | n + 1 => by
    obtain ⟨Z, hv, hN, hd⟩ := base_nat n
    have hx : (e (3 + n : ℤ) : ℤ →₀ K) ∈ Wd K 0 (3 + ((n + 1 : ℕ) : ℤ)) :=
      single_mem_supported K _ ⟨by omega, by push_cast; omega⟩
    have hxZ : (e (3 + n : ℤ) : ℤ →₀ K) ∉ Z := fun h => single_not_mem_S _ (hv.2.2 h)
    obtain ⟨hv', hd'⟩ := paso (hv.ext le_rfl (by push_cast; omega)) hx hxZ
    refine ⟨Z ⊔ K ∙ e (3 + n : ℤ), hv', ?_, by rw [hd', hd]; push_cast; ring⟩
    intro g hg
    obtain ⟨z, hz, y, hy, rfl⟩ := Submodule.mem_sup.1 hg
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
    obtain ⟨h0, h1, h2⟩ := hN z hz
    have n0 : (e (3 + n : ℤ) : ℤ →₀ K) 0 = 0 := e_ne (by omega)
    have n1 : (e (3 + n : ℤ) : ℤ →₀ K) 1 = 0 := e_ne (by omega)
    have n2 : (e (3 + n : ℤ) : ℤ →₀ K) 2 = 0 := e_ne (by omega)
    refine ⟨?_, ?_, ?_⟩ <;>
      rw [Finsupp.add_apply, Finsupp.smul_apply] <;> simp only [h0, h1, h2, n0, n1, n2, smul_zero,
        add_zero]

/-- **Bases en todo nivel**: para cada `k ∈ ℤ` hay `Z` de dimensión relativa `k`, nulo en las
coordenadas `0, 1, 2`, con una ventana `(a, b)`, `a ≤ 0`, `3 ≤ b`. -/
theorem base (k : ℤ) : ∃ Z : Submodule K (ℤ →₀ K), ∃ a b : ℤ,
    a ≤ 0 ∧ 3 ≤ b ∧ Ventana Z a b ∧ Nula Z ∧ dimRel Z = k := by
  rcases le_or_gt k 0 with hk | hk
  · exact ⟨S K k, k, 3, hk, le_rfl, ⟨by omega, le_rfl, S_mono (by omega)⟩, nula_S hk,
      dimRel_S k⟩
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk.le
    obtain ⟨Z, hv, hN, hd⟩ := base_nat (K := K) n
    exact ⟨Z, 0, 3 + n, le_rfl, by omega, hv, hN, hd⟩

/-! ## Herramientas -/

theorem mem_sup_span {X : Submodule K (ℤ →₀ K)} {w g : ℤ →₀ K} (hg : g ∈ X ⊔ K ∙ w) :
    ∃ x ∈ X, ∃ c : K, g = x + c • w := by
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 hg
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
  exact ⟨x, hx, c, rfl⟩

theorem mem_span_r {X : Submodule K (ℤ →₀ K)} (w : ℤ →₀ K) : w ∈ X ⊔ K ∙ w :=
  Submodule.mem_sup_right (Submodule.mem_span_singleton_self w)

theorem mem_span_l {X : Submodule K (ℤ →₀ K)} {w g : ℤ →₀ K} (hg : g ∈ X) : g ∈ X ⊔ K ∙ w :=
  Submodule.mem_sup_left hg

theorem e_mem_Wd {a b i : ℤ} (ha : a ≤ i) (hb : i < b) : (e i : ℤ →₀ K) ∈ Wd K a b :=
  single_mem_supported K _ ⟨ha, hb⟩

/-- Si `X ≤ P`, `Y ≤ P`, `Y ⊄ X` y `P` está un nivel arriba de `X`, entonces `X ⊔ Y` también. -/
theorem sup_dim {a b : ℤ} {X Y P : Submodule K (ℤ →₀ K)} (hX : Ventana X a b)
    (hY : Ventana Y a b) (hP : Ventana P a b) (hXP : X ≤ P) (hYP : Y ≤ P) (hYX : ¬ Y ≤ X)
    (hd : dimRel P = dimRel X + 1) : dimRel (X ⊔ Y) = dimRel X + 1 := by
  have hv := hX.sup hY
  have h1 := dimRel_lt hX hv (lt_of_le_of_ne le_sup_left fun h => hYX (le_sup_right.trans h.symm.le))
  have h2 := dimRel_le hv hP (sup_le hXP hYP)
  omega

namespace DosH

/-- Criterio de paralelismo en `DosH K`: mismo nivel, todo vector común tiene la coordenada
`0` o la `1` nula (no hay objeto debajo de los dos) y la unión sube un nivel. -/
theorem paralelo_de {A B : DosH K} (hδ : dimRel A.1 = dimRel B.1)
    (hn : ∀ g, g ∈ A.1 → g ∈ B.1 → g 0 = 0 ∨ g 1 = 0)
    (hM : dimRel (A.1 ⊔ B.1) = dimRel A.1 + 1) : ParaleloO A B := by
  refine ⟨hδ, Or.inr ⟨fun h => ?_, ?_⟩⟩
  · obtain ⟨E, hEA, hEB⟩ := RedGraduada.mExiste_iff.1 h
    obtain ⟨g, hg, hg0, hg1⟩ := E.2.2
    exact (hn g (le_def.1 hEA hg) (le_def.1 hEB hg)).elim hg0 hg1
  · rw [RedGraduada.MValO_eq]; exact hM

theorem delta_eq' (A : DosH K) : δ A = dimRel A.1 := rfl

end DosH

/-! ## El trío de rectas -/

/-- `ℓ₁ = Z + ⟨e₁, e₀ + e₂⟩`. -/
noncomputable def L1 (Z : Submodule K (ℤ →₀ K)) : Submodule K (ℤ →₀ K) := Z ⊔ K ∙ (e 1) ⊔ K ∙ (e 0 + e 2)
/-- `ℓ₂ = Z + ⟨e₀, e₁⟩`. -/
noncomputable def L2 (Z : Submodule K (ℤ →₀ K)) : Submodule K (ℤ →₀ K) := Z ⊔ K ∙ (e 0) ⊔ K ∙ (e 1)
/-- `ℓ₃ = Z + ⟨e₀, e₁ + e₂⟩`. -/
noncomputable def L3 (Z : Submodule K (ℤ →₀ K)) : Submodule K (ℤ →₀ K) := Z ⊔ K ∙ (e 0) ⊔ K ∙ (e 1 + e 2)

theorem L1_mono {Z Z' : Submodule K (ℤ →₀ K)} (h : Z ≤ Z') : L1 Z ≤ L1 Z' :=
  sup_le_sup_right (sup_le_sup_right h _) _
theorem L2_mono {Z Z' : Submodule K (ℤ →₀ K)} (h : Z ≤ Z') : L2 Z ≤ L2 Z' :=
  sup_le_sup_right (sup_le_sup_right h _) _
theorem L3_mono {Z Z' : Submodule K (ℤ →₀ K)} (h : Z ≤ Z') : L3 Z ≤ L3 Z' :=
  sup_le_sup_right (sup_le_sup_right h _) _

theorem e1_mem_L1 (Z : Submodule K (ℤ →₀ K)) : (e 1 : ℤ →₀ K) ∈ L1 Z :=
  mem_span_l (mem_span_r _)

/-- Los vectores de `ℓ₃` cumplen `g₁ = g₂`. -/
theorem coord_L3 {Z : Submodule K (ℤ →₀ K)} (hN : Nula Z) : ∀ g ∈ L3 Z, g 1 = g 2 := by
  intro g hg
  obtain ⟨y, hy, d, rfl⟩ := mem_sup_span hg
  obtain ⟨z, hz, c, rfl⟩ := mem_sup_span hy
  simp [(hN z hz).2.1, (hN z hz).2.2, e]

/-- **El trío** sobre una base `Z` (nula en `0, 1, 2`, ventana `(a, b)` con `a ≤ 0`, `3 ≤ b`). -/
theorem trio {Z : Submodule K (ℤ →₀ K)} {a b : ℤ} (ha : a ≤ 0) (hb : 3 ≤ b) (hv : Ventana Z a b)
    (hN : Nula Z) :
    ∃ ℓ₁ ℓ₂ ℓ₃ R Pl : DosH K,
      δ ℓ₁ = dimRel Z + 2 ∧ δ ℓ₂ = dimRel Z + 2 ∧ δ ℓ₃ = dimRel Z + 2 ∧
      δ R = dimRel Z + 1 ∧ δ Pl = dimRel Z + 3 ∧
      R ≤ ℓ₁ ∧ R ≤ ℓ₃ ∧ ℓ₁ ≤ Pl ∧ ℓ₂ ≤ Pl ∧ ℓ₃ ≤ Pl ∧
      ParaleloO ℓ₁ ℓ₂ ∧ ParaleloO ℓ₂ ℓ₃ ∧ ¬ ParaleloO ℓ₁ ℓ₃ ∧ ℓ₁ ≠ ℓ₃ ∧
      ℓ₁.1 = L1 Z ∧ ℓ₂.1 = L2 Z ∧ ℓ₃.1 = L3 Z := by
  -- vectores en la ventana
  have w0 : (e 0 : ℤ →₀ K) ∈ Wd K a b := e_mem_Wd ha (by omega)
  have w1 : (e 1 : ℤ →₀ K) ∈ Wd K a b := e_mem_Wd (by omega) (by omega)
  have w2 : (e 2 : ℤ →₀ K) ∈ Wd K a b := e_mem_Wd (by omega) (by omega)
  -- fuera de `Z`
  have z0 : (e 0 : ℤ →₀ K) ∉ Z := fun h => by simpa [e] using (hN _ h).1
  have z1 : (e 1 : ℤ →₀ K) ∉ Z := fun h => by simpa [e] using (hN _ h).2.1
  have zr : (e 0 + e 1 + e 2 : ℤ →₀ K) ∉ Z := fun h => by simpa [e] using (hN _ h).1
  -- coordenadas de `Z + ⟨e₀⟩` y `Z + ⟨e₁⟩`
  have c0 : ∀ g ∈ Z ⊔ K ∙ (e 0 : ℤ →₀ K), g 1 = 0 := by
    intro g hg
    obtain ⟨z, hz, c, rfl⟩ := mem_sup_span hg
    simp [(hN z hz).2.1, e]
  have c1 : ∀ g ∈ Z ⊔ K ∙ (e 1 : ℤ →₀ K), g 0 = 0 := by
    intro g hg
    obtain ⟨z, hz, c, rfl⟩ := mem_sup_span hg
    simp [(hN z hz).1, e]
  -- las tres rectas
  set L₁ := Z ⊔ K ∙ (e 1 : ℤ →₀ K) ⊔ K ∙ (e 0 + e 2) with hL₁
  set L₂ := Z ⊔ K ∙ (e 0 : ℤ →₀ K) ⊔ K ∙ (e 1) with hL₂
  set L₃ := Z ⊔ K ∙ (e 0 : ℤ →₀ K) ⊔ K ∙ (e 1 + e 2) with hL₃
  obtain ⟨v1a, d1a⟩ := paso hv w1 z1
  obtain ⟨v1, d1⟩ := paso v1a (add_mem w0 w2) fun h => by simpa [e] using c1 _ h
  obtain ⟨v2a, d2a⟩ := paso hv w0 z0
  obtain ⟨v2, d2⟩ := paso v2a w1 fun h => by simpa [e] using c0 _ h
  obtain ⟨v3, d3⟩ := paso v2a (add_mem w1 w2) fun h => by simpa [e] using c0 _ h
  -- invariantes de coordenadas
  have i1 : ∀ g ∈ L₁, g 0 = g 2 := by
    intro g hg
    obtain ⟨y, hy, d, rfl⟩ := mem_sup_span hg
    obtain ⟨z, hz, c, rfl⟩ := mem_sup_span hy
    simp [(hN z hz).1, (hN z hz).2.2, e]
  have i2 : ∀ g ∈ L₂, g 2 = 0 := by
    intro g hg
    obtain ⟨y, hy, d, rfl⟩ := mem_sup_span hg
    obtain ⟨z, hz, c, rfl⟩ := mem_sup_span hy
    simp [(hN z hz).2.2, e]
  have i3 : ∀ g ∈ L₃, g 1 = g 2 := by
    intro g hg
    obtain ⟨y, hy, d, rfl⟩ := mem_sup_span hg
    obtain ⟨z, hz, c, rfl⟩ := mem_sup_span hy
    simp [(hN z hz).2.1, (hN z hz).2.2, e]
  -- miembros
  have e0L₂ : (e 0 : ℤ →₀ K) ∈ L₂ := mem_span_l (mem_span_r _)
  have e1L₂ : (e 1 : ℤ →₀ K) ∈ L₂ := mem_span_r _
  have e1L₁ : (e 1 : ℤ →₀ K) ∈ L₁ := mem_span_l (mem_span_r _)
  have e02L₁ : (e 0 + e 2 : ℤ →₀ K) ∈ L₁ := mem_span_r _
  have e0L₃ : (e 0 : ℤ →₀ K) ∈ L₃ := mem_span_l (mem_span_r _)
  have e12L₃ : (e 1 + e 2 : ℤ →₀ K) ∈ L₃ := mem_span_r _
  have rL₁ : (e 0 + e 1 + e 2 : ℤ →₀ K) ∈ L₁ := by
    have : (e 0 + e 1 + e 2 : ℤ →₀ K) = e 1 + (e 0 + e 2) := by abel
    rw [this]; exact add_mem e1L₁ e02L₁
  have rL₃ : (e 0 + e 1 + e 2 : ℤ →₀ K) ∈ L₃ := by
    have : (e 0 + e 1 + e 2 : ℤ →₀ K) = e 0 + (e 1 + e 2) := by abel
    rw [this]; exact add_mem e0L₃ e12L₃
  have ZL₁ : Z ≤ L₁ := le_sup_left.trans le_sup_left
  have ZL₂ : Z ≤ L₂ := le_sup_left.trans le_sup_left
  have ZL₃ : Z ≤ L₃ := le_sup_left.trans le_sup_left
  have e0n1 : (e 0 : ℤ →₀ K) ∉ L₁ := fun h => by simpa [e] using i1 _ h
  -- el plano
  have e2L₂ : (e 2 : ℤ →₀ K) ∉ L₂ := fun h => by simpa [e] using i2 _ h
  obtain ⟨vP, dP⟩ := paso v2 w2 e2L₂
  set P := L₂ ⊔ K ∙ (e 2 : ℤ →₀ K) with hP
  have L₂P : L₂ ≤ P := le_sup_left
  have e2P : (e 2 : ℤ →₀ K) ∈ P := mem_span_r _
  have L₁P : L₁ ≤ P :=
    sup_le (sup_le (ZL₂.trans L₂P) ((Submodule.span_singleton_le_iff_mem _ _).2 (L₂P e1L₂)))
      ((Submodule.span_singleton_le_iff_mem _ _).2 (add_mem (L₂P e0L₂) e2P))
  have L₃P : L₃ ≤ P :=
    sup_le (sup_le (ZL₂.trans L₂P) ((Submodule.span_singleton_le_iff_mem _ _).2 (L₂P e0L₂)))
      ((Submodule.span_singleton_le_iff_mem _ _).2 (add_mem (L₂P e1L₂) e2P))
  -- el punto
  obtain ⟨vR, dR⟩ := paso hv (add_mem (add_mem w0 w1) w2) zr
  -- los objetos
  have s01 : ((e 0 + e 1 + e 2 : ℤ →₀ K) 0 ≠ 0) ∧ ((e 0 + e 1 + e 2 : ℤ →₀ K) 1 ≠ 0) := by
    simp [e]
  let ℓ₁ : DosH K := ⟨L₁, ⟨a, b, v1⟩, _, rL₁, s01.1, s01.2⟩
  let ℓ₂ : DosH K := ⟨L₂, ⟨a, b, v2⟩, e 0 + e 1, add_mem e0L₂ e1L₂, by simp [e], by simp [e]⟩
  let ℓ₃ : DosH K := ⟨L₃, ⟨a, b, v3⟩, _, rL₃, s01.1, s01.2⟩
  let R : DosH K := ⟨Z ⊔ K ∙ (e 0 + e 1 + e 2), ⟨a, b, vR⟩, _, mem_span_r _, s01.1, s01.2⟩
  let Pl : DosH K := ⟨P, ⟨a, b, vP⟩, e 0 + e 1, L₂P (add_mem e0L₂ e1L₂), by simp [e], by simp [e]⟩
  have R1 : R ≤ ℓ₁ := DosH.le_def.2 (sup_le ZL₁ ((Submodule.span_singleton_le_iff_mem _ _).2 rL₁))
  have R3 : R ≤ ℓ₃ := DosH.le_def.2 (sup_le ZL₃ ((Submodule.span_singleton_le_iff_mem _ _).2 rL₃))
  have dL₁ : dimRel L₁ = dimRel Z + 2 := by rw [d1, d1a]; ring
  have dL₂ : dimRel L₂ = dimRel Z + 2 := by rw [d2, d2a]; ring
  have dL₃ : dimRel L₃ = dimRel Z + 2 := by rw [d3, d2a]; ring
  have ne13 : ℓ₁ ≠ ℓ₃ := fun h => e0n1 (by
    have : L₁ = L₃ := congrArg Subtype.val h
    rw [this]; exact e0L₃)
  refine ⟨ℓ₁, ℓ₂, ℓ₃, R, Pl, dL₁, dL₂, dL₃, dR, by
    show dimRel P = _; rw [dP, dL₂]; ring, R1, R3, L₁P, L₂P, L₃P, ?_, ?_, ?_, ne13, rfl, rfl, rfl⟩
  · refine DosH.paralelo_de (by show dimRel L₁ = dimRel L₂; rw [dL₁, dL₂]) ?_ ?_
    · intro g h1 h2
      exact Or.inl ((i1 g h1).trans (i2 g h2))
    · exact sup_dim v1 v2 vP L₁P L₂P (fun h => e0n1 (h e0L₂)) (by rw [dP, dL₁, dL₂])
  · refine DosH.paralelo_de (by show dimRel L₂ = dimRel L₃; rw [dL₂, dL₃]) ?_ ?_
    · intro g h2 h3
      exact Or.inr ((i3 g h3).trans (i2 g h2))
    · refine sup_dim v2 v3 vP L₂P L₃P (fun h => ?_) (by rw [dP])
      have := i2 _ (h e12L₃)
      simp [e] at this
  · rintro ⟨-, hc | ⟨hm, -⟩⟩
    · exact ne13 (RedGraduada.cong_iff.1 hc)
    · exact hm (RedGraduada.mExiste_iff.2 ⟨R, R1, R3⟩)

/-! ## El resultado -/

/-- **En todo nivel `k ∈ ℤ` el paralelismo de `DosH K` no es transitivo**, y falla la unicidad
de Playfair: por el objeto `R` (nivel `k − 1`) pasan dos paralelas distintas `ℓ₁`, `ℓ₃` a `ℓ₂`,
todas dentro de `Pl` (nivel `k + 1`), y debajo de `R` hay un fondo `o` de nivel `k − 2`. -/
theorem no_transitivo (k : ℤ) :
    ∃ ℓ₁ ℓ₂ ℓ₃ R Pl o : DosH K,
      δ ℓ₁ = k ∧ δ ℓ₂ = k ∧ δ ℓ₃ = k ∧ δ R = k - 1 ∧ δ Pl = k + 1 ∧ δ o = k - 2 ∧
      o ≤ R ∧ R ≤ ℓ₁ ∧ R ≤ ℓ₃ ∧ ℓ₁ ≤ Pl ∧ ℓ₂ ≤ Pl ∧ ℓ₃ ≤ Pl ∧
      ParaleloO ℓ₁ ℓ₂ ∧ ParaleloO ℓ₂ ℓ₃ ∧ ¬ ParaleloO ℓ₁ ℓ₃ ∧ ℓ₁ ≠ ℓ₃ := by
  obtain ⟨Z, a, b, ha, hb, hv, hN, hd⟩ := base (K := K) (k - 2)
  obtain ⟨ℓ₁, ℓ₂, ℓ₃, R, Pl, h1, h2, h3, hR, hPl, R1, R3, P1, P2, P3, p12, p23, n13, ne, -⟩ :=
    trio ha hb hv hN
  rw [hd] at h1 h2 h3 hR hPl
  obtain ⟨o, ho, hδo⟩ := RedGraduada.abajo_todo R (z := k - 2) (by
    show k - 2 ≤ δ R; rw [hR]; omega)
  exact ⟨ℓ₁, ℓ₂, ℓ₃, R, Pl, o, by rw [h1]; ring, by rw [h2]; ring, by rw [h3]; ring,
    by rw [hR]; ring, by rw [hPl]; ring, hδo, ho, R1, R3, P1, P2, P3, p12, p23, n13, ne⟩

/-- **Ax5 no implica la transitividad** (ni la unicidad de Playfair): `DosH ℚ` cumple el
sistema completo de la opción 1 y en él `∥` no es transitivo. -/
theorem ax5_no_implica_transitividad :
    (Ax1 (DosH ℚ) ∧ Ax2O (DosH ℚ) ∧ Ax3O (DosH ℚ) ∧ ModularO (DosH ℚ) ∧ AxDireccion (DosH ℚ)) ∧
      (¬ ∀ C D E : DosH ℚ, ParaleloO C D → ParaleloO D E → ParaleloO C E) ∧
      (¬ ∀ P C C' D : DosH ℚ, P ≤ C → P ≤ C' → ParaleloO C D → ParaleloO C' D → C = C') := by
  refine ⟨sistema_dosH, fun htr => ?_, fun hu => ?_⟩
  · obtain ⟨ℓ₁, ℓ₂, ℓ₃, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, p12, p23, n13, -⟩ :=
      no_transitivo (K := ℚ) 0
    exact n13 (htr _ _ _ p12 p23)
  · obtain ⟨ℓ₁, ℓ₂, ℓ₃, R, -, -, -, -, -, -, -, -, -, R1, R3, -, -, -, p12, p23, -, ne⟩ :=
      no_transitivo (K := ℚ) 0
    exact ne (hu R ℓ₁ ℓ₃ ℓ₂ R1 R3 p12 (paraleloO_symm p23))

end Sato

end Dimz
