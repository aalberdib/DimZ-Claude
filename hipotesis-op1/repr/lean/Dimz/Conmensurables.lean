import Mathlib

/-!
# Subespacios conmensurables y dimensión relativa

Adaptación de la primera parte de `dimz/lean/ModeloAfin.lean` de dimz-inicio (namespace
`Dimz.Sato`, desde «Colas y ventanas» hasta `elige`), sin el modelo afín: mismas definiciones
(`S`, `Wd`, `Ventana`, `Conm`, `dimRel`) y mismos enunciados, compilados aquí solo con `Mathlib`.
El archivo de dimz-inicio no se modifica.

* `V = ℤ →₀ K`, colas `S n = ⟨e_i : i < n⟩`, ventanas `Wd a b = ⟨e_i : a ≤ i < b⟩`.
* `Conm W`: `S a ≤ W ≤ S b` para algún `a ≤ b`.
* `dimRel W = dim (W ∩ Wd a b) + a`, independiente de la ventana; fórmula modular; `paso`.
-/

set_option linter.style.show false
set_option linter.deprecated false

namespace Dimz

namespace Sato

open Finsupp Module

variable (K : Type*) [Field K]

/-! ## Colas y ventanas -/

/-- La cola `S n = ⟨e_i : i < n⟩`. -/
def S (n : ℤ) : Submodule K (ℤ →₀ K) := supported K K (Set.Iio n)

/-- La ventana `Wd a b = ⟨e_i : a ≤ i < b⟩`. -/
def Wd (a b : ℤ) : Submodule K (ℤ →₀ K) := supported K K (Set.Ico a b)

variable {K}

theorem S_mono {a b : ℤ} (h : a ≤ b) : S K a ≤ S K b := supported_mono (Set.Iio_subset_Iio h)

theorem Wd_le_S (a b : ℤ) : Wd K a b ≤ S K b := supported_mono Set.Ico_subset_Iio_self

theorem Wd_mono_right {a b b' : ℤ} (h : b ≤ b') : Wd K a b ≤ Wd K a b' :=
  supported_mono (Set.Ico_subset_Ico_right h)

theorem Wd_mono_left {a a' b : ℤ} (h : a' ≤ a) : Wd K a b ≤ Wd K a' b :=
  supported_mono (Set.Ico_subset_Ico_left h)

theorem S_inf_Wd (a b : ℤ) : S K a ⊓ Wd K a b = ⊥ := by
  refine disjoint_iff.1 (disjoint_supported_supported ?_)
  exact Set.disjoint_left.2 fun x hx hy => absurd hy.1 (not_le.2 hx)

theorem S_sup_Wd {a b : ℤ} (h : a ≤ b) : S K a ⊔ Wd K a b = S K b := by
  rw [S, Wd, ← supported_union, Set.Iio_union_Ico_eq_Iio h]; rfl

theorem Wd_sup_Wd {a' a b : ℤ} (h₁ : a' ≤ a) (h₂ : a ≤ b) :
    Wd K a' a ⊔ Wd K a b = Wd K a' b := by
  rw [Wd, Wd, ← supported_union, Set.Ico_union_Ico_eq_Ico h₁ h₂]; rfl

theorem Wd_inf_Wd (a' a b : ℤ) : Wd K a' a ⊓ Wd K a b = ⊥ :=
  disjoint_iff.1 (disjoint_supported_supported Set.Ico_disjoint_Ico_same)

theorem Wd_inf_S {a b b' : ℤ} (h : b ≤ b') : Wd K a b' ⊓ S K b = Wd K a b := by
  rw [Wd, Wd, S, ← supported_inter, Set.Ico_inter_Iio, min_eq_right h]

instance (a b : ℤ) : FiniteDimensional K (Wd K a b) :=
  Module.Finite.equiv (supportedEquivFinsupp (M := K) (R := K) (Set.Ico a b)).symm

theorem finrank_Wd {a b : ℤ} (h : a ≤ b) : (finrank K (Wd K a b) : ℤ) = b - a := by
  rw [Wd, LinearEquiv.finrank_eq (supportedEquivFinsupp (M := K) (R := K) (Set.Ico a b)),
    finrank_finsupp_self, Int.card_fintype_Ico_of_le _ _ h]

theorem apply_eq_zero_of_mem_S {n i : ℤ} {f : ℤ →₀ K} (hf : f ∈ S K n) (hi : n ≤ i) :
    f i = 0 := by
  by_contra h
  have := (mem_supported K f).1 hf (Finsupp.mem_support_iff.2 h)
  exact absurd (Set.mem_Iio.1 this) (not_lt.2 hi)

theorem single_not_mem_S (b : ℤ) : Finsupp.single b (1 : K) ∉ S K b := fun h => by
  have := apply_eq_zero_of_mem_S h le_rfl
  simp at this

theorem single_mem_Wd {a b : ℤ} (h : a < b) : Finsupp.single a (1 : K) ∈ Wd K a b :=
  single_mem_supported K _ ⟨le_rfl, h⟩

/-! ## Subespacios conmensurables y su dimensión relativa -/

/-- `W` está encajonado entre las colas `S a` y `S b`. -/
def Ventana (W : Submodule K (ℤ →₀ K)) (a b : ℤ) : Prop := a ≤ b ∧ S K a ≤ W ∧ W ≤ S K b

/-- **Subespacio conmensurable** (encajonado entre dos colas). -/
def Conm (W : Submodule K (ℤ →₀ K)) : Prop := ∃ a b, Ventana W a b

variable {W W' : Submodule K (ℤ →₀ K)}

theorem Ventana.ext {a b a' b' : ℤ} (h : Ventana W a b) (ha : a' ≤ a) (hb : b ≤ b') :
    Ventana W a' b' :=
  ⟨by have := h.1; omega, (S_mono ha).trans h.2.1, h.2.2.trans (S_mono hb)⟩

theorem Ventana.sup {a b : ℤ} (h : Ventana W a b) (h' : Ventana W' a b) : Ventana (W ⊔ W') a b :=
  ⟨h.1, h.2.1.trans le_sup_left, sup_le h.2.2 h'.2.2⟩

theorem Ventana.inf {a b : ℤ} (h : Ventana W a b) (h' : Ventana W' a b) : Ventana (W ⊓ W') a b :=
  ⟨h.1, le_inf h.2.1 h'.2.1, inf_le_left.trans h.2.2⟩

theorem conm_win (h : Conm W) (a₀ b₀ : ℤ) : ∃ a b, a ≤ a₀ ∧ b₀ ≤ b ∧ Ventana W a b := by
  obtain ⟨a, b, h⟩ := h
  exact ⟨min a a₀, max b b₀, min_le_right _ _, le_max_right _ _,
    h.ext (min_le_left _ _) (le_max_left _ _)⟩

theorem ventana2 (h₁ : Conm W) (h₂ : Conm W') :
    ∃ a b, a ≤ 0 ∧ Ventana W a b ∧ Ventana W' a b := by
  obtain ⟨a₁, b₁, ha₁, -, hv₁⟩ := conm_win h₁ 0 0
  obtain ⟨a, b, ha, hb, hv₂⟩ := conm_win h₂ a₁ b₁
  exact ⟨a, b, by omega, hv₁.ext ha hb, hv₂⟩

theorem ventana3 {W'' : Submodule K (ℤ →₀ K)} (h₁ : Conm W) (h₂ : Conm W') (h₃ : Conm W'') :
    ∃ a b, a ≤ 0 ∧ Ventana W a b ∧ Ventana W' a b ∧ Ventana W'' a b := by
  obtain ⟨a₁, b₁, ha₁, hv₁, hv₂⟩ := ventana2 h₁ h₂
  obtain ⟨a, b, ha, hb, hv₃⟩ := conm_win h₃ a₁ b₁
  exact ⟨a, b, by omega, hv₁.ext ha hb, hv₂.ext ha hb, hv₃⟩

theorem inf_Wd_right {a b b' : ℤ} (hW : W ≤ S K b) (hb : b ≤ b') :
    W ⊓ Wd K a b' = W ⊓ Wd K a b := by
  apply le_antisymm
  · refine le_inf inf_le_left ?_
    rw [← Wd_inf_S hb]
    exact le_inf inf_le_right (inf_le_left.trans hW)
  · exact inf_le_inf_left W (Wd_mono_right hb)

theorem inf_Wd_left {a' a b : ℤ} (hS : S K a ≤ W) (ha : a' ≤ a) (hab : a ≤ b) :
    W ⊓ Wd K a' b = Wd K a' a ⊔ (W ⊓ Wd K a b) := by
  rw [← Wd_sup_Wd ha hab, inf_comm, sup_inf_assoc_of_le _ ((Wd_le_S a' a).trans hS), inf_comm]

theorem finrank_Wd_sup {a' a b : ℤ} (ha : a' ≤ a) :
    (finrank K ↥(Wd K a' a ⊔ (W ⊓ Wd K a b)) : ℤ) = (a - a') + finrank K ↥(W ⊓ Wd K a b) := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq (Wd K a' a) (W ⊓ Wd K a b)
  have hbot : Wd K a' a ⊓ (W ⊓ Wd K a b) = ⊥ :=
    eq_bot_iff.2 ((inf_le_inf_left _ inf_le_right).trans (Wd_inf_Wd a' a b).le)
  rw [hbot, finrank_bot] at h
  have h2 := finrank_Wd (K := K) ha
  omega

/-- El índice no depende de la ventana elegida. -/
theorem ind_ext {a b a' b' : ℤ} (h : Ventana W a b) (ha : a' ≤ a) (hb : b ≤ b') :
    (finrank K ↥(W ⊓ Wd K a' b') : ℤ) + a' = finrank K ↥(W ⊓ Wd K a b) + a := by
  rw [inf_Wd_right h.2.2 hb, inf_Wd_left h.2.1 ha h.1, finrank_Wd_sup ha]; ring

/-- **Dimensión relativa** de un subespacio conmensurable (`0` por convención fuera). -/
noncomputable def dimRel (W : Submodule K (ℤ →₀ K)) : ℤ := by
  classical
  exact if h : Conm W then
    (finrank K ↥(W ⊓ Wd K h.choose h.choose_spec.choose) : ℤ) + h.choose else 0

/-- `dimRel W = dim (W ∩ Wd a b) + a` en cualquier ventana. -/
theorem dimRel_eq {a b : ℤ} (h : Ventana W a b) :
    dimRel W = (finrank K ↥(W ⊓ Wd K a b) : ℤ) + a := by
  have hc : Conm W := ⟨a, b, h⟩
  unfold dimRel
  rw [dif_pos hc]
  set a₀ := hc.choose
  set b₀ := hc.choose_spec.choose
  have h₀ : Ventana W a₀ b₀ := hc.choose_spec.choose_spec
  rw [← ind_ext h₀ (min_le_right a a₀) (le_max_right b b₀),
    ← ind_ext h (min_le_left a a₀) (le_max_left b b₀)]

/-- Un objeto de la ventana: `S a ⊔ Y` con `Y ≤ Wd a b`. -/
theorem obj_window {a b : ℤ} {Y : Submodule K (ℤ →₀ K)} (hab : a ≤ b) (hY : Y ≤ Wd K a b) :
    Ventana (S K a ⊔ Y) a b ∧ (S K a ⊔ Y) ⊓ Wd K a b = Y := by
  refine ⟨⟨hab, le_sup_left, sup_le (S_mono hab) (hY.trans (Wd_le_S a b))⟩, ?_⟩
  rw [sup_comm, sup_inf_assoc_of_le _ hY, S_inf_Wd, sup_bot_eq]

theorem decomp {a b : ℤ} (h : Ventana W a b) : S K a ⊔ (W ⊓ Wd K a b) = W := by
  calc S K a ⊔ (W ⊓ Wd K a b) = S K a ⊔ (Wd K a b ⊓ W) := by rw [inf_comm]
    _ = (S K a ⊔ Wd K a b) ⊓ W := (sup_inf_assoc_of_le _ h.2.1).symm
    _ = W := by rw [S_sup_Wd h.1]; exact inf_eq_right.2 h.2.2

/-- `dimRel (S n) = n`. -/
theorem dimRel_S (n : ℤ) : dimRel (S K n) = n := by
  rw [dimRel_eq (a := n) (b := n) ⟨le_rfl, le_rfl, le_rfl⟩, S_inf_Wd, finrank_bot]; simp

/-- **Fórmula modular** de la dimensión relativa. -/
theorem dimRel_modular {a b : ℤ} (h : Ventana W a b) (h' : Ventana W' a b) :
    dimRel (W ⊔ W') + dimRel (W ⊓ W') = dimRel W + dimRel W' := by
  have e1 : W ⊔ W' = S K a ⊔ ((W ⊓ Wd K a b) ⊔ (W' ⊓ Wd K a b)) := by
    calc W ⊔ W' = (S K a ⊔ (W ⊓ Wd K a b)) ⊔ (S K a ⊔ (W' ⊓ Wd K a b)) := by
          rw [decomp h, decomp h']
      _ = _ := (sup_sup_distrib_left _ _ _).symm
  have e2 : (W ⊔ W') ⊓ Wd K a b = (W ⊓ Wd K a b) ⊔ (W' ⊓ Wd K a b) := by
    rw [e1]; exact (obj_window h.1 (sup_le inf_le_right inf_le_right)).2
  have e3 : (W ⊓ W') ⊓ Wd K a b = (W ⊓ Wd K a b) ⊓ (W' ⊓ Wd K a b) := inf_inf_distrib_right _ _ _
  rw [dimRel_eq (h.sup h'), dimRel_eq (h.inf h'), dimRel_eq h, dimRel_eq h', e2, e3]
  have := Submodule.finrank_sup_add_finrank_inf_eq (W ⊓ Wd K a b) (W' ⊓ Wd K a b)
  omega

theorem dimRel_lt {a b : ℤ} (h : Ventana W a b) (h' : Ventana W' a b) (hlt : W < W') :
    dimRel W < dimRel W' := by
  rw [dimRel_eq h, dimRel_eq h']
  have hle : W ⊓ Wd K a b ≤ W' ⊓ Wd K a b := inf_le_inf_right _ hlt.le
  have hne : W ⊓ Wd K a b ≠ W' ⊓ Wd K a b := fun he => by
    apply hlt.ne
    rw [← decomp h, ← decomp h', he]
  have := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hle hne)
  omega

theorem dimRel_le {a b : ℤ} (h : Ventana W a b) (h' : Ventana W' a b) (hle : W ≤ W') :
    dimRel W ≤ dimRel W' := by
  rcases hle.lt_or_eq with hlt | rfl
  · exact (dimRel_lt h h' hlt).le
  · exact le_rfl

/-- **Agregar una recta** de la ventana sube la dimensión relativa en uno. -/
theorem paso {a b : ℤ} (h : Ventana W a b) {x : ℤ →₀ K} (hx : x ∈ Wd K a b) (hxW : x ∉ W) :
    Ventana (W ⊔ K ∙ x) a b ∧ dimRel (W ⊔ K ∙ x) = dimRel W + 1 := by
  have hv : Ventana (W ⊔ K ∙ x) a b :=
    ⟨h.1, h.2.1.trans le_sup_left,
      sup_le h.2.2 ((Submodule.span_singleton_le_iff_mem _ _).2 (Wd_le_S a b hx))⟩
  refine ⟨hv, ?_⟩
  have hY : (W ⊓ Wd K a b) ⊔ K ∙ x ≤ Wd K a b :=
    sup_le inf_le_right ((Submodule.span_singleton_le_iff_mem _ _).2 hx)
  have e1 : W ⊔ K ∙ x = S K a ⊔ ((W ⊓ Wd K a b) ⊔ K ∙ x) := by
    calc W ⊔ K ∙ x = (S K a ⊔ (W ⊓ Wd K a b)) ⊔ K ∙ x := by rw [decomp h]
      _ = _ := sup_assoc _ _ _
  have e2 : (W ⊔ K ∙ x) ⊓ Wd K a b = (W ⊓ Wd K a b) ⊔ K ∙ x := by
    rw [e1]; exact (obj_window h.1 hY).2
  have hx0 : x ≠ 0 := fun h0 => hxW (h0 ▸ W.zero_mem)
  have hdisj : (W ⊓ Wd K a b) ⊓ K ∙ x = ⊥ :=
    disjoint_iff.1 ((Submodule.disjoint_span_singleton' hx0).2 fun hm => hxW hm.1)
  have := Submodule.finrank_sup_add_finrank_inf_eq (W ⊓ Wd K a b) (K ∙ x)
  rw [hdisj, finrank_bot, finrank_span_singleton hx0] at this
  rw [dimRel_eq hv, dimRel_eq h, e2]
  omega

/-- Si `W < W'` en una misma ventana, hay un vector de la ventana en `W'` y fuera de `W`. -/
theorem elige {a b : ℤ} (h : Ventana W a b) (h' : Ventana W' a b) (hn : ¬ W' ≤ W) :
    ∃ x ∈ W', x ∈ Wd K a b ∧ x ∉ W := by
  by_contra hc
  push Not at hc
  apply hn
  rw [← decomp h']
  exact sup_le h.2.1 fun x hx => hc x hx.1 hx.2

end Sato

end Dimz
