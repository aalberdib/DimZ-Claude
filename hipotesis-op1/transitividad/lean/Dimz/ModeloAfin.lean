import Dimz.RedGraduada

/-!
# El retículo de subespacios conmensurables y el modelo afín

Modelo de la opción 1: el retículo de subespacios
conmensurables.

## Construcción

* `V = ℤ →₀ K` (sumas finitas de los vectores `e_i`, `i ∈ ℤ`), `K` un cuerpo cualquiera.
* Colas `S n = ⟨e_i : i < n⟩` y ventanas `Wd a b = ⟨e_i : a ≤ i < b⟩`.
* Un subespacio `W` es **conmensurable** si está «encajonado» entre dos colas:
  `S a ≤ W ≤ S b` (`Ventana W a b`). Para la suma directa algebraica `ℤ →₀ K` esta es la clase
  correcta: un subespacio conmensurable con `S 0` en el sentido de la codimensión finita no
  siempre contiene una cola (el núcleo de `f ↦ Σ_{i<0} f i` no contiene ningún `e_i`), así que
  la afirmación de `notas/18` sobre colas se corrige restringiendo a los encajonados.
* **Dimensión relativa**: `dimRel W = dim (W ∩ Wd a b) + a` para cualquier ventana `(a, b)` de
  `W` (`dimRel_eq`: no depende de la ventana). `S n` tiene dimensión `n`.
* Fórmula modular `dimRel (W ⊔ W') + dimRel (W ⊓ W') = dimRel W + dimRel W'`.
* **Modelo afín**: `Afin K` = subespacios conmensurables no contenidos en el hiperplano
  `H = {f : f 0 = 0}` (los «subespacios afines» vistos en la carta `x₀ = 1`). Orden: inclusión.

## Resultado

`Afin K` es un `RedAfin` (`Dimz/RedGraduada.lean`), así que cumple el sistema completo de la
opción 1 (`sistema_afin`), y tiene parejas sin `m` (`afin_sin_m`): `consistencia_afin`.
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

/-- En una ventana con `a ≤ 0`, un vector con coordenada `0` no nula se puede tomar dentro de
la ventana. -/
theorem afin_window {a b : ℤ} (h : Ventana W a b) (ha : a ≤ 0) {f : ℤ →₀ K} (hf : f ∈ W)
    (hf0 : f 0 ≠ 0) : ∃ x ∈ W, x ∈ Wd K a b ∧ x 0 ≠ 0 := by
  rw [← decomp h] at hf
  obtain ⟨s, hs, x, hx, rfl⟩ := Submodule.mem_sup.1 hf
  have hs0 : s 0 = 0 := apply_eq_zero_of_mem_S hs ha
  refine ⟨x, hx.1, hx.2, ?_⟩
  simpa [hs0] using hf0

/-! ## El modelo afín -/

/-- `W` es conmensurable y no está contenido en el hiperplano `H = {f : f 0 = 0}`. -/
def EsAfin (W : Submodule K (ℤ →₀ K)) : Prop := Conm W ∧ ∃ f ∈ W, f 0 ≠ 0

theorem EsAfin.sup (h : EsAfin W) (h' : EsAfin W') : EsAfin (W ⊔ W') := by
  obtain ⟨a, b, -, hv, hv'⟩ := ventana2 h.1 h'.1
  obtain ⟨f, hf, hf0⟩ := h.2
  exact ⟨⟨a, b, hv.sup hv'⟩, f, Submodule.mem_sup_left hf, hf0⟩

variable (K) in
/-- **Modelo afín**: subespacios conmensurables no contenidos en `H`, ordenados por inclusión. -/
abbrev Afin := {W : Submodule K (ℤ →₀ K) // EsAfin W}

noncomputable instance : SemilatticeSup (Afin K) := Subtype.semilatticeSup fun _ _ h h' => h.sup h'

theorem S1_afin : EsAfin (S K 1) :=
  ⟨⟨1, 1, le_rfl, le_rfl, le_rfl⟩, Finsupp.single 0 1,
    single_mem_supported K _ (by norm_num : (0 : ℤ) ∈ Set.Iio 1), by simp⟩

namespace Afin

theorem le_def {A B : Afin K} : A ≤ B ↔ A.1 ≤ B.1 := Iff.rfl

theorem coe_sup (A B : Afin K) : (A ⊔ B).1 = A.1 ⊔ B.1 := rfl

theorem conm_inf (A B : Afin K) : Conm (A.1 ⊓ B.1) := by
  obtain ⟨a, b, -, hA, hB⟩ := ventana2 A.2.1 B.2.1
  exact ⟨a, b, hA.inf hB⟩

theorem mono' (A B : Afin K) (h : A < B) : dimRel A.1 < dimRel B.1 := by
  obtain ⟨a, b, -, hA, hB⟩ := ventana2 A.2.1 B.2.1
  exact dimRel_lt hA hB (lt_of_le_of_ne h.le fun he => h.ne (Subtype.ext he))

theorem intermedio' (A B : Afin K) (hAB : A ≤ B) (hlt : dimRel A.1 < dimRel B.1) :
    ∃ C : Afin K, A ≤ C ∧ C ≤ B ∧ dimRel C.1 = dimRel A.1 + 1 := by
  obtain ⟨a, b, -, hA, hB⟩ := ventana2 A.2.1 B.2.1
  have hn : ¬ B.1 ≤ A.1 := fun h => by have := dimRel_le hB hA h; omega
  obtain ⟨x, hxB, hx, hxA⟩ := elige hA hB hn
  obtain ⟨hv, hd⟩ := paso hA hx hxA
  obtain ⟨f, hf, hf0⟩ := A.2.2
  let C : Afin K := ⟨A.1 ⊔ K ∙ x, ⟨a, b, hv⟩, f, Submodule.mem_sup_left hf, hf0⟩
  refine ⟨C, show A.1 ≤ A.1 ⊔ K ∙ x from le_sup_left, ?_, hd⟩
  exact show A.1 ⊔ K ∙ x ≤ B.1 from
    sup_le (le_def.1 hAB) ((Submodule.span_singleton_le_iff_mem _ _).2 hxB)

theorem abajo' (A : Afin K) : ∃ C : Afin K, C ≤ A ∧ dimRel C.1 = dimRel A.1 - 1 := by
  obtain ⟨a, b, ha, -, hA⟩ := conm_win A.2.1 0 0
  obtain ⟨f, hf, hf0⟩ := A.2.2
  obtain ⟨x, hxA, hx, hx0⟩ := afin_window hA ha hf hf0
  have hY : A.1 ⊓ Wd K a b ≤ Wd K (a - 1) b := inf_le_right.trans (Wd_mono_left (by omega))
  obtain ⟨hv, he⟩ := obj_window (show a - 1 ≤ b by have := hA.1; omega) hY
  let C : Afin K := ⟨S K (a - 1) ⊔ (A.1 ⊓ Wd K a b), ⟨_, _, hv⟩, x,
    Submodule.mem_sup_right (Submodule.mem_inf.2 ⟨hxA, hx⟩), hx0⟩
  refine ⟨C, ?_, ?_⟩
  · exact show S K (a - 1) ⊔ (A.1 ⊓ Wd K a b) ≤ A.1 from
      sup_le ((S_mono (by omega)).trans hA.2.1) inf_le_left
  · show dimRel (S K (a - 1) ⊔ (A.1 ⊓ Wd K a b)) = dimRel A.1 - 1
    rw [dimRel_eq hv, he, dimRel_eq hA]; ring

theorem cubre' (B' B C' : Afin K) (hB'B : B' ≤ B) (hδ : dimRel B.1 = dimRel B'.1 + 1)
    (hC'B' : C' ≤ B') :
    ∃ C : Afin K, C' ≤ C ∧ C ≤ B ∧ dimRel C.1 = dimRel C'.1 + 1 ∧ ¬ C ≤ B' := by
  obtain ⟨a, b, -, hB', hB, hC'⟩ := ventana3 B'.2.1 B.2.1 C'.2.1
  have hn : ¬ B.1 ≤ B'.1 := fun h => by have := dimRel_le hB hB' h; omega
  obtain ⟨x, hxB, hx, hxB'⟩ := elige hB' hB hn
  have hxC' : x ∉ C'.1 := fun h => hxB' (le_def.1 hC'B' h)
  obtain ⟨hv, hd⟩ := paso hC' hx hxC'
  obtain ⟨f, hf, hf0⟩ := C'.2.2
  let C : Afin K := ⟨C'.1 ⊔ K ∙ x, ⟨a, b, hv⟩, f, Submodule.mem_sup_left hf, hf0⟩
  refine ⟨C, show C'.1 ≤ C'.1 ⊔ K ∙ x from le_sup_left, ?_, hd, fun h => ?_⟩
  · exact show C'.1 ⊔ K ∙ x ≤ B.1 from
      sup_le ((le_def.1 hC'B').trans (le_def.1 hB'B))
        ((Submodule.span_singleton_le_iff_mem _ _).2 hxB)
  · exact hxB' (le_def.1 h (Submodule.mem_sup_right (Submodule.mem_span_singleton_self x)))

theorem fuera' (E D : Afin K) (hDE : D ≤ E) : ∃ D' : Afin K, D ≤ D' ∧
    dimRel D'.1 = dimRel D.1 + 1 ∧ ∀ X : Afin K, X ≤ E → X ≤ D' → X ≤ D := by
  obtain ⟨a, b, -, hD, hE⟩ := ventana2 D.2.1 E.2.1
  have hvE : Finsupp.single b (1 : K) ∉ E.1 := fun h => single_not_mem_S b (hE.2.2 h)
  have hvD : Finsupp.single b (1 : K) ∉ D.1 := fun h => hvE (le_def.1 hDE h)
  have hv : Finsupp.single b (1 : K) ∈ Wd K a (b + 1) :=
    single_mem_supported K _ ⟨hD.1, by omega⟩
  obtain ⟨hv', hd⟩ := paso (hD.ext le_rfl (by omega : b ≤ b + 1)) hv hvD
  obtain ⟨f, hf, hf0⟩ := D.2.2
  let D' : Afin K := ⟨D.1 ⊔ K ∙ Finsupp.single b (1 : K), ⟨a, b + 1, hv'⟩, f,
    Submodule.mem_sup_left hf, hf0⟩
  refine ⟨D', show D.1 ≤ D.1 ⊔ K ∙ Finsupp.single b (1 : K) from le_sup_left, hd,
    fun X hXE hXD' => ?_⟩
  have hdisj : K ∙ Finsupp.single b (1 : K) ⊓ E.1 = ⊥ := by
    rw [inf_comm]
    exact disjoint_iff.1 ((Submodule.disjoint_span_singleton' (by simp)).2 hvE)
  have he : (D.1 ⊔ K ∙ Finsupp.single b (1 : K)) ⊓ E.1 = D.1 := by
    rw [sup_inf_assoc_of_le _ (le_def.1 hDE), hdisj, sup_bot_eq]
  show X.1 ≤ D.1
  rw [← he]
  exact le_inf (le_def.1 hXD') (le_def.1 hXE)

/-- El modelo afín es un orden graduado. -/
noncomputable instance : RedGraduada (Afin K) where
  δr A := dimRel A.1
  no_vacio := ⟨⟨S K 1, S1_afin⟩⟩
  mono := mono'
  intermedio := intermedio'
  abajo := abajo'
  cubre := cubre'
  fuera := fuera'

theorem inf_cond' (A B D : Afin K) (hA : D ≤ A) (hB : D ≤ B) :
    ∃ I : Afin K, I ≤ A ∧ I ≤ B ∧ ∀ X : Afin K, X ≤ A → X ≤ B → X ≤ I := by
  obtain ⟨f, hf, hf0⟩ := D.2.2
  let I : Afin K := ⟨A.1 ⊓ B.1, conm_inf A B, f,
    Submodule.mem_inf.2 ⟨le_def.1 hA hf, le_def.1 hB hf⟩, hf0⟩
  exact ⟨I, show A.1 ⊓ B.1 ≤ A.1 from inf_le_left, show A.1 ⊓ B.1 ≤ B.1 from inf_le_right,
    fun X hXA hXB => show X.1 ≤ A.1 ⊓ B.1 from le_inf hXA hXB⟩

/-- **Ínfimo ideal** del modelo afín: la dimensión relativa de la intersección lineal, aunque
esa intersección esté dentro de `H` (no sea afín). -/
noncomputable def mu (A B : Afin K) : ℤ := dimRel (A.1 ⊓ B.1)

theorem mu_sup (A B : Afin K) : dimRel (A ⊔ B).1 = dimRel A.1 + dimRel B.1 - mu A B := by
  obtain ⟨a, b, -, hA, hB⟩ := ventana2 A.2.1 B.2.1
  have := dimRel_modular hA hB
  rw [coe_sup, mu]; omega

theorem mu_inf (A B I : Afin K) (hIA : I ≤ A) (hIB : I ≤ B)
    (hI : ∀ X : Afin K, X ≤ A → X ≤ B → X ≤ I) : mu A B = dimRel I.1 := by
  obtain ⟨f, hf, hf0⟩ := I.2.2
  let J : Afin K := ⟨A.1 ⊓ B.1, conm_inf A B, f,
    Submodule.mem_inf.2 ⟨le_def.1 hIA hf, le_def.1 hIB hf⟩, hf0⟩
  have h := hI J (show A.1 ⊓ B.1 ≤ A.1 from inf_le_left) (show A.1 ⊓ B.1 ≤ B.1 from inf_le_right)
  have : A.1 ⊓ B.1 = I.1 := le_antisymm h (le_inf hIA hIB)
  rw [mu, this]

theorem mu_mono (A B C D : Afin K) (hC : C ≤ A) (hD : D ≤ B) : mu C D ≤ mu A B := by
  obtain ⟨a, b, -, h1, h2⟩ := ventana2 (conm_inf C D) (conm_inf A B)
  exact dimRel_le h1 h2 (inf_le_inf (le_def.1 hC) (le_def.1 hD))

theorem mu_estricto (A B C D : Afin K) (hC : C ≤ A) (hD : D ≤ B)
    (hE : ∃ E : Afin K, E ≤ A ∧ E ≤ B) (hn : ¬ ∃ E : Afin K, E ≤ C ∧ E ≤ D) :
    mu C D < mu A B := by
  obtain ⟨a, b, -, h1, h2⟩ := ventana2 (conm_inf C D) (conm_inf A B)
  refine dimRel_lt h1 h2 (lt_of_le_of_ne (inf_le_inf (le_def.1 hC) (le_def.1 hD)) fun he => hn ?_)
  obtain ⟨E, hEA, hEB⟩ := hE
  obtain ⟨f, hf, hf0⟩ := E.2.2
  have hfm : f ∈ C.1 ⊓ D.1 := by
    rw [he]; exact Submodule.mem_inf.2 ⟨le_def.1 hEA hf, le_def.1 hEB hf⟩
  exact ⟨⟨C.1 ⊓ D.1, conm_inf C D, f, hfm, hf0⟩, show C.1 ⊓ D.1 ≤ C.1 from inf_le_left,
    show C.1 ⊓ D.1 ≤ D.1 from inf_le_right⟩

theorem mu_par (A B : Afin K) (hn : ¬ ∃ E : Afin K, E ≤ A ∧ E ≤ B) :
    ∃ C D : Afin K, C ≤ A ∧ D ≤ B ∧ dimRel C.1 = mu A B + 1 ∧ dimRel D.1 = mu A B + 1 ∧
      ¬ (∃ E : Afin K, E ≤ C ∧ E ≤ D) ∧ dimRel (C ⊔ D).1 = mu A B + 2 := by
  obtain ⟨a, b, ha, hA, hB⟩ := ventana2 A.2.1 B.2.1
  have hM : Ventana (A.1 ⊓ B.1) a b := hA.inf hB
  have hMH : ∀ g ∈ A.1 ⊓ B.1, g 0 = 0 := by
    intro g hg
    by_contra hg0
    exact hn ⟨⟨A.1 ⊓ B.1, ⟨a, b, hM⟩, g, hg, hg0⟩, show A.1 ⊓ B.1 ≤ A.1 from inf_le_left,
      show A.1 ⊓ B.1 ≤ B.1 from inf_le_right⟩
  obtain ⟨fa, hfa, hfa0⟩ := A.2.2
  obtain ⟨x, hxA, hx, hx0⟩ := afin_window hA ha hfa hfa0
  obtain ⟨fb, hfb, hfb0⟩ := B.2.2
  obtain ⟨y, hyB, hy, hy0⟩ := afin_window hB ha hfb hfb0
  obtain ⟨hvC, hdC⟩ := paso hM hx fun h => hx0 (hMH x h)
  obtain ⟨hvD, hdD⟩ := paso hM hy fun h => hy0 (hMH y h)
  let C : Afin K := ⟨A.1 ⊓ B.1 ⊔ K ∙ x, ⟨a, b, hvC⟩, x,
    Submodule.mem_sup_right (Submodule.mem_span_singleton_self x), hx0⟩
  let D : Afin K := ⟨A.1 ⊓ B.1 ⊔ K ∙ y, ⟨a, b, hvD⟩, y,
    Submodule.mem_sup_right (Submodule.mem_span_singleton_self y), hy0⟩
  have hCA : A.1 ⊓ B.1 ⊔ K ∙ x ≤ A.1 :=
    sup_le inf_le_left ((Submodule.span_singleton_le_iff_mem _ _).2 hxA)
  have hDB : A.1 ⊓ B.1 ⊔ K ∙ y ≤ B.1 :=
    sup_le inf_le_right ((Submodule.span_singleton_le_iff_mem _ _).2 hyB)
  have hCD : (A.1 ⊓ B.1 ⊔ K ∙ x) ⊓ (A.1 ⊓ B.1 ⊔ K ∙ y) = A.1 ⊓ B.1 :=
    le_antisymm (inf_le_inf hCA hDB) (le_inf le_sup_left le_sup_left)
  refine ⟨C, D, hCA, hDB, hdC, hdD, ?_, ?_⟩
  · rintro ⟨X, hXC, hXD⟩
    obtain ⟨g, hg, hg0⟩ := X.2.2
    have : g ∈ A.1 ⊓ B.1 := by
      rw [← hCD]; exact Submodule.mem_inf.2 ⟨le_def.1 hXC hg, le_def.1 hXD hg⟩
    exact hg0 (hMH g this)
  · have := dimRel_modular hvC hvD
    rw [hCD, hdC, hdD] at this
    show dimRel ((A.1 ⊓ B.1 ⊔ K ∙ x) ⊔ (A.1 ⊓ B.1 ⊔ K ∙ y)) = dimRel (A.1 ⊓ B.1) + 2
    omega

/-- El modelo afín es un orden graduado afín. -/
noncomputable instance : RedAfin (Afin K) where
  toRedGraduada := inferInstance
  inf_cond := inf_cond'
  μ := mu
  μ_sup := mu_sup
  μ_inf := mu_inf
  μ_mono := mu_mono
  μ_estricto := mu_estricto
  μ_par := mu_par

end Afin

open Conglomerado EstructuraConglomerado

/-- **El modelo afín cumple el sistema completo de la opción 1.** -/
theorem sistema_afin :
    Ax1 (Afin K) ∧ Ax2O (Afin K) ∧ Ax3O (Afin K) ∧ ModularO (Afin K) ∧ AxDireccion (Afin K) :=
  RedGraduada.sistema_opcion1

/-- **El modelo afín tiene parejas sin `m`**: `S 1` y `S 0 ⊔ ⟨e₀ + e₁⟩` (dos «rectas
paralelas» en la carta afín: se cortan solo dentro de `H`). -/
theorem afin_sin_m : ∃ A B : Afin K, ¬ mExiste A B := by
  have he : Finsupp.single 0 (1 : K) + Finsupp.single 1 1 ∈ S K 2 :=
    add_mem (single_mem_supported K _ (by norm_num [Set.mem_Iio]))
      (single_mem_supported K _ (by norm_num [Set.mem_Iio]))
  have hB : EsAfin (S K 0 ⊔ K ∙ (Finsupp.single 0 (1 : K) + Finsupp.single 1 1)) :=
    ⟨⟨0, 2, by norm_num, le_sup_left,
      sup_le (S_mono (by norm_num)) ((Submodule.span_singleton_le_iff_mem _ _).2 he)⟩,
      _, Submodule.mem_sup_right (Submodule.mem_span_singleton_self _), by simp⟩
  refine ⟨⟨S K 1, S1_afin⟩, ⟨_, hB⟩, fun h => ?_⟩
  obtain ⟨E, hEA, hEB⟩ := RedGraduada.mExiste_iff.1 h
  obtain ⟨g, hg, hg0⟩ := E.2.2
  have hgA : g ∈ S K 1 := Afin.le_def.1 hEA hg
  have hgB := Afin.le_def.1 hEB hg
  obtain ⟨s, hs, t, ht, rfl⟩ := Submodule.mem_sup.1 hgB
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 ht
  have h1 := apply_eq_zero_of_mem_S hgA (le_refl 1)
  have hs0 : s 0 = 0 := apply_eq_zero_of_mem_S hs le_rfl
  have hs1 : s 1 = 0 := apply_eq_zero_of_mem_S hs (by norm_num)
  simp [hs1] at h1
  simp [hs0, h1] at hg0

/-- **Consistencia del sistema completo de la opción 1 con paralelas**: hay un modelo que
cumple Ax1, Ax2O, Ax3O, el axioma modular y el de dirección, y en el que hay parejas sin `m`. -/
theorem consistencia_afin :
    (Ax1 (Afin ℚ) ∧ Ax2O (Afin ℚ) ∧ Ax3O (Afin ℚ) ∧ ModularO (Afin ℚ) ∧ AxDireccion (Afin ℚ)) ∧
      ∃ A B : Afin ℚ, ¬ mExiste A B :=
  ⟨sistema_afin, afin_sin_m⟩

end Sato

end Dimz
