import OrdenFinal.SepVecK
import Orden.Pasch
import Orden.Lineal

/-!
# `Lin K` cumple AxO1 y AxO2 sobre fondos de todo nivel

`Lin K`: subespacios conmensurables de `K^(ℤ)` (el modelo que contiene los `ℝⁿ`/`Kⁿ`, con niveles en
todo `ℤ`). Sobre un fondo `o`, un punto es `o ⊔ ⟨x⟩` y una recta `o ⊔ ⟨x, y⟩`.

**Separación** (`linSep`): `AB // CD` si hay vectores `a ∈ A`, `b ∈ B`, `c ∈ C`, `d ∈ D`,
independientes `a, b` módulo `o = A ⊓ B`, con `c ≡ αa + βb` y `d ≡ γa + δb` (mód `o`) y
`αβγδ < 0`. Es el signo de la razón doble.

* `lin_AxO1`: en cada recta de cada fondo, `linSep` cumple los axiomas de Coxeter.
* `lin_AxO2`: la proyección central conserva `linSep`.
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace OrdenFinal.OK

open Orden

open Resto Resto.Valuado Dimz Dimz.Sato Finsupp

section General

variable {K : Type*} [Field K]

/-! ## Álgebra lineal módulo un subespacio -/

/-- `e, f` independientes módulo `o`. -/
def Indep (o : Submodule K (ℤ →₀ K)) (e f : ℤ →₀ K) : Prop :=
  ∀ α β : K, α • e + β • f ∈ o → α = 0 ∧ β = 0

/-- `x ≡ p e + q f` módulo `o`. -/
def Coord (o : Submodule K (ℤ →₀ K)) (e f x : ℤ →₀ K) (p q : K) : Prop :=
  x - (p • e + q • f) ∈ o

theorem coord_comb {o : Submodule K (ℤ →₀ K)} {e f x y : ℤ →₀ K} {p q r s : K}
    (hx : Coord o e f x p q) (hy : Coord o e f y r s) (α β : K) :
    Coord o e f (α • x + β • y) (α * p + β * r) (α * q + β * s) := by
  unfold Coord at *
  have : α • x + β • y - ((α * p + β * r) • e + (α * q + β * s) • f) =
      α • (x - (p • e + q • f)) + β • (y - (r • e + s • f)) := by module
  rw [this]; exact o.add_mem (o.smul_mem _ hx) (o.smul_mem _ hy)

theorem coord_unique {o : Submodule K (ℤ →₀ K)} {e f x : ℤ →₀ K} {p q p' q' : K}
    (hi : Indep o e f) (h : Coord o e f x p q) (h' : Coord o e f x p' q') : p = p' ∧ q = q' := by
  unfold Coord at *
  have : (p' - p) • e + (q' - q) • f = (x - (p • e + q • f)) - (x - (p' • e + q' • f)) := by
    module
  have hm := hi _ _ (this ▸ o.sub_mem h h')
  exact ⟨(sub_eq_zero.1 hm.1).symm, (sub_eq_zero.1 hm.2).symm⟩

theorem coord_zero {o : Submodule K (ℤ →₀ K)} {e f x : ℤ →₀ K} (h : Coord o e f x 0 0) : x ∈ o := by
  unfold Coord at h; simpa using h

theorem coord_of_mem {o : Submodule K (ℤ →₀ K)} {e f x : ℤ →₀ K} (h : x ∈ o) : Coord o e f x 0 0 := by
  unfold Coord; simpa using h

/-! ## Puntos de `Lin K` -/

theorem lin_le {A B : Lin K} : A ≤ B ↔ A.1 ≤ B.1 := Iff.rfl
theorem lin_sup (A B : Lin K) : (A ⊔ B).1 = A.1 ⊔ B.1 := rfl
theorem lin_inf (A B : Lin K) : (A ⊓ B).1 = A.1 ⊓ B.1 := rfl

theorem conm_span {o X : Lin K} (hoX : o ≤ X) {x : ℤ →₀ K} (hx : x ∈ X.1) :
    Conm (o.1 ⊔ K ∙ x) := by
  obtain ⟨a, b, -, ho, hX⟩ := ventana2 o.2 X.2
  have hoX' : o.1 ≤ X.1 := lin_le.1 hoX
  exact ⟨a, b, ho.1, ho.2.1.trans le_sup_left,
    sup_le (hoX'.trans hX.2.2) ((Submodule.span_singleton_le_iff_mem _ _).2 (hX.2.2 hx))⟩

/-- El objeto `o ⊔ ⟨x⟩`. -/
noncomputable def spanL (o X : Lin K) (hoX : o ≤ X) (x : ℤ →₀ K) (hx : x ∈ X.1) : Lin K :=
  ⟨o.1 ⊔ K ∙ x, conm_span hoX hx⟩

theorem spanL_le (o X : Lin K) (hoX : o ≤ X) (x : ℤ →₀ K) (hx : x ∈ X.1) :
    spanL o X hoX x hx ≤ X :=
  lin_le.2 (show o.1 ⊔ K ∙ x ≤ X.1 from
    sup_le (lin_le.1 hoX) ((Submodule.span_singleton_le_iff_mem _ _).2 hx))

theorem mem_spanL (o X : Lin K) (hoX : o ≤ X) (x : ℤ →₀ K) (hx : x ∈ X.1) :
    x ∈ (spanL o X hoX x hx).1 := Submodule.mem_sup_right (Submodule.mem_span_singleton_self x)

/-- **Un punto sobre `o` es `o ⊔ ⟨x⟩` para todo `x` suyo fuera de `o`.** -/
theorem pto_span {o X : Lin K} (hX : Pto o X) {x : ℤ →₀ K} (hx : x ∈ X.1) (hxo : x ∉ o.1) :
    X.1 = o.1 ⊔ K ∙ x := by
  set Y := spanL o X hX.1 x hx
  have hYX : Y ≤ X := spanL_le o X hX.1 x hx
  have hoY : o ≤ Y := lin_le.2 (show o.1 ≤ o.1 ⊔ K ∙ x from le_sup_left)
  have hne : o ≠ Y := fun e => hxo (e ▸ mem_spanL o X hX.1 x hx)
  have h1 := v_lt_of_lt_of_le hoY hne
  have h2 := v_mono hYX
  have hYX' : Y = X := eq_of_le_v hYX (by rw [hX.2] at h2 ⊢; omega)
  exact (congrArg Subtype.val hYX').symm

/-- Dos vectores de un punto (el primero fuera de `o`) son proporcionales módulo `o`. -/
theorem prop_rep {o X : Lin K} (hX : Pto o X) {x y : ℤ →₀ K} (hx : x ∈ X.1) (hxo : x ∉ o.1)
    (hy : y ∈ X.1) : ∃ t : K, y - t • x ∈ o.1 := by
  rw [pto_span hX hx hxo] at hy
  obtain ⟨s, hs, w, hw, rfl⟩ := Submodule.mem_sup.1 hy
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hw
  exact ⟨t, by simpa using hs⟩

theorem rep_exists {o X : Lin K} (hX : Pto o X) : ∃ x ∈ X.1, x ∉ o.1 := by
  have hne : o ≠ X := by
    intro e
    have h2 := hX.2
    rw [e] at h2
    omega
  have hlt : o.1 < X.1 := lt_of_le_of_ne (lin_le.1 hX.1) (fun e => hne (Subtype.ext e))
  obtain ⟨x, hx, hxo⟩ := exists_mem_notMem_of_lt hlt
  exact ⟨x, hx, hxo⟩

/-- **Todo vector fuera del fondo genera un punto.** -/
theorem spanL_pto {o W : Lin K} (hoW : o ≤ W) {w : ℤ →₀ K} (hw : w ∈ W.1) (hwo : w ∉ o.1) :
    Pto o (spanL o W hoW w hw) := by
  refine ⟨lin_le.2 (show o.1 ≤ o.1 ⊔ K ∙ w from le_sup_left), ?_⟩
  obtain ⟨a, b, -, ho, hW⟩ := ventana2 o.2 W.2
  have hwS : w ∈ S K a ⊔ Wd K a b := by rw [S_sup_Wd ho.1]; exact hW.2.2 hw
  obtain ⟨s, hs, w', hw', rfl⟩ := Submodule.mem_sup.1 hwS
  have hso : s ∈ o.1 := ho.2.1 hs
  have hw'o : w' ∉ o.1 := fun h => hwo (o.1.add_mem hso h)
  have heq : o.1 ⊔ K ∙ (s + w') = o.1 ⊔ K ∙ w' := by
    apply le_antisymm
    · refine sup_le le_sup_left ((Submodule.span_singleton_le_iff_mem _ _).2 ?_)
      exact Submodule.add_mem _ (Submodule.mem_sup_left hso)
        (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
    · refine sup_le le_sup_left ((Submodule.span_singleton_le_iff_mem _ _).2 ?_)
      convert Submodule.sub_mem _
        (Submodule.mem_sup_right (Submodule.mem_span_singleton_self (s + w')))
        (Submodule.mem_sup_left hso) using 1
      abel
  show dimRel (o.1 ⊔ K ∙ (s + w')) = dimRel o.1 + 1
  rw [heq]
  exact (paso ho hw' hw'o).2

theorem pto_of_vec {o W : Lin K} (hoW : o ≤ W) {w : ℤ →₀ K} (hw : w ∈ W.1) (hwo : w ∉ o.1) :
    ∃ X : Lin K, Pto o X ∧ X ≤ W ∧ w ∈ X.1 :=
  ⟨spanL o W hoW w hw, spanL_pto hoW hw hwo, spanL_le o W hoW w hw, mem_spanL o W hoW w hw⟩

/-- Vectores de dos puntos distintos (fuera de `o`) son independientes módulo `o`. -/
theorem indep_of_ne {o A B : Lin K} (hA : Pto o A) (hB : Pto o B) (hAB : A ≠ B) {a b : ℤ →₀ K}
    (ha : a ∈ A.1) (hao : a ∉ o.1) (hb : b ∈ B.1) (hbo : b ∉ o.1) : Indep o.1 a b := by
  intro α β h
  have hinf : (A ⊓ B).1 = o.1 := congrArg Subtype.val (pto_inf hA hB hAB).1
  by_cases hβ : β = 0
  · subst hβ
    refine ⟨?_, rfl⟩
    by_contra hα
    simp only [zero_smul, add_zero] at h
    exact hao (by simpa [hα] using o.1.smul_mem α⁻¹ h)
  · exfalso
    apply hbo
    have hbA : b ∈ A.1 := by
      have : b = β⁻¹ • ((α • a + β • b) - α • a) := by
        rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hβ, one_smul]
      rw [this]
      exact A.1.smul_mem _ (A.1.sub_mem (lin_le.1 hA.1 h) (A.1.smul_mem _ ha))
    rw [← hinf]; exact ⟨hbA, hb⟩

end General

/-! ## Coordenadas en una recta de `Lin K` -/

section Q

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Generan juntos: todo vector de `A ⊔ B` tiene coordenadas respecto de `a, b`. -/
theorem coord_of_two {K : Type*} [Field K] {o A B : Lin K} (hA : Pto o A) (hB : Pto o B)
    {a b : ℤ →₀ K} (ha : a ∈ A.1) (hao : a ∉ o.1) (hb : b ∈ B.1) (hbo : b ∉ o.1) {x : ℤ →₀ K}
    (hx : x ∈ (A ⊔ B).1) : ∃ p q : K, Coord o.1 a b x p q := by
  rw [lin_sup, pto_span hA ha hao, pto_span hB hb hbo] at hx
  obtain ⟨y, hy, w, hw, rfl⟩ := Submodule.mem_sup.1 hx
  obtain ⟨s1, hs1, u1, hu1, rfl⟩ := Submodule.mem_sup.1 hy
  obtain ⟨s2, hs2, u2, hu2, rfl⟩ := Submodule.mem_sup.1 hw
  obtain ⟨p, rfl⟩ := Submodule.mem_span_singleton.1 hu1
  obtain ⟨q, rfl⟩ := Submodule.mem_span_singleton.1 hu2
  refine ⟨p, q, ?_⟩
  unfold Coord
  convert o.1.add_mem hs1 hs2 using 1
  abel

/-- Base de una recta: dos vectores independientes módulo `o` que la generan. -/
def Base (o ℓ : Lin K) (e f : ℤ →₀ K) : Prop :=
  Indep o.1 e f ∧ e ∈ ℓ.1 ∧ f ∈ ℓ.1 ∧ ∀ x ∈ ℓ.1, ∃ p q : K, Coord o.1 e f x p q

theorem base_exists {o ℓ : Lin K} (hℓ : Rec o ℓ) : ∃ e f, Base o ℓ e f := by
  have hoℓ : o ≠ ℓ := by intro h; have := hℓ.2; rw [h] at this; omega
  obtain ⟨e, he, heo⟩ := exists_mem_notMem_of_lt
    (lt_of_le_of_ne (lin_le.1 hℓ.1) (fun h => hoℓ (Subtype.ext h)))
  obtain ⟨E, hE, hEℓ, heE⟩ := pto_of_vec hℓ.1 he heo
  have hEne : E ≠ ℓ := by intro h; have := hE.2; rw [h, hℓ.2] at this; omega
  obtain ⟨f, hf, hfE⟩ := exists_mem_notMem_of_lt
    (lt_of_le_of_ne (lin_le.1 hEℓ) (fun h => hEne (Subtype.ext h)))
  have hfo : f ∉ o.1 := fun h => hfE (lin_le.1 hE.1 h)
  obtain ⟨F, hF, hFℓ, hfF⟩ := pto_of_vec hℓ.1 hf hfo
  have hEF : E ≠ F := fun h => hfE (h ▸ hfF)
  refine ⟨e, f, indep_of_ne hE hF hEF heE heo hfF hfo, he, hf, fun x hx => ?_⟩
  rw [← sup_eq_rec hℓ hE hF hEℓ hFℓ hEF] at hx
  exact coord_of_two hE hF heE heo hfF hfo hx

/-- Representante de un punto fuera del fondo. -/
noncomputable def rep (o X : Lin K) : ℤ →₀ K := by
  classical
  exact if h : ∃ x ∈ X.1, x ∉ o.1 then h.choose else 0

theorem rep_spec {o X : Lin K} (hX : Pto o X) : rep o X ∈ X.1 ∧ rep o X ∉ o.1 := by
  classical
  have h := rep_exists hX
  unfold rep; rw [dif_pos h]; exact h.choose_spec

/-- Coordenadas del representante de `X` respecto de `e, f`. -/
noncomputable def kap (o : Lin K) (e f : ℤ →₀ K) (X : Lin K) : K × K := by
  classical
  exact if h : ∃ p q : K, Coord o.1 e f (rep o X) p q then (h.choose, h.choose_spec.choose) else 0

variable {o ℓ : Lin K} {e f : ℤ →₀ K}

theorem kap_spec (hb : Base o ℓ e f) {X : Lin K} (hX : X ∈ Ptos o ℓ) :
    Coord o.1 e f (rep o X) (kap o e f X).1 (kap o e f X).2 := by
  classical
  have h := hb.2.2.2 _ (lin_le.1 hX.2 (rep_spec hX.1).1)
  unfold kap; rw [dif_pos h]; exact h.choose_spec.choose_spec

theorem kap_inj (hb : Base o ℓ e f) :
    ∀ X ∈ Ptos o ℓ, ∀ Y ∈ Ptos o ℓ, det2 (kap o e f X) (kap o e f Y) = 0 → X = Y := by
  intro X hX Y hY hd
  by_contra hne
  set u := kap o e f X
  set w := kap o e f Y
  have hu : u ≠ 0 := by
    intro h0
    apply (rep_spec hX.1).2
    have := kap_spec hb hX
    rw [show (kap o e f X) = u from rfl, h0] at this
    exact coord_zero this
  obtain ⟨l, μ, hμ, h1, h2⟩ : ∃ l μ : K, μ ≠ 0 ∧ l * u.1 + μ * w.1 = 0 ∧ l * u.2 + μ * w.2 = 0 := by
    unfold det2 at hd
    by_cases h : u.1 = 0
    · have h' : u.2 ≠ 0 := fun h' => hu (Prod.ext h h')
      exact ⟨w.2, -u.2, neg_ne_zero.2 h', by linear_combination hd, by ring⟩
    · exact ⟨w.1, -u.1, neg_ne_zero.2 h, by ring, by linear_combination -hd⟩
  have hz := coord_comb (kap_spec hb hX) (kap_spec hb hY) l μ
  rw [h1, h2] at hz
  have hzo := coord_zero hz
  have hYX : rep o Y ∈ X.1 := by
    have : rep o Y = μ⁻¹ • ((l • rep o X + μ • rep o Y) - l • rep o X) := by
      rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hμ, one_smul]
    rw [this]
    exact X.1.smul_mem _ (X.1.sub_mem (lin_le.1 hX.1.1 hzo) (X.1.smul_mem _ (rep_spec hX.1).1))
  have hinf := congrArg Subtype.val (pto_inf hX.1 hY.1 hne).1
  apply (rep_spec hY.1).2
  rw [← hinf]; exact ⟨hYX, (rep_spec hY.1).1⟩

theorem kap_surj (hℓ : Rec o ℓ) (hb : Base o ℓ e f) :
    ∀ w : K × K, w ≠ 0 → ∃ X ∈ Ptos o ℓ, ∃ t : K, t ≠ 0 ∧ kap o e f X = t • w := by
  intro w hw
  set x := w.1 • e + w.2 • f
  have hxℓ : x ∈ ℓ.1 := ℓ.1.add_mem (ℓ.1.smul_mem _ hb.2.1) (ℓ.1.smul_mem _ hb.2.2.1)
  have hxo : x ∉ o.1 := by
    intro h
    obtain ⟨h1, h2⟩ := hb.1 _ _ h
    exact hw (Prod.ext h1 h2)
  obtain ⟨X, hX, hXℓ, hxX⟩ := pto_of_vec hℓ.1 hxℓ hxo
  obtain ⟨t, ht⟩ := prop_rep hX hxX hxo (rep_spec hX).1
  have hc : Coord o.1 e f (rep o X) (t * w.1) (t * w.2) := by
    unfold Coord
    convert ht using 1
    simp only [x, smul_add, smul_smul]
  obtain ⟨e1, e2⟩ := coord_unique hb.1 (kap_spec hb ⟨hX, hXℓ⟩) hc
  refine ⟨X, ⟨hX, hXℓ⟩, t, ?_, Prod.ext (by simpa using e1) (by simpa using e2)⟩
  rintro rfl
  apply (rep_spec hX).2
  simpa using ht

theorem sepK_sep (hℓ : Rec o ℓ) (hb : Base o ℓ e f) :
    Sep (Ptos o ℓ) (SepK (Ptos o ℓ) (kap o e f)) :=
  sepVec_sep (kap_inj hb) (kap_surj hℓ hb)

end Q

/-! ## La separación de `Lin K` y AxO1 -/

section Sep

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **Separación en `Lin K`** (signo de la razón doble): `AB // CD` si hay `a ∈ A`, `b ∈ B`
independientes módulo `A ⊓ B`, `c ∈ C`, `d ∈ D` con `c ≡ αa + βb`, `d ≡ γa + δb` y `αβγδ < 0`. -/
def linSep (A B C D : Lin K) : Prop :=
  ∃ (a b c d : ℤ →₀ K) (α β γ δ : K), a ∈ A.1 ∧ b ∈ B.1 ∧ c ∈ C.1 ∧ d ∈ D.1 ∧
    Indep (A ⊓ B).1 a b ∧ Coord (A ⊓ B).1 a b c α β ∧ Coord (A ⊓ B).1 a b d γ δ ∧
    α * β * (γ * δ) < 0

variable {o ℓ : Lin K} {e f : ℤ →₀ K}

/-- Coordenadas de un vector cualquiera de un punto: múltiplo de las del representante. -/
theorem coord_de_punto (hb : Base o ℓ e f) {X : Lin K} (hX : X ∈ Ptos o ℓ) {x : ℤ →₀ K}
    (hx : x ∈ X.1) : ∃ t : K, Coord o.1 e f x (t * (kap o e f X).1) (t * (kap o e f X).2) ∧
      (x ∉ o.1 → t ≠ 0) := by
  obtain ⟨t, ht⟩ := prop_rep hX.1 (rep_spec hX.1).1 (rep_spec hX.1).2 hx
  have h := coord_comb (coord_of_mem (e := e) (f := f) ht) (kap_spec hb hX) 1 t
  simp only [one_smul, one_mul, zero_add, sub_add_cancel] at h
  refine ⟨t, h, fun hxo ht0 => hxo ?_⟩
  rw [ht0, zero_smul, sub_zero] at ht; exact ht

theorem ne_of_indep {A B : Lin K} {a b : ℤ →₀ K} (ha : a ∈ A.1) (hi : Indep (A ⊓ B).1 a b) :
    A ≠ B := by
  rintro rfl
  have := hi 1 0 (by rw [inf_idem]; simpa using ha)
  exact one_ne_zero this.1

theorem cramer1 (a1 a2 b1 b2 c1 c2 : K) (h : a1 * b2 - a2 * b1 ≠ 0) :
    1 * c1 + -1 * ((c1 * b2 - c2 * b1) / (a1 * b2 - a2 * b1) * a1 +
      (a1 * c2 - a2 * c1) / (a1 * b2 - a2 * b1) * b1) = 0 := by
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div,
    show (c1 * b2 - c2 * b1) * a1 + (a1 * c2 - a2 * c1) * b1 = c1 * (a1 * b2 - a2 * b1) by ring,
    mul_div_assoc, div_self h]; ring

theorem cramer2 (a1 a2 b1 b2 c1 c2 : K) (h : a1 * b2 - a2 * b1 ≠ 0) :
    1 * c2 + -1 * ((c1 * b2 - c2 * b1) / (a1 * b2 - a2 * b1) * a2 +
      (a1 * c2 - a2 * c1) / (a1 * b2 - a2 * b1) * b2) = 0 := by
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div,
    show (c1 * b2 - c2 * b1) * a2 + (a1 * c2 - a2 * c1) * b2 = c2 * (a1 * b2 - a2 * b1) by ring,
    mul_div_assoc, div_self h]; ring

/-- **Caracterización**: en una recta, `linSep` es la separación por coordenadas. -/
theorem sepEn_iff (hℓ : Rec o ℓ) (hb : Base o ℓ e f) (A B C D : Lin K) :
    SepEn linSep o ℓ A B C D ↔ SepK (Ptos o ℓ) (kap o e f) A B C D := by
  have hS := sepK_sep hℓ hb
  constructor
  · rintro ⟨⟨a, b, c, d, α, β, γ, δ, ha, hb', hc, hd, hi, hcc, hdc, hp⟩, hA, hB, hC, hD⟩
    have hAB := ne_of_indep ha hi
    have hinf : A ⊓ B = o := (pto_inf hA.1 hB.1 hAB).1
    rw [hinf] at hi hcc hdc
    have hao : a ∉ o.1 := fun h => one_ne_zero (hi 1 0 (by simpa using h)).1
    have hbo : b ∉ o.1 := fun h => one_ne_zero (hi 0 1 (by simpa using h)).2
    obtain ⟨lA, hlA, hlA0⟩ := coord_de_punto hb hA ha
    obtain ⟨lB, hlB, hlB0⟩ := coord_de_punto hb hB hb'
    obtain ⟨lC, hlC, -⟩ := coord_de_punto hb hC hc
    obtain ⟨lD, hlD, -⟩ := coord_de_punto hb hD hd
    set ka := kap o e f A; set kb := kap o e f B
    set kc := kap o e f C; set kd := kap o e f D
    -- coordenadas de `c` y `d` por combinación
    have hc' := coord_comb (coord_of_mem (e := e) (f := f) hcc)
      (coord_comb hlA hlB α β) 1 1
    have hd' := coord_comb (coord_of_mem (e := e) (f := f) hdc)
      (coord_comb hlA hlB γ δ) 1 1
    simp only [one_smul, one_mul, zero_add, sub_add_cancel] at hc' hd'
    obtain ⟨c1, c2⟩ := coord_unique hb.1 hlC hc'
    obtain ⟨d1, d2⟩ := coord_unique hb.1 hlD hd'
    have hΔ : det2 ka kb ≠ 0 := fun h => hAB (kap_inj hb A hA B hB h)
    refine ⟨hA, hB, hC, hD, ?_⟩
    have eAC : lC * det2 ka kc = β * lB * det2 ka kb := by
      unfold det2; linear_combination ka.1 * c2 - ka.2 * c1
    have eBD : lD * det2 kb kd = -(γ * lA * det2 ka kb) := by
      unfold det2; linear_combination kb.1 * d2 - kb.2 * d1
    have eAD : lD * det2 ka kd = δ * lB * det2 ka kb := by
      unfold det2; linear_combination ka.1 * d2 - ka.2 * d1
    have eBC : lC * det2 kb kc = -(α * lA * det2 ka kb) := by
      unfold det2; linear_combination kb.1 * c2 - kb.2 * c1
    have key : (lC * lD) ^ 2 * Qsep ka kb kc kd =
        α * β * (γ * δ) * (lA ^ 2 * lB ^ 2 * det2 ka kb ^ 4) := by
      calc (lC * lD) ^ 2 * Qsep ka kb kc kd
          = (lC * det2 ka kc) * (lD * det2 kb kd) * ((lD * det2 ka kd) * (lC * det2 kb kc)) := by
            unfold Qsep; ring
        _ = _ := by rw [eAC, eBD, eAD, eBC]; ring
    have hpos : 0 < lA ^ 2 * lB ^ 2 * det2 ka kb ^ 4 := by
      have := hlA0 hao; have := hlB0 hbo; positivity
    by_contra hq
    push Not at hq
    have : 0 ≤ (lC * lD) ^ 2 * Qsep ka kb kc kd := mul_nonneg (sq_nonneg _) hq
    rw [key] at this
    linarith [mul_neg_of_neg_of_pos hp hpos]
  · intro hK
    obtain ⟨hA, hB, hC, hD, hq⟩ := hK
    have hAB : A ≠ B := (hS.dist ⟨hA, hB, hC, hD, hq⟩).1
    have hinf : A ⊓ B = o := (pto_inf hA.1 hB.1 hAB).1
    set ka := kap o e f A; set kb := kap o e f B
    set kc := kap o e f C; set kd := kap o e f D
    set Δ := det2 ka kb
    have hΔ : Δ ≠ 0 := fun h => hAB (kap_inj hb A hA B hB h)
    refine ⟨⟨rep o A, rep o B, rep o C, rep o D, det2 kc kb / Δ, det2 ka kc / Δ,
      det2 kd kb / Δ, det2 ka kd / Δ, (rep_spec hA.1).1, (rep_spec hB.1).1, (rep_spec hC.1).1,
      (rep_spec hD.1).1, ?_, ?_, ?_, ?_⟩, hA, hB, hC, hD⟩
    · rw [hinf]
      exact indep_of_ne hA.1 hB.1 hAB (rep_spec hA.1).1 (rep_spec hA.1).2 (rep_spec hB.1).1
        (rep_spec hB.1).2
    · rw [hinf]
      have h1 := coord_comb (kap_spec hb hC) (coord_comb (kap_spec hb hA) (kap_spec hb hB)
        (det2 kc kb / Δ) (det2 ka kc / Δ)) 1 (-1)
      have z1 : 1 * kc.1 + -1 * (det2 kc kb / Δ * ka.1 + det2 ka kc / Δ * kb.1) = 0 :=
        cramer1 _ _ _ _ _ _ hΔ
      have z2 : 1 * kc.2 + -1 * (det2 kc kb / Δ * ka.2 + det2 ka kc / Δ * kb.2) = 0 :=
        cramer2 _ _ _ _ _ _ hΔ
      rw [z1, z2] at h1
      have := coord_zero h1
      unfold Coord
      convert this using 1
      module
    · rw [hinf]
      have h1 := coord_comb (kap_spec hb hD) (coord_comb (kap_spec hb hA) (kap_spec hb hB)
        (det2 kd kb / Δ) (det2 ka kd / Δ)) 1 (-1)
      have z1 : 1 * kd.1 + -1 * (det2 kd kb / Δ * ka.1 + det2 ka kd / Δ * kb.1) = 0 :=
        cramer1 _ _ _ _ _ _ hΔ
      have z2 : 1 * kd.2 + -1 * (det2 kd kb / Δ * ka.2 + det2 ka kd / Δ * kb.2) = 0 :=
        cramer2 _ _ _ _ _ _ hΔ
      rw [z1, z2] at h1
      have := coord_zero h1
      unfold Coord
      convert this using 1
      module
    · have e1 : det2 kc kb / Δ * (det2 ka kc / Δ) * (det2 kd kb / Δ * (det2 ka kd / Δ)) =
          Qsep ka kb kc kd / Δ ^ 4 := by
        unfold Qsep; rw [det2_anti kb kc, det2_anti kb kd]; field_simp
      rw [e1]
      exact div_neg_of_neg_of_pos hq (by positivity)

/-- **AxO1 en `Lin K`**: sobre todo fondo, de cualquier nivel, cada recta cumple los axiomas de
separación de Coxeter. -/
theorem lin_AxO1 : AxO1 (α := Lin K) linSep := by
  intro o ℓ hℓ
  obtain ⟨e, f, hb⟩ := base_exists hℓ
  have h : SepEn linSep o ℓ = SepK (Ptos o ℓ) (kap o e f) := by
    funext A B C D; exact propext (sepEn_iff hℓ hb A B C D)
  rw [h]; exact sepK_sep hℓ hb

end Sep

/-! ## AxO2 en `Lin K` -/

section Persp

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- En un plano, una recta y un punto fuera de ella generan el plano. -/
theorem rec_sup_pto {α : Type*} [Lattice α] [Valuado α] {o P m Z : α} (hP : Pla o P)
    (hm : Rec o m) (hmP : m ≤ P) (hZ : Pto o Z) (hZP : Z ≤ P) (hZm : ¬ Z ≤ m) : m ⊔ Z = P := by
  have hle : o ≤ Z ⊓ m := le_inf hZ.1 hm.1
  have hne : Z ⊓ m ≠ Z := fun e => hZm (e ▸ inf_le_right)
  have h1 := v_lt_of_lt_of_le inf_le_left hne
  have h2 := v_mono hle
  have h3 := Valuado.v_mod m Z
  rw [inf_comm] at h3
  have hv : v (m ⊔ Z) = v P := by rw [hZ.2] at h1; rw [hm.2, hZ.2, hP.2] at *; omega
  exact eq_of_le_v (sup_le hmP hZP) hv

/-- **AxO2 en `Lin K`**: la proyección central desde un punto `Z` conserva la separación, sobre
todo fondo y todo nivel. -/
theorem lin_AxO2 : AxO2 (α := Lin K) linSep := by
  intro o P ℓ m Z hP hℓ hm hℓP hmP hZ hZP hZℓ hZm A B C D hs
  obtain ⟨⟨a, b, c, d, α, β, γ, δ, ha, hb, hc, hd, hi, hcc, hdc, hp⟩, hA, hB, hC, hD⟩ := hs
  have hAB := ne_of_indep ha hi
  rw [(pto_inf hA.1 hB.1 hAB).1] at hi hcc hdc
  obtain ⟨z, hzZ, hzo⟩ := rep_exists hZ
  have hZs := pto_span hZ hzZ hzo
  have hmZ := rec_sup_pto hP hm hmP hZ hZP hZm
  -- descomposición `x = y + t z` módulo `o`, con `y ∈ m`
  have dec : ∀ x ∈ ℓ.1, ∃ y ∈ m.1, ∃ t : K, x - y - t • z ∈ o.1 := by
    intro x hx
    have hxP : x ∈ (m ⊔ Z).1 := by rw [hmZ]; exact lin_le.1 hℓP hx
    rw [lin_sup, hZs] at hxP
    obtain ⟨y, hy, w, hw, rfl⟩ := Submodule.mem_sup.1 hxP
    obtain ⟨s, hs, u, hu, rfl⟩ := Submodule.mem_sup.1 hw
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hu
    exact ⟨y, hy, t, by convert hs using 1; abel⟩
  obtain ⟨ya, hya, ta, hra⟩ := dec a (lin_le.1 hA.2 ha)
  obtain ⟨yb, hyb, tb, hrb⟩ := dec b (lin_le.1 hB.2 hb)
  -- independencia de las proyecciones
  have hiy : Indep o.1 ya yb := by
    intro l μ h
    set w := l • a + μ • b
    have hw : w - (l * ta + μ * tb) • z ∈ o.1 := by
      convert o.1.add_mem (o.1.add_mem (o.1.smul_mem l hra) (o.1.smul_mem μ hrb)) h using 1
      simp only [w]; module
    by_cases hwo : w ∈ o.1
    · exact hi l μ hwo
    · exfalso
      have hwℓ : w ∈ ℓ.1 :=
        ℓ.1.add_mem (ℓ.1.smul_mem _ (lin_le.1 hA.2 ha)) (ℓ.1.smul_mem _ (lin_le.1 hB.2 hb))
      have hwZ : w ∈ Z.1 := by
        convert Z.1.add_mem (lin_le.1 hZ.1 hw) (Z.1.smul_mem (l * ta + μ * tb) hzZ) using 1
        abel
      obtain ⟨X, hX, hXℓ, hwX⟩ := pto_of_vec hℓ.1 hwℓ hwo
      have hXZ : X ≤ Z := by
        rw [lin_le, pto_span hX hwX hwo]
        exact sup_le (lin_le.1 hZ.1) ((Submodule.span_singleton_le_iff_mem _ _).2 hwZ)
      exact hZℓ ((pto_eq hX hZ hXZ) ▸ hXℓ)
  have hyao : ya ∉ o.1 := fun h => one_ne_zero (hiy 1 0 (by simpa using h)).1
  -- los puntos proyectados
  have hZX : ∀ {X : Lin K}, X ∈ Ptos o ℓ → Z ≠ X := fun hX e => hZℓ (e ▸ hX.2)
  have πpto : ∀ {X : Lin K}, X ∈ Ptos o ℓ → (Z ⊔ X) ⊓ m ∈ Ptos o m := by
    intro X hX
    have hr := (pto_inf hZ hX.1 (hZX hX)).2
    exact ⟨corte hP hr hm (sup_le hZP (hX.2.trans hℓP)) hmP
      (fun e => hZm (e ▸ le_sup_left)), inf_le_right⟩
  -- pertenencia de un vector `x - r - t z` (con `r ∈ o`) a la proyección de `X`
  have memπ : ∀ {X : Lin K} {x r : ℤ →₀ K} (t : K), X ∈ Ptos o ℓ → x ∈ X.1 → r ∈ o.1 →
      x - r - t • z ∈ m.1 → x - r - t • z ∈ ((Z ⊔ X) ⊓ m).1 := by
    intro X x r t hX hx hr hm'
    refine ⟨?_, hm'⟩
    rw [lin_sup]
    have : x - r - t • z = (x - r) + -(t • z) := by abel
    rw [this, sup_comm]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (X.1.sub_mem hx (lin_le.1 hX.1.1 hr)))
      (Submodule.mem_sup_right (Z.1.neg_mem (Z.1.smul_mem _ hzZ)))
  have hya' : ya ∈ ((Z ⊔ A) ⊓ m).1 := by
    have := memπ ta hA ha hra (by convert hya using 1; abel)
    convert this using 1; abel
  have hyb' : yb ∈ ((Z ⊔ B) ⊓ m).1 := by
    have := memπ tb hB hb hrb (by convert hyb using 1; abel)
    convert this using 1; abel
  have hyc' : α • ya + β • yb ∈ ((Z ⊔ C) ⊓ m).1 := by
    set r := (c - (α • a + β • b)) + α • (a - ya - ta • z) + β • (b - yb - tb • z)
    have hr : r ∈ o.1 := o.1.add_mem (o.1.add_mem hcc (o.1.smul_mem _ hra)) (o.1.smul_mem _ hrb)
    have e : α • ya + β • yb = c - r - (α * ta + β * tb) • z := by simp only [r]; module
    have hin : α • ya + β • yb ∈ m.1 := m.1.add_mem (m.1.smul_mem _ hya) (m.1.smul_mem _ hyb)
    rw [e] at hin ⊢
    exact memπ _ hC hc hr hin
  have hyd' : γ • ya + δ • yb ∈ ((Z ⊔ D) ⊓ m).1 := by
    set r := (d - (γ • a + δ • b)) + γ • (a - ya - ta • z) + δ • (b - yb - tb • z)
    have hr : r ∈ o.1 := o.1.add_mem (o.1.add_mem hdc (o.1.smul_mem _ hra)) (o.1.smul_mem _ hrb)
    have e : γ • ya + δ • yb = d - r - (γ * ta + δ * tb) • z := by simp only [r]; module
    have hin : γ • ya + δ • yb ∈ m.1 := m.1.add_mem (m.1.smul_mem _ hya) (m.1.smul_mem _ hyb)
    rw [e] at hin ⊢
    exact memπ _ hD hd hr hin
  -- las proyecciones de `A` y `B` son distintas, y se cortan en `o`
  have hπAB : (Z ⊔ A) ⊓ m ≠ (Z ⊔ B) ⊓ m := by
    intro e
    rw [← e] at hyb'
    obtain ⟨t, ht⟩ := prop_rep (πpto hA).1 hya' hyao hyb'
    have := hiy (-t) 1 (by convert ht using 1; module)
    exact one_ne_zero this.2
  have hπinf : (Z ⊔ A) ⊓ m ⊓ ((Z ⊔ B) ⊓ m) = o := (pto_inf (πpto hA).1 (πpto hB).1 hπAB).1
  refine ⟨⟨ya, yb, α • ya + β • yb, γ • ya + δ • yb, α, β, γ, δ, hya', hyb', hyc', hyd',
    by rw [hπinf]; exact hiy, ?_, ?_, hp⟩, πpto hA, πpto hB, πpto hC, πpto hD⟩
  · rw [hπinf]; unfold Coord; rw [sub_self]; exact o.1.zero_mem
  · rw [hπinf]; unfold Coord; rw [sub_self]; exact o.1.zero_mem

end Persp

/-! ## Hilbert II en `Lin K`, sobre todo fondo -/

/-- **Pasch (II.4) en `Lin K`**, en toda carta afín de todo plano sobre todo fondo. -/
theorem lin_hilbert_II4 {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {o P h A B C ℓ D : Lin K} (hP : Pla o P) (hh : Rec o h) (hhP : h ≤ P)
    (hA : Afin o P h A) (hB : Afin o P h B) (hC : Afin o P h C) (hnc : ¬ C ≤ A ⊔ B)
    (hℓ : Rec o ℓ) (hℓP : ℓ ≤ P) (hℓh : ℓ ≠ h) (hAℓ : ¬ A ≤ ℓ) (hBℓ : ¬ B ≤ ℓ) (hCℓ : ¬ C ≤ ℓ)
    (hDℓ : D ≤ ℓ) (hD : EntreAf linSep o h A D B) :
    (∃ F, F ≤ ℓ ∧ EntreAf linSep o h A F C) ∨ (∃ E, E ≤ ℓ ∧ EntreAf linSep o h B E C) :=
  hilbert_II4 lin_AxO1 lin_AxO2 hP hh hhP hA hB hC hnc hℓ hℓP hℓh hAℓ hBℓ hCℓ hDℓ hD

end OrdenFinal.OK
