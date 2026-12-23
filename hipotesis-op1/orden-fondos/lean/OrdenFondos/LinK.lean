import OrdenFondos.Coherencia
import OrdenFinal.ModeloLinK
import Orden.LinNivel

/-!
# `Lin K` con un orden de `K` en cada fondo

`OrdenDe K` es un orden de cuerpo de `K`. Para `σ : Lin K → OrdenDe K`, `sepMixta σ` usa sobre cada
fondo `o` el signo de la razón doble en el orden `σ o`.

* `sepMixta_compatible`: **`sepMixta σ` cumple (O1) y (O2) para toda `σ`**, sin ninguna relación
  entre los órdenes de fondos distintos.
* `sep_signo`: sobre el fondo `o`, `X_0, X_∞` separan a `X_1, X_t` si y solo si `t < 0` en `σ o`:
  la separación recuerda el orden del fondo.
* `linSep_coherente`: con un solo orden, la separación es coherente.
* `sepMixta_coherente_iff`: **`sepMixta σ` es coherente si y solo si `σ` es constante.**
* `linK_amplio`, `linK_coherente_unica`: en `Lin K` una separación coherente queda determinada por
  un solo fondo.
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace OrdenFondos

open Orden OrdenFinal Resto Resto.Valuado Dimz Dimz.Sato Finsupp

variable {K : Type*} [Field K]

/-! ## Geometría de `Lin K` que se usa -/

/-- Por encima de todo fondo hay dos vectores independientes módulo él. -/
theorem dos_vectores (o : Lin K) : ∃ (W : Lin K) (e f : ℤ →₀ K), o ≤ W ∧ e ∈ W.1 ∧ f ∈ W.1 ∧
    OK.Indep o.1 e f := by
  obtain ⟨a, b, hab, h1, h2⟩ := o.2
  refine ⟨⟨S K (b + 2), b, b + 2, ⟨by omega, S_mono (by omega), le_rfl⟩⟩, single b 1,
    single (b + 1) 1, h2.trans (S_mono (by omega)),
    single_mem_supported K _ (Set.mem_Iio.2 (by omega)),
    single_mem_supported K _ (Set.mem_Iio.2 (by omega)), ?_⟩
  intro α β h
  have h' := h2 h
  have e1 := apply_eq_zero_of_mem_S h' (le_refl b)
  have e2 := apply_eq_zero_of_mem_S h' (by omega : b ≤ b + 1)
  constructor
  · simpa [Finsupp.single_apply] using e1
  · simpa [Finsupp.single_apply] using e2

/-- Un punto `Z` sobre `o` que no está en `ℓ` corta a `ℓ` solo en `o`. -/
theorem punto_inf {o ℓ Z : Lin K} (hℓ : Rec o ℓ) (hZ : Pto o Z) (hZℓ : ¬ Z ≤ ℓ) : Z ⊓ ℓ = o := by
  have hle : o ≤ Z ⊓ ℓ := le_inf hZ.1 hℓ.1
  have hne : Z ⊓ ℓ ≠ Z := fun e => hZℓ (e ▸ inf_le_right)
  have h1 := v_lt_of_lt_of_le inf_le_left hne
  have h2 := v_mono hle
  exact (eq_of_le_v hle (by rw [hZ.2] at h1; omega)).symm

theorem lin_escalonado : Escalonado (Lin K) := by
  intro o o' h
  obtain ⟨x, hx, hxo⟩ := exists_mem_notMem_of_lt (Lin.lt_iff.1 h)
  obtain ⟨X, hX, hXo', -⟩ := OK.pto_of_vec h.le hx hxo
  exact ⟨X, hX, hXo'⟩

/-- **`Lin K` es amplio.** -/
theorem linK_amplio : Amplio (Lin K) := by
  have hfuera : ∀ o ℓ Z : Lin K, Rec o ℓ → Pto o Z → ¬ Z ≤ ℓ → Pla o (Z ⊔ ℓ) := by
    intro o ℓ Z hℓ hZ hZℓ
    refine ⟨hZ.1.trans le_sup_left, ?_⟩
    have := Valuado.v_mod Z ℓ
    rw [punto_inf hℓ hZ hZℓ, hZ.2, hℓ.2] at this; omega
  refine ⟨lin_escalonado, ?_, fun o ℓ Z hℓ hZ hZℓ =>
    ⟨Z ⊔ ℓ, hfuera o ℓ Z hℓ hZ hZℓ, le_sup_right, le_sup_left⟩, ?_⟩
  · -- una recta de `P` que evita `Z`
    intro o P Z hP hZ hZP
    have hZne : Z ≠ P := by intro e; have := hZ.2; rw [e, hP.2] at this; omega
    obtain ⟨x, hx, hxZ⟩ := exists_mem_notMem_of_lt (Lin.lt_iff.1 (lt_of_le_of_ne hZP hZne))
    have hxo : x ∉ o.1 := fun h => hxZ (hZ.1 h)
    obtain ⟨X, hX, hXP, hxX⟩ := OK.pto_of_vec hP.1 hx hxo
    have hZX : Z ≠ X := fun e => hxZ (e ▸ hxX)
    have hk := (pto_inf hZ hX hZX).2
    have hkne : Z ⊔ X ≠ P := by intro e; have := hk.2; rw [e, hP.2] at this; omega
    obtain ⟨y, hy, hyk⟩ := exists_mem_notMem_of_lt
      (Lin.lt_iff.1 (lt_of_le_of_ne (sup_le hZP hXP) hkne))
    have hyo : y ∉ o.1 := fun h => hyk (hk.1 h)
    obtain ⟨Y, hY, hYP, hyY⟩ := OK.pto_of_vec hP.1 hy hyo
    have hXY : X ≠ Y := fun e => hyk ((e ▸ le_sup_right : Y ≤ Z ⊔ X) hyY)
    have hℓ := (pto_inf hX hY hXY).2
    refine ⟨X ⊔ Y, hℓ, sup_le hXP hYP, fun h => ?_⟩
    have : X ⊔ Y = Z ⊔ X := by
      rw [sup_comm Z X, sup_eq_rec hℓ hX hZ le_sup_left h hZX.symm]
    exact hyk ((this ▸ le_sup_right : Y ≤ Z ⊔ X) hyY)
  · -- `Z` en `ℓ`: otra recta `m` que evita `Z` y un centro `W` fuera de ambas
    intro o ℓ Z hℓ hZ hZℓ
    have hZne : Z ≠ ℓ := by intro e; have := hZ.2; rw [e, hℓ.2] at this; omega
    obtain ⟨x, hx, hxZ⟩ := exists_mem_notMem_of_lt (Lin.lt_iff.1 (lt_of_le_of_ne hZℓ hZne))
    have hxo : x ∉ o.1 := fun h => hxZ (hZ.1 h)
    obtain ⟨X, hX, hXℓ, hxX⟩ := OK.pto_of_vec hℓ.1 hx hxo
    have hZX : Z ≠ X := fun e => hxZ (e ▸ hxX)
    obtain ⟨V, e, _f, hℓV, heV, -, hi⟩ := dos_vectores ℓ
    have heℓ : e ∉ ℓ.1 := fun h => one_ne_zero (hi 1 0 (by simpa using h)).1
    have heo : e ∉ o.1 := fun h => heℓ (hℓ.1 h)
    obtain ⟨E, hE, hEV, heE⟩ := OK.pto_of_vec (hℓ.1.trans hℓV) heV heo
    have hEℓ : ¬ E ≤ ℓ := fun h => heℓ (h heE)
    have hP := hfuera o ℓ E hℓ hE hEℓ
    obtain ⟨z, hzZ, hzo⟩ := OK.rep_exists hZ
    have hzℓ : z ∈ ℓ.1 := hZℓ hzZ
    have hwP : z + e ∈ (E ⊔ ℓ).1 := Submodule.add_mem _ ((le_sup_right : ℓ ≤ E ⊔ ℓ) hzℓ)
      ((le_sup_left : E ≤ E ⊔ ℓ) heE)
    have hwℓ : z + e ∉ ℓ.1 := fun h => heℓ (by simpa using ℓ.1.sub_mem h hzℓ)
    have hwo : z + e ∉ o.1 := fun h => hwℓ (hℓ.1 h)
    obtain ⟨W, hW, hWP, hwW⟩ := OK.pto_of_vec hP.1 hwP hwo
    have hXE : X ≠ E := fun h => hEℓ (h ▸ hXℓ)
    have hm := (pto_inf hX hE hXE).2
    have hZm : ¬ Z ≤ X ⊔ E := fun h => by
      have : X ⊔ E = ℓ := by
        rw [← sup_eq_rec hm hZ hX h le_sup_left hZX, sup_eq_rec hℓ hZ hX hZℓ hXℓ hZX]
      exact hEℓ (this ▸ le_sup_right)
    refine ⟨E ⊔ ℓ, X ⊔ E, W, hP, hm, le_sup_right, sup_le (hXℓ.trans le_sup_right) le_sup_left,
      hW, hWP, fun h => hwℓ (h hwW), fun h => hZm ?_, hZm⟩
    have hzm : z ∈ (X ⊔ E).1 := by
      have := (X ⊔ E).1.sub_mem (h hwW) ((le_sup_right : E ≤ X ⊔ E) heE)
      simpa using this
    show Z.1 ≤ (X ⊔ E).1
    rw [OK.pto_span hZ hzZ hzo]
    exact sup_le hm.1 ((Submodule.span_singleton_le_iff_mem _ _).2 hzm)

/-! ## Con un solo orden la separación es coherente -/

/-- **La separación por el signo de la razón doble es coherente entre niveles.** -/
theorem linSep_coherente [LinearOrder K] [IsStrictOrderedRing K] :
    Coherente (OK.linSep (K := K)) := by
  intro o P ℓ Z hP hℓ hℓP hZ hZP hZℓ A B C D hs
  obtain ⟨⟨a, b, c, d, α, β, γ, δ, ha, hb, hc, hd, hi, hcc, hdc, hp⟩, hA, hB, hC, hD⟩ := hs
  have hAB := OK.ne_of_indep ha hi
  rw [(pto_inf hA.1 hB.1 hAB).1] at hi hcc hdc
  have q := fun {X} (hX : X ∈ Ptos o ℓ) => pto_subir hℓP hZ hZP hZℓ hX
  have hne : Z ⊔ A ≠ Z ⊔ B := fun e => hAB (subir_inj hP hℓ hℓP hZ hZP hZℓ hA hB e)
  have hinf : (Z ⊔ A) ⊓ (Z ⊔ B) = Z := (pto_inf (q hA).1 (q hB).1 hne).1
  have hZo : ∀ x ∈ o.1, x ∈ Z.1 := fun x hx => hZ.1 hx
  have up : ∀ (X : Lin K) (x : ℤ →₀ K), x ∈ X.1 → x ∈ (Z ⊔ X).1 := fun X x hx =>
    (le_sup_right : X ≤ Z ⊔ X) hx
  refine ⟨⟨a, b, c, d, α, β, γ, δ, up A a ha, up B b hb, up C c hc, up D d hd, ?_, ?_, ?_, hp⟩,
    q hA, q hB, q hC, q hD⟩
  · rw [hinf]
    intro l μ h
    refine hi l μ ?_
    rw [← punto_inf hℓ hZ hZℓ]
    exact ⟨h, ℓ.1.add_mem (ℓ.1.smul_mem _ (hA.2 ha)) (ℓ.1.smul_mem _ (hB.2 hb))⟩
  · rw [hinf]; exact hZo _ hcc
  · rw [hinf]; exact hZo _ hdc

/-! ## La separación recuerda el orden -/

/-- **El signo se lee en la separación**: si `e, f` son independientes módulo `o`, los puntos
`o + ⟨e⟩` y `o + ⟨f⟩` separan a `o + ⟨e + f⟩` y `o + ⟨e + t f⟩` si y solo si `t < 0`. -/
theorem linSep_signo [LinearOrder K] [IsStrictOrderedRing K] {o A B C D : Lin K} {e f : ℤ →₀ K}
    {t : K} (hi : OK.Indep o.1 e f) (hA : Pto o A) (hB : Pto o B) (hC : Pto o C) (hD : Pto o D)
    (ha : e ∈ A.1) (hb : f ∈ B.1) (hc : e + f ∈ C.1) (hd : e + t • f ∈ D.1) :
    OK.linSep A B C D ↔ t < 0 := by
  have heo : e ∉ o.1 := fun h => one_ne_zero (hi 1 0 (by simpa using h)).1
  have hfo : f ∉ o.1 := fun h => one_ne_zero (hi 0 1 (by simpa using h)).2
  have hco : e + f ∉ o.1 := fun h => one_ne_zero (hi 1 1 (by simpa using h)).1
  have hdo : e + t • f ∉ o.1 := fun h => one_ne_zero (hi 1 t (by simpa using h)).1
  have hAB : A ≠ B := by
    rintro rfl
    obtain ⟨s, hs⟩ := OK.prop_rep hA ha heo hb
    have := hi (-s) 1 (by convert hs using 1; module)
    exact one_ne_zero this.2
  have hrec := (pto_inf hA hB hAB).2
  have hinf := (pto_inf hA hB hAB).1
  have eA : e ∈ (A ⊔ B).1 := (le_sup_left : A ≤ A ⊔ B) ha
  have eB : f ∈ (A ⊔ B).1 := (le_sup_right : B ≤ A ⊔ B) hb
  have le_of : ∀ {X : Lin K} {x : ℤ →₀ K}, Pto o X → x ∈ X.1 → x ∉ o.1 → x ∈ (A ⊔ B).1 →
      X ≤ A ⊔ B := by
    intro X x hX hx hxo hxm
    show X.1 ≤ (A ⊔ B).1
    rw [OK.pto_span hX hx hxo]
    exact sup_le hrec.1 ((Submodule.span_singleton_le_iff_mem _ _).2 hxm)
  have mA : A ∈ Ptos o (A ⊔ B) := ⟨hA, le_sup_left⟩
  have mB : B ∈ Ptos o (A ⊔ B) := ⟨hB, le_sup_right⟩
  have mC : C ∈ Ptos o (A ⊔ B) := ⟨hC, le_of hC hc hco ((A ⊔ B).1.add_mem eA eB)⟩
  have mD : D ∈ Ptos o (A ⊔ B) :=
    ⟨hD, le_of hD hd hdo ((A ⊔ B).1.add_mem eA ((A ⊔ B).1.smul_mem _ eB))⟩
  have hS := OK.lin_AxO1 (K := K) o _ hrec
  constructor
  · intro hs
    have hs' : SepEn OK.linSep o (A ⊔ B) A B C D := ⟨hs, mA, mB, mC, mD⟩
    obtain ⟨-, -, hAD, -, -, hCD⟩ := hS.dist hs'
    by_contra ht
    push Not at ht
    rcases ht.eq_or_lt with ht | ht
    · -- `t = 0`: `D = A`
      apply hAD
      rw [← ht, zero_smul, add_zero] at hd
      exact Subtype.ext ((OK.pto_span hA ha heo).trans (OK.pto_span hD hd heo).symm)
    have hAC : A ⊓ C = o := (pto_inf hA hC (hS.dist hs').2.1).1
    have hAD' : A ⊓ D = o := (pto_inf hA hD hAD).1
    rcases lt_trichotomy t 1 with h1 | h1 | h1
    · -- `0 < t < 1`: `A, C` separan a `B, D`
      refine hS.excl hs' ⟨⟨e, e + f, f, e + t • f, -1, 1, 1 - t, t, ha, hc, hb, hd, ?_, ?_, ?_, ?_⟩,
        mA, mC, mB, mD⟩
      · rw [hAC]
        intro l μ h
        obtain ⟨h2, h3⟩ := hi (l + μ) μ (by convert h using 1; module)
        subst h3; exact ⟨by simpa using h2, rfl⟩
      · rw [hAC]; unfold OK.Coord; convert o.1.zero_mem using 1; module
      · rw [hAC]; unfold OK.Coord; convert o.1.zero_mem using 1; module
      · nlinarith
    · -- `t = 1`: `D = C`
      apply hCD
      rw [h1, one_smul] at hd
      exact Subtype.ext ((OK.pto_span hC hc hco).trans (OK.pto_span hD hd hco).symm)
    · -- `1 < t`: `A, D` separan a `B, C`
      have ht0 : t ≠ 0 := ht.ne'
      refine hS.excl' hs' ⟨⟨e, e + t • f, f, e + f, -t⁻¹, t⁻¹, 1 - t⁻¹, t⁻¹, ha, hd, hb, hc,
        ?_, ?_, ?_, ?_⟩, mA, mD, mB, mC⟩
      · rw [hAD']
        intro l μ h
        obtain ⟨h2, h3⟩ := hi (l + μ) (μ * t) (by convert h using 1; module)
        have h4 : μ = 0 := (mul_eq_zero.1 h3).resolve_right ht0
        subst h4; exact ⟨by simpa using h2, rfl⟩
      · rw [hAD']; unfold OK.Coord; convert o.1.zero_mem using 1
        rw [smul_add, smul_smul, inv_mul_cancel₀ ht0]; module
      · rw [hAD']; unfold OK.Coord; convert o.1.zero_mem using 1
        rw [smul_add, smul_smul, inv_mul_cancel₀ ht0]; module
      · have h2 : 0 < t⁻¹ := inv_pos.2 ht
        have h3 : t⁻¹ < 1 := inv_lt_one_of_one_lt₀ h1
        have h4 : 0 < (1 - t⁻¹) * t⁻¹ := mul_pos (by linarith) h2
        nlinarith [mul_pos (mul_pos h2 h2) h4]
  · intro ht
    refine ⟨e, f, e + f, e + t • f, 1, 1, 1, t, ha, hb, hc, hd, ?_, ?_, ?_, by simpa using ht⟩
    · rw [hinf]; exact hi
    · rw [hinf]; unfold OK.Coord; convert o.1.zero_mem using 1; module
    · rw [hinf]; unfold OK.Coord; convert o.1.zero_mem using 1; module

/-! ## Un orden por fondo -/

/-- Un orden de cuerpo de `K`. -/
structure OrdenDe (K : Type*) [Field K] where
  ord : LinearOrder K
  comp : @IsStrictOrderedRing K _ ord.toPartialOrder

/-- `t` es negativo en el orden `r`. -/
def OrdenDe.Neg (r : OrdenDe K) (t : K) : Prop := r.ord.lt t 0

/-- La separación por el signo de la razón doble en el orden `r`. -/
def sepOrd (r : OrdenDe K) : Lin K → Lin K → Lin K → Lin K → Prop :=
  @OK.linSep K _ r.ord

theorem sepOrd_AxO1 (r : OrdenDe K) : AxO1 (sepOrd r) :=
  @OK.lin_AxO1 K _ r.ord r.comp

theorem sepOrd_AxO2 (r : OrdenDe K) : AxO2 (sepOrd r) :=
  @OK.lin_AxO2 K _ r.ord r.comp

theorem sepOrd_coherente (r : OrdenDe K) : Coherente (sepOrd r) :=
  @linSep_coherente K _ r.ord r.comp

/-- Dos órdenes de cuerpo con los mismos negativos son el mismo orden. -/
theorem OrdenDe.lt_iff (r : OrdenDe K) (a b : K) : r.ord.lt a b ↔ r.Neg (a - b) := by
  let _ := r.ord; have _ := r.comp
  exact (sub_neg (a := a) (b := b)).symm

theorem OrdenDe.ext_neg {r s : OrdenDe K} (h : ∀ t, r.Neg t ↔ s.Neg t) : r = s := by
  obtain ⟨ro, rc⟩ := r
  obtain ⟨so, sc⟩ := s
  have : ro = so := LinearOrder.ext_lt fun a b => by
    have := h (a - b)
    rw [← OrdenDe.lt_iff ⟨ro, rc⟩, ← OrdenDe.lt_iff ⟨so, sc⟩] at this
    exact this
  subst this; rfl

/-- **Separación mixta**: sobre cada fondo `o`, el signo de la razón doble en el orden `σ o`. -/
def sepMixta (σ : Lin K → OrdenDe K) : Lin K → Lin K → Lin K → Lin K → Prop := mezcla sepOrd σ

/-- **Órdenes arbitrarios en fondos distintos dan una separación compatible**: `sepMixta σ` cumple
(O1) y (O2) para toda elección `σ` de un orden de `K` por fondo. -/
theorem sepMixta_compatible (σ : Lin K → OrdenDe K) :
    AxO1 (sepMixta σ) ∧ AxO2 (sepMixta σ) :=
  mezcla_compatible sepOrd_AxO1 sepOrd_AxO2 σ

theorem sepEn_sepMixta (σ : Lin K → OrdenDe K) {o ℓ : Lin K} (hℓ : Rec o ℓ) :
    SepEn (sepMixta σ) o ℓ = SepEn (sepOrd (σ o)) o ℓ :=
  sepEn_mezcla sepOrd_AxO1 σ hℓ

/-- **Sobre `o` se lee el signo en el orden `σ o`.** -/
theorem sep_signo (σ : Lin K → OrdenDe K) {o ℓ A B C D : Lin K} {e f : ℤ →₀ K} {t : K}
    (hℓ : Rec o ℓ) (hi : OK.Indep o.1 e f) (hA : A ∈ Ptos o ℓ) (hB : B ∈ Ptos o ℓ)
    (hC : C ∈ Ptos o ℓ) (hD : D ∈ Ptos o ℓ) (ha : e ∈ A.1) (hb : f ∈ B.1) (hc : e + f ∈ C.1)
    (hd : e + t • f ∈ D.1) : SepEn (sepMixta σ) o ℓ A B C D ↔ (σ o).Neg t := by
  rw [sepEn_sepMixta σ hℓ]
  have := @linSep_signo K _ (σ o).ord (σ o).comp o A B C D e f t hi hA.1 hB.1 hC.1 hD.1 ha hb hc hd
  exact ⟨fun h => this.1 h.1, fun h => ⟨this.2 h, hA, hB, hC, hD⟩⟩

/-- Para `Z` sobre `o` hay una recta `ℓ` que no pasa por `Z`, y en ella los puntos `0, ∞, 1, t`:
sobre `o` su separación dice si `t` es negativo en `σ o`, y proyectados sobre `Z`, si `t` es
negativo en `σ Z`. -/
theorem testigo {o Z : Lin K} (hZ : Pto o Z) (t : K) :
    ∃ P ℓ A B C D : Lin K, Pla o P ∧ Rec o ℓ ∧ ℓ ≤ P ∧ Z ≤ P ∧ ¬ Z ≤ ℓ ∧
      A ∈ Ptos o ℓ ∧ B ∈ Ptos o ℓ ∧ C ∈ Ptos o ℓ ∧ D ∈ Ptos o ℓ ∧
      ∀ σ : Lin K → OrdenDe K, (SepEn (sepMixta σ) o ℓ A B C D ↔ (σ o).Neg t) ∧
      (SepEn (sepMixta σ) Z P (Z ⊔ A) (Z ⊔ B) (Z ⊔ C) (Z ⊔ D) ↔ (σ Z).Neg t) := by
  obtain ⟨W, e, f, hZW, he, hf, hi⟩ := dos_vectores Z
  have hio : OK.Indep o.1 e f := fun α β h => hi α β (hZ.1 h)
  have hoW : o ≤ W := hZ.1.trans hZW
  have nz : ∀ α β : K, ¬ (α = 0 ∧ β = 0) → α • e + β • f ∉ Z.1 := fun α β h h' => h (hi α β h')
  have hx : ∀ α β : K, ¬ (α = 0 ∧ β = 0) → ∃ X : Lin K, Pto o X ∧ α • e + β • f ∈ X.1 :=
    fun α β h => by
      obtain ⟨X, h1, -, h2⟩ := OK.pto_of_vec hoW
        (W.1.add_mem (W.1.smul_mem α he) (W.1.smul_mem β hf)) (fun h' => nz α β h (hZ.1 h'))
      exact ⟨X, h1, h2⟩
  obtain ⟨A, hA, ha⟩ := hx 1 0 (by simp)
  obtain ⟨B, hB, hb⟩ := hx 0 1 (by simp)
  obtain ⟨C, hC, hc⟩ := hx 1 1 (by simp)
  obtain ⟨D, hD, hd⟩ := hx 1 t (by simp)
  simp only [one_smul, zero_smul, add_zero, zero_add] at ha hb hc hd
  have hAB : A ≠ B := by
    rintro rfl
    obtain ⟨s, hs⟩ := OK.prop_rep hA ha
      (fun h => one_ne_zero (hio 1 0 (by simpa using h)).1) hb
    exact one_ne_zero (hio (-s) 1 (by convert hs using 1; module)).2
  have hℓ := (pto_inf hA hB hAB).2
  have eA : e ∈ (A ⊔ B).1 := (le_sup_left : A ≤ A ⊔ B) ha
  have eB : f ∈ (A ⊔ B).1 := (le_sup_right : B ≤ A ⊔ B) hb
  have le_of : ∀ {X : Lin K} {x : ℤ →₀ K}, Pto o X → x ∈ X.1 → x ∉ o.1 → x ∈ (A ⊔ B).1 →
      X ≤ A ⊔ B := by
    intro X x hX hx hxo hxm
    show X.1 ≤ (A ⊔ B).1
    rw [OK.pto_span hX hx hxo]
    exact sup_le hℓ.1 ((Submodule.span_singleton_le_iff_mem _ _).2 hxm)
  have mA : A ∈ Ptos o (A ⊔ B) := ⟨hA, le_sup_left⟩
  have mB : B ∈ Ptos o (A ⊔ B) := ⟨hB, le_sup_right⟩
  have mC : C ∈ Ptos o (A ⊔ B) := ⟨hC, le_of hC hc
    (fun h => one_ne_zero (hio 1 1 (by simpa using h)).1) ((A ⊔ B).1.add_mem eA eB)⟩
  have mD : D ∈ Ptos o (A ⊔ B) := ⟨hD, le_of hD hd
    (fun h => one_ne_zero (hio 1 t (by simpa using h)).1)
    ((A ⊔ B).1.add_mem eA ((A ⊔ B).1.smul_mem _ eB))⟩
  -- `Z` no está en `ℓ`
  have hZℓ : ¬ Z ≤ A ⊔ B := by
    intro h
    obtain ⟨z, hz, hzo⟩ := OK.rep_exists hZ
    obtain ⟨p, q, hpq⟩ := OK.coord_of_two hA hB ha
      (fun h => one_ne_zero (hio 1 0 (by simpa using h)).1) hb
      (fun h => one_ne_zero (hio 0 1 (by simpa using h)).2) (h hz)
    have h1 : p • e + q • f ∈ Z.1 := by
      have := Z.1.sub_mem hz (hZ.1 hpq)
      simpa using this
    obtain ⟨rfl, rfl⟩ := hi p q h1
    exact hzo (OK.coord_zero hpq)
  have hP : Pla o (Z ⊔ (A ⊔ B)) := by
    refine ⟨hZ.1.trans le_sup_left, ?_⟩
    have := Valuado.v_mod Z (A ⊔ B)
    rw [punto_inf hℓ hZ hZℓ, hZ.2, hℓ.2] at this; omega
  have q := fun {X} (hX : X ∈ Ptos o (A ⊔ B)) => pto_subir le_sup_right hZ le_sup_left hZℓ hX
  have up : ∀ (X : Lin K) {x : ℤ →₀ K}, x ∈ X.1 → x ∈ (Z ⊔ X).1 := fun X x hx =>
    (le_sup_right : X ≤ Z ⊔ X) hx
  exact ⟨Z ⊔ (A ⊔ B), A ⊔ B, A, B, C, D, hP, hℓ, le_sup_right, le_sup_left, hZℓ, mA, mB, mC, mD,
    fun σ => ⟨sep_signo σ hℓ hio mA mB mC mD ha hb hc hd,
    sep_signo σ (rec_subir hP hZ le_sup_left) hi (q mA) (q mB) (q mC) (q mD) (up A ha) (up B hb)
      (up C hc) (up D hd)⟩⟩

/-- **`sepMixta σ` es coherente si y solo si usa el mismo orden en todos los fondos.** -/
theorem sepMixta_coherente_iff (σ : Lin K → OrdenDe K) :
    Coherente (sepMixta σ) ↔ ∀ o o' : Lin K, σ o = σ o' := by
  constructor
  · intro hc
    have paso1 : ∀ o Z : Lin K, Pto o Z → σ o = σ Z := by
      intro o Z hZ
      refine OrdenDe.ext_neg fun t => ?_
      obtain ⟨P, ℓ, A, B, C, D, hP, hℓ, hℓP, hZP, hZℓ, hA, hB, hC, hD, hw⟩ := testigo hZ t
      obtain ⟨h1, h2⟩ := hw σ
      rw [← h1, ← h2]
      exact coherente_iff_en (sepMixta_compatible σ).1 hc hP hℓ hℓP hZ hZP hZℓ hA hB hC hD
    have cad : ∀ (n : ℕ) (o o' : Lin K), o ≤ o' → v o' = v o + n → σ o = σ o' := by
      intro n
      induction n with
      | zero => intro o o' hle hv; rw [eq_of_le_v hle (by simp [hv])]
      | succ n ih =>
        intro o o' hle hv
        have hlt : o < o' :=
          lt_of_le_of_ne hle (fun e => by rw [e] at hv; push_cast at hv; omega)
        obtain ⟨Z, hZ, hZo'⟩ := lin_escalonado o o' hlt
        exact (paso1 o Z hZ).trans (ih Z o' hZo' (by rw [hv, hZ.2]; push_cast; ring))
    intro o o'
    have a1 := v_mono (le_sup_left : o ≤ o ⊔ o')
    have a2 := v_mono (le_sup_right : o' ≤ o ⊔ o')
    exact (cad (v (o ⊔ o') - v o).toNat o (o ⊔ o') le_sup_left (by omega)).trans
      (cad (v (o ⊔ o') - v o').toNat o' (o ⊔ o') le_sup_right (by omega)).symm
  · intro h o P ℓ Z hP hℓ hℓP hZ hZP hZℓ a b c d hs
    rw [sepEn_sepMixta σ hℓ] at hs
    rw [sepEn_sepMixta σ (rec_subir hP hZ hZP), ← h o Z]
    exact sepOrd_coherente (σ o) o P ℓ Z hP hℓ hℓP hZ hZP hZℓ a b c d hs

/-- **La elección de órdenes se recupera de la separación**: `σ ↦ sepMixta σ` es inyectiva. -/
theorem sepMixta_inj {σ τ : Lin K → OrdenDe K} (h : sepMixta σ = sepMixta τ) : σ = τ := by
  funext o
  refine OrdenDe.ext_neg fun t => ?_
  obtain ⟨W, e, _f, hoW, he, -, hi⟩ := dos_vectores o
  have heo : e ∉ o.1 := fun h => one_ne_zero (hi 1 0 (by simpa using h)).1
  obtain ⟨Z, hZ, -, -⟩ := OK.pto_of_vec hoW he heo
  obtain ⟨P, ℓ, A, B, C, D, -, -, -, -, -, -, -, -, -, hw⟩ := testigo hZ t
  rw [← (hw σ).1, ← (hw τ).1, h]

/-- **En `Lin K`, con `K` cualquiera, una separación coherente queda determinada por un solo
fondo.** -/
theorem linK_coherente_unica {S T : Lin K → Lin K → Lin K → Lin K → Prop} (hS1 : AxO1 S)
    (hS : Coherente S) (hT1 : AxO1 T) (hT : Coherente T) {o : Lin K} (h : IgualEn S T o) :
    ∀ o', IgualEn S T o' :=
  coherente_unica linK_amplio hS1 hS hT1 hT h

end OrdenFondos
