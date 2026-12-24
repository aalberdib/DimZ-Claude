import OrdenCongruenciaKn.Representa

/-!
# Cuándo hay congruencia en `Kⁿ`, y cuál es

* `tieneIIIE_iff`: en dimensión finita `n ≥ 2`, el espacio admite III.1–III.5 si y solo si `K` es
  conmutativo y pitagórico. Es la misma condición que en el plano.
* `congruencia_de_base`: toda congruencia del espacio es la de una base ortonormal.
* `III4_iff`: **desde dimensión 3, el transporte de ángulos ya obliga a que `K` sea pitagórico**: la
  congruencia de una base cumple III.4 si y solo si cumple III.1. En el plano no es así
  (`Coo.sin_transporte`: III.2–III.5 valen sobre todo cuerpo ordenado).
* `no_unicaE`: si hay una congruencia, hay otra distinta.
-/

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false

namespace Congruencia

open Module

section
variable {K : Type*} {V : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup V] [Module K V]

/-- El producto escalar en el que la base `b` es ortonormal. -/
noncomputable def escBase {ι : Type*} [Fintype ι] (b : Basis ι K V) : LinearMap.BilinForm K V :=
  LinearMap.mk₂ K (fun u w => ∑ i, b.repr u i * b.repr w i)
    (fun u u' w => by simp only [map_add, add_apply, add_mul, Finset.sum_add_distrib])
    (fun k u w => by simp only [map_smul, smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum])
    (fun u w w' => by simp only [map_add, add_apply, mul_add, Finset.sum_add_distrib])
    (fun k u w => by
      simp only [map_smul, smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring)

theorem escBase_ap {ι : Type*} [Fintype ι] (b : Basis ι K V) (u w : V) :
    escBase b u w = ∑ i, b.repr u i * b.repr w i := rfl

theorem escBase_escalar {ι : Type*} [Fintype ι] (b : Basis ι K V) : Escalar (escBase b) := by
  refine ⟨fun u w => Finset.sum_congr rfl fun i _ => mul_comm _ _, fun v hv => ?_⟩
  rw [escBase_ap]
  refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg _) fun h => hv ?_
  have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg _).1 h.symm
  apply b.repr.injective
  ext i
  simpa using this i (Finset.mem_univ i)

theorem suma_cuadrados (hp : Pitagorico K) {ι : Type*} (s : Finset ι) (f : ι → K) :
    ∃ z : K, ∑ i ∈ s, f i * f i = z * z := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a s ha ih =>
    obtain ⟨z, hz⟩ := ih
    obtain ⟨w, hw⟩ := hp (f a) z
    exact ⟨w, by rw [Finset.sum_insert ha, hz, hw]⟩

theorem escBase_III (hp : Pitagorico K) {ι : Type*} [Fintype ι] (b : Basis ι K V) :
    HilbertIIIE (Ent K) (PlK K) (segB (escBase b)) (angB (escBase b)) :=
  (escBase_escalar b).metrica_III fun v => suma_cuadrados hp _ _

theorem escBase_base {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι K V) (i j : ι) :
    escBase b (b i) (b j) = if i = j then 1 else 0 := by
  rw [escBase_ap]
  simp only [Basis.repr_self, Finsupp.single_apply]
  simp [eq_comm]

/-- **Base ortonormal** de un producto escalar en el que toda longitud existe. -/
theorem Escalar.base_ortonormal [FiniteDimensional K V] {B : LinearMap.BilinForm K V}
    (hB : Escalar B) (hq : ∀ v, ∃ z, B v v = z * z) :
    ∃ b : Basis (Fin (finrank K V)) K V, B = escBase b := by
  haveI : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  obtain ⟨v, hv⟩ := LinearMap.BilinForm.exists_orthogonal_basis (K := K) (V := V) (B := B) ⟨fun u w => hB.sim u w⟩
  have hz := fun i => hB.raiz hq (v.ne_zero i)
  choose z z0 hz using hz
  let b := v.unitsSMul fun i => Units.mk0 (z i)⁻¹ (inv_ne_zero (z0 i).ne')
  have hb : ∀ i, b i = (z i)⁻¹ • v i := fun i => by
    simp only [b, Basis.unitsSMul_apply]; rfl
  refine ⟨b, ?_⟩
  refine LinearMap.BilinForm.ext_basis b fun i j => ?_
  rw [escBase_base, hb, hb]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  by_cases h : i = j
  · subst h
    have := (z0 i).ne'
    rw [ite_eq_left rfl, hz]; field_simp
  · rw [ite_eq_right h, hv h]; simp

/-- **Desde dimensión 3, III.4 ya pide que el cuerpo sea pitagórico.** Si un producto escalar tiene tres
vectores ortonormales y su congruencia cumple III.2–III.5, toda suma de dos cuadrados es un cuadrado:
se lleva el ángulo de `e₁` y `e₁ + e₂` al plano de `e₃` y `e₁ + t e₂`. -/
theorem Escalar.pitagorico_de_III4 {B : LinearMap.BilinForm K V} (hB : Escalar B) {e f g : V}
    (he : B e e = 1) (hf : B f f = 1) (hg : B g g = 1) (hef : B e f = 0) (heg : B e g = 0)
    (hfg : B f g = 0) (M : SinTransporteE (Ent K) (PlK K) (segB B) (angB B)) : Pitagorico K := by
  have hfe : B f e = 0 := by rw [hB.sim]; exact hef
  have hge : B g e = 0 := by rw [hB.sim]; exact heg
  have hgf : B g f = 0 := by rw [hB.sim]; exact hfg
  have key : ∀ t : K, ∃ z : K, 1 + t * t = z * z := by
    intro t
    have i1 : Ind K e (e + f) := by
      intro x y h
      have h1 := congrArg (B f) h
      have h2 := congrArg (B e) h
      simp only [map_add, map_smul, smul_eq_mul, hef, hfe, hf, he, map_zero] at h1 h2
      constructor <;> linarith
    have i2 : Ind K g (e + t • f) := by
      intro x y h
      have h1 := congrArg (B g) h
      have h2 := congrArg (B e) h
      simp only [map_add, map_smul, smul_eq_mul, hef, hge, hgf, heg, hg, he, map_zero] at h1 h2
      constructor <;> linarith
    obtain ⟨C', ⟨x, k, e0⟩, c1, -, c3, -⟩ := M.III4 (O := 0) (A := 0 + e) (B := 0 + (e + f)) (O' := 0)
      (A' := 0 + g) (C' := 0 + (e + t • f)) (ne_add i1.ne_left) ((nocol_iff i1.ne_left).2 i1)
      (ne_add i2.ne_left) ((nocol_iff i2.ne_left).2 i2)
    simp only [zero_add, sub_zero] at e0
    have hk : k ≠ 0 := by
      rintro rfl
      exact c1 ((col_iff (ne_add i2.ne_left)).2 ⟨x, by rw [e0]; simp⟩)
    unfold angB cosB at c3
    simp only [zero_add, sub_zero] at c3
    have n1 : B e (e + f) = 1 := by simp only [map_add, he, hef, add_zero]
    have n2 : B (e + f) (e + f) = 2 := by
      simp only [map_add, LinearMap.add_apply, he, hef, hfe, hf]; ring
    have n3 : B g C' = x := by
      rw [e0]; simp only [map_add, map_smul, smul_eq_mul, hg, hge, hgf]; ring
    have n4 : B C' C' = x * x + k * k * (1 + t * t) := by
      rw [e0]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hg, hge,
        hgf, heg, hfg, he, hf, hef, hfe]
      ring
    rw [n1, n2, he, hg, n3, n4, abs_one] at c3
    have hkk := mul_self_pos.2 hk
    have htt := mul_self_nonneg t
    have hxx := mul_self_nonneg x
    have pos : 0 < x * x + k * k * (1 + t * t) := by nlinarith [mul_pos hkk (by linarith : 0 < 1 + t * t)]
    have h4 : 2 * (x * |x|) = x * x + k * k * (1 + t * t) := by
      rw [one_mul, one_mul, one_mul, div_eq_div_iff two_ne_zero pos.ne'] at c3; linarith
    have hx : 0 < x := by
      by_contra hx
      push Not at hx
      rw [abs_of_nonpos hx] at h4
      linarith
    rw [abs_of_pos hx] at h4
    refine ⟨x / k, ?_⟩
    rw [div_mul_div_comm, eq_div_iff hkk.ne']; linarith
  intro x y
  by_cases hx : x = 0
  · exact ⟨y, by rw [hx]; ring⟩
  · obtain ⟨z, hz⟩ := key (y / x)
    refine ⟨x * z, ?_⟩
    have : x * x + y * y = x * x * (1 + y / x * (y / x)) := by field_simp
    rw [this, hz]; ring

/-- **III.4 ⟺ III.1 ⟺ pitagórico, en la congruencia de una base de `Kⁿ` con `n ≥ 3`.** -/
theorem III4_iff {n : ℕ} (hn : 3 ≤ n) (b : Basis (Fin n) K V) :
    (SinTransporteE (Ent K) (PlK K) (segB (escBase b)) (angB (escBase b)) ↔ Pitagorico K) ∧
    (HilbertIIIE (Ent K) (PlK K) (segB (escBase b)) (angB (escBase b)) ↔ Pitagorico K) := by
  have h : SinTransporteE (Ent K) (PlK K) (segB (escBase b)) (angB (escBase b)) → Pitagorico K := by
    intro M
    have o := escBase_base b
    refine (escBase_escalar b).pitagorico_de_III4 (e := b ⟨0, by omega⟩) (f := b ⟨1, by omega⟩)
      (g := b ⟨2, by omega⟩) ?_ ?_ ?_ ?_ ?_ ?_ M <;> rw [o] <;> simp
  exact ⟨⟨h, fun hp => (escBase_III hp b).toSinTransporteE⟩,
    ⟨fun M => h M.toSinTransporteE, fun hp => escBase_III hp b⟩⟩

end

/-! ## Sobre un anillo de división ordenado -/

section
variable {K : Type*} {V : Type*} [DivisionRing K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup V] [Module K V]

/-- Producto escalar de coordenadas en la base `b`. -/
noncomputable def escD {ι : Type*} [Fintype ι] (b : Basis ι K V) (u w : V) : K :=
  ∑ i, b.repr u i * b.repr w i

/-- Segmentos iguales en la base `b`: igual suma de cuadrados. -/
noncomputable def segBase {ι : Type*} [Fintype ι] (b : Basis ι K V) (A B C D : V) : Prop :=
  escD b (B - A) (B - A) = escD b (D - C) (D - C)

/-- Ángulos iguales en la base `b`: igual `p |p| / (N(u) N(w))`, con `p` el producto escalar. -/
noncomputable def angBase {ι : Type*} [Fintype ι] (b : Basis ι K V) (A O B A' O' B' : V) : Prop :=
  escD b (A - O) (B - O) * |escD b (A - O) (B - O)| /
      (escD b (A - O) (A - O) * escD b (B - O) (B - O)) =
    escD b (A' - O') (B' - O') * |escD b (A' - O') (B' - O')| /
      (escD b (A' - O') (A' - O') * escD b (B' - O') (B' - O'))

theorem dim2_de_finrank {n : ℕ} (hn : 2 ≤ n) (b : Basis (Fin n) K V) : Dim2 K V := by
  refine ⟨⟨b ⟨0, by omega⟩, b.ne_zero _⟩, fun u hu => ?_⟩
  by_contra hno
  push Not at hno
  have h1 : ∀ w, ∃ k : K, w = k • u := fun w => by
    have := hno w; rw [ind_iff hu] at this; push Not at this; exact this
  obtain ⟨k, hk⟩ := h1 (b ⟨0, by omega⟩)
  obtain ⟨l, hl⟩ := h1 (b ⟨1, by omega⟩)
  have hk0 : k ≠ 0 := by rintro rfl; exact b.ne_zero _ (by rw [hk, zero_smul])
  have h2 : b ⟨1, by omega⟩ = (l * k⁻¹) • b ⟨0, by omega⟩ := by
    rw [hk, smul_smul, mul_assoc, inv_mul_cancel₀ hk0, mul_one, hl]
  have h3 := congrArg (fun v => b.repr v ⟨1, by omega⟩) h2
  simp at h3

/-- La congruencia de una base cumple el grupo III, si `K` es conmutativo y pitagórico. -/
theorem base_III (hc : ∀ s t : K, s * t = t * s) (hp : Pitagorico K) {ι : Type*} [Fintype ι]
    (b : Basis ι K V) : HilbertIIIE (Ent K) (PlK K) (segBase b) (angBase b) := by
  letI : Field K := { ‹DivisionRing K› with mul_comm := hc }
  exact escBase_III hp b

/-- **Toda congruencia de `Kⁿ` es la de una base ortonormal.** -/
theorem congruencia_de_base {n : ℕ} (hn : 2 ≤ n) (b₀ : Basis (Fin n) K V)
    {seg : V → V → V → V → Prop} {ang : V → V → V → V → V → V → Prop}
    (M : HilbertIIIE (Ent K) (PlK K) seg ang) :
    ∃ b : Basis (Fin n) K V,
      (∀ {A B C D : V}, A ≠ B → C ≠ D → (seg A B C D ↔ segBase b A B C D)) ∧
      ∀ {A O D A' O' D' : V}, O ≠ A → ¬ Col (Ent K) O A D → O' ≠ A' → ¬ Col (Ent K) O' A' D' →
        (ang A O D A' O' D' ↔ angBase b A O D A' O' D') := by
  have hV := dim2_de_finrank hn b₀
  letI : Field K := { ‹DivisionRing K› with mul_comm := IIIE.conmutativoE M hV }
  obtain ⟨B, hB, hq, h1, h2⟩ := representacionE M hV
  haveI : FiniteDimensional K V := b₀.finiteDimensional_of_finite
  obtain ⟨b, rfl⟩ := hB.base_ortonormal hq
  have hf : finrank K V = n := by simpa using finrank_eq_card_basis b₀
  refine ⟨b.reindex (finCongr hf), ?_⟩
  have e : ∀ u w, escD (b.reindex (finCongr hf)) u w = escBase b u w := by
    intro u w
    unfold escD
    rw [escBase_ap]
    refine (Equiv.sum_comp (finCongr hf) _).symm.trans (Finset.sum_congr rfl fun i _ => ?_)
    simp
  constructor
  · intro A B C D h h'
    unfold segBase; rw [e, e]; exact h1 h h'
  · intro A O D A' O' D' h h' h3 h4
    unfold angBase; simp only [e]; exact h2 h h' h3 h4

/-- **El grupo III en `Kⁿ`**, `n ≥ 2`: hay congruencia si y solo si `K` es conmutativo y pitagórico. -/
theorem tieneIIIE_iff {n : ℕ} (hn : 2 ≤ n) (b : Basis (Fin n) K V) :
    TieneIIIE (Ent K (V := V)) (PlK K) ↔ (∀ s t : K, s * t = t * s) ∧ Pitagorico K := by
  have hV := dim2_de_finrank hn b
  constructor
  · rintro ⟨seg, ang, M⟩
    exact ⟨IIIE.conmutativoE M hV, IIIE.pitagoricoE M hV⟩
  · rintro ⟨hc, hp⟩
    exact ⟨_, _, base_III hc hp b⟩

/-- Con `K` conmutativo y `n ≥ 3`, III.4 de la congruencia de una base equivale a «pitagórico». -/
theorem III4_base_iff (hc : ∀ s t : K, s * t = t * s) {n : ℕ} (hn : 3 ≤ n) (b : Basis (Fin n) K V) :
    SinTransporteE (Ent K) (PlK K) (segBase b) (angBase b) ↔ Pitagorico K := by
  letI : Field K := { ‹DivisionRing K› with mul_comm := hc }
  exact (III4_iff hn b).1

/-- Si hay una congruencia en `Kⁿ`, hay otra que compara distinto dos segmentos. -/
theorem no_unicaE {n : ℕ} (hn : 2 ≤ n) (b₀ : Basis (Fin n) K V)
    {seg : V → V → V → V → Prop} {ang : V → V → V → V → V → V → Prop}
    (M : HilbertIIIE (Ent K) (PlK K) seg ang) :
    ∃ seg' ang', HilbertIIIE (Ent K) (PlK K) seg' ang' ∧
      ∃ A B C D : V, A ≠ B ∧ C ≠ D ∧ seg A B C D ∧ ¬ seg' A B C D := by
  classical
  have hV := dim2_de_finrank hn b₀
  obtain ⟨b, h1, -⟩ := congruencia_de_base hn b₀ M
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  let b' := b.unitsSMul fun i => if i = i0 then Units.mk0 (2 : K) two_ne_zero else 1
  refine ⟨_, _, base_III (IIIE.conmutativoE M hV) (IIIE.pitagoricoE M hV) b', 0, b i0, 0, b i1,
    (b.ne_zero _).symm, (b.ne_zero _).symm, (h1 (b.ne_zero _).symm (b.ne_zero _).symm).2 ?_, ?_⟩
  · unfold segBase escD
    simp [Finsupp.single_apply]
  · have e0 : b i0 = (2 : K)⁻¹ • b' i0 := by
      simp only [b', Basis.unitsSMul_apply, ite_eq_left]
      rw [Units.smul_def, Units.val_mk0, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
    have e1 : b i1 = b' i1 := by
      simp only [b', Basis.unitsSMul_apply, ite_eq_right h01.symm, one_smul]
    unfold segBase escD
    rw [e0, e1]
    simp only [sub_zero, map_smul, Basis.repr_self, smul_apply, Finsupp.single_apply,
      smul_eq_mul]
    intro h
    simp at h
    norm_num at h

end

end Congruencia
