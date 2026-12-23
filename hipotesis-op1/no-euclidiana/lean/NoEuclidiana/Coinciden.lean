import NoEuclidiana.AsintOrden

/-!
# Incidencia y orden coinciden en todo Klein (problema abierto 4)

Sobre todo fondo ideal `F_a` de Klein (`a ≤ 0`), en todo plano `π`, para toda recta `ℓ`, todo
punto `P` de `π` fuera de `ℓ` y toda recta `m` por `P` que no corta a `ℓ`:

* `m` es asintótica a `ℓ` (incidencia) si y solo si es de borde en las no secantes por `P` (orden);
* `m` es ultraparalela a `ℓ` si y solo si es interior;
* y siempre ocurre una de las dos (`klein_coinciden`).

La prueba clasifica el punto común `c` de `ℓ` y `m` (un vector de la parte `≥ a`):
`q(c) > 0` da ultraparalela e interior; `q(c) = 0` da asintótica y borde. Todo sin axiomas nuevos.
-/

set_option linter.style.show false
set_option linter.deprecated false
set_option linter.style.longLine false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Dimz

open Conglomerado EstructuraConglomerado

namespace Sato

open Finsupp Module Orden

/-! ## La forma bilineal -/

theorem Bq_eq_sum {w x : ℤ →₀ ℚ} {s : Finset ℤ} (hw : w.support ⊆ s) (hx : x.support ⊆ s) :
    Bq w x = (∑ i ∈ s, w i * x i) - 2 * w 0 * x 0 := by
  classical
  unfold Bq
  congr 1
  apply Finset.sum_subset (Finset.union_subset hw hx)
  intro i _ hi
  simp only [Finset.mem_union, Finsupp.mem_support_iff, not_or, not_not] at hi
  rw [hi.1, zero_mul]

theorem Bq_comm (w x : ℤ →₀ ℚ) : Bq w x = Bq x w := by
  unfold Bq; rw [Finset.union_comm]; simp_rw [mul_comm (w _)]; ring

theorem Bq_self (w : ℤ →₀ ℚ) : Bq w w = qL w := by
  classical
  rw [Bq_eq_sum (s := w.support) le_rfl le_rfl, qL_eq_sum (s := w.support) le_rfl]
  simp_rw [← sq]; ring

theorem Bq_add_right (w x y : ℤ →₀ ℚ) : Bq w (x + y) = Bq w x + Bq w y := by
  classical
  set s := w.support ∪ x.support ∪ y.support
  have hw : w.support ⊆ s := fun i h => by simp [s, h]
  have hx : x.support ⊆ s := fun i h => by simp [s, h]
  have hy : y.support ⊆ s := fun i h => by simp [s, h]
  have hxy : (x + y).support ⊆ s := Finsupp.support_add.trans (Finset.union_subset hx hy)
  rw [Bq_eq_sum hw hxy, Bq_eq_sum hw hx, Bq_eq_sum hw hy]
  simp only [Finsupp.coe_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring

theorem Bq_smul_right (w x : ℤ →₀ ℚ) (t : ℚ) : Bq w (t • x) = t * Bq w x := by
  classical
  set s := w.support ∪ x.support
  have hw : w.support ⊆ s := Finset.subset_union_left
  have hx : x.support ⊆ s := Finset.subset_union_right
  have htx : (t • x).support ⊆ s := Finsupp.support_smul.trans hx
  rw [Bq_eq_sum hw htx, Bq_eq_sum hw hx]
  simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
  rw [mul_sub, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => by ring
  · ring

theorem Bq_sub_right (w x y : ℤ →₀ ℚ) : Bq w (x - y) = Bq w x - Bq w y := by
  rw [sub_eq_add_neg, Bq_add_right, show -y = (-1 : ℚ) • y by simp, Bq_smul_right]; ring

theorem Bq_zero_right (w : ℤ →₀ ℚ) : Bq w 0 = 0 := by
  have := Bq_smul_right w 0 0; simpa using this

theorem qL_add' (w x : ℤ →₀ ℚ) : qL (w + x) = qL w + 2 * Bq w x + qL x := by
  have := qL_add_smul w x 1; simpa using this

theorem qL_smul' (t : ℚ) (w : ℤ →₀ ℚ) : qL (t • w) = t ^ 2 * qL w := by
  have := qL_add_smul 0 w t
  simp only [zero_add] at this
  rw [this]
  have h0 : qL 0 = 0 := by simp [qL]
  rw [h0, show Bq 0 w = 0 by rw [Bq_comm]; exact Bq_zero_right w]; ring

/-- Si `f 0 = 0`, `q(f)` es una suma de cuadrados. -/
theorem qL_nonneg_of {f : ℤ →₀ ℚ} (h : f 0 = 0) : 0 ≤ qL f := by
  classical
  rw [qL_eq_sum (s := f.support) le_rfl, h]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero]
  exact Finset.sum_nonneg fun i _ => sq_nonneg _

theorem eq_zero_of_qL {f : ℤ →₀ ℚ} (h : f 0 = 0) (hq : qL f = 0) : f = 0 := by
  classical
  rw [qL_eq_sum (s := f.support) le_rfl, h] at hq
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero] at hq
  have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (f i)).1 hq
  ext i
  by_cases hi : i ∈ f.support
  · exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (this i hi)
  · simpa using hi

/-- **Un isótropo no nulo**: lo ortogonal a él es semidefinido, y solo sus múltiplos dan `q = 0`. -/
theorem iso_perp {c z : ℤ →₀ ℚ} (hc : qL c = 0) (hc0 : c ≠ 0) (hz : Bq c z = 0) :
    0 ≤ qL z ∧ (qL z = 0 → ∃ μ : ℚ, z = μ • c) := by
  have c0 : c 0 ≠ 0 := fun h => hc0 (eq_zero_of_qL h hc)
  set μ := z 0 / c 0
  set z' := z - μ • c with hz'
  have z'0 : z' 0 = 0 := by simp [hz', μ, div_mul_cancel₀ _ c0]
  have hB : Bq c z' = 0 := by rw [hz', Bq_sub_right, Bq_smul_right, Bq_self, hc, hz]; ring
  have e : qL z = qL z' := by
    have : z = z' + μ • c := by rw [hz']; abel
    rw [this, qL_add', Bq_smul_right, Bq_comm z' c, hB, qL_smul', hc]; ring
  refine ⟨e ▸ qL_nonneg_of z'0, fun h0 => ⟨μ, ?_⟩⟩
  have := eq_zero_of_qL z'0 (e ▸ h0)
  rw [hz'] at this
  exact sub_eq_zero.1 this

/-- Un isótropo no nulo no es ortogonal a ningún vector temporal. -/
theorem iso_temporal {c y : ℤ →₀ ℚ} (hc : qL c = 0) (hc0 : c ≠ 0) (hy : qL y < 0) :
    Bq c y ≠ 0 := fun h => absurd (iso_perp hc hc0 h).1 (not_le.2 hy)

/-! ## La parte `≥ a` -/

/-- Los vectores con soporte en `[a, ∞)`. -/
def Up (a : ℤ) : Submodule ℚ (ℤ →₀ ℚ) := supported ℚ ℚ (Set.Ici a)

/-- La parte `≥ a` de un vector. -/
noncomputable def ρ (a : ℤ) (g : ℤ →₀ ℚ) : ℤ →₀ ℚ := g.filter (fun i => a ≤ i)

theorem ρ_Up (a : ℤ) (g : ℤ →₀ ℚ) : ρ a g ∈ Up a := by
  rw [Up, mem_supported]
  intro i hi
  simp only [ρ, Finset.mem_coe, Finsupp.mem_support_iff, Finsupp.filter_apply] at hi
  split_ifs at hi with h
  · exact h
  · exact absurd rfl hi

theorem sub_ρ_S (a : ℤ) (g : ℤ →₀ ℚ) : g - ρ a g ∈ S ℚ a := by
  rw [S, mem_supported]
  intro i hi
  simp only [ρ, Finset.mem_coe, Finsupp.mem_support_iff, Finsupp.coe_sub, Pi.sub_apply,
    Finsupp.filter_apply] at hi
  split_ifs at hi with h
  · simp at hi
  · exact not_le.1 h

theorem S_inf_Up {a : ℤ} {f : ℤ →₀ ℚ} (h1 : f ∈ S ℚ a) (h2 : f ∈ Up a) : f = 0 := by
  ext i
  by_contra hne
  have a1 := (mem_supported ℚ f).1 h1 (Finsupp.mem_support_iff.2 hne)
  have a2 := (mem_supported ℚ f).1 h2 (Finsupp.mem_support_iff.2 hne)
  simp only [Set.mem_Iio, Set.mem_Ici] at a1 a2
  exact absurd a1 (not_lt.2 a2)

theorem Bq_S_Up {a : ℤ} {s w : ℤ →₀ ℚ} (hs : s ∈ S ℚ a) (hw : w ∈ Up a) (ha : a ≤ 0) :
    Bq w s = 0 := by
  classical
  rw [Bq_eq_sum (s := w.support ∪ s.support) Finset.subset_union_left Finset.subset_union_right]
  have h0 : s 0 = 0 := apply_eq_zero_of_mem_S hs ha
  rw [h0, mul_zero, sub_zero]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : a ≤ i
  · rw [apply_eq_zero_of_mem_S hs hi, mul_zero]
  · have : w i = 0 := by
      by_contra hne
      have := (mem_supported ℚ w).1 hw (Finsupp.mem_support_iff.2 hne)
      exact hi this
    rw [this, zero_mul]

theorem qL_S_nonneg {a : ℤ} {s : ℤ →₀ ℚ} (hs : s ∈ S ℚ a) (ha : a ≤ 0) : 0 ≤ qL s :=
  qL_nonneg_of (apply_eq_zero_of_mem_S hs ha)

theorem qL_S_add {a : ℤ} (ha : a ≤ 0) {s w : ℤ →₀ ℚ} (hs : s ∈ S ℚ a) (hw : w ∈ Up a) :
    qL (s + w) = qL s + qL w := by
  rw [qL_add', Bq_comm, Bq_S_Up hs hw ha]; ring

theorem qL_ρ_le {a : ℤ} (ha : a ≤ 0) (g : ℤ →₀ ℚ) : qL (ρ a g) ≤ qL g := by
  have e : g = (g - ρ a g) + ρ a g := by abel
  have := qL_S_add ha (sub_ρ_S a g) (ρ_Up a g)
  rw [← e] at this
  rw [this]; linarith [qL_S_nonneg (sub_ρ_S a g) ha]

/-- En `S a + ⟨c⟩` con `c` en la parte `≥ a` y `q(c) ≥ 0` no hay vectores temporales. -/
theorem sin_temporal' {a : ℤ} (ha : a ≤ 0) {c : ℤ →₀ ℚ} (hc : c ∈ Up a) (hq : 0 ≤ qL c)
    {g : ℤ →₀ ℚ} (hg : g ∈ S ℚ a ⊔ ℚ ∙ c) : 0 ≤ qL g := by
  obtain ⟨s, hs, w, hw, rfl⟩ := Submodule.mem_sup.1 hg
  obtain ⟨μ, rfl⟩ := Submodule.mem_span_singleton.1 hw
  rw [qL_S_add ha hs (Submodule.smul_mem _ _ hc), qL_smul']
  have := qL_S_nonneg hs ha
  positivity

theorem no_corta' {a : ℤ} (ha : a ≤ 0) {k n : Klein} {c : ℤ →₀ ℚ} (hc : c ∈ Up a)
    (hq : 0 ≤ qL c) (hkn : k.1 ⊓ n.1 ≤ S ℚ a ⊔ ℚ ∙ c) : ¬ (fondoKlein ha).Corta n k := by
  rintro ⟨p, -, hpn, hpk⟩
  obtain ⟨g, hg, hgΩ⟩ := p.2.2
  have hgn := LinOmega.le_def.1 (RedGraduada.u_iff.1 hpn) hg
  have hgk := LinOmega.le_def.1 (RedGraduada.u_iff.1 hpk) hg
  exact absurd (sin_temporal' ha hc hq (hkn (Submodule.mem_inf.2 ⟨hgk, hgn⟩))) (not_le.2 hgΩ)

/-! ## Dimensiones y objetos -/

theorem paso' {W : Submodule ℚ (ℤ →₀ ℚ)} (hW : Conm W) {x : ℤ →₀ ℚ} (hx : x ∉ W) :
    Conm (W ⊔ ℚ ∙ x) ∧ dimRel (W ⊔ ℚ ∙ x) = dimRel W + 1 := by
  obtain ⟨a0, b0, hv⟩ := hW
  obtain ⟨c, hc⟩ := x.support.bddBelow
  obtain ⟨d, hd⟩ := x.support.bddAbove
  have hv' := hv.ext (min_le_left a0 c) (le_max_left b0 (d + 1))
  have hxW : x ∈ Wd ℚ (min a0 c) (max b0 (d + 1)) := by
    rw [Wd, mem_supported]
    intro i hi
    have h1 := hc hi
    have h2 := hd hi
    simp only [Set.mem_Ico]
    constructor
    · exact (min_le_right _ _).trans h1
    · exact lt_of_lt_of_le (by simpa using Int.lt_add_one_iff.2 h2) (le_max_right _ _)
  obtain ⟨h1, h2⟩ := paso hv' hxW hx
  exact ⟨⟨_, _, h1⟩, h2⟩

theorem conm_S' (a : ℤ) : Conm (S ℚ a) := conm_S a

/-- Un subespacio conmensurable con un vector temporal es un objeto de Klein. -/
theorem mkObj {W : Submodule ℚ (ℤ →₀ ℚ)} (hW : Conm W) {g : ℤ →₀ ℚ} (hg : g ∈ W)
    (hq : qL g < 0) : ∃ X : Klein, X.1 = W := ⟨⟨W, hW, g, hg, hq⟩, rfl⟩

theorem dimRel_eq_of_le {X Y : Submodule ℚ (ℤ →₀ ℚ)} (hX : Conm X) (hY : Conm Y) (h : X ≤ Y)
    (hd : dimRel X = dimRel Y) : X = Y := by
  obtain ⟨a', b, -, h1, h2⟩ := ventana2 hX hY
  exact eq_of_le_dimRel h1 h2 h hd

/-- Un subespacio de nivel `a + 1` que contiene a `S a` es `S a + ⟨c⟩` con `c` en la parte `≥ a`. -/
theorem rep_up {a : ℤ} {L : Submodule ℚ (ℤ →₀ ℚ)} (hL : Conm L) (hSL : S ℚ a ≤ L)
    (dL : dimRel L = a + 1) :
    ∃ c, c ∈ Up a ∧ c ∈ L ∧ c ≠ 0 ∧ c ∉ S ℚ a ∧ L = S ℚ a ⊔ ℚ ∙ c := by
  have hlt : S ℚ a < L := lt_of_le_of_ne hSL fun h => by rw [← h, dimRel_S] at dL; omega
  obtain ⟨g, hgL, hgS⟩ := SetLike.exists_of_lt hlt
  have hcL : ρ a g ∈ L := by
    have := sub_mem hgL (hSL (sub_ρ_S a g)); simpa using this
  have hcS : ρ a g ∉ S ℚ a := fun h => hgS (by
    have := add_mem (sub_ρ_S a g) h; simpa using this)
  have hc0 : ρ a g ≠ 0 := fun h => hcS (h ▸ zero_mem _)
  obtain ⟨hc, hd⟩ := paso' (conm_S a) hcS
  refine ⟨ρ a g, ρ_Up a g, hcL, hc0, hcS,
    (dimRel_eq_of_le hc hL (sup_le hSL ((Submodule.span_singleton_le_iff_mem _ _).2 hcL))
      (by rw [hd, dimRel_S, dL])).symm⟩

/-- Un objeto sobre `F_a` tiene un vector temporal en su parte `≥ a`. -/
theorem temporal_up {a : ℤ} (ha : a ≤ 0) {X : Klein} (hSX : S ℚ a ≤ X.1) :
    ∃ y, y ∈ X.1 ∧ y ∈ Up a ∧ qL y < 0 := by
  obtain ⟨g, hg, hgΩ⟩ := X.2.2
  refine ⟨ρ a g, ?_, ρ_Up a g, lt_of_le_of_lt (qL_ρ_le ha g) hgΩ⟩
  have := sub_mem hg (hSX (sub_ρ_S a g)); simpa using this

/-- Un vector temporal común da un corte sobre `F_a`. -/
theorem corta_de {a : ℤ} (ha : a ≤ 0) {A B : Klein} (hSA : S ℚ a ≤ A.1) (hSB : S ℚ a ≤ B.1)
    {w : ℤ →₀ ℚ} (hwA : w ∈ A.1) (hwB : w ∈ B.1) (hw : qL w < 0) : (fondoKlein ha).Corta A B := by
  obtain ⟨p, hp, hd⟩ := punto_de ha A.2.2 hSA hwA hw
  refine ⟨p, ⟨(mem_fondoKlein ha).2 (by rw [hp]; exact le_sup_left), hd⟩,
    RedGraduada.u_iff.2 (LinOmega.le_def.2 ?_), RedGraduada.u_iff.2 (LinOmega.le_def.2 ?_)⟩
  · rw [hp]; exact sup_le hSA ((Submodule.span_singleton_le_iff_mem _ _).2 hwA)
  · rw [hp]; exact sup_le hSB ((Submodule.span_singleton_le_iff_mem _ _).2 hwB)

theorem corta_symm {a : ℤ} (ha : a ≤ 0) {A B : Klein} (h : (fondoKlein ha).Corta A B) :
    (fondoKlein ha).Corta B A := by
  obtain ⟨p, hp, h1, h2⟩ := h; exact ⟨p, hp, h2, h1⟩

/-- Dos rectas distintas de un plano se cortan en un subespacio de nivel `a + 1`. -/
theorem dim_inf {a : ℤ} {ℓ m π : Klein} (dℓ : dimRel ℓ.1 = a + 2) (dm : dimRel m.1 = a + 2)
    (dπ : dimRel π.1 = a + 3) (hℓπ : ℓ.1 ≤ π.1) (hmπ : m.1 ≤ π.1) (hne : ¬ m.1 ≤ ℓ.1) :
    dimRel (ℓ.1 ⊓ m.1) = a + 1 := by
  obtain ⟨a', b, -, h1, h2⟩ := ventana2 ℓ.2.1 m.2.1
  have hmod := dimRel_modular h1 h2
  have hlt : ℓ.1 < ℓ.1 ⊔ m.1 := lt_of_le_of_ne le_sup_left fun h => hne (h ▸ le_sup_right)
  have d1 := dimRel_lt_of ℓ.2.1 (conm_sup (K := ℚ) ℓ.2.1 m.2.1) hlt
  have d2 := dimRel_le_of (conm_sup (K := ℚ) ℓ.2.1 m.2.1) π.2.1 (sup_le hℓπ hmπ)
  omega

/-! ## Herramientas para el caso general -/

/-- El funcional `B(c, ·)`. -/
noncomputable def BcL (c : ℤ →₀ ℚ) : (ℤ →₀ ℚ) →ₗ[ℚ] ℚ where
  toFun := Bq c
  map_add' := Bq_add_right c
  map_smul' t x := by simp [Bq_smul_right]

theorem mem_ker_BcL {c f : ℤ →₀ ℚ} : f ∈ LinearMap.ker (BcL c) ↔ Bq c f = 0 := by
  simp [BcL]

theorem conm_between {a : ℤ} {W π : Submodule ℚ (ℤ →₀ ℚ)} (hπ : Conm π) (hS : S ℚ a ≤ W)
    (hW : W ≤ π) : Conm W := by
  obtain ⟨a0, b0, hv⟩ := hπ
  exact ⟨min a0 a, b0, (min_le_left _ _).trans hv.1, (S_mono (min_le_right _ _)).trans hS,
    hW.trans hv.2.2⟩

/-- Proyección ortogonal a un vector espacial `c`: no sube `q`. -/
theorem proy_perp {c : ℤ →₀ ℚ} (hc : 0 < qL c) (w : ℤ →₀ ℚ) :
    Bq c (w - (Bq c w / qL c) • c) = 0 ∧ qL (w - (Bq c w / qL c) • c) ≤ qL w := by
  have hne : qL c ≠ 0 := hc.ne'
  constructor
  · rw [Bq_sub_right, Bq_smul_right, Bq_self]; field_simp; ring
  · have e : w - (Bq c w / qL c) • c = w + (-(Bq c w / qL c)) • c := by rw [neg_smul]; abel
    rw [e, qL_add_smul, Bq_comm w c]
    have : 2 * -(Bq c w / qL c) * Bq c w + (-(Bq c w / qL c)) ^ 2 * qL c =
        -(Bq c w ^ 2 / qL c) := by field_simp; ring
    have h2 : 0 ≤ Bq c w ^ 2 / qL c := div_nonneg (sq_nonneg _) hc.le
    linarith

theorem ne_zero_of_neg {y : ℤ →₀ ℚ} (h : qL y < 0) : y ≠ 0 := by
  rintro rfl; simp [qL] at h

theorem notS_of_up {a : ℤ} {y : ℤ →₀ ℚ} (hy : y ∈ Up a) (h0 : y ≠ 0) : y ∉ S ℚ a :=
  fun h => h0 (S_inf_Up h hy)

/-- Hay un punto de `F_a` fuera de cualquier objeto. -/
theorem exterior_gen {a : ℤ} (ha : a ≤ 0) (π : Klein) :
    ∃ O : Klein, (fondoKlein ha).Exterior π O := by
  classical
  obtain ⟨a0, b0, hv⟩ := π.2.1
  set b := max b0 1
  have hb0 : b ≠ 0 := by have := le_max_right b0 1; omega
  set v : ℤ →₀ ℚ := (2 : ℚ) • E 0 + E b
  have vb : v b = 1 := by simp [v, E, Finsupp.single_apply, Ne.symm hb0, hb0]
  have v0 : v 0 = 2 := by simp [v, E, Finsupp.single_apply, Ne.symm hb0, hb0]
  have hs : v.support ⊆ ({0, b} : Finset ℤ) := by
    intro i hi
    rw [Finsupp.mem_support_iff] at hi
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_contra h
    push_neg at h
    apply hi
    simp [v, E, Finsupp.single_apply, h.1, h.2, Ne.symm h.1, Ne.symm h.2]
  have hq : qL v < 0 := by
    rw [qL_eq_sum hs, Finset.sum_pair (Ne.symm hb0), vb, v0]; norm_num
  have hvS : v ∉ S ℚ a := fun h => by
    have := apply_eq_zero_of_mem_S h ha; rw [v0] at this; norm_num at this
  obtain ⟨hc, hd⟩ := paso' (conm_S a) hvS
  obtain ⟨O, hO⟩ := mkObj hc (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)) hq
  refine ⟨O, ⟨(mem_fondoKlein ha).2 (by rw [hO]; exact le_sup_left),
    by show dimRel O.1 = a + 1; rw [hO, hd, dimRel_S]⟩, fun h => ?_⟩
  have hvπ : v ∈ π.1 := LinOmega.le_def.1 (RedGraduada.u_iff.1 h)
    (by rw [hO]; exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
  have := apply_eq_zero_of_mem_S (hv.2.2 hvπ) (le_max_left b0 1)
  rw [vb] at this; norm_num at this

/-! ## Incidencia: todo par de no secantes de un plano -/

section Inc

variable {a : ℤ} (ha : a ≤ 0) {π ℓ m : Klein}
  (hSπ : S ℚ a ≤ π.1) (dπ : dimRel π.1 = a + 3)
  (hSℓ : S ℚ a ≤ ℓ.1) (dℓ : dimRel ℓ.1 = a + 2) (hℓπ : ℓ ≤ π)
  (hSm : S ℚ a ≤ m.1) (dm : dimRel m.1 = a + 2) (hmπ : m ≤ π)
  {c : ℤ →₀ ℚ} (hc : c ∈ Up a) (hc0 : c ≠ 0) (hL : ℓ.1 ⊓ m.1 = S ℚ a ⊔ ℚ ∙ c)
include ha hSπ dπ hSℓ dℓ hℓπ hSm dm hmπ hc hc0 hL

theorem c_mem : c ∈ ℓ.1 ∧ c ∈ m.1 ∧ c ∈ π.1 := by
  have h : c ∈ ℓ.1 ⊓ m.1 := by rw [hL]; exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  exact ⟨(Submodule.mem_inf.1 h).1, (Submodule.mem_inf.1 h).2, LinOmega.le_def.1 hℓπ (Submodule.mem_inf.1 h).1⟩

theorem concurre_gen {O k : Klein} (hO : (fondoKlein ha).Punto O) (hOP : ¬ O ≤ᵤ π)
    (hSk : S ℚ a ≤ k.1) (hkπ : k ≤ π) :
    Fondo.Concurre O ℓ m k ↔ S ℚ a ⊔ ℚ ∙ c ≤ k.1 :=
  concurre_iff ha (paso' (conm_S a) (notS_of_up hc hc0)).1 hO
    (fun h => hOP (RedGraduada.u_iff.2 h)) hSπ hSk hSm hℓπ hmπ hkπ
    (hL ▸ inf_le_left) (hL ▸ inf_le_right) hL.le

/-- **Punto común exterior (`q(c) > 0`)**: desde todo punto exterior hay polar. -/
theorem ultra_gen (hq : 0 < qL c) :
    ∀ O, (fondoKlein ha).Exterior π O → (fondoKlein ha).UltraEn O π ℓ m := by
  rintro O ⟨hO, hOP⟩
  obtain ⟨-, -, hcπ⟩ := c_mem ha hSπ dπ hSℓ dℓ hℓπ hSm dm hmπ hc hc0 hL
  set N := π.1 ⊓ LinearMap.ker (BcL c) with hNdef
  have hSN : S ℚ a ≤ N := le_inf hSπ fun s hs => mem_ker_BcL.2 (Bq_S_Up hs hc ha)
  have hN : Conm N := conm_between π.2.1 hSN inf_le_left
  have projN : ∀ {w}, w ∈ π.1 → w - (Bq c w / qL c) • c ∈ N := fun hw =>
    Submodule.mem_inf.2 ⟨sub_mem hw (Submodule.smul_mem _ _ hcπ), mem_ker_BcL.2 (proy_perp hq _).1⟩
  obtain ⟨y, hyπ, hyq⟩ := π.2.2
  have hwq : qL (y - (Bq c y / qL c) • c) < 0 := lt_of_le_of_lt (proy_perp hq y).2 hyq
  obtain ⟨n, hn⟩ := mkObj hN (projN hyπ) hwq
  have hcN : c ∉ N := fun h => by
    have := mem_ker_BcL.1 (Submodule.mem_inf.1 h).2; rw [Bq_self] at this; linarith
  have hπN : π.1 = N ⊔ ℚ ∙ c := by
    apply le_antisymm
    · intro f hf
      have : f = (f - (Bq c f / qL c) • c) + (Bq c f / qL c) • c := by abel
      rw [this]
      exact add_mem (Submodule.mem_sup_left (projN hf))
        (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))
    · exact sup_le inf_le_left ((Submodule.span_singleton_le_iff_mem _ _).2 hcπ)
  have dN : dimRel N = a + 2 := by
    have := (paso' hN hcN).2; rw [← hπN, dπ] at this; omega
  refine ⟨n, ⟨(mem_fondoKlein ha).2 (by rw [hn]; exact hSN), by show dimRel n.1 = a + 2; rw [hn, dN]⟩,
    RedGraduada.u_iff.2 (LinOmega.le_def.2 (by rw [hn]; exact inf_le_left)), ?_⟩
  intro k hk hkπ hconc
  have hkπ' := RedGraduada.u_iff.1 hkπ
  have hLk := (concurre_gen ha hSπ dπ hSℓ dℓ hℓπ hSm dm hmπ hc hc0 hL hO hOP hk.1 hkπ').1 hconc
  have hck : c ∈ k.1 := hLk (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
  obtain ⟨y', hy'k, hy'q⟩ := k.2.2
  have hw'k : y' - (Bq c y' / qL c) • c ∈ k.1 := sub_mem hy'k (Submodule.smul_mem _ _ hck)
  have hw'n : y' - (Bq c y' / qL c) • c ∈ n.1 := by
    rw [hn]; exact projN (LinOmega.le_def.1 hkπ' hy'k)
  exact corta_de ha (by rw [hn]; exact hSN) hk.1 hw'n hw'k (lt_of_le_of_lt (proy_perp hq y').2 hy'q)

/-- Recta por el punto común `c` y por `r`, con `B(c, r) ≠ 0`. -/
theorem recta_c (hq : qL c = 0) {r : ℤ →₀ ℚ} (hrπ : r ∈ π.1) (hr : Bq c r ≠ 0) :
    ∃ k : Klein, k.1 = S ℚ a ⊔ ℚ ∙ c ⊔ ℚ ∙ r ∧ (fondoKlein ha).Recta k ∧ k ≤ π := by
  obtain ⟨-, -, hcπ⟩ := c_mem ha hSπ dπ hSℓ dℓ hℓπ hSm dm hmπ hc hc0 hL
  obtain ⟨h1, d1⟩ := paso' (conm_S a) (notS_of_up hc hc0)
  have hrL : r ∉ S ℚ a ⊔ ℚ ∙ c := fun h => hr (by
    obtain ⟨s', hs', w, hw, rfl⟩ := Submodule.mem_sup.1 h
    obtain ⟨μ, rfl⟩ := Submodule.mem_span_singleton.1 hw
    rw [Bq_add_right, Bq_S_Up hs' hc ha, Bq_smul_right, Bq_self, hq]; ring)
  obtain ⟨h2, d2⟩ := paso' h1 hrL
  set s : ℚ := -(qL r + 1) / (2 * Bq c r)
  have hneg : qL (r + s • c) < 0 := by
    rw [qL_add_smul, Bq_comm, hq]
    have : 2 * s * Bq c r = -(qL r + 1) := by simp only [s]; field_simp
    nlinarith
  obtain ⟨k, hk⟩ := mkObj h2 (add_mem (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
    (Submodule.smul_mem _ _ (Submodule.mem_sup_left (Submodule.mem_sup_right
      (Submodule.mem_span_singleton_self _))))) hneg
  refine ⟨k, hk, ⟨(mem_fondoKlein ha).2 (by rw [hk]; exact le_sup_left.trans le_sup_left),
    by show dimRel k.1 = a + 2; rw [hk, d2, d1, dimRel_S]; ring⟩, LinOmega.le_def.2 ?_⟩
  rw [hk]
  exact sup_le (sup_le hSπ ((Submodule.span_singleton_le_iff_mem _ _).2 hcπ))
    ((Submodule.span_singleton_le_iff_mem _ _).2 hrπ)

/-- **Punto común en el borde (`q(c) = 0`)**: desde ningún punto exterior hay polar. -/
theorem asint_gen (hq : qL c = 0) :
    ∀ O, (fondoKlein ha).Exterior π O → ¬ (fondoKlein ha).UltraEn O π ℓ m := by
  rintro O ⟨hO, hOP⟩ ⟨n, ⟨hnF, dn⟩, hnπ, hall⟩
  have hSn : S ℚ a ≤ n.1 := hnF
  have dn' : dimRel n.1 = a + 2 := dn
  have hnπ' := LinOmega.le_def.1 (RedGraduada.u_iff.1 hnπ)
  obtain ⟨hcℓ, hcm, hcπ⟩ := c_mem ha hSπ dπ hSℓ dℓ hℓπ hSm dm hmπ hc hc0 hL
  have hLc : Conm (S ℚ a ⊔ ℚ ∙ c) := (paso' (conm_S a) (notS_of_up hc hc0)).1
  have dLc : dimRel (S ℚ a ⊔ ℚ ∙ c) = a + 1 := by
    rw [(paso' (conm_S a) (notS_of_up hc hc0)).2, dimRel_S]
  -- basta una recta `k ⊇ S a + ⟨c⟩` del plano que no corte a `n`
  suffices key : ∃ k : Klein, (fondoKlein ha).Recta k ∧ k ≤ π ∧ S ℚ a ⊔ ℚ ∙ c ≤ k.1 ∧
      ¬ (fondoKlein ha).Corta n k by
    obtain ⟨k, hk, hkπ, hLk, hnc⟩ := key
    exact hnc (hall k hk (RedGraduada.u_iff.2 hkπ)
      ((concurre_gen ha hSπ dπ hSℓ dℓ hℓπ hSm dm hmπ hc hc0 hL hO hOP hk.1 hkπ).2 hLk))
  have mkk := fun {r : ℤ →₀ ℚ} (h1 : r ∈ π.1) (h2 : Bq c r ≠ 0) =>
    recta_c ha hSπ dπ hSℓ dℓ hℓπ hSm dm hmπ hc hc0 hL hq h1 h2
  by_cases hcn : c ∈ n.1
  · have hlt : n.1 < π.1 := lt_of_le_of_ne hnπ' fun h => by rw [h, dπ] at dn'; omega
    obtain ⟨r0, hr0π, hr0n⟩ := SetLike.exists_of_lt hlt
    obtain ⟨y', hy'n, hy'q⟩ := n.2.2
    have hBy' := iso_temporal hq hc0 hy'q
    obtain ⟨r, hrπ, hrn, hr⟩ : ∃ r, r ∈ π.1 ∧ r ∉ n.1 ∧ Bq c r ≠ 0 := by
      by_cases h0 : Bq c r0 = 0
      · refine ⟨r0 + y', add_mem hr0π (hnπ' hy'n), fun h => hr0n ?_, ?_⟩
        · have := sub_mem h hy'n; simpa using this
        · rw [Bq_add_right, h0]; simpa using hBy'
      · exact ⟨r0, hr0π, hr0n, h0⟩
    obtain ⟨k, hk, hkr, hkπ⟩ := mkk hrπ hr
    refine ⟨k, hkr, hkπ, by rw [hk]; exact le_sup_left, no_corta' ha hc (le_of_eq hq.symm) ?_⟩
    exact inter_eq hLc dLc hkr.2 (le_inf (by rw [hk]; exact le_sup_left)
      (sup_le hSn ((Submodule.span_singleton_le_iff_mem _ _).2 hcn)))
      (by rw [hk]; exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)) hrn
  · obtain ⟨y, hyn, hyU, hyq⟩ := temporal_up ha hSn
    have hyS := notS_of_up hyU (ne_zero_of_neg hyq)
    obtain ⟨hM0, dM0⟩ := paso' (conm_S a) hyS
    have hlt : S ℚ a ⊔ ℚ ∙ y < n.1 := lt_of_le_of_ne
      (sup_le hSn ((Submodule.span_singleton_le_iff_mem _ _).2 hyn)) fun h => by
        rw [← h, dM0, dimRel_S] at dn'; omega
    obtain ⟨x0, hx0n, hx0M⟩ := SetLike.exists_of_lt hlt
    set x := ρ a x0
    have hxn : x ∈ n.1 := by have := sub_mem hx0n (hSn (sub_ρ_S a x0)); simpa using this
    have hxM : x ∉ S ℚ a ⊔ ℚ ∙ y := fun h => hx0M (by
      have := add_mem (Submodule.mem_sup_left (sub_ρ_S a x0)) h; rwa [sub_add_cancel] at this)
    have hxU : x ∈ Up a := ρ_Up a x0
    have hBy := iso_temporal hq hc0 hyq
    set z := Bq c y • x - Bq c x • y with hz
    have hzn : z ∈ n.1 := sub_mem (Submodule.smul_mem _ _ hxn) (Submodule.smul_mem _ _ hyn)
    have hzU : z ∈ Up a := sub_mem (Submodule.smul_mem _ _ hxU) (Submodule.smul_mem _ _ hyU)
    have hBz : Bq c z = 0 := by
      rw [hz, Bq_sub_right, Bq_smul_right, Bq_smul_right]; ring
    obtain ⟨hz0, hzeq⟩ := iso_perp hq hc0 hBz
    have hzpos : 0 < qL z := by
      rcases lt_or_eq_of_le hz0 with h | h
      · exact h
      · exfalso
        obtain ⟨μ, hμ⟩ := hzeq h.symm
        by_cases hμ0 : μ = 0
        · apply hxM
          rw [hμ0, zero_smul] at hμ
          have e : Bq c y • x = Bq c x • y := sub_eq_zero.1 (hz ▸ hμ)
          have : x = (Bq c x / Bq c y) • y := by
            rw [div_eq_mul_inv, mul_comm, mul_smul, ← e, smul_smul, inv_mul_cancel₀ hBy, one_smul]
          rw [this]
          exact Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
        · apply hcn
          have : c = μ⁻¹ • z := by rw [hμ, smul_smul, inv_mul_cancel₀ hμ0, one_smul]
          rw [this]; exact Submodule.smul_mem _ _ hzn
    -- `r = z + t y` con `t > 0` chico
    set Q := qL z
    set P' := Bq z y
    set R := qL y
    set K := 2 * |P'| + |R| + Q with hK
    have hK0 : 0 < K := by have := abs_nonneg P'; have := abs_nonneg R; linarith
    set t := Q / (2 * K) with ht
    have ht0 : 0 < t := div_pos hzpos (by linarith)
    have htK : t * K = Q / 2 := by rw [ht]; field_simp
    have ht1 : t ≤ 1 := by
      rw [ht, div_le_one (by linarith)]; have := abs_nonneg P'; have := abs_nonneg R; linarith
    set r := z + t • y with hr
    have hrq : 0 ≤ qL r := by
      rw [hr, qL_add_smul]
      have h1 : -(2 * t * |P'|) ≤ 2 * t * P' := by have := neg_abs_le P'; nlinarith
      have h2 : -(t ^ 2 * |R|) ≤ t ^ 2 * R := by have := neg_abs_le R; nlinarith [sq_nonneg t]
      have h3 : t ^ 2 * |R| ≤ t * |R| := by
        have : t ^ 2 ≤ t := by nlinarith
        exact mul_le_mul_of_nonneg_right this (abs_nonneg R)
      have h4 : t * (2 * |P'| + |R|) = t * K - t * Q := by rw [hK]; ring
      have h5 : 0 ≤ t * Q := mul_nonneg ht0.le hzpos.le
      linarith
    have hBr : Bq c r ≠ 0 := by
      rw [hr, Bq_add_right, hBz, Bq_smul_right, zero_add]; exact mul_ne_zero ht0.ne' hBy
    have hrn : r ∈ n.1 := add_mem hzn (Submodule.smul_mem _ _ hyn)
    have hrU : r ∈ Up a := add_mem hzU (Submodule.smul_mem _ _ hyU)
    have hr0 : r ≠ 0 := fun h => hBr (by rw [h, Bq_zero_right])
    obtain ⟨hMr, dMr⟩ := paso' (conm_S a) (notS_of_up hrU hr0)
    obtain ⟨k, hk, hkr, hkπ⟩ := mkk (hnπ' hrn) hBr
    refine ⟨k, hkr, hkπ, by rw [hk]; exact le_sup_left, no_corta' ha hrU hrq ?_⟩
    exact inter_eq (a := a) hMr (by rw [dMr, dimRel_S]) hkr.2
      (le_inf (by rw [hk]; exact sup_le (le_sup_left.trans le_sup_left) le_sup_right)
        (sup_le hSn ((Submodule.span_singleton_le_iff_mem _ _).2 hrn)))
      (by rw [hk]; exact Submodule.mem_sup_left (Submodule.mem_sup_right
        (Submodule.mem_span_singleton_self _))) hcn

end Inc

/-! ## Orden: el haz de rectas por un punto -/

theorem sup_span_smul {W : Submodule ℚ (ℤ →₀ ℚ)} {x : ℤ →₀ ℚ} {μ : ℚ} (hμ : μ ≠ 0) :
    W ⊔ ℚ ∙ (μ • x) = W ⊔ ℚ ∙ x := by
  rw [Submodule.span_singleton_smul_eq (IsUnit.mk0 μ hμ)]

/-- Si `f ∉ S a + ⟨c⟩` y `β ≠ 0`, entonces `αc + βf ∉ S a + ⟨c⟩`. -/
theorem notin_Sc {a : ℤ} {c f : ℤ →₀ ℚ} (hf : f ∉ S ℚ a ⊔ ℚ ∙ c) {α β : ℚ} (hβ : β ≠ 0) :
    α • c + β • f ∉ S ℚ a ⊔ ℚ ∙ c := fun h => hf (by
  have e : f = β⁻¹ • ((α • c + β • f) - α • c) := by
    rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hβ, one_smul]
  rw [e]
  exact Submodule.smul_mem _ _ (sub_mem h (Submodule.mem_sup_right
    (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))))

theorem indep_cf {a : ℤ} {c f : ℤ →₀ ℚ} (hc0 : c ≠ 0) (hf : f ∉ S ℚ a ⊔ ℚ ∙ c) {α β : ℚ}
    (h : α • c + β • f = 0) : α = 0 ∧ β = 0 := by
  by_cases hβ : β = 0
  · subst hβ; simp at h; exact ⟨h.resolve_right hc0, rfl⟩
  · exact absurd (h ▸ zero_mem _) (notin_Sc hf hβ)

section Ord

variable {a : ℤ} (ha : a ≤ 0) {π ℓ P : Klein}
  (hSπ : S ℚ a ≤ π.1) (dπ : dimRel π.1 = a + 3)
  (hSℓ : S ℚ a ≤ ℓ.1) (dℓ : dimRel ℓ.1 = a + 2) (hℓπ : ℓ ≤ π)
  (hP : (fondoKlein ha).Punto P) (hPπ : P ≤ π) (hPℓ : ¬ P ≤ ℓ)
include ha hSπ dπ hSℓ dℓ hℓπ hP hPπ hPℓ

theorem Pℓ_S : P.1 ⊓ ℓ.1 ≤ S ℚ a := ext_inf ha hP hPℓ hSℓ

theorem dP : dimRel P.1 = a + 1 := hP.2

/-- Coordenadas en el plano `ℓ`: todo vector de `ℓ` en la parte `≥ a` es `αc + βf`. -/
theorem coord_l {c f : ℤ →₀ ℚ} (hcℓ : c ∈ ℓ.1) (hfℓ : f ∈ ℓ.1) (hcU : c ∈ Up a) (hfU : f ∈ Up a)
    (hc0 : c ≠ 0) (hf : f ∉ S ℚ a ⊔ ℚ ∙ c) {x : ℤ →₀ ℚ} (hxℓ : x ∈ ℓ.1) (hxU : x ∈ Up a) :
    ∃ α β : ℚ, x = α • c + β • f := by
  obtain ⟨h1, d1⟩ := paso' (conm_S a) (notS_of_up hcU hc0)
  obtain ⟨h2, d2⟩ := paso' h1 hf
  have hle : S ℚ a ⊔ ℚ ∙ c ⊔ ℚ ∙ f ≤ ℓ.1 := sup_le (sup_le hSℓ
    ((Submodule.span_singleton_le_iff_mem _ _).2 hcℓ)) ((Submodule.span_singleton_le_iff_mem _ _).2 hfℓ)
  have e := dimRel_eq_of_le h2 ℓ.2.1 hle (by rw [d2, d1, dimRel_S, dℓ]; ring)
  rw [← e] at hxℓ
  obtain ⟨s', hs', w, hw, rfl⟩ := Submodule.mem_sup.1 hxℓ
  obtain ⟨s, hs, w', hw', rfl⟩ := Submodule.mem_sup.1 hs'
  obtain ⟨α, rfl⟩ := Submodule.mem_span_singleton.1 hw'
  obtain ⟨β, rfl⟩ := Submodule.mem_span_singleton.1 hw
  refine ⟨α, β, ?_⟩
  have hsU : s ∈ Up a := by
    have : s = (s + α • c + β • f) - α • c - β • f := by abel
    rw [this]
    exact sub_mem (sub_mem hxU (Submodule.smul_mem _ _ hcU)) (Submodule.smul_mem _ _ hfU)
  rw [S_inf_Up hs hsU, zero_add]

/-- Toda recta del haz de `P` corta a `ℓ` (quizá en un punto ideal) en `S a + ⟨x⟩`. -/
theorem pencil_dir {k : Klein} (hk : (fondoKlein ha).Recta k) (hPk : P ≤ k) (hkπ : k ≤ π) :
    ∃ x, x ∈ ℓ.1 ∧ x ∈ Up a ∧ x ≠ 0 ∧ k.1 = P.1 ⊔ ℚ ∙ x ∧ k.1 ⊓ ℓ.1 = S ℚ a ⊔ ℚ ∙ x := by
  have hPk' := LinOmega.le_def.1 hPk
  have hne : ¬ k.1 ≤ ℓ.1 := fun h => hPℓ (LinOmega.le_def.2 (hPk'.trans h))
  have d := dim_inf dℓ hk.2 dπ (LinOmega.le_def.1 hℓπ) (LinOmega.le_def.1 hkπ) hne
  obtain ⟨x, hxU, hxL, hx0, hxS, hL⟩ := rep_up (LinOmega.conm_inf ℓ k)
    (le_inf hSℓ hk.1) d
  have hxℓ := (Submodule.mem_inf.1 hxL).1
  have hxk := (Submodule.mem_inf.1 hxL).2
  have hxP : x ∉ P.1 := fun h =>
    hxS (Pℓ_S ha hSπ dπ hSℓ dℓ hℓπ hP hPπ hPℓ (Submodule.mem_inf.2 ⟨h, hxℓ⟩))
  obtain ⟨h1, d1⟩ := paso' P.2.1 hxP
  refine ⟨x, hxℓ, hxU, hx0, (dimRel_eq_of_le h1 k.2.1 (sup_le hPk'
    ((Submodule.span_singleton_le_iff_mem _ _).2 hxk))
    (by rw [d1, dP ha hSπ dπ hSℓ dℓ hℓπ hP hPπ hPℓ, show dimRel k.1 = a + 2 from hk.2]; ring)).symm,
    by rw [inf_comm, hL]⟩

/-- Una recta del haz es secante si y solo si su punto en `ℓ` es temporal. -/
theorem secante_iff {k : Klein} (hSk : S ℚ a ≤ k.1) {x : ℤ →₀ ℚ} (hxU : x ∈ Up a)
    (hx : k.1 ⊓ ℓ.1 = S ℚ a ⊔ ℚ ∙ x) : (fondoKlein ha).Corta k ℓ ↔ qL x < 0 := by
  have hxkℓ : x ∈ k.1 ⊓ ℓ.1 := by
    rw [hx]; exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  constructor
  · intro hc
    by_contra hq
    push_neg at hq
    exact no_corta' (k := k) (n := ℓ) ha hxU hq hx.le (corta_symm ha hc)
  · intro hq
    exact corta_de ha hSk hSℓ (Submodule.mem_inf.1 hxkℓ).1 (Submodule.mem_inf.1 hxkℓ).2 hq

/-- La recta del haz por el punto `x` de `ℓ`. -/
theorem line_of {x : ℤ →₀ ℚ} (hxℓ : x ∈ ℓ.1) (hxU : x ∈ Up a) (hx0 : x ≠ 0) :
    ∃ k : Klein, k.1 = P.1 ⊔ ℚ ∙ x ∧ (fondoKlein ha).Recta k ∧ P ≤ k ∧ k ≤ π ∧
      k.1 ⊓ ℓ.1 = S ℚ a ⊔ ℚ ∙ x := by
  have hxS := notS_of_up hxU hx0
  have hxP : x ∉ P.1 := fun h =>
    hxS (Pℓ_S ha hSπ dπ hSℓ dℓ hℓπ hP hPπ hPℓ (Submodule.mem_inf.2 ⟨h, hxℓ⟩))
  obtain ⟨h1, d1⟩ := paso' P.2.1 hxP
  obtain ⟨g, hgP, hgq⟩ := P.2.2
  obtain ⟨k, hk⟩ := mkObj h1 (Submodule.mem_sup_left hgP) hgq
  have hSP : S ℚ a ≤ P.1 := hP.1
  have dk : dimRel k.1 = a + 2 := by rw [hk, d1, dP ha hSπ dπ hSℓ dℓ hℓπ hP hPπ hPℓ]; ring
  have hSk : S ℚ a ≤ k.1 := by rw [hk]; exact hSP.trans le_sup_left
  obtain ⟨p, -, hpP, -, hpS, hPp⟩ := rep_up P.2.1 hSP (dP ha hSπ dπ hSℓ dℓ hℓπ hP hPπ hPℓ)
  have hpℓ : p ∉ ℓ.1 := fun h => hPℓ (LinOmega.le_def.2 (by
    rw [hPp]; exact sup_le hSℓ ((Submodule.span_singleton_le_iff_mem _ _).2 h)))
  obtain ⟨hMc, dMc⟩ := paso' (conm_S a) hxS
  have hkπ : k.1 ≤ π.1 := by
    rw [hk]
    exact sup_le (LinOmega.le_def.1 hPπ)
      ((Submodule.span_singleton_le_iff_mem _ _).2 (LinOmega.le_def.1 hℓπ hxℓ))
  have hPk : P.1 ≤ k.1 := by rw [hk]; exact le_sup_left
  refine ⟨k, hk, ⟨(mem_fondoKlein ha).2 hSk, dk⟩, LinOmega.le_def.2 hPk,
    LinOmega.le_def.2 hkπ, ?_⟩
  apply le_antisymm
  · exact inter_eq (a := a) hMc (by rw [dMc, dimRel_S]) dk
      (le_inf (by rw [hk]; exact sup_le (hSP.trans le_sup_left) le_sup_right)
        (sup_le hSℓ ((Submodule.span_singleton_le_iff_mem _ _).2 hxℓ)))
      (by rw [hk]; exact Submodule.mem_sup_left hpP) hpℓ
  · exact le_inf (by rw [hk]; exact sup_le (hSP.trans le_sup_left) le_sup_right)
      (sup_le hSℓ ((Submodule.span_singleton_le_iff_mem _ _).2 hxℓ))

theorem rec_gen : Rec (toLin P) (toLin π) := by
  refine ⟨show P.1 ≤ π.1 from LinOmega.le_def.1 hPπ, ?_⟩
  show dimRel π.1 = dimRel P.1 + 2
  rw [dπ, dP ha hSπ dπ hSℓ dℓ hℓπ hP hPπ hPℓ]; ring

theorem mem_gen {X : Klein} (hr : (fondoKlein ha).Recta X) (hPX : P ≤ X) (hXπ : X ≤ π) :
    toLin X ∈ Ptos (toLin P) (toLin π) := by
  refine ⟨⟨LinOmega.le_def.1 hPX, ?_⟩, LinOmega.le_def.1 hXπ⟩
  show dimRel X.1 = dimRel P.1 + 1
  rw [show dimRel X.1 = a + 2 from hr.2, dP ha hSπ dπ hSℓ dℓ hℓπ hP hPπ hPℓ]; ring

/-- **Criterio de separación en el haz de `P`**, con coordenadas en `ℓ`. -/
theorem kSep_gen {A B C D : Klein} {xa xb xc xd : ℤ →₀ ℚ}
    (hA : A.1 = P.1 ⊔ ℚ ∙ xa) (hB : B.1 = P.1 ⊔ ℚ ∙ xb) (hxc : xc ∈ C.1) (hxd : xd ∈ D.1)
    (haℓ : xa ∈ ℓ.1) (hbℓ : xb ∈ ℓ.1) (haU : xa ∈ Up a) (hbU : xb ∈ Up a)
    (hind : ∀ α β : ℚ, α • xa + β • xb = 0 → α = 0 ∧ β = 0)
    {α β γ δ : ℚ} (hc : xc = α • xa + β • xb) (hd : xd = γ • xa + δ • xb)
    (hs : α * β * (γ * δ) < 0) : kSep A B C D := by
  have hPℓ' := Pℓ_S ha hSπ dπ hSℓ dℓ hℓπ hP hPπ hPℓ
  -- `A ⊓ B ≤ P`
  have hAB : A.1 ⊓ B.1 ≤ P.1 := by
    intro g hg
    rw [hA, hB] at hg
    obtain ⟨hg1, hg2⟩ := Submodule.mem_inf.1 hg
    obtain ⟨p1, hp1, w1, hw1, rfl⟩ := Submodule.mem_sup.1 hg1
    obtain ⟨l1, rfl⟩ := Submodule.mem_span_singleton.1 hw1
    obtain ⟨p2, hp2, w2, hw2, he⟩ := Submodule.mem_sup.1 hg2
    obtain ⟨l2, rfl⟩ := Submodule.mem_span_singleton.1 hw2
    have hmem : l1 • xa + (-l2) • xb ∈ P.1 := by
      have : l1 • xa + (-l2) • xb = p2 - p1 := by
        calc l1 • xa + (-l2) • xb = (p1 + l1 • xa) - p1 - l2 • xb := by rw [neg_smul]; abel
          _ = (p2 + l2 • xb) - p1 - l2 • xb := by rw [← he]
          _ = p2 - p1 := by abel
      rw [this]; exact sub_mem hp2 hp1
    have hℓ' : l1 • xa + (-l2) • xb ∈ ℓ.1 :=
      add_mem (Submodule.smul_mem _ _ haℓ) (Submodule.smul_mem _ _ hbℓ)
    have hU' : l1 • xa + (-l2) • xb ∈ Up a :=
      add_mem (Submodule.smul_mem _ _ haU) (Submodule.smul_mem _ _ hbU)
    have h0 := S_inf_Up (hPℓ' (Submodule.mem_inf.2 ⟨hmem, hℓ'⟩)) hU'
    obtain ⟨e1, -⟩ := hind _ _ h0
    rw [e1, zero_smul, add_zero]; exact hp1
  refine ⟨xa, xb, xc, xd, α, β, γ, δ, ?_, ?_, hxc, hxd, ?_, ?_, ?_, hs⟩
  · show xa ∈ A.1; rw [hA]; exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  · show xb ∈ B.1; rw [hB]; exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  · intro α' β' hm
    have h1 : α' • xa + β' • xb ∈ P.1 := hAB hm
    have h2 : α' • xa + β' • xb ∈ ℓ.1 :=
      add_mem (Submodule.smul_mem _ _ haℓ) (Submodule.smul_mem _ _ hbℓ)
    have h3 : α' • xa + β' • xb ∈ Up a :=
      add_mem (Submodule.smul_mem _ _ haU) (Submodule.smul_mem _ _ hbU)
    exact hind _ _ (S_inf_Up (hPℓ' (Submodule.mem_inf.2 ⟨h1, h2⟩)) h3)
  · unfold Orden.Coord; rw [hc, sub_self]; exact zero_mem _
  · unfold Orden.Coord; rw [hd, sub_self]; exact zero_mem _

end Ord

theorem qL_cf (c f : ℤ →₀ ℚ) (α β : ℚ) :
    qL (α • c + β • f) = α ^ 2 * qL c + 2 * α * β * Bq c f + β ^ 2 * qL f := by
  rw [qL_add', qL_smul', qL_smul', Bq_smul_right, Bq_comm, Bq_smul_right, Bq_comm f c]; ring

theorem sgn_pos {D s : ℚ} (hD : D ≠ 0) (hs : |s| ≤ |D| / 2) : 0 < (D + s) * D := by
  have h1 : 0 < D ^ 2 := by positivity
  have h2 : |s * D| ≤ D ^ 2 / 2 := by
    rw [abs_mul]
    calc |s| * |D| ≤ |D| / 2 * |D| := mul_le_mul_of_nonneg_right hs (abs_nonneg D)
      _ = D ^ 2 / 2 := by rw [div_mul_eq_mul_div, ← sq, sq_abs]
  have h3 := neg_abs_le (s * D)
  nlinarith

section Ord2

variable {a : ℤ} (ha : a ≤ 0) {π ℓ P m : Klein}
  (hSπ : S ℚ a ≤ π.1) (dπ : dimRel π.1 = a + 3)
  (hSℓ : S ℚ a ≤ ℓ.1) (dℓ : dimRel ℓ.1 = a + 2) (hℓπ : ℓ ≤ π)
  (hP : (fondoKlein ha).Punto P) (hPπ : P ≤ π) (hPℓ : ¬ P ≤ ℓ)
  {c : ℤ →₀ ℚ} (hcℓ : c ∈ ℓ.1) (hcU : c ∈ Up a) (hc0 : c ≠ 0)
  (hmc : m.1 = P.1 ⊔ ℚ ∙ c) (hmℓ : m.1 ⊓ ℓ.1 = S ℚ a ⊔ ℚ ∙ c)
include ha hSπ dπ hSℓ dℓ hℓπ hP hPπ hPℓ hcℓ hcU hc0 hmc hmℓ

/-- **Punto común exterior (`q(c) > 0`)**: `m` es interior a las no secantes. -/
theorem interior_gen (hq : 0 < qL c) : (fondoKlein ha).InteriorNS kSep P π ℓ m := by
  obtain ⟨y, hyℓ, hyU, hyq⟩ := temporal_up ha hSℓ
  set f := y - (Bq c y / qL c) • c with hfdef
  have hfℓ : f ∈ ℓ.1 := sub_mem hyℓ (Submodule.smul_mem _ _ hcℓ)
  have hfU : f ∈ Up a := sub_mem hyU (Submodule.smul_mem _ _ hcU)
  obtain ⟨hBf, hqf⟩ := proy_perp hq y
  have hqf' : qL f < 0 := lt_of_le_of_lt hqf hyq
  have hfSc : f ∉ S ℚ a ⊔ ℚ ∙ c := by
    intro h
    obtain ⟨s', hs', w, hw, he⟩ := Submodule.mem_sup.1 h
    obtain ⟨l, rfl⟩ := Submodule.mem_span_singleton.1 hw
    have e1 : s' = f - l • c := by rw [← he]; abel
    have hs0 : s' = 0 := S_inf_Up hs' (e1 ▸ sub_mem hfU (Submodule.smul_mem _ _ hcU))
    have hf' : f = l • c := by rw [← he, hs0, zero_add]
    have e2 : Bq c f = l * qL c := by rw [hf', Bq_smul_right, Bq_self]
    rw [hBf] at e2
    have hl : l = 0 := by
      rcases mul_eq_zero.1 e2.symm with h | h
      · exact h
      · linarith
    rw [hf', hl, zero_smul] at hqf'; simp [qL] at hqf'
  set A := qL c with hA
  set Bv := -qL f with hBv
  have hBv0 : 0 < Bv := by linarith
  set s := min 1 (A / Bv) with hsdef
  have hs0 : 0 < s := lt_min one_pos (div_pos hq hBv0)
  have hs1 : s ≤ 1 := min_le_left _ _
  have hsA : s ≤ A / Bv := min_le_right _ _
  have hs2 : s ^ 2 * Bv ≤ A := by
    have : s ^ 2 ≤ A / Bv := by nlinarith
    rwa [le_div_iff₀ hBv0] at this
  have ind : ∀ {α β : ℚ}, α • c + β • f = 0 → α = 0 ∧ β = 0 := fun h => indep_cf hc0 hfSc h
  -- las dos no secantes `u = c + s f`, `v = c − s f`
  have mk : ∀ σ : ℚ, σ ≠ 0 → σ ^ 2 * Bv ≤ A →
      ∃ k : Klein, k.1 = P.1 ⊔ ℚ ∙ ((1 : ℚ) • c + σ • f) ∧ (fondoKlein ha).HazNoSec P π ℓ k ∧
        ¬ k ≅ₜ m := by
    intro σ hσ hσA
    have hxℓ : (1 : ℚ) • c + σ • f ∈ ℓ.1 :=
      add_mem (Submodule.smul_mem _ _ hcℓ) (Submodule.smul_mem _ _ hfℓ)
    have hxU : (1 : ℚ) • c + σ • f ∈ Up a :=
      add_mem (Submodule.smul_mem _ _ hcU) (Submodule.smul_mem _ _ hfU)
    have hx0 : (1 : ℚ) • c + σ • f ≠ 0 := fun h => one_ne_zero (ind h).1
    have hxq : 0 ≤ qL ((1 : ℚ) • c + σ • f) := by
      rw [qL_cf, hBf]; nlinarith
    obtain ⟨k, hk, rk, hPk, hkπ, hkℓ⟩ := line_of ha hSπ dπ hSℓ dℓ hℓπ hP hPπ hPℓ hxℓ hxU hx0
    refine ⟨k, hk, ⟨rk, RedGraduada.u_iff.2 hPk, RedGraduada.u_iff.2 hkπ,
      fun hc => absurd ((secante_iff ha hSπ dπ hSℓ dℓ hℓπ hP hPπ hPℓ rk.1 hxU hkℓ).1 hc) (not_lt.2 hxq)⟩, fun h => ?_⟩
    have e := RedGraduada.cong_iff.1 h
    have hm : (1 : ℚ) • c + σ • f ∈ m.1 ⊓ ℓ.1 := by
      rw [← e, hkℓ]; exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
    rw [hmℓ] at hm
    exact notin_Sc hfSc hσ hm
  obtain ⟨u, hu, nsu, neu⟩ := mk s hs0.ne' hs2
  obtain ⟨v, hv, nsv, nev⟩ := mk (-s) (neg_ne_zero.2 hs0.ne') (by rw [neg_sq]; exact hs2)
  refine ⟨u, v, nsu, nsv, neu, nev, ?_⟩
  rintro x ⟨rx, hPx, hxπ, hcx⟩
  obtain ⟨xk, hxkℓ, hxkU, hxk0, hxk, hxkℓ'⟩ :=
    pencil_dir ha hSπ dπ hSℓ dℓ hℓπ hP hPπ hPℓ rx (RedGraduada.u_iff.1 hPx) (RedGraduada.u_iff.1 hxπ)
  have hqk := (secante_iff ha hSπ dπ hSℓ dℓ hℓπ hP hPπ hPℓ rx.1 hxkU hxkℓ').1 hcx
  obtain ⟨ξ, η, hξη⟩ := coord_l ha hSπ dπ hSℓ dℓ hℓπ hP hPπ hPℓ hcℓ hfℓ hcU hfU hc0 hfSc hxkℓ hxkU
  rw [hξη, qL_cf, hBf] at hqk
  have hlt : ξ ^ 2 * A < η ^ 2 * Bv := by rw [hA, hBv]; linarith
  have hlt2 : s ^ 2 * ξ ^ 2 < η ^ 2 := by
    have h1 : ξ ^ 2 * (s ^ 2 * Bv) ≤ ξ ^ 2 * A := mul_le_mul_of_nonneg_left hs2 (sq_nonneg ξ)
    by_contra hc
    push_neg at hc
    nlinarith [mul_le_mul_of_nonneg_right hc hBv0.le]
  refine kSep_gen ha hSπ dπ hSℓ dℓ hℓπ hP hPπ hPℓ (xc := (2 : ℚ) • c) (xd := (2 * s) • xk) hu hv
    (by rw [hmc]; exact Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))
    (by rw [hxk]; exact Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))
    (add_mem (Submodule.smul_mem _ _ hcℓ) (Submodule.smul_mem _ _ hfℓ))
    (add_mem (Submodule.smul_mem _ _ hcℓ) (Submodule.smul_mem _ _ hfℓ))
    (add_mem (Submodule.smul_mem _ _ hcU) (Submodule.smul_mem _ _ hfU))
    (add_mem (Submodule.smul_mem _ _ hcU) (Submodule.smul_mem _ _ hfU)) ?_
    (α := 1) (β := 1) (γ := s * ξ + η) (δ := s * ξ - η) (by module) (by rw [hξη]; module) ?_
  · intro α β h
    have h' : (α + β) • c + (s * (α - β)) • f = 0 := by rw [← h]; module
    obtain ⟨e1, e2⟩ := ind h'
    have e3 : α - β = 0 := (mul_eq_zero.1 e2).resolve_left hs0.ne'
    constructor <;> linarith
  · nlinarith

/-- **Punto común en el borde (`q(c) = 0`)**: `m` es de borde. -/
theorem borde_gen (hq : qL c = 0) (hns : (fondoKlein ha).HazNoSec P π ℓ m) :
    (fondoKlein ha).BordeNS kSep P π ℓ m := by
  refine ⟨hns, ?_⟩
  have hS := lin_AxO1 (toLin P) (toLin π) (rec_gen ha hSπ dπ hSℓ dℓ hℓπ hP hPπ hPℓ)
  rintro ⟨u, v, ⟨ru, hPu, huπ, -⟩, ⟨rv, hPv, hvπ, -⟩, hum, hvm, hall⟩
  obtain ⟨rm, hPm, hmπ, -⟩ := hns
  obtain ⟨y, hyℓ, hyU, hyq⟩ := temporal_up ha hSℓ
  have hβ0 := iso_temporal hq hc0 hyq
  have hySc : y ∉ S ℚ a ⊔ ℚ ∙ c := by
    intro h
    obtain ⟨s', hs', w, hw, he⟩ := Submodule.mem_sup.1 h
    obtain ⟨l, rfl⟩ := Submodule.mem_span_singleton.1 hw
    have e1 : s' = y - l • c := by rw [← he]; abel
    have hs0 : s' = 0 := S_inf_Up hs' (e1 ▸ sub_mem hyU (Submodule.smul_mem _ _ hcU))
    have hy' : y = l • c := by rw [← he, hs0, zero_add]
    rw [hy', qL_smul', hq, mul_zero] at hyq; exact lt_irrefl _ hyq
  have ind : ∀ {α β : ℚ}, α • c + β • y = 0 → α = 0 ∧ β = 0 := fun h => indep_cf hc0 hySc h
  -- direcciones de `u` y `v`
  have dirs : ∀ {k : Klein}, (fondoKlein ha).Recta k → P ≤ᵤ k → k ≤ᵤ π → ¬ k ≅ₜ m →
      ∃ k1 k2 : ℚ, k2 ≠ 0 ∧ k.1 = P.1 ⊔ ℚ ∙ (k1 • c + k2 • y) := by
    intro k rk hPk hkπ hkm
    obtain ⟨xk, hxkℓ, hxkU, hxk0, hxk, -⟩ :=
      pencil_dir ha hSπ dπ hSℓ dℓ hℓπ hP hPπ hPℓ rk (RedGraduada.u_iff.1 hPk) (RedGraduada.u_iff.1 hkπ)
    obtain ⟨k1, k2, he⟩ := coord_l ha hSπ dπ hSℓ dℓ hℓπ hP hPπ hPℓ hcℓ hyℓ hcU hyU hc0 hySc hxkℓ hxkU
    refine ⟨k1, k2, fun h2 => hkm (RedGraduada.cong_iff.2 (Subtype.ext ?_)), he ▸ hxk⟩
    rw [h2, zero_smul, add_zero] at he
    have hk1 : k1 ≠ 0 := fun h1 => hxk0 (by rw [he, h1, zero_smul])
    rw [hxk, he, sup_span_smul hk1, hmc]
  obtain ⟨u1, u2, hu2, hu⟩ := dirs ru hPu huπ hum
  obtain ⟨v1, v2, hv2, hv⟩ := dirs rv hPv hvπ hvm
  -- la secante cerca de `c`
  set β0 := Bq c y
  set M' := min 1 (min |u2| |v2|) with hM'
  have hM0 : 0 < M' := lt_min one_pos (lt_min (abs_pos.2 hu2) (abs_pos.2 hv2))
  set K := |qL y| + |β0| * (|u1| + |v1|) + 1 with hK
  have hK0 : 0 < K := by positivity
  set t := M' / (2 * K) with ht
  have ht0 : 0 < t := by positivity
  have htK : t * K = M' / 2 := by rw [ht]; field_simp
  set t' := -(t * β0) with ht'
  have hxxq : qL ((1 : ℚ) • c + t' • y) < 0 := by
    rw [qL_cf, hq]
    have hKq : |qL y| ≤ K := by
      rw [hK]; have := abs_nonneg β0; have := abs_nonneg u1; have := abs_nonneg v1
      nlinarith [mul_nonneg (abs_nonneg β0) (add_nonneg (abs_nonneg u1) (abs_nonneg v1))]
    have h1 : t * |qL y| ≤ t * K := mul_le_mul_of_nonneg_left hKq ht0.le
    have h2 : t * K ≤ 1 / 2 := by rw [htK, hM']; have := min_le_left 1 (min |u2| |v2|); linarith
    have h3 : t * qL y ≤ t * |qL y| := mul_le_mul_of_nonneg_left (le_abs_self _) ht0.le
    have h4 : 0 < β0 ^ 2 := by positivity
    have e : 1 ^ 2 * 0 + 2 * 1 * t' * β0 + t' ^ 2 * qL y = t * β0 ^ 2 * (t * qL y - 2) := by
      rw [ht']; ring
    rw [e]
    apply mul_neg_of_pos_of_neg (by positivity)
    linarith
  have hxxℓ : (1 : ℚ) • c + t' • y ∈ ℓ.1 :=
    add_mem (Submodule.smul_mem _ _ hcℓ) (Submodule.smul_mem _ _ hyℓ)
  have hxxU : (1 : ℚ) • c + t' • y ∈ Up a :=
    add_mem (Submodule.smul_mem _ _ hcU) (Submodule.smul_mem _ _ hyU)
  obtain ⟨x, hx, rx, hPx, hxπ, hxℓ⟩ := line_of ha hSπ dπ hSℓ dℓ hℓπ hP hPπ hPℓ hxxℓ hxxU (ne_zero_of_neg hxxq)
  have hxs : (fondoKlein ha).HazSec P π ℓ x :=
    ⟨rx, RedGraduada.u_iff.2 hPx, RedGraduada.u_iff.2 hxπ, (secante_iff ha hSπ dπ hSℓ dℓ hℓπ hP hPπ hPℓ rx.1 hxxU hxℓ).2 hxxq⟩
  have mm := mem_gen ha hSπ dπ hSℓ dℓ hℓπ hP hPπ hPℓ rm (RedGraduada.u_iff.1 hPm) (RedGraduada.u_iff.1 hmπ)
  have mu' := mem_gen ha hSπ dπ hSℓ dℓ hℓπ hP hPπ hPℓ ru (RedGraduada.u_iff.1 hPu) (RedGraduada.u_iff.1 huπ)
  have mv' := mem_gen ha hSπ dπ hSℓ dℓ hℓπ hP hPπ hPℓ rv (RedGraduada.u_iff.1 hPv) (RedGraduada.u_iff.1 hvπ)
  have mx := mem_gen ha hSπ dπ hSℓ dℓ hℓπ hP hPπ hPℓ rx hPx hxπ
  have hyp := hall x hxs
  by_cases huv : u = v
  · subst huv
    exact (hS.dist ⟨hyp, mu', mu', mm, mx⟩).1 rfl
  have H := hS.simC ⟨hyp, mu', mv', mm, mx⟩
  set Δ := u2 * v1 - u1 * v2 with hΔ
  have hΔ0 : Δ ≠ 0 := by
    intro h0
    apply huv
    have hmem : v1 • c + v2 • y ∈ u.1 := by
      have e : v1 • c + v2 • y = (v2 / u2) • (u1 • c + u2 • y) := by
        have e1 : v1 = v2 / u2 * u1 := by field_simp; linear_combination h0
        have e2 : v2 = v2 / u2 * u2 := by field_simp
        rw [smul_add, smul_smul, smul_smul, ← e1, ← e2]
      rw [e, hu]
      exact Submodule.smul_mem _ _ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
    have hle : v.1 ≤ u.1 := by
      rw [hv]; exact sup_le (by rw [hu]; exact le_sup_left)
        ((Submodule.span_singleton_le_iff_mem _ _).2 hmem)
    exact (Subtype.ext (dimRel_eq_of_le v.2.1 u.2.1 hle
      (by rw [show dimRel v.1 = a + 2 from rv.2, show dimRel u.1 = a + 2 from ru.2]))).symm
  have hu1 : |-(u1 * t')| ≤ |u2| / 2 := by
    rw [abs_neg, abs_mul, ht', abs_neg, abs_mul, abs_of_pos ht0]
    have : |u1| * (t * |β0|) ≤ t * K := by
      rw [hK]; nlinarith [mul_nonneg (mul_nonneg ht0.le (abs_nonneg β0)) (abs_nonneg v1), mul_nonneg (mul_nonneg ht0.le (abs_nonneg β0)) (abs_nonneg u1), mul_nonneg ht0.le (abs_nonneg (qL y))]
    have h2 : t * K ≤ |u2| / 2 := by
      rw [htK, hM']; have := (min_le_right 1 (min |u2| |v2|)).trans (min_le_left _ _); linarith
    linarith
  have hv1 : |-(v1 * t')| ≤ |v2| / 2 := by
    rw [abs_neg, abs_mul, ht', abs_neg, abs_mul, abs_of_pos ht0]
    have : |v1| * (t * |β0|) ≤ t * K := by
      rw [hK]; nlinarith [mul_nonneg (mul_nonneg ht0.le (abs_nonneg β0)) (abs_nonneg v1), mul_nonneg (mul_nonneg ht0.le (abs_nonneg β0)) (abs_nonneg u1), mul_nonneg ht0.le (abs_nonneg (qL y))]
    have h2 : t * K ≤ |v2| / 2 := by
      rw [htK, hM']; have := (min_le_right 1 (min |u2| |v2|)).trans (min_le_right _ _); linarith
    linarith
  have sU := sgn_pos hu2 hu1
  have sV := sgn_pos hv2 hv1
  have ht'0 : t' ≠ 0 := by rw [ht']; exact neg_ne_zero.2 (mul_ne_zero ht0.ne' hβ0)
  have indU : ∀ α β : ℚ, α • c + β • (u1 • c + u2 • y) = 0 → α = 0 ∧ β = 0 := by
    intro α β h
    have h' : (α + β * u1) • c + (β * u2) • y = 0 := by rw [← h]; module
    obtain ⟨e1, e2⟩ := ind h'
    have : β = 0 := (mul_eq_zero.1 e2).resolve_right hu2
    exact ⟨by rw [this] at e1; linarith, this⟩
  have indV : ∀ α β : ℚ, α • c + β • (v1 • c + v2 • y) = 0 → α = 0 ∧ β = 0 := by
    intro α β h
    have h' : (α + β * v1) • c + (β * v2) • y = 0 := by rw [← h]; module
    obtain ⟨e1, e2⟩ := ind h'
    have : β = 0 := (mul_eq_zero.1 e2).resolve_right hv2
    exact ⟨by rw [this] at e1; linarith, this⟩
  have memv : u2 • (v1 • c + v2 • y) ∈ v.1 := by
    rw [hv]; exact Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  have memu : v2 • (u1 • c + u2 • y) ∈ u.1 := by
    rw [hu]; exact Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  have memx : ∀ σ : ℚ, σ • ((1 : ℚ) • c + t' • y) ∈ x.1 := fun σ => by
    rw [hx]; exact Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  have hcl : ∀ {w : ℤ →₀ ℚ}, w ∈ ℓ.1 → ∀ (k1 k2 : ℚ), k1 • c + k2 • w ∈ ℓ.1 := fun hw k1 k2 =>
    add_mem (Submodule.smul_mem _ _ hcℓ) (Submodule.smul_mem _ _ hw)
  have hcu : ∀ (k1 k2 : ℚ), k1 • c + k2 • y ∈ Up a := fun k1 k2 =>
    add_mem (Submodule.smul_mem _ _ hcU) (Submodule.smul_mem _ _ hyU)
  rcases lt_or_gt_of_ne (mul_ne_zero (mul_ne_zero (mul_ne_zero hΔ0 hv2) hu2) ht'0) with hneg | hpos
  · have k : kSep m u v x := by
      refine kSep_gen ha hSπ dπ hSℓ dℓ hℓπ hP hPπ hPℓ hmc hu memv (memx u2) hcℓ (hcl hyℓ u1 u2) hcU (hcu u1 u2) indU
        (α := Δ) (β := v2) (γ := u2 - u1 * t') (δ := t') (by rw [hΔ]; module) (by module) ?_
      by_contra hc
      push_neg at hc
      have := mul_nonneg hc (sq_nonneg u2)
      have e : Δ * v2 * ((u2 - u1 * t') * t') * u2 ^ 2 =
          (Δ * v2 * u2 * t') * ((u2 + -(u1 * t')) * u2) := by ring
      nlinarith [mul_neg_of_neg_of_pos hneg sU]
    exact hS.excl (hS.simD ⟨k, mm, mu', mv', mx⟩) H
  · have k : kSep m v u x := by
      refine kSep_gen ha hSπ dπ hSℓ dℓ hℓπ hP hPπ hPℓ hmc hv memu (memx v2) hcℓ (hcl hyℓ v1 v2) hcU (hcu v1 v2) indV
        (α := -Δ) (β := u2) (γ := v2 - v1 * t') (δ := t') (by rw [hΔ]; module) (by module) ?_
      by_contra hc
      push_neg at hc
      have := mul_nonneg hc (sq_nonneg v2)
      have e : -Δ * u2 * ((v2 - v1 * t') * t') * v2 ^ 2 =
          -((Δ * v2 * u2 * t') * ((v2 + -(v1 * t')) * v2)) := by ring
      nlinarith [mul_pos hpos sV]
    exact hS.excl (hS.simD ⟨k, mm, mv', mu', mx⟩) (hS.simD H)

end Ord2

/-! ## El teorema: incidencia y orden coinciden -/

/-- **Incidencia y orden coinciden en todo Klein.** Sobre el fondo ideal `F_a` (todo `a ≤ 0`), en
todo plano `π`, para toda recta `ℓ` de `π`, todo punto `P` de `π` fuera de `ℓ` y toda recta `m` por
`P` que no corta a `ℓ`: `m` es asintótica a `ℓ` si y solo si es de borde entre las no secantes por
`P`, es ultraparalela si y solo si es interior, y siempre es una de las dos. -/
theorem klein_coinciden {a : ℤ} (ha : a ≤ 0) {π ℓ P m : Klein}
    (hπ : (fondoKlein ha).Plano π) (hℓ : (fondoKlein ha).Recta ℓ) (hℓπ : ℓ ≤ᵤ π)
    (hP : (fondoKlein ha).Punto P) (hPπ : P ≤ᵤ π) (hPℓ : ¬ P ≤ᵤ ℓ)
    (hm : (fondoKlein ha).HazNoSec P π ℓ m) :
    ((fondoKlein ha).Asintoticas π ℓ m ↔ (fondoKlein ha).BordeNS kSep P π ℓ m) ∧
    ((fondoKlein ha).Ultraparalelas π ℓ m ↔ (fondoKlein ha).InteriorNS kSep P π ℓ m) ∧
    ((fondoKlein ha).Asintoticas π ℓ m ∨ (fondoKlein ha).Ultraparalelas π ℓ m) := by
  have hSπ : S ℚ a ≤ π.1 := hπ.1
  have dπ : dimRel π.1 = a + 3 := hπ.2
  have hSℓ : S ℚ a ≤ ℓ.1 := hℓ.1
  have dℓ : dimRel ℓ.1 = a + 2 := hℓ.2
  have hℓπ' := RedGraduada.u_iff.1 hℓπ
  have hPπ' := RedGraduada.u_iff.1 hPπ
  have hPℓ' : ¬ P ≤ ℓ := fun h => hPℓ (RedGraduada.u_iff.2 h)
  have hns := hm
  obtain ⟨rm, hPm, hmπ, hnc⟩ := hm
  have hSm : S ℚ a ≤ m.1 := rm.1
  have dm : dimRel m.1 = a + 2 := rm.2
  have hmπ' := RedGraduada.u_iff.1 hmπ
  obtain ⟨c, hcℓ, hcU, hc0, hmc, hmℓ⟩ := pencil_dir ha hSπ dπ hSℓ dℓ hℓπ' hP hPπ' hPℓ' rm
    (RedGraduada.u_iff.1 hPm) hmπ'
  have hq0 : 0 ≤ qL c := by
    by_contra h
    push_neg at h
    exact hnc ((secante_iff ha hSπ dπ hSℓ dℓ hℓπ' hP hPπ' hPℓ' rm.1 hcU hmℓ).2 h)
  have hL : ℓ.1 ⊓ m.1 = S ℚ a ⊔ ℚ ∙ c := by rw [inf_comm, hmℓ]
  have hne : ¬ ℓ ≅ₜ m := fun h => hPℓ (by rw [RedGraduada.cong_iff.1 h]; exact hPm)
  have nsec : (fondoKlein ha).NoSecantesEn π ℓ m :=
    ⟨hℓ, rm, hℓπ, hmπ, hne, fun h => hnc (corta_symm ha h)⟩
  have ext := exterior_gen ha π
  rcases lt_or_eq_of_le hq0 with hq | hq
  · have hU : (fondoKlein ha).Ultraparalelas π ℓ m :=
      ⟨nsec, ext, ultra_gen ha hSπ dπ hSℓ dℓ hℓπ' hSm dm hmπ' hcU hc0 hL hq⟩
    have hI := interior_gen ha hSπ dπ hSℓ dℓ hℓπ' hP hPπ' hPℓ' hcℓ hcU hc0 hmc hmℓ hq
    exact ⟨⟨fun hA => absurd ⟨hU, hA⟩ Fondo.no_ambas, fun hB => absurd hI hB.2⟩,
      ⟨fun _ => hI, fun _ => hU⟩, Or.inr hU⟩
  · have hq' : qL c = 0 := hq.symm
    have hA : (fondoKlein ha).Asintoticas π ℓ m :=
      ⟨nsec, ext, asint_gen ha hSπ dπ hSℓ dℓ hℓπ' hSm dm hmπ' hcU hc0 hL hq'⟩
    have hB := borde_gen ha hSπ dπ hSℓ dℓ hℓπ' hP hPπ' hPℓ' hcℓ hcU hc0 hmc hmℓ hq' hns
    exact ⟨⟨fun _ => hB, fun _ => hA⟩,
      ⟨fun hU => absurd ⟨hU, hA⟩ Fondo.no_ambas, fun hI => absurd hI hB.2⟩, Or.inl hA⟩

/-- La clasificación por el punto común: asintótica si `q(c) = 0`, ultraparalela si `q(c) > 0`. -/
theorem klein_clasifica {a : ℤ} (ha : a ≤ 0) {π ℓ P m : Klein}
    (hπ : (fondoKlein ha).Plano π) (hℓ : (fondoKlein ha).Recta ℓ) (hℓπ : ℓ ≤ᵤ π)
    (hP : (fondoKlein ha).Punto P) (hPπ : P ≤ᵤ π) (hPℓ : ¬ P ≤ᵤ ℓ)
    (hm : (fondoKlein ha).HazNoSec P π ℓ m) :
    ∃ c, c ∈ Up a ∧ c ≠ 0 ∧ ℓ.1 ⊓ m.1 = S ℚ a ⊔ ℚ ∙ c ∧ 0 ≤ qL c ∧
      ((fondoKlein ha).Asintoticas π ℓ m ↔ qL c = 0) := by
  have hSπ : S ℚ a ≤ π.1 := hπ.1
  have dπ : dimRel π.1 = a + 3 := hπ.2
  have hSℓ : S ℚ a ≤ ℓ.1 := hℓ.1
  have dℓ : dimRel ℓ.1 = a + 2 := hℓ.2
  have hℓπ' := RedGraduada.u_iff.1 hℓπ
  have hPπ' := RedGraduada.u_iff.1 hPπ
  have hPℓ' : ¬ P ≤ ℓ := fun h => hPℓ (RedGraduada.u_iff.2 h)
  have hall := klein_coinciden ha hπ hℓ hℓπ hP hPπ hPℓ hm
  obtain ⟨rm, hPm, hmπ, hnc⟩ := hm
  have hmπ' := RedGraduada.u_iff.1 hmπ
  obtain ⟨c, hcℓ, hcU, hc0, hmc, hmℓ⟩ := pencil_dir ha hSπ dπ hSℓ dℓ hℓπ' hP hPπ' hPℓ' rm
    (RedGraduada.u_iff.1 hPm) hmπ'
  have hq0 : 0 ≤ qL c := by
    by_contra h
    push_neg at h
    exact hnc ((secante_iff ha hSπ dπ hSℓ dℓ hℓπ' hP hPπ' hPℓ' rm.1 hcU hmℓ).2 h)
  have hL : ℓ.1 ⊓ m.1 = S ℚ a ⊔ ℚ ∙ c := by rw [inf_comm, hmℓ]
  refine ⟨c, hcU, hc0, hL, hq0, fun hA => ?_, fun hq => ?_⟩
  · by_contra hq
    have hpos : 0 < qL c := lt_of_le_of_ne hq0 (Ne.symm hq)
    exact hA.2.2 _ (exterior_gen ha π).choose_spec
      (ultra_gen ha hSπ dπ hSℓ dℓ hℓπ' rm.1 rm.2 hmπ' hcU hc0 hL hpos _
        (exterior_gen ha π).choose_spec)
  · rcases hall.2.2 with h | h
    · exact h
    · exact absurd (h.2.2 _ (exterior_gen ha π).choose_spec)
        (asint_gen ha hSπ dπ hSℓ dℓ hℓπ' rm.1 rm.2 hmπ' hcU hc0 hL hq _
          (exterior_gen ha π).choose_spec)

end Sato

end Dimz
