import OrdenCongruenciaKn.Unica

/-!
# Todo orden de `K` da una separación en la ventana

`exists_separacion`: si el anillo de división `K` de la ventana tiene un orden compatible con suma y
producto, hay una relación `R` en la ventana que cumple la separación (O1) en todas sus rectas y la
perspectividad (O2) en todos sus planos, sobre el fondo `o`, y cuyos positivos son los del orden dado.
Con `orden_espacio` y `separacion_unica`: **las separaciones de la ventana son los órdenes de `K`**.

La separación es la del signo de la razón doble: `AB // CD` si hay vectores `u, w` independientes y
`t > 0` con `A = ⟨u⟩`, `B = ⟨w⟩`, `C = ⟨u + w⟩`, `D = ⟨u − t w⟩`. No se pide que `K` sea conmutativo.
-/

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false

namespace HilbertIIIV

open Resto Resto.Valuado Orden Congruencia Module

/-! ## Puntos dados por vectores -/

variable {α : Type*} [Lattice α] [Valuado α]

/-- `pt u` es el punto de la ventana del vector `u`: propiedades que se usan. -/
structure PuntosDe {K W : Type*} [DivisionRing K] [AddCommGroup W] [Module K W] (o Ω : α)
    (pt : W → α) : Prop where
  pto : ∀ {u : W}, u ≠ 0 → Pto o (pt u) ∧ pt u ≤ Ω
  rep : ∀ {x : α}, Pto o x → x ≤ Ω → ∃ u : W, u ≠ 0 ∧ x = pt u
  igual : ∀ {u w : W}, u ≠ 0 → w ≠ 0 → (pt u = pt w ↔ ∃ k : K, w = k • u)
  linea : ∀ {u w x : W}, u ≠ 0 → w ≠ 0 → x ≠ 0 → pt u ≠ pt w →
    (pt x ≤ pt u ⊔ pt w ↔ ∃ p q : K, x = p • u + q • w)

section
variable {K W : Type*} [DivisionRing K] [LinearOrder K] [IsStrictOrderedRing K] [AddCommGroup W]
  [Module K W] {o Ω : α} {pt : W → α}

/-- Separación por el signo de la razón doble. -/
def sepPt (K : Type*) {W : Type*} [DivisionRing K] [LinearOrder K] [AddCommGroup W] [Module K W]
    (pt : W → α) (a b c d : α) : Prop :=
  ∃ (u w : W) (t : K), Ind K u w ∧ 0 < t ∧ a = pt u ∧ b = pt w ∧ c = pt (u + w) ∧ d = pt (u - t • w)

variable (H : PuntosDe (K := K) o Ω pt)
include H

theorem PuntosDe.ind {u w : W} (hu : u ≠ 0) (hw : w ≠ 0) : pt u ≠ pt w ↔ Ind K u w := by
  rw [ind_iff hu, Ne, H.igual hu hw]; push Not; rfl

omit H in
theorem ind_ne {u w : W} (h : Ind K u w) {p q : K} (hpq : ¬ (p = 0 ∧ q = 0)) : p • u + q • w ≠ 0 :=
  fun e => hpq (h p q e)

theorem PuntosDe.esc {u : W} (hu : u ≠ 0) {k : K} (hk : k ≠ 0) : pt (k • u) = pt u :=
  ((H.igual hu (smul_ne_zero hk hu)).2 ⟨k, rfl⟩).symm

/-- Un tercer punto de la recta de `u, w` es `⟨u' + w'⟩` con `u' ∈ ⟨u⟩`, `w' ∈ ⟨w⟩`. -/
theorem PuntosDe.normal {u w x : W} (hi : Ind K u w) (hx : x ≠ 0) (hl : pt x ≤ pt u ⊔ pt w)
    (h1 : pt x ≠ pt u) (h2 : pt x ≠ pt w) : ∃ u' w' : W, Ind K u' w' ∧ pt u' = pt u ∧ pt w' = pt w ∧
      pt x = pt (u' + w') := by
  have hu := hi.ne_left
  have hw := hi.ne_right
  obtain ⟨p, q, rfl⟩ := (H.linea hu hw hx ((H.ind hu hw).2 hi)).1 hl
  have hp : p ≠ 0 := by
    rintro rfl
    apply h2
    rw [zero_smul, zero_add] at hx ⊢
    exact H.esc hw (fun e => hx (by rw [e, zero_smul]))
  have hq : q ≠ 0 := by
    rintro rfl
    apply h1
    rw [zero_smul, add_zero] at hx ⊢
    exact H.esc hu (fun e => hx (by rw [e, zero_smul]))
  exact ⟨p • u, q • w, (hi.smul_left hp).smul_right hq, H.esc hu hp, H.esc hw hq, rfl⟩

/-- **Evaluación**: con `A = ⟨u⟩`, `B = ⟨w⟩`, `C = ⟨u + w⟩`, `D = ⟨u + r w⟩`, `AB // CD` es `r < 0`. -/
theorem PuntosDe.signo {u w : W} (hi : Ind K u w) (r : K) :
    sepPt K pt (pt u) (pt w) (pt (u + w)) (pt (u + r • w)) ↔ r < 0 := by
  have hu := hi.ne_left
  have hw := hi.ne_right
  constructor
  · rintro ⟨u', w', t, hi', ht, e1, e2, e3, e4⟩
    obtain ⟨x, rfl⟩ := (H.igual hu hi'.ne_left).1 e1
    obtain ⟨y, rfl⟩ := (H.igual hw hi'.ne_right).1 e2
    have n1 : u + w ≠ 0 := by simpa using ind_ne hi (p := 1) (q := 1) (by simp)
    have n2 : u + r • w ≠ 0 := by simpa using ind_ne hi (p := 1) (q := r) (by simp)
    have n3 : x • u + y • w ≠ 0 := by simpa using ind_ne hi' (p := 1) (q := 1) (by simp)
    have n4 : x • u - t • y • w ≠ 0 := by
      have := ind_ne hi' (p := 1) (q := -t) (by simp)
      simpa [sub_eq_add_neg] using this
    obtain ⟨z, hz⟩ := (H.igual n1 n3).1 e3
    obtain ⟨k, hk⟩ := (H.igual n2 n4).1 e4
    have a1 := hi.comb (x := x) (y := y) (x' := z) (y' := z) (by rw [hz, smul_add])
    have a2 := hi.comb (x := x) (y := -(t * y)) (x' := k) (y' := k * r) (by
      rw [neg_smul, ← sub_eq_add_neg, mul_smul, hk, smul_add, mul_smul])
    have hx : x ≠ 0 := fun e => hi'.ne_left (by rw [e, zero_smul])
    have hyx : y = x := a1.2.trans a1.1.symm
    -- `x r = −t x`
    have e5 : x * r = -(t * x) := by rw [← hyx] at a2 ⊢; rw [a2.2, ← a2.1]
    by_contra hr
    push Not at hr
    rcases lt_or_gt_of_ne hx with h | h
    · have := mul_nonpos_of_nonpos_of_nonneg h.le hr
      have h3 := mul_neg_of_pos_of_neg ht h
      rw [e5] at this; exact absurd this (not_le.2 (neg_pos.2 h3))
    · have := mul_nonneg h.le hr
      have h3 := mul_pos ht h
      rw [e5] at this; exact absurd this (not_le.2 (neg_neg_of_pos h3))
  · intro hr
    exact ⟨u, w, -r, hi, neg_pos.2 hr, rfl, rfl, rfl, by rw [neg_smul, sub_neg_eq_add]⟩

/-- Los puntos de una recta de la ventana, por dos vectores. -/
theorem PuntosDe.en_recta {ℓ a b x : α} (hℓ : Rec o ℓ) (hℓΩ : ℓ ≤ Ω) (ha : a ∈ Ptos o ℓ)
    (hb : b ∈ Ptos o ℓ) (hab : a ≠ b) (hx : x ∈ Ptos o ℓ) (hxa : x ≠ a) (hxb : x ≠ b) :
    ∃ u w : W, Ind K u w ∧ a = pt u ∧ b = pt w ∧ x = pt (u + w) := by
  obtain ⟨u, hu, rfl⟩ := H.rep ha.1 (ha.2.trans hℓΩ)
  obtain ⟨w, hw, rfl⟩ := H.rep hb.1 (hb.2.trans hℓΩ)
  obtain ⟨z, hz, rfl⟩ := H.rep hx.1 (hx.2.trans hℓΩ)
  have e : pt u ⊔ pt w = ℓ := sup_eq_rec hℓ ha.1 hb.1 ha.2 hb.2 hab
  obtain ⟨u', w', hi, e1, e2, e3⟩ := H.normal ((H.ind hu hw).1 hab) hz (e.symm ▸ hx.2) hxa hxb
  exact ⟨u', w', hi, e1.symm, e2.symm, e3⟩

theorem PuntosDe.cuarto {ℓ : α} {u w : W} (hi : Ind K u w) (hℓ : Rec o ℓ) (hℓΩ : ℓ ≤ Ω)
    (ha : pt u ∈ Ptos o ℓ) (hb : pt w ∈ Ptos o ℓ) {x : α} (hx : x ∈ Ptos o ℓ) (hxb : x ≠ pt w) :
    ∃ r : K, x = pt (u + r • w) := by
  have hu := hi.ne_left
  have hw := hi.ne_right
  obtain ⟨z, hz, rfl⟩ := H.rep hx.1 (hx.2.trans hℓΩ)
  have hab := (H.ind hu hw).2 hi
  have e : pt u ⊔ pt w = ℓ := sup_eq_rec hℓ ha.1 hb.1 ha.2 hb.2 hab
  obtain ⟨p, q, rfl⟩ := (H.linea hu hw hz hab).1 (e.symm ▸ hx.2)
  have hp : p ≠ 0 := by
    rintro rfl
    apply hxb
    rw [zero_smul, zero_add] at hz ⊢
    exact H.esc hw (fun e => hz (by rw [e, zero_smul]))
  refine ⟨p⁻¹ * q, ?_⟩
  have : p⁻¹ • (p • u + q • w) = u + (p⁻¹ * q) • w := by
    rw [smul_add, smul_smul, inv_mul_cancel₀ hp, one_smul, mul_smul]
  rw [← this, H.esc hz (inv_ne_zero hp)]

theorem PuntosDe.simA {a b c d : α} (h : sepPt K pt a b c d) : sepPt K pt b a c d := by
  obtain ⟨u, w, t, hi, ht, rfl, rfl, rfl, rfl⟩ := h
  refine ⟨w, u, t⁻¹, hi.symm, inv_pos.2 ht, rfl, rfl, by rw [add_comm], ?_⟩
  have e : w - t⁻¹ • u = (-t⁻¹) • (u - t • w) := by
    rw [smul_sub, smul_smul, neg_mul, inv_mul_cancel₀ ht.ne', neg_smul, neg_smul, one_smul]; abel
  have hn : u - t • w ≠ 0 := by
    have := ind_ne hi (p := 1) (q := -t) (by simp)
    simpa [sub_eq_add_neg] using this
  rw [e, H.esc hn (neg_ne_zero.2 (inv_ne_zero ht.ne'))]

theorem PuntosDe.simC {a b c d : α} (h : sepPt K pt a b c d) : sepPt K pt c d a b := by
  obtain ⟨u, w, t, hi, ht, rfl, rfl, rfl, rfl⟩ := h
  have h1 : (1 + t) ≠ 0 := by positivity
  have hi' : Ind K (t • (u + w)) (u - t • w) := by
    intro x y e
    have := hi (x * t + y) (x * t - y * t) (by
      rw [← e]; simp only [smul_add, smul_sub, add_smul, sub_smul, mul_smul]; abel)
    have e2 : y * (1 + t) = 0 := by
      have h3 := this.1; have h4 := this.2
      rw [mul_add, mul_one]
      have : x * t = -y := eq_neg_of_add_eq_zero_left h3
      rw [this] at h4
      rw [← neg_eq_zero, neg_add, ← sub_eq_add_neg]; exact h4
    have hy := (mul_eq_zero.1 e2).resolve_right h1
    have hx := this.1
    rw [hy, add_zero] at hx
    exact ⟨(mul_eq_zero.1 hx).resolve_right ht.ne', hy⟩
  have n1 : u + w ≠ 0 := by simpa using ind_ne hi (p := 1) (q := 1) (by simp)
  refine ⟨t • (u + w), u - t • w, t, hi', ht, (H.esc n1 ht.ne').symm, rfl, ?_, ?_⟩
  · have : t • (u + w) + (u - t • w) = (1 + t) • u := by rw [add_smul, one_smul, smul_add]; abel
    rw [this, H.esc hi.ne_left h1]
  · have : t • (u + w) - t • (u - t • w) = (t * (1 + t)) • w := by
      rw [mul_add, mul_one, add_smul, mul_smul, smul_add, smul_sub]; abel
    rw [this, H.esc hi.ne_right (mul_ne_zero ht.ne' h1)]

/-- (O1) para la separación del signo. -/
theorem PuntosDe.sep {ℓ : α} (hℓ : Rec o ℓ) (hℓΩ : ℓ ≤ Ω) :
    Sep (Ptos o ℓ) (SepEn (sepPt K pt) o ℓ) := by
  have ne : ∀ {u w : W}, Ind K u w → ∀ {p q p' q' : K}, ¬ (p = 0 ∧ q = 0) → ¬ (p' = 0 ∧ q' = 0) →
      pt (p • u + q • w) = pt (p' • u + q' • w) → ∃ k : K, p' = k * p ∧ q' = k * q := by
    intro u w hi p q p' q' h h' e
    obtain ⟨k, hk⟩ := (H.igual (ind_ne hi h) (ind_ne hi h')).1 e
    refine ⟨k, ?_⟩
    rw [smul_add, smul_smul, smul_smul] at hk
    exact hi.comb hk
  have dist : ∀ {a b c d : α}, SepEn (sepPt K pt) o ℓ a b c d →
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
    rintro a b c d ⟨⟨u, w, t, hi, ht, rfl, rfl, rfl, rfl⟩, -⟩
    have e1 : pt u = pt ((1 : K) • u + (0 : K) • w) := by simp
    have e2 : pt w = pt ((0 : K) • u + (1 : K) • w) := by simp
    have e3 : pt (u + w) = pt ((1 : K) • u + (1 : K) • w) := by simp
    have e4 : pt (u - t • w) = pt ((1 : K) • u + (-t) • w) := by simp [sub_eq_add_neg]
    rw [e1, e2, e3, e4]
    have ht' := ht.ne'
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro e <;>
      obtain ⟨k, k1, k2⟩ := ne hi (by simp) (by simp) e <;> simp at k1 k2
    all_goals first
      | exact ht' k2
      | exact absurd (k2.trans k1.symm) (((neg_neg_of_pos ht).trans one_pos).ne)
  have excl : ∀ {a b c d : α}, SepEn (sepPt K pt) o ℓ a b c d → ¬ SepEn (sepPt K pt) o ℓ a c b d := by
    rintro a b c d ⟨⟨u, w, t, hi, ht, rfl, rfl, rfl, rfl⟩, ha, hb, hc, hd⟩ ⟨h, -⟩
    -- en la base `u, −(u + w)`: `w` es la suma y `u − t w` tiene razón positiva
    have hi' : Ind K u (-(u + w)) := by
      have := (hi.gen (one_ne_zero (α := K)) 1).neg_right
      rwa [one_smul, one_smul, add_comm w u] at this
    have n1 : u + w ≠ 0 := by simpa using ind_ne hi (p := 1) (q := 1) (by simp)
    have h1 : (1 + t) ≠ 0 := by positivity
    have hpos : 0 < (1 + t)⁻¹ * t := mul_pos (inv_pos.2 (by positivity)) ht
    have e1 : pt (u + w) = pt (-(u + w)) := by
      rw [← neg_one_smul K, H.esc n1 (by simp)]
    have e2 : pt w = pt (u + -(u + w)) := by
      have : u + -(u + w) = (-1 : K) • w := by rw [neg_one_smul]; abel
      rw [this, H.esc hi.ne_right (by simp)]
    have n4 : u - t • w ≠ 0 := by
      have := ind_ne hi (p := 1) (q := -t) (by simp)
      simpa [sub_eq_add_neg] using this
    have e3 : pt (u - t • w) = pt (u + ((1 + t)⁻¹ * t) • -(u + w)) := by
      have : u + ((1 + t)⁻¹ * t) • -(u + w) = (1 + t)⁻¹ • (u - t • w) := by
        have e : u = ((1 + t)⁻¹ * (1 + t)) • u := by rw [inv_mul_cancel₀ h1, one_smul]
        nth_rw 1 [e]
        rw [mul_smul, mul_smul, ← smul_add]
        congr 1
        rw [add_smul, one_smul, smul_neg, smul_add]; abel
      rw [this, H.esc n4 (inv_ne_zero h1)]
    rw [e1, e2, e3, H.signo hi'] at h
    exact lt_asymm h hpos
  refine ⟨fun h => h.2, dist, ?_, ?_, excl, ?_, ?_, ?_⟩
  · rintro a b c d ⟨h, ha, hb, hc, hd⟩; exact ⟨H.simA h, hb, ha, hc, hd⟩
  · rintro a b c d ⟨h, ha, hb, hc, hd⟩; exact ⟨H.simC h, hc, hd, ha, hb⟩
  · intro a b c d ha hb hc hd hab hac had hbc hbd hcd
    obtain ⟨u, w, hi, rfl, rfl, rfl⟩ := H.en_recta hℓ hℓΩ ha hb hab hc hac.symm hbc.symm
    obtain ⟨r, rfl⟩ := H.cuarto hi hℓ hℓΩ ha hb hd hbd.symm
    have n4 : u + r • w ≠ 0 := by simpa using ind_ne hi (p := 1) (q := r) (by simp)
    have n1 : u + w ≠ 0 := by simpa using ind_ne hi (p := 1) (q := 1) (by simp)
    have r0 : r ≠ 0 := by rintro rfl; exact had (by simp)
    have r1 : r ≠ 1 := by rintro rfl; exact hcd (by simp)
    rcases lt_or_gt_of_ne r0 with h | h
    · exact Or.inl ⟨(H.signo hi r).2 h, ha, hb, hc, hd⟩
    rcases lt_or_gt_of_ne r1 with h' | h'
    · -- `0 < r < 1`: `AC // BD`
      right; left
      refine ⟨⟨u, -(u + w), (1 - r)⁻¹ * r, ?_, mul_pos (inv_pos.2 (sub_pos.2 h')) h, rfl, ?_, ?_, ?_⟩,
        ha, hc, hb, hd⟩
      · have := (hi.gen (one_ne_zero (α := K)) 1).neg_right
        rwa [one_smul, one_smul, add_comm w u] at this
      · rw [← neg_one_smul K, H.esc n1 (by simp)]
      · have : u + -(u + w) = (-1 : K) • w := by rw [neg_one_smul]; abel
        rw [this, H.esc hi.ne_right (by simp)]
      · have h1 := (sub_pos.2 h').ne'
        have : u - ((1 - r)⁻¹ * r) • -(u + w) = (1 - r)⁻¹ • (u + r • w) := by
          have e : u = ((1 - r)⁻¹ * (1 - r)) • u := by rw [inv_mul_cancel₀ h1, one_smul]
          nth_rw 1 [e]
          rw [mul_smul, mul_smul, ← smul_sub]
          congr 1
          rw [sub_smul, one_smul, smul_neg, smul_add]; abel
        rw [this, H.esc n4 (inv_ne_zero h1)]
    · -- `r > 1`: `AD // BC`
      right; right
      have h1 := (sub_pos.2 h').ne'
      refine ⟨⟨u, -(u + r • w), (r - 1)⁻¹, ?_, inv_pos.2 (sub_pos.2 h'), rfl, ?_, ?_, ?_⟩,
        ha, hd, hb, hc⟩
      · have := (hi.gen r0 1).neg_right
        rwa [one_smul, add_comm _ u] at this
      · rw [← neg_one_smul K, H.esc n4 (by simp)]
      · have : u + -(u + r • w) = (-r) • w := by rw [neg_smul]; abel
        rw [this, H.esc hi.ne_right (neg_ne_zero.2 r0)]
      · have : u - (r - 1)⁻¹ • -(u + r • w) = ((r - 1)⁻¹ * r) • (u + w) := by
          have e : u = ((r - 1)⁻¹ * (r - 1)) • u := by rw [inv_mul_cancel₀ h1, one_smul]
          nth_rw 1 [e]
          rw [mul_smul, mul_smul, ← smul_sub]
          congr 1
          rw [sub_smul, one_smul, smul_add]; abel
        rw [this, H.esc n1 (mul_ne_zero (inv_ne_zero h1) r0)]
  · rintro a b c d e ⟨h1, ha, hb, hc, hd⟩ h2
    have he := h2.2.2.2.2
    obtain ⟨-, d2, d3, -, d5, -⟩ := dist h2
    refine ⟨?_, ha, hb, hd, he⟩
    obtain ⟨u, w, t, hi, ht, rfl, rfl, rfl, rfl⟩ := h1
    obtain ⟨r, rfl⟩ := H.cuarto hi hℓ hℓΩ ha hb he (dist h2).2.2.2.2.2.symm
    have r0 : r ≠ 0 := by rintro rfl; exact d3 (by simp)
    have hr : 0 < r := by
      refine lt_of_le_of_ne (not_lt.1 fun h => ?_) r0.symm
      exact excl ⟨(H.signo hi r).2 h, ha, hb, hc, he⟩ h2
    have hi' := hi.smul_right (neg_ne_zero.2 ht.ne')
    have e1 : pt w = pt ((-t) • w) := (H.esc hi.ne_right (neg_ne_zero.2 ht.ne')).symm
    have e2 : u - t • w = u + (-t) • w := by rw [neg_smul, sub_eq_add_neg]
    have e3 : u + r • w = u + (-(r * t⁻¹)) • ((-t) • w) := by
      rw [smul_smul, neg_mul_neg, mul_assoc, inv_mul_cancel₀ ht.ne', mul_one]
    rw [e1, e2, e3, H.signo hi']
    exact neg_neg_of_pos (mul_pos hr (inv_pos.2 ht))
  · intro a b c ha hb hc hab hac hbc
    obtain ⟨u, w, hi, rfl, rfl, rfl⟩ := H.en_recta hℓ hℓΩ ha hb hab hc hac.symm hbc.symm
    have n : u - (1 : K) • w ≠ 0 := by
      have := ind_ne hi (p := 1) (q := -1) (by simp)
      simpa [sub_eq_add_neg] using this
    refine ⟨pt (u - (1 : K) • w), ⟨u, w, 1, hi, one_pos, rfl, rfl, rfl, rfl⟩, ha, hb, hc, (H.pto n).1, ?_⟩
    have e : pt u ⊔ pt w = ℓ := sup_eq_rec hℓ ha.1 hb.1 ha.2 hb.2 hab
    rw [← e]
    exact (H.linea hi.ne_left hi.ne_right n hab).2 ⟨1, -1, by simp [sub_eq_add_neg]⟩

/-- (O2) para la separación del signo: la proyección central conserva la separación. -/
theorem PuntosDe.persp {P ℓ m Z : α} (hP : Pla o P) (hPΩ : P ≤ Ω) (hℓ : Rec o ℓ) (hm : Rec o m)
    (hℓP : ℓ ≤ P) (hmP : m ≤ P) (hZ : Pto o Z) (hZP : Z ≤ P) (hZℓ : ¬ Z ≤ ℓ) (hZm : ¬ Z ≤ m)
    {a b c d : α} (h : SepEn (sepPt K pt) o ℓ a b c d) :
    SepEn (sepPt K pt) o m ((Z ⊔ a) ⊓ m) ((Z ⊔ b) ⊓ m) ((Z ⊔ c) ⊓ m) ((Z ⊔ d) ⊓ m) := by
  obtain ⟨⟨u, w, t, hi, ht, rfl, rfl, rfl, rfl⟩, ha, hb, hc, hd⟩ := h
  obtain ⟨z, hz, rfl⟩ := H.rep hZ (hZP.trans hPΩ)
  have neZ : ∀ {x : α}, x ∈ Ptos o ℓ → pt z ≠ x := fun hx e => hZℓ (e ▸ hx.2)
  -- imagen de un punto de `ℓ`
  have im : ∀ {x : W}, x ≠ 0 → pt x ∈ Ptos o ℓ →
      ∃ k : K, x + k • z ≠ 0 ∧ (pt z ⊔ pt x) ⊓ m = pt (x + k • z) := by
    intro x hx hxℓ
    have r := (pto_inf hZ hxℓ.1 (neZ hxℓ)).2
    have hrP : pt z ⊔ pt x ≤ P := sup_le hZP (hxℓ.2.trans hℓP)
    have hp := corte hP r hm hrP hmP (fun e => hZm (e ▸ le_sup_left))
    obtain ⟨y, hy, ey⟩ := H.rep hp (inf_le_right.trans (hmP.trans hPΩ))
    obtain ⟨p, q, rfl⟩ := (H.linea hz hx hy (neZ hxℓ)).1 (ey ▸ inf_le_left)
    have hq : q ≠ 0 := by
      rintro rfl
      apply hZm
      rw [zero_smul, add_zero] at ey hy
      have hp0 : p ≠ 0 := fun e => hy (by rw [e, zero_smul])
      rw [← H.esc hz hp0, ← ey]; exact inf_le_right
    have e : x + (q⁻¹ * p) • z = q⁻¹ • (p • z + q • x) := by
      rw [smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hq, one_smul, add_comm]
    refine ⟨q⁻¹ * p, ?_, ?_⟩
    · rw [e]; exact smul_ne_zero (inv_ne_zero hq) hy
    · rw [ey, e, H.esc hy (inv_ne_zero hq)]
  have hu := hi.ne_left
  have hw := hi.ne_right
  have n1 : u + w ≠ 0 := by simpa using ind_ne hi (p := 1) (q := 1) (by simp)
  have n4 : u - t • w ≠ 0 := by
    have := ind_ne hi (p := 1) (q := -t) (by simp)
    simpa [sub_eq_add_neg] using this
  -- `z` no está en el plano de vectores de `ℓ`
  have hzl : ∀ p q k : K, p • u + q • w = k • z → k = 0 := by
    intro p q k e
    by_contra hk
    apply hZℓ
    have h1 : pt z ≤ pt u ⊔ pt w := by
      refine (H.linea hu hw hz ((H.ind hu hw).2 hi)).2 ⟨k⁻¹ * p, k⁻¹ * q, ?_⟩
      rw [mul_smul, mul_smul, ← smul_add, e, smul_smul, inv_mul_cancel₀ hk, one_smul]
    exact h1.trans (sup_le ha.2 hb.2)
  obtain ⟨k1, m1, e1⟩ := im hu ha
  obtain ⟨k2, m2, e2⟩ := im hw hb
  obtain ⟨k3, m3, e3⟩ := im n1 hc
  obtain ⟨k4, m4, e4⟩ := im n4 hd
  have hi' : Ind K (u + k1 • z) (w + k2 • z) := by
    intro x y e
    have e' : x • u + y • w = (-(x * k1 + y * k2)) • z := by
      rw [neg_smul, eq_neg_iff_add_eq_zero, ← e]
      simp only [smul_add, add_smul, mul_smul]; abel
    have := hzl _ _ _ e'
    rw [this, zero_smul] at e'
    exact hi x y e'
  have en : ∀ {x : W} {k : K}, (pt z ⊔ pt x) ⊓ m = pt (x + k • z) → pt (x + k • z) ≤ m :=
    fun h => h ▸ inf_le_right
  -- los puntos de `m` son combinaciones de las dos primeras imágenes
  have em : pt (u + k1 • z) ⊔ pt (w + k2 • z) = m :=
    sup_eq_rec hm (H.pto m1).1 (H.pto m2).1 (en e1) (en e2) ((H.ind m1 m2).2 hi')
  have coef : ∀ {p q k : K}, p • u + q • w + k • z ≠ 0 → pt (p • u + q • w + k • z) ≤ m →
      k = p * k1 + q * k2 := by
    intro p q k h0 h
    obtain ⟨p', q', e⟩ := (H.linea m1 m2 h0 ((H.ind m1 m2).2 hi')).1 (em.symm ▸ h)
    have e' : (p - p') • u + (q - q') • w = (p' * k1 + q' * k2 - k) • z := by
      have h3 : (p - p') • u + (q - q') • w - (p' * k1 + q' * k2 - k) • z =
          (p • u + q • w + k • z) - (p' • (u + k1 • z) + q' • (w + k2 • z)) := by
        simp only [smul_add, add_smul, sub_smul, mul_smul]; abel
      rw [e, sub_self] at h3
      exact sub_eq_zero.1 h3
    have h1 := hzl _ _ _ e'
    rw [h1, zero_smul] at e'
    obtain ⟨a1, a2⟩ := hi _ _ e'
    rw [sub_eq_zero.1 a1, sub_eq_zero.1 a2]; exact (sub_eq_zero.1 h1).symm
  have c3 : u + w + k3 • z = (u + k1 • z) + (w + k2 • z) := by
    have h0 : (1 : K) • u + (1 : K) • w + k3 • z ≠ 0 := by simpa using m3
    have := coef h0 (by simpa using en e3)
    rw [this]; simp only [one_mul, add_smul]; abel
  have c4 : u - t • w + k4 • z = (u + k1 • z) - t • (w + k2 • z) := by
    have h0 : (1 : K) • u + (-t) • w + k4 • z ≠ 0 := by simpa [sub_eq_add_neg] using m4
    have := coef h0 (by simpa [sub_eq_add_neg] using en e4)
    rw [this]; simp only [one_mul, add_smul, neg_mul, neg_smul, mul_smul, smul_add]; abel
  refine ⟨⟨_, _, t, hi', ht, e1, e2, by rw [e3, c3], by rw [e4, c4]⟩, ?_, ?_, ?_, ?_⟩
  · rw [e1]; exact ⟨(H.pto m1).1, en e1⟩
  · rw [e2]; exact ⟨(H.pto m2).1, en e2⟩
  · rw [e3]; exact ⟨(H.pto m3).1, en e3⟩
  · rw [e4]; exact ⟨(H.pto m4).1, en e4⟩

end

/-! ## En la ventana -/

variable {o Ω I O E : α}

namespace EspAf

universe u
variable {α : Type u} [Lattice α] [Valuado α] {o Ω I O E : α}
variable (S : EspAf o Ω I) (C : Carta.Coord o Ω I O E)

/-- El punto de la ventana de un vector de `K × V`. -/
noncomputable def ptV (x : Kc S C × Vc S C) : α := ((S.isoTotal C).symm (Submodule.span _ {x})).1

theorem ptV_le (x : Kc S C × Vc S C) {y : α} (hoy : o ≤ y) (hy : y ≤ Ω) :
    S.ptV C x ≤ y ↔ x ∈ S.proy C y := by
  have h := (S.isoTotal C).symm_apply_le (y := Submodule.span _ {x}) (x := ⟨y, hoy, hy⟩)
  have h2 : S.ptV C x ≤ y ↔ (S.isoTotal C).symm (Submodule.span _ {x}) ≤ ⟨y, hoy, hy⟩ := Iff.rfl
  rw [h2, h, Submodule.span_singleton_le_iff_mem]; rfl

theorem puntosDe : PuntosDe (K := Kc S C) o Ω (S.ptV C) := by
  have hoΩ := S.oI.trans S.hI
  obtain ⟨n, -, hn, hf, ⟨b⟩⟩ : ∃ n : ℕ, 2 ≤ n ∧ v Ω = v o + 1 + n ∧
      FiniteDimensional (Kc S C) (Vc S C) ∧ Nonempty (Unit) := by
    have hv := S.alt
    have hn : v Ω = v o + 1 + ((v Ω - v o - 1).toNat : ℕ) := by omega
    exact ⟨_, by omega, hn, (dim_total (S := S) (C := C) hn).1, ⟨()⟩⟩
  have hd := (dim_total (S := S) (C := C) hn).2
  have hN : v Ω = v o + finrank (Kc S C) (Kc S C × Vc S C) := by
    rw [finrank_prod, finrank_self, hd]; push_cast; omega
  have niv := nivel_dim (S.isoTotal C) hoΩ hN
  have cota : ∀ x, o ≤ S.ptV C x ∧ S.ptV C x ≤ Ω := fun x =>
    ((S.isoTotal C).symm (Submodule.span _ {x})).2
  have pto : ∀ {u : Kc S C × Vc S C}, u ≠ 0 → Pto o (S.ptV C u) ∧ S.ptV C u ≤ Ω := by
    intro u hu
    refine ⟨⟨(cota u).1, ?_⟩, (cota u).2⟩
    have := niv (Submodule.span _ {u})
    rw [finrank_span_singleton hu] at this
    exact_mod_cast this
  have inj : ∀ {U U' : Submodule (Kc S C) (Kc S C × Vc S C)},
      ((S.isoTotal C).symm U).1 = ((S.isoTotal C).symm U').1 → U = U' := fun h =>
    (S.isoTotal C).symm.injective (Subtype.ext h)
  refine ⟨pto, ?_, ?_, ?_⟩
  · intro x hx hxΩ
    set U := S.isoTotal C ⟨x, hx.1, hxΩ⟩ with hU
    have h1 := niv U
    rw [hU, OrderIso.symm_apply_apply] at h1
    have h2 : finrank (Kc S C) U = 1 := by
      have := hx.2
      have h3 : (finrank (Kc S C) U : ℤ) = 1 := by rw [hU]; simp only at h1; omega
      exact_mod_cast h3
    obtain ⟨u, hu, hs⟩ := finrank_eq_one_iff'.1 h2
    refine ⟨u.1, fun e => hu (Subtype.ext e), ?_⟩
    have e : Submodule.span (Kc S C) {u.1} = U := by
      apply le_antisymm ((Submodule.span_singleton_le_iff_mem _ _).2 u.2)
      intro w hw
      obtain ⟨c, hc⟩ := hs ⟨w, hw⟩
      exact Submodule.mem_span_singleton.2 ⟨c, congrArg Subtype.val hc⟩
    show x = ((S.isoTotal C).symm (Submodule.span _ {u.1})).1
    rw [e, hU, OrderIso.symm_apply_apply]
  · intro u w hu hw
    constructor
    · intro h
      have := inj h
      have hm : w ∈ Submodule.span (Kc S C) {u} := this ▸ Submodule.mem_span_singleton_self w
      obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.1 hm
      exact ⟨k, hk.symm⟩
    · rintro ⟨k, rfl⟩
      have hk : k ≠ 0 := by rintro rfl; exact hw (zero_smul _ _)
      unfold ptV
      rw [Submodule.span_singleton_smul_eq (IsUnit.mk0 k hk)]
  · intro u w x hu hw hx hne
    have hr := (pto_inf (pto hu).1 (pto hw).1 hne).2
    have hrΩ : S.ptV C u ⊔ S.ptV C w ≤ Ω := sup_le (pto hu).2 (pto hw).2
    rw [S.ptV_le C x hr.1 hrΩ]
    set U := S.proy C (S.ptV C u ⊔ S.ptV C w) with hU
    have mu : u ∈ U := (S.ptV_le C u hr.1 hrΩ).1 le_sup_left
    have mw : w ∈ U := (S.ptV_le C w hr.1 hrΩ).1 le_sup_right
    constructor
    · intro hxU
      -- `ptV u ⊔ ptV w ≤` el objeto de `⟨u, w⟩`
      set W := Submodule.span (Kc S C) {u, w} with hW
      have k1 : S.ptV C u ≤ ((S.isoTotal C).symm W).1 :=
        (S.isoTotal C).symm.monotone ((Submodule.span_singleton_le_iff_mem _ _).2
          (Submodule.subset_span (by simp)))
      have k2 : S.ptV C w ≤ ((S.isoTotal C).symm W).1 :=
        (S.isoTotal C).symm.monotone ((Submodule.span_singleton_le_iff_mem _ _).2
          (Submodule.subset_span (by simp)))
      have k3 : U ≤ W := by
        have h4 : (⟨_, hr.1, hrΩ⟩ : Set.Icc o Ω) ≤ (S.isoTotal C).symm W := sup_le k1 k2
        exact (S.isoTotal C).le_symm_apply.1 h4
      obtain ⟨p, q, e⟩ := Submodule.mem_span_pair.1 (k3 hxU)
      exact ⟨p, q, e.symm⟩
    · rintro ⟨p, q, rfl⟩
      exact U.add_mem (U.smul_mem p mu) (U.smul_mem q mw)

/-- **Todo orden de `K` da una separación en la ventana**, sobre un fondo de cualquier nivel: vale (O1)
en todas las rectas, (O2) en todos los planos, y los positivos de `O ⊔ E` son los del orden. -/
theorem exists_separacion [LinearOrder (Kc S C)] [IsStrictOrderedRing (Kc S C)] :
    ∃ R : α → α → α → α → Prop,
      (∀ ℓ, Rec o ℓ → ℓ ≤ Ω → Sep (Ptos o ℓ) (SepEn R o ℓ)) ∧
      (∀ P ℓ m Z : α, Pla o P → P ≤ Ω → Rec o ℓ → Rec o m → ℓ ≤ P → m ≤ P → Pto o Z → Z ≤ P →
        ¬ Z ≤ ℓ → ¬ Z ≤ m → ∀ a b c d, SepEn R o ℓ a b c d →
          SepEn R o m ((Z ⊔ a) ⊓ m) ((Z ⊔ b) ⊓ m) ((Z ⊔ c) ⊓ m) ((Z ⊔ d) ⊓ m)) ∧
      ∀ r : Kc S C, 0 < r ↔ PosV R S C r := by
  have H := S.puntosDe C
  refine ⟨sepPt (Kc S C) (S.ptV C), fun ℓ hℓ hℓΩ => H.sep hℓ hℓΩ,
    fun P ℓ m Z hP hPΩ hℓ hm hℓP hmP hZ hZP hZℓ hZm a b c d h =>
      H.persp hP hPΩ hℓ hm hℓP hmP hZ hZP hZℓ hZm h, fun r => ?_⟩
  -- los puntos `O`, `X∞`, `E`, `r` en coordenadas homogéneas
  let e : Vc S C := S.pt C C.hE
  have he : e ≠ 0 := fun h => C.hOE (congrArg Subtype.val h).symm
  have hrec := (pto_inf C.hO.1 C.hE.1 C.hOE).2
  have hrΩ : O ⊔ E ≤ Ω := sup_le C.hO.2.1 C.hE.2.1
  have uno : ∀ P : Vc S C, S.ptV C ((1 : Kc S C), P) = P.1 := fun P =>
    pto_eq (H.pto (by simp)).1 P.2.1
      ((S.ptV_le C _ P.2.1.1 P.2.2.1).2 ((mem_proy_uno P.2.1.1 P.2.2.1).2 le_rfl))
  have hX : Pto o ((O ⊔ E) ⊓ I) := S.dir C.hO C.hE C.hOE
  have inf' : S.ptV C ((0 : Kc S C), e) = (O ⊔ E) ⊓ I := by
    refine pto_eq (H.pto (by simpa using he)).1 hX ?_
    rw [S.ptV_le C _ hX.1 (inf_le_right.trans S.hI), mem_proy_cero hX.1 (inf_le_right.trans S.hI),
      inf_assoc, inf_idem, mem_direc, S.linea_dir C.hO C.hE C.hOE]
    exact le_sup_right
  have hi : Ind (Kc S C) ((1 : Kc S C), (0 : Vc S C)) ((0 : Kc S C), e) := by
    intro x y h
    simp only [Prod.smul_mk, smul_eq_mul, mul_one, smul_zero, mul_zero, Prod.mk_add_mk, add_zero,
      zero_add, Prod.mk_eq_zero] at h
    exact ⟨h.1, (smul_eq_zero.1 h.2).resolve_right he⟩
  have hr : (r • e).1 = r.1 := by
    obtain ⟨π, hπ, hπΩ, c, e', -⟩ := S.plano3 C.hO C.hE C.hE
    exact (S.mulE_eq C r.2 C.hE hπ hπΩ c e' e').trans
      ((S.carta hπ hπΩ C.hO c).mul_uno (bajaC C c e') (bajaL r.2 c e'))
  have hs := H.signo hi r
  have a1 : ((1 : Kc S C), (0 : Vc S C)) + ((0 : Kc S C), e) = (1, e) := by simp
  have a2 : ((1 : Kc S C), (0 : Vc S C)) + r • ((0 : Kc S C), e) = (1, r • e) := by simp
  rw [a1, a2, uno, uno, uno, inf', hr] at hs
  have mem : O ∈ Ptos o (O ⊔ E) ∧ (O ⊔ E) ⊓ I ∈ Ptos o (O ⊔ E) ∧ E ∈ Ptos o (O ⊔ E) ∧
      r.1 ∈ Ptos o (O ⊔ E) :=
    ⟨⟨C.hO.1, le_sup_left⟩, ⟨hX, inf_le_left⟩, ⟨C.hE.1, le_sup_right⟩, ⟨r.2.1.1, r.2.2⟩⟩
  have hs' : SepEn (sepPt (Kc S C) (S.ptV C)) o (O ⊔ E) O ((O ⊔ E) ⊓ I) E r.1 ↔ r < 0 :=
    ⟨fun h => hs.1 h.1, fun h => ⟨hs.2 h, mem⟩⟩
  unfold PosV
  rw [hs', not_lt]
  constructor
  · intro h
    exact ⟨fun e => h.ne' (Subtype.ext e), h.le⟩
  · rintro ⟨h1, h2⟩
    exact lt_of_le_of_ne h2 fun e => h1 (congrArg Subtype.val e.symm)

end EspAf

end HilbertIIIV
