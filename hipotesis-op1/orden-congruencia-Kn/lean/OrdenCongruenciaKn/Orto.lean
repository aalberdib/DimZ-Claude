import OrdenCongruenciaKn.Existe

/-!
# La perpendicularidad de una congruencia de `Kⁿ`

* `perp_escalar`: el ángulo de `n` y `m` es recto si y solo si `B(n,m) = 0`, en todo vértice.
* `orto_lineal`: `W ↦ W^⊥` es una ortocomplementación del retículo de subespacios.
* `orto_determina`: dos congruencias con la misma perpendicularidad coinciden.
-/

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false

namespace Congruencia

open Module

section
variable {K : Type*} {V : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup V] [Module K V] {B : LinearMap.BilinForm K V}

theorem Escalar.ind_de_orto (hB : Escalar B) {n m : V} (hn : n ≠ 0) (hm : m ≠ 0) (h : B n m = 0) :
    Ind K n m := by
  intro x y e
  have h1 := congrArg (B n) e
  have h2 := congrArg (B m) e
  simp only [map_add, map_smul, smul_eq_mul, map_zero, h, hB.sim m n, mul_zero, add_zero,
    zero_add] at h1 h2
  exact ⟨(mul_eq_zero.1 h1).resolve_right (hB.pos n hn).ne',
    (mul_eq_zero.1 h2).resolve_right (hB.pos m hm).ne'⟩

/-- El ortogonal de un subespacio. -/
def ortoB (B : LinearMap.BilinForm K V) (W : Submodule K V) : Submodule K V where
  carrier := {m | ∀ n ∈ W, B n m = 0}
  add_mem' ha hb n hn := by rw [map_add, ha n hn, hb n hn, add_zero]
  zero_mem' n _ := map_zero _
  smul_mem' c x hx n hn := by rw [map_smul, hx n hn, smul_zero]

theorem mem_ortoB {W : Submodule K V} {m : V} : m ∈ ortoB B W ↔ ∀ n ∈ W, B n m = 0 := Iff.rfl

theorem Escalar.ortoB_inf (hB : Escalar B) (W : Submodule K V) : W ⊓ ortoB B W = ⊥ := by
  rw [eq_bot_iff]
  rintro x ⟨h1, h2⟩
  by_contra hx
  exact (hB.pos x hx).ne' (h2 x h1)

theorem Escalar.ortoB_sup [FiniteDimensional K V] (hB : Escalar B) (W : Submodule K V) :
    W ⊔ ortoB B W = ⊤ := by
  have hr : B.IsRefl := fun u w h => by rw [hB.sim]; exact h
  have hn : (B.restrict W).Nondegenerate := by
    have k : ∀ x : W, (∀ y : W, B x.1 y.1 = 0) → x = 0 := fun x hx => by
      by_contra h0
      exact (hB.pos x.1 (fun e => h0 (Subtype.ext e))).ne' (hx x)
    exact ⟨fun x hx => k x hx, fun x hx => k x fun y => by rw [hB.sim]; exact hx y⟩
  have := (LinearMap.BilinForm.isCompl_orthogonal_of_restrict_nondegenerate hr hn).sup_eq_top
  refine eq_top_iff.2 (this.ge.trans (sup_le_sup le_rfl fun m hm n hn => ?_))
  exact hm n hn

theorem Escalar.ortoB_doble [FiniteDimensional K V] (hB : Escalar B) (W : Submodule K V) :
    ortoB B (ortoB B W) = W := by
  apply le_antisymm
  · intro x hx
    obtain ⟨w, hw, w', hw', rfl⟩ := Submodule.mem_sup.1 ((hB.ortoB_sup W).ge (Submodule.mem_top (x := x)))
    have h1 := hx w' hw'
    rw [map_add, hB.sim w' w, hw' w hw, zero_add] at h1
    have : w' = 0 := by by_contra h0; exact (hB.pos w' h0).ne' h1
    rw [this, add_zero]; exact hw
  · intro x hx n hn; rw [hB.sim]; exact hn x hx

theorem ortoB_anti {W W' : Submodule K V} (h : W ≤ W') : ortoB B W' ≤ ortoB B W :=
  fun _ hm n hn => hm n (h hn)

/-- **La perpendicularidad determina el producto escalar** salvo un factor positivo. -/
theorem Escalar.orto_factor {B' : LinearMap.BilinForm K V} (hB : Escalar B)
    (hq : ∀ v, ∃ z, B v v = z * z) (hB' : Escalar B') (h : ∀ n m, B n m = 0 → B' n m = 0) :
    ∃ c : K, 0 < c ∧ ∀ u w, B' u w = c * B u w := by
  by_cases h0 : ∀ v : V, v = 0
  · exact ⟨1, one_pos, fun u w => by rw [h0 u]; simp⟩
  push Not at h0
  obtain ⟨e, he⟩ := h0
  have p := hB.pos e he
  -- ortogonales de igual longitud en `B` tienen igual longitud en `B'`
  have ig : ∀ {n m : V}, B n m = 0 → B n n = B m m → B' n n = B' m m := by
    intro n m h1 h2
    have h3 := h (n + m) (n - m) (by
      simp only [map_add, map_sub, LinearMap.add_apply, h1, hB.sim m n, h2]; ring)
    have h4 := h n m h1
    simp only [map_add, map_sub, LinearMap.add_apply, h4, hB'.sim m n] at h3
    linarith
  have ot : ∀ g : V, B e g = 0 → B' g g * B e e = B' e e * B g g := by
    intro g hg
    by_cases g0 : g = 0
    · subst g0; simp
    obtain ⟨a, ha, ea⟩ := hB.raiz hq he
    obtain ⟨b, hb, eb⟩ := hB.raiz hq g0
    have h1 := ig (n := b • e) (m := a • g) (by simp [hg]) (by rw [hB.smul, hB.smul, ea, eb]; ring)
    rw [hB'.smul, hB'.smul] at h1
    rw [ea, eb]; linarith
  have quad : ∀ v : V, B' v v = B' e e / B e e * B v v := by
    intro v
    set t := B e v / B e e with ht
    set g := v - t • e with hg
    have hge : B e g = 0 := by
      rw [hg, map_sub, map_smul, smul_eq_mul, ht, div_mul_cancel₀ _ p.ne', sub_self]
    have ev : v = t • e + (1 : K) • g := by rw [hg]; module
    rw [ev, hB.comb, hB'.comb, hge, h e g hge]
    have := ot g hge
    field_simp
    linear_combination this
  refine ⟨_, div_pos (hB'.pos e he) p, fun u w => ?_⟩
  have h1 := quad (u + w)
  simp only [map_add, LinearMap.add_apply, hB.sim w u, hB'.sim w u, quad u, quad w] at h1
  linarith

end

section
variable {K : Type*} {V : Type*} [DivisionRing K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup V] [Module K V]
variable {seg seg' : V → V → V → V → Prop} {ang ang' : V → V → V → V → V → V → Prop}

/-- El ángulo de vértice `P` y lados `n, m` es recto: es igual a su suplementario. -/
def PerpE (K : Type*) {V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    (ang : V → V → V → V → V → V → Prop) (P n m : V) : Prop := GG K ang P n m P (-n) m

/-- `PerpE` dicho con puntos: el ángulo `APD` es igual a `A'PD`, con `P` entre `A` y `A'`. -/
theorem perpE_puntos (M : HilbertIIIE (Ent K) (PlK K) seg ang) (A P D : V) :
    (P ≠ A ∧ ¬ Col (Ent K) P A D ∧ ∃ A', Ent K A P A' ∧ ang A P D A' P D) ↔
      PerpE K ang P (A - P) (D - P) := by
  constructor
  · rintro ⟨h1, h2, A', ⟨hne, t, t0, t1, e⟩, h4⟩
    have hi : Ind K (A - P) (D - P) := by
      rw [← nocol_iff (O := P) (sub_ne_zero.2 h1.symm)]; simpa using h2
    have hk : 0 < t⁻¹ - 1 := sub_pos.2 ((one_lt_inv₀ t0).2 t1)
    have eA : A' = P + (t⁻¹ - 1) • -(A - P) := by
      have h5 : A' - A = t⁻¹ • (P - A) := by
        rw [eq_inv_smul_iff₀ t0.ne', eq_sub_iff_add_eq, add_comm]; exact e.symm
      have h6 : A' = A + t⁻¹ • (P - A) := by rw [← h5]; abel
      rw [h6, sub_smul, one_smul, neg_sub]; abel
    have g : GG K ang P (A - P) (D - P) P ((t⁻¹ - 1) • -(A - P)) (D - P) := by
      refine ⟨hi, hi.neg_left.smul_left hk.ne', ?_⟩
      rw [← eA, add_sub_cancel, add_sub_cancel]; exact h4
    have := IIIE.r3 M g (inv_pos.2 hk)
    rwa [smul_smul, inv_mul_cancel₀ hk.ne', one_smul] at this
  · intro g
    have hn := g.1.ne_left
    have hA : P ≠ A := fun e => hn (sub_eq_zero.2 e.symm)
    refine ⟨hA, ?_, P + -(A - P), ⟨?_, 2⁻¹, inv_pos.2 two_pos, inv_lt_one_of_one_lt₀ one_lt_two, ?_⟩,
      ?_⟩
    · have := (nocol_iff (O := P) hn).2 g.1; simpa using this
    · intro e
      have h2 : (2 : K) • (A - P) = 0 := by rw [two_smul]; nth_rw 1 [e]; abel
      exact hn ((smul_eq_zero.1 h2).resolve_left two_ne_zero)
    · have h2 : P + -(A - P) - A = (2 : K) • (P - A) := by rw [two_smul]; abel
      rw [h2, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]; abel
    · have := g.2.2
      rwa [add_sub_cancel, add_sub_cancel] at this

/-- **La perpendicularidad de una congruencia de `Kⁿ` es una ortocomplementación** `τ` del retículo de
subespacios: `m` es perpendicular a `n`, en cualquier vértice, si y solo si `m ∈ τ⟨n⟩`. -/
theorem orto_lineal [FiniteDimensional K V] (M : HilbertIIIE (Ent K) (PlK K) seg ang)
    (hV : Dim2 K V) :
    ∃ τ : Submodule K V → Submodule K V, (∀ W, τ (τ W) = W) ∧ (∀ W W', W ≤ W' → τ W' ≤ τ W) ∧
      (∀ W, W ⊓ τ W = ⊥) ∧ (∀ W, W ⊔ τ W = ⊤) ∧
      ∀ P n m : V, n ≠ 0 → m ≠ 0 → (PerpE K ang P n m ↔ m ∈ τ (Submodule.span K {n})) := by
  letI : Field K := { ‹DivisionRing K› with mul_comm := IIIE.conmutativoE M hV }
  obtain ⟨B, hB, hq, -, h2⟩ := representacionE M hV
  refine ⟨ortoB B, hB.ortoB_doble, fun W W' h => ortoB_anti h, hB.ortoB_inf, hB.ortoB_sup,
    fun P n m hn hm => ?_⟩
  have e1 : m ∈ ortoB B (Submodule.span K {n}) ↔ B n m = 0 := by
    rw [mem_ortoB]
    constructor
    · intro h; exact h n (Submodule.mem_span_singleton_self n)
    · intro h x hx
      obtain ⟨k, rfl⟩ := Submodule.mem_span_singleton.1 hx
      rw [map_smul, LinearMap.smul_apply, h, smul_zero]
  rw [e1]
  have key : ∀ hi : Ind K n m, (ang (P + n) P (P + m) (P + -n) P (P + m) ↔ B n m = 0) := by
    intro hi
    rw [h2 (ne_add hn) ((nocol_iff hn).2 hi) (ne_add (neg_ne_zero.2 hn))
      ((nocol_iff (neg_ne_zero.2 hn)).2 hi.neg_left)]
    unfold angB
    simp only [add_sub_cancel_left]
    rw [hB.cos_neg, ← hB.cos_cero hn hm]
    constructor
    · intro h; linarith
    · intro h; rw [h, neg_zero]
  constructor
  · intro h; exact (key h.1).1 h.2.2
  · intro h
    have hi := hB.ind_de_orto hn hm h
    exact ⟨hi, hi.neg_left, (key hi).2 h⟩

/-- **La perpendicularidad determina la congruencia.** -/
theorem orto_determina [FiniteDimensional K V] (M : HilbertIIIE (Ent K) (PlK K) seg ang)
    (M' : HilbertIIIE (Ent K) (PlK K) seg' ang') (hV : Dim2 K V)
    (hp : ∀ n m : V, PerpE K ang 0 n m → PerpE K ang' 0 n m) :
    (∀ {A B C D : V}, A ≠ B → C ≠ D → (seg A B C D ↔ seg' A B C D)) ∧
    ∀ {A O D A' O' D' : V}, O ≠ A → ¬ Col (Ent K) O A D → O' ≠ A' → ¬ Col (Ent K) O' A' D' →
      (ang A O D A' O' D' ↔ ang' A O D A' O' D') := by
  letI : Field K := { ‹DivisionRing K› with mul_comm := IIIE.conmutativoE M hV }
  obtain ⟨B, hB, hq, h1, h2⟩ := representacionE M hV
  obtain ⟨B', hB', hq', h1', h2'⟩ := representacionE M' hV
  have perp : ∀ {ang : V → V → V → V → V → V → Prop} {B : LinearMap.BilinForm K V}, Escalar B →
      (∀ {A O D A' O' D' : V}, O ≠ A → ¬ Col (Ent K) O A D → O' ≠ A' → ¬ Col (Ent K) O' A' D' →
        (ang A O D A' O' D' ↔ angB B A O D A' O' D')) → ∀ {n m : V}, n ≠ 0 → m ≠ 0 →
      (PerpE K ang 0 n m ↔ B n m = 0) := by
    intro ang B hB h2 n m hn hm
    have key : ∀ hi : Ind K n m, (ang (0 + n) 0 (0 + m) (0 + -n) 0 (0 + m) ↔ B n m = 0) := by
      intro hi
      rw [h2 (ne_add hn) ((nocol_iff hn).2 hi) (ne_add (neg_ne_zero.2 hn))
        ((nocol_iff (neg_ne_zero.2 hn)).2 hi.neg_left)]
      unfold angB
      simp only [add_sub_cancel_left]
      rw [hB.cos_neg, ← hB.cos_cero hn hm]
      constructor
      · intro h; linarith
      · intro h; rw [h, neg_zero]
    exact ⟨fun h => (key h.1).1 h.2.2, fun h =>
      have hi := hB.ind_de_orto hn hm h
      ⟨hi, hi.neg_left, (key hi).2 h⟩⟩
  obtain ⟨c, hc, e⟩ := hB.orto_factor hq hB' (fun n m h => by
    by_cases hn : n = 0
    · rw [hn]; simp
    by_cases hm : m = 0
    · rw [hm]; simp
    exact (perp hB' h2' hn hm).1 (hp n m ((perp hB h2 hn hm).2 h)))
  have ec : ∀ u w, cosB B' u w = cosB B u w := by
    intro u w
    unfold cosB
    rw [e, e, e, abs_mul, abs_of_pos hc,
      show c * B u w * (c * |B u w|) = (c * c) * (B u w * |B u w|) by ring,
      show c * B u u * (c * B w w) = (c * c) * (B u u * B w w) by ring,
      mul_div_mul_left _ _ (mul_pos hc hc).ne']
  constructor
  · intro A C D F h h'
    rw [h1 h h', h1' h h']; unfold segB; rw [e, e]
    exact ⟨fun h => by rw [h], fun h => mul_left_cancel₀ hc.ne' h⟩
  · intro A O D A' O' D' a1 a2 a3 a4
    rw [h2 a1 a2 a3 a4, h2' a1 a2 a3 a4]; unfold angB; rw [ec, ec]

end

end Congruencia
