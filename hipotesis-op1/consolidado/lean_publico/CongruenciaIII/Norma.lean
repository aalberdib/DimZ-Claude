import CongruenciaIII.Necesidad

/-!
# Del anillo al grupo III: la congruencia de un marco

`K` es un cuerpo ordenado y `e, f` una base del plano. En las coordenadas `v = X v · e + Y v · f`:

* `norma v = (X v)² + (Y v)²`; `segN A B C D`: `B − A` y `D − C` tienen igual norma;
* `cot u w = ⟨u, w⟩ / |det(u, w)|`; `angN`: igual cotangente.

`sin_transporte`: III.2–III.5 valen sobre **todo** cuerpo ordenado. `transporte_iff`: III.1 vale si
y solo si `K` es pitagórico. `representacion`: toda congruencia es la de un marco ortonormal suyo.
-/

set_option linter.unusedSectionVars false

namespace Congruencia

variable {K : Type*} {V : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup V] [Module K V]

/-- Toda suma de dos cuadrados es un cuadrado. -/
def Pitagorico (K : Type*) [Mul K] [Add K] : Prop := ∀ x y : K, ∃ z : K, x * x + y * y = z * z

/-- Coordenadas en la base `e, f`. -/
structure Coo (e f : V) (X Y : V → K) : Prop where
  ind : Ind K e f
  rep : ∀ v, v = X v • e + Y v • f

theorem existe_coo (h2 : Plano2 K V) {e f : V} (h : Ind K e f) : ∃ X Y : V → K, Coo e f X Y := by
  choose X Y hXY using h2.2 e f h
  exact ⟨X, Y, h, hXY⟩

/-- Norma de `v`. -/
def norma (X Y : V → K) (v : V) : K := X v * X v + Y v * Y v
/-- Producto escalar. -/
def pesc (X Y : V → K) (u w : V) : K := X u * X w + Y u * Y w
/-- Determinante. -/
def dete (X Y : V → K) (u w : V) : K := X u * Y w - Y u * X w
/-- Cotangente del ángulo (sin orientar) de `u` y `w`. -/
def cot (X Y : V → K) (u w : V) : K := pesc X Y u w / |dete X Y u w|

/-- Igualdad de segmentos del marco. -/
def segN (X Y : V → K) (A B C D : V) : Prop := norma X Y (B - A) = norma X Y (D - C)
/-- Igualdad de ángulos del marco. -/
def angN (X Y : V → K) (A O B A' O' B' : V) : Prop :=
  cot X Y (A - O) (B - O) = cot X Y (A' - O') (B' - O')

namespace Coo
variable {e f : V} {X Y : V → K} (c : Coo e f X Y)
include c

theorem eval (x y : K) : X (x • e + y • f) = x ∧ Y (x • e + y • f) = y := by
  have := c.ind.comb (c.rep (x • e + y • f))
  exact ⟨this.1.symm, this.2.symm⟩

theorem lin (x y : K) (u w : V) : X (x • u + y • w) = x * X u + y * X w ∧
    Y (x • u + y • w) = x * Y u + y * Y w := by
  have : x • u + y • w = (x * X u + y * X w) • e + (x * Y u + y * Y w) • f := by
    conv_lhs => rw [c.rep u, c.rep w]
    module
  rw [this]; exact c.eval _ _

theorem smul (x : K) (u : V) : X (x • u) = x * X u ∧ Y (x • u) = x * Y u := by
  simpa using c.lin x 0 u u

theorem sub (u w : V) : X (u - w) = X u - X w ∧ Y (u - w) = Y u - Y w := by
  have := c.lin 1 (-1) u w
  simpa [sub_eq_add_neg] using this

theorem neg (u : V) : X (-u) = -X u ∧ Y (-u) = -Y u := by
  simpa using c.smul (-1) u

theorem norma_pos {v : V} (hv : v ≠ 0) : 0 < norma X Y v := by
  unfold norma
  rcases eq_or_ne (X v) 0 with h | h
  · rcases eq_or_ne (Y v) 0 with h' | h'
    · exact (hv (by rw [c.rep v, h, h']; simp)).elim
    · have := mul_self_pos.2 h'; have := mul_self_nonneg (X v); linarith
  · have := mul_self_pos.2 h; have := mul_self_nonneg (Y v); linarith

theorem dete_ne {u w : V} : Ind K u w ↔ dete X Y u w ≠ 0 := by
  unfold dete
  constructor
  · intro h h0
    have h1 := h (Y w) (-Y u) (by
      rw [c.rep (Y w • u + -Y u • w), (c.lin _ _ u w).1, (c.lin _ _ u w).2]
      rw [show Y w * X u + -Y u * X w = 0 by linear_combination h0,
        show Y w * Y u + -Y u * Y w = 0 by ring]; simp)
    have h3 := h (X w) (-X u) (by
      rw [c.rep (X w • u + -X u • w), (c.lin _ _ u w).1, (c.lin _ _ u w).2]
      rw [show X w * X u + -X u * X w = 0 by ring,
        show X w * Y u + -X u * Y w = 0 by linear_combination -h0]; simp)
    exact h.ne_left (by rw [c.rep u, neg_eq_zero.1 h1.2, neg_eq_zero.1 h3.2]; simp)
  · intro h x y h0
    have e1 := (c.lin x y u w).1
    have e2 := (c.lin x y u w).2
    rw [h0] at e1 e2
    have z := c.smul 0 u
    rw [zero_smul, zero_mul, zero_mul] at z
    rw [z.1] at e1; rw [z.2] at e2
    constructor
    · exact (mul_eq_zero.1 (show x * (X u * Y w - Y u * X w) = 0 by
        linear_combination -(Y w) * e1 + (X w) * e2)).resolve_right h
    · exact (mul_eq_zero.1 (show y * (X u * Y w - Y u * X w) = 0 by
        linear_combination (Y u) * e1 - (X u) * e2)).resolve_right h

theorem norma_smul (k : K) (v : V) : norma X Y (k • v) = k * k * norma X Y v := by
  unfold norma; rw [(c.smul k v).1, (c.smul k v).2]; ring

theorem dete_comb (x y : K) (u w : V) : dete X Y u (x • u + y • w) = y * dete X Y u w := by
  unfold dete; rw [(c.lin x y u w).1, (c.lin x y u w).2]; ring

theorem pesc_comb (x y : K) (u w : V) :
    pesc X Y u (x • u + y • w) = x * norma X Y u + y * pesc X Y u w := by
  unfold pesc norma; rw [(c.lin x y u w).1, (c.lin x y u w).2]; ring

theorem cot_smul {k : K} (hk : 0 < k) (u w : V) : cot X Y (k • u) w = cot X Y u w := by
  unfold cot pesc dete
  rw [(c.smul k u).1, (c.smul k u).2,
    show k * X u * X w + k * Y u * Y w = k * (X u * X w + Y u * Y w) by ring,
    show k * X u * Y w - k * Y u * X w = k * (X u * Y w - Y u * X w) by ring, abs_mul,
    abs_of_pos hk, mul_div_mul_left _ _ hk.ne']

omit c in
theorem cot_symm (u w : V) : cot X Y u w = cot X Y w u := by
  unfold cot pesc dete
  rw [abs_sub_comm]; congr 1
  · ring
  · congr 1; ring

theorem cot_smul' {k : K} (hk : 0 < k) (u w : V) : cot X Y u (k • w) = cot X Y u w := by
  rw [cot_symm, c.cot_smul hk, cot_symm]

/-- Igual cotangente y mismo lado: misma semirrecta. -/
theorem cot_unico {u w w' : V} (hi : Ind K u w)
    (hl : MismoLado K u w w') (h : cot X Y u w = cot X Y u w') : ∃ k : K, 0 < k ∧ w' = k • w := by
  obtain ⟨k, x, hk, rfl⟩ := hl
  have hN := c.norma_pos hi.ne_left
  have hD := abs_pos.2 (c.dete_ne.1 hi)
  unfold cot at h
  rw [add_comm, c.dete_comb, c.pesc_comb, abs_mul, abs_of_pos hk,
    div_eq_div_iff hD.ne' (mul_pos hk hD).ne'] at h
  have : x * (norma X Y u * |dete X Y u w|) = 0 := by linear_combination -h
  have hx : x = 0 := (mul_eq_zero.1 this).resolve_right (mul_pos hN hD).ne'
  exact ⟨k, hk, by simp [hx]⟩

omit c in
theorem lagrange (u w : V) : pesc X Y u w * pesc X Y u w + dete X Y u w * dete X Y u w =
    norma X Y u * norma X Y w := by unfold pesc dete norma; ring

theorem norma_sub (u w : V) :
    norma X Y (w - u) = norma X Y w + norma X Y u - 2 * pesc X Y u w := by
  unfold norma pesc; rw [(c.sub w u).1, (c.sub w u).2]; ring

/-- Dos lados iguales e igual ángulo: iguales productos y determinantes. -/
theorem sas_cot {u w u' w' : V} (hi : Ind K u w) (hi' : Ind K u' w')
    (h1 : norma X Y u = norma X Y u') (h3 : norma X Y w = norma X Y w')
    (h : cot X Y u w = cot X Y u' w') :
    pesc X Y u w = pesc X Y u' w' ∧ |dete X Y u w| = |dete X Y u' w'| := by
  have hD := abs_pos.2 (c.dete_ne.1 hi)
  have hD' := abs_pos.2 (c.dete_ne.1 hi')
  have l1 := lagrange (X := X) (Y := Y) u w
  have l2 := lagrange (X := X) (Y := Y) u' w'
  rw [← abs_mul_abs_self (dete X Y u w)] at l1
  rw [← abs_mul_abs_self (dete X Y u' w')] at l2
  unfold cot at h
  set d := |dete X Y u w|
  set d' := |dete X Y u' w'|
  set κ := pesc X Y u w / d with hκ
  have p1 : pesc X Y u w = κ * d := by rw [hκ, div_mul_cancel₀ _ hD.ne']
  have p2 : pesc X Y u' w' = κ * d' := by rw [h, div_mul_cancel₀ _ hD'.ne']
  rw [p1] at l1; rw [p2] at l2
  have hk : 0 < κ * κ + 1 := by have := mul_self_nonneg κ; linarith
  have : (κ * κ + 1) * (d * d) = (κ * κ + 1) * (d' * d') := by
    rw [h1, h3] at l1; linear_combination l1 - l2
  have hd : d = d' := (mul_self_inj hD.le hD'.le).1 (mul_left_cancel₀ hk.ne' this)
  exact ⟨by rw [p1, p2, hd], hd⟩

/-- **III.2–III.5 valen en la congruencia de todo marco, sobre todo cuerpo ordenado.** -/
theorem sin_transporte (h2 : Plano2 K V) :
    SinTransporte (Ent K) (segN X Y) (angN X Y) := by
  have iN : ∀ {A O B : V}, O ≠ A → ¬ Col (Ent K) O A B → Ind K (A - O) (B - O) := by
    intro A O B hOA h
    have hu : A - O ≠ 0 := sub_ne_zero.2 hOA.symm
    rw [← nocol_iff (O := O) hu]; simpa using h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro A B C D h
    unfold segN at *
    rw [← h, ← neg_sub B A]
    unfold norma; rw [(c.neg _).1, (c.neg _).2]; ring
  · intro A O B A' O' B' h
    unfold angN at *; rw [cot_symm]; exact h
  · intro A O B A' O' B' Z hOA hr h
    obtain ⟨k, hk, rfl⟩ := (rayo_iff hOA).1 hr
    unfold angN at *
    rw [add_sub_cancel_left, c.cot_smul hk]; exact h
  · intro A B C D X' Y' _ _ _ h h'
    exact h.trans h'.symm
  · rintro A B C A' B' C' ⟨hAC, t, t0, t1, rfl⟩ ⟨hAC', t', t0', t1', rfl⟩ h h'
    unfold segN at *
    have hN := c.norma_pos (sub_ne_zero.2 hAC.symm)
    have hN' := c.norma_pos (sub_ne_zero.2 hAC'.symm)
    have e : ∀ (A C : V) (t : K), C - (A + t • (C - A)) = (1 - t) • (C - A) := by
      intro A C t; module
    rw [add_sub_cancel_left, add_sub_cancel_left, c.norma_smul, c.norma_smul] at h
    rw [e, e, c.norma_smul, c.norma_smul] at h'
    set n := norma X Y (C - A)
    set n' := norma X Y (C' - A')
    have h3 : (t * (1 - t')) * (t * (1 - t')) * (n * n') =
        (t' * (1 - t)) * (t' * (1 - t)) * (n * n') := by
      linear_combination (1 - t') * (1 - t') * n' * h - t' * t' * n' * h'
    have h4 := mul_right_cancel₀ (mul_pos hN hN').ne' h3
    have h5 := (mul_self_inj (mul_pos t0 (sub_pos.2 t1')).le (mul_pos t0' (sub_pos.2 t1)).le).1 h4
    have h6 : t = t' := by linear_combination h5
    subst h6
    exact mul_left_cancel₀ (mul_pos t0 t0).ne' h
  · intro A O B _ _; exact rfl
  · intro A O B A' O' B' _ _ _ _ _ _ _ _ _ h h'
    exact h.trans h'.symm
  · intro A O B A' O' C' hOA hAB hOA' hAC'
    have i1 := iN hOA hAB
    have i2 := iN hOA' hAC'
    set u := A - O
    set w := B - O
    set u' := A' - O' with hu'
    set z := C' - O' with hz
    have eA : A' = O' + u' := by rw [hu']; abel
    have eC : C' = O' + z := by rw [hz]; abel
    have hN := c.norma_pos i2.ne_left
    have hs := abs_pos.2 (c.dete_ne.1 i1)
    have hd := c.dete_ne.1 i2
    have hd' := abs_pos.2 hd
    -- `w'` con `det(u', w') = k det(u', z)` y la cotangente pedida
    set k := |dete X Y u w| * norma X Y u' / |dete X Y u' z| with hk
    have hk0 : 0 < k := div_pos (mul_pos hs hN) hd'
    set x := (pesc X Y u w * norma X Y u' - k * pesc X Y u' z) / norma X Y u' with hx
    set w' := x • u' + k • z with hw'
    have d1 : dete X Y u' w' = k * dete X Y u' z := c.dete_comb _ _ _ _
    have p1 : pesc X Y u' w' = pesc X Y u w * norma X Y u' := by
      rw [hw', c.pesc_comb, hx, div_mul_cancel₀ _ hN.ne']; ring
    have i3 : Ind K u' w' := c.dete_ne.2 (by rw [d1]; exact mul_ne_zero hk0.ne' hd)
    have hl : MismoLado K u' z w' := ⟨k, x, hk0, by rw [hw', add_comm]⟩
    have hc : cot X Y u w = cot X Y u' w' := by
      unfold cot
      rw [d1, p1, abs_mul, abs_of_pos hk0, hk, div_mul_cancel₀ _ hd'.ne',
        mul_div_mul_right _ _ hN.ne']
    rw [eA, eC] at *
    refine ⟨O' + w', (nocol_iff i2.ne_left).2 i3, (lado_iff h2 i2 i3).2 hl, ?_, ?_⟩
    · unfold angN; rw [add_sub_cancel_left, add_sub_cancel_left]; exact hc
    · intro B'' h1 h3 h4
      obtain ⟨w'', rfl⟩ : ∃ w'', B'' = O' + w'' := ⟨B'' - O', by abel⟩
      have i4 := (nocol_iff i2.ne_left).1 h1
      have l4 := (lado_iff h2 i2 i4).1 h3
      unfold angN at h4
      rw [add_sub_cancel_left, add_sub_cancel_left] at h4
      have l5 : MismoLado K u' w' w'' := by
        obtain ⟨k1, x1, hk1, e1⟩ := l4
        refine ⟨k1 * k⁻¹, x1 - k1 * k⁻¹ * x, mul_pos hk1 (inv_pos.2 hk0), ?_⟩
        have h6 : k1 * k⁻¹ * k = k1 := by rw [mul_assoc, inv_mul_cancel₀ hk0.ne', mul_one]
        rw [e1, hw', smul_add, smul_smul, smul_smul, h6, sub_smul]; abel
      obtain ⟨m, hm, e⟩ := c.cot_unico i3 l5 (hc.symm.trans h4)
      rw [e]; exact rayo_vec i3.ne_right hm
  · intro A B C A' B' C' hAB hABC hAB' hABC' h1 h3 h
    have i1 := iN hAB hABC
    have i2 := iN hAB' hABC'
    unfold segN at h1 h3
    unfold angN at *
    obtain ⟨p, d⟩ := c.sas_cot i1 i2 h1 h3 h
    have key : ∀ (A B C : V), pesc X Y (A - B) (C - B) =
        norma X Y (B - A) - pesc X Y (B - A) (C - A) ∧
        dete X Y (A - B) (C - B) = - dete X Y (B - A) (C - A) := by
      intro A B C
      unfold pesc dete norma
      simp only [(c.sub _ _).1, (c.sub _ _).2]
      constructor <;> ring
    unfold cot
    rw [(key A B C).1, (key A B C).2, (key A' B' C').1, (key A' B' C').2, abs_neg, abs_neg, h1, p, d]

/-- **III.1 (transporte de segmentos) equivale a que el cuerpo sea pitagórico.** -/
theorem transporte_iff (h2 : Plano2 K V) :
    HilbertIII (Ent K) (segN X Y) (angN X Y) ↔ Pitagorico K := by
  constructor
  · intro M; exact pitagorico M h2
  · intro hp
    refine ⟨c.sin_transporte h2, ?_⟩
    intro A B A' C' hAB hAC
    have hN := c.norma_pos (sub_ne_zero.2 hAB.symm)
    have hN' := c.norma_pos (sub_ne_zero.2 hAC.symm)
    obtain ⟨z, hz⟩ := hp (X (B - A)) (Y (B - A))
    obtain ⟨z', hz'⟩ := hp (X (C' - A')) (Y (C' - A'))
    have hz0 : z ≠ 0 := by
      rintro rfl; unfold norma at hN; rw [hz] at hN; simp at hN
    have hz0' : z' ≠ 0 := by
      rintro rfl; unfold norma at hN'; rw [hz'] at hN'; simp at hN'
    refine ⟨A' + (|z| / |z'|) • (C' - A'), (rayo_iff hAC).2
      ⟨_, div_pos (abs_pos.2 hz0) (abs_pos.2 hz0'), rfl⟩, ?_⟩
    unfold segN
    rw [add_sub_cancel_left, c.norma_smul]
    unfold norma
    rw [hz, hz', div_mul_div_comm, abs_mul_abs_self, abs_mul_abs_self,
      div_mul_cancel₀ _ (mul_ne_zero hz0' hz0')]

end Coo

section
variable {seg : V → V → V → V → Prop} {ang : V → V → V → V → V → V → Prop}
variable (M : HilbertIII (Ent K) seg ang) (h2 : Plano2 K V)
include M h2

/-- **Representación.** Toda congruencia con III.1–III.5 es la de cualquiera de sus marcos
ortonormales: en sus coordenadas, los segmentos se comparan con `x² + y²` y los ángulos con la
cotangente. -/
theorem representacion {e f : V} (B : Marco K seg ang e f) {X Y : V → K} (c : Coo e f X Y) :
    (∀ {A B C D : V}, A ≠ B → C ≠ D → (seg A B C D ↔ segN X Y A B C D)) ∧
    ∀ {A O B A' O' B' : V}, O ≠ A → ¬ Col (Ent K) O A B → O' ≠ A' → ¬ Col (Ent K) O' A' B' →
      (ang A O B A' O' B' ↔ angN X Y A O B A' O' B') := by
  have L : ∀ {u w : V}, u ≠ 0 → w ≠ 0 → (LL seg u w ↔ norma X Y u = norma X Y w) := by
    intro u w hu hw
    have ne : ∀ {v : V}, v ≠ 0 → ¬ (X v = 0 ∧ Y v = 0) := by
      rintro v hv ⟨h1, h3⟩; exact hv (by rw [c.rep v, h1, h3]; simp)
    have := LL_iff_norma M h2 B (ne hu) (ne hw)
    rwa [← c.rep u, ← c.rep w] at this
  have G1 : ∀ {u w u' w' : V}, GG K ang 0 u w 0 u' w' → cot X Y u w = cot X Y u' w' := by
    intro u w u' w' g
    obtain ⟨k, hk, l1⟩ := LL_transp M h2 g.1.ne_left g.2.1.ne_left
    obtain ⟨l, hl, l2⟩ := LL_transp M h2 g.1.ne_right g.2.1.ne_right
    have g' := GG.r4 M (GG.r3 M g hk) hl
    have l3 := lal M h2 g' l1 l2
    rw [← c.cot_smul hk u' w', ← c.cot_smul' hl (k • u') w']
    have n1 := (L l1.ne1 l1.ne2).1 l1
    have n2 := (L l2.ne1 l2.ne2).1 l2
    have n3 := (L l3.ne1 l3.ne2).1 l3
    rw [c.norma_sub, c.norma_sub, n1, n2] at n3
    have hp : pesc X Y u w = pesc X Y (k • u') (l • w') := by linarith
    have a1 := Coo.lagrange (X := X) (Y := Y) u w
    have a2 := Coo.lagrange (X := X) (Y := Y) (k • u') (l • w')
    have hd : |dete X Y u w| = |dete X Y (k • u') (l • w')| := by
      apply abs_eq_abs.2 (mul_self_eq_mul_self_iff.1 _)
      rw [n1, n2, hp] at a1; linear_combination a1 - a2
    unfold cot; rw [hp, hd]
  constructor
  · intro A B C D hAB hCD
    rw [LL_iff M h2 hAB hCD, L (sub_ne_zero.2 hAB.symm) (sub_ne_zero.2 hCD.symm)]; rfl
  · intro A O B A' O' B' h1 h3 h1' h3'
    obtain ⟨u, rfl⟩ : ∃ u, A = O + u := ⟨A - O, by abel⟩
    obtain ⟨w, rfl⟩ : ∃ w, B = O + w := ⟨B - O, by abel⟩
    obtain ⟨u', rfl⟩ : ∃ u, A' = O' + u := ⟨A' - O', by abel⟩
    obtain ⟨w', rfl⟩ : ∃ w, B' = O' + w := ⟨B' - O', by abel⟩
    have hu : u ≠ 0 := by rintro rfl; exact h1 (by simp)
    have hu' : u' ≠ 0 := by rintro rfl; exact h1' (by simp)
    have i1 := (nocol_iff hu).1 h3
    have i2 := (nocol_iff hu').1 h3'
    unfold angN
    simp only [add_sub_cancel_left]
    have t : GG K ang O u w O' u' w' ↔ GG K ang 0 u w 0 u' w' := by
      constructor
      · intro g; exact GG.trans M (ang_tras M h2 i1 0 O) (GG.trans M g (ang_tras M h2 i2 O' 0))
      · intro g; exact GG.trans M (ang_tras M h2 i1 O 0) (GG.trans M g (ang_tras M h2 i2 0 O'))
    constructor
    · intro h; exact G1 (t.1 ⟨i1, i2, h⟩)
    · intro h
      obtain ⟨z, hl, g, -⟩ := transp M h2 (O := (0 : V)) (O' := (0 : V)) i1 i2
      have hc := G1 g
      have hl' : MismoLado K u' z w' := by
        obtain ⟨k, x, hk, e⟩ := hl
        refine ⟨k⁻¹, -(k⁻¹ * x), inv_pos.2 hk, ?_⟩
        rw [e, smul_add, smul_smul, inv_mul_cancel₀ hk.ne', one_smul, smul_smul, neg_smul]; abel
      obtain ⟨m, hm, e⟩ := c.cot_unico g.2.1 hl' (hc.symm.trans h)
      have := GG.r4 M g hm
      rw [← e] at this
      exact (t.2 this).2.2

end

end Congruencia
