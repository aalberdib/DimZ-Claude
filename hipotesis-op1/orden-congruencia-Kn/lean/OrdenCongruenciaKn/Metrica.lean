import OrdenCongruenciaKn.Definicion

/-!
# La congruencia de un producto escalar

`K` cuerpo ordenado, `V` espacio vectorial de cualquier dimensión, `B` producto escalar (bilineal, simétrico,
definido positivo). Segmentos: `B(v,v)`. Ángulos: `cosB u w = p |p| / (B(u,u) B(w,w))` con
`p = B(u,w)`, que no pide raíces cuadradas (es «coseno por valor absoluto del coseno»).

* `sin_III4`: III.2, III.3, III.5 y las convenciones valen siempre.
* `metrica_III`: si todo `B(v,v)` es un cuadrado, vale todo el grupo III del espacio.
-/

set_option linter.unusedSectionVars false

namespace Congruencia

variable {K : Type*} {V : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup V] [Module K V]

/-- Producto escalar: bilineal simétrico definido positivo. -/
structure Escalar (B : LinearMap.BilinForm K V) : Prop where
  sim : ∀ u w, B u w = B w u
  pos : ∀ v, v ≠ 0 → 0 < B v v

/-- Invariante del ángulo de `u` y `w`: `cos · |cos|`. -/
def cosB (B : LinearMap.BilinForm K V) (u w : V) : K := B u w * |B u w| / (B u u * B w w)

/-- Igualdad de segmentos del producto escalar. -/
def segB (B : LinearMap.BilinForm K V) (A C A' C' : V) : Prop :=
  B (C - A) (C - A) = B (C' - A') (C' - A')
/-- Igualdad de ángulos del producto escalar. -/
def angB (B : LinearMap.BilinForm K V) (A O C A' O' C' : V) : Prop :=
  cosB B (A - O) (C - O) = cosB B (A' - O') (C' - O')

theorem mul_abs_inj {x y : K} (h : x * |x| = y * |y|) : x = y := by
  have cero : ∀ x y : K, x * x + y * y = 0 → x = y := fun x y e => by
    have h1 := mul_self_nonneg x
    have h2 := mul_self_nonneg y
    rw [mul_self_eq_zero.1 (show x * x = 0 by linarith),
      mul_self_eq_zero.1 (show y * y = 0 by linarith)]
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
  · rw [abs_of_nonneg hx, abs_of_nonneg hy] at h; exact (mul_self_inj hx hy).1 h
  · rw [abs_of_nonneg hx, abs_of_nonpos hy] at h; exact cero _ _ (by linarith)
  · rw [abs_of_nonpos hx, abs_of_nonneg hy] at h; exact cero _ _ (by linarith)
  · rw [abs_of_nonpos hx, abs_of_nonpos hy] at h
    exact neg_injective ((mul_self_inj (neg_nonneg.2 hx) (neg_nonneg.2 hy)).1 (by linarith))

theorem iN {A O C : V} (hOA : O ≠ A) (h : ¬ Col (Ent K) O A C) : Ind K (A - O) (C - O) := by
  have hu : A - O ≠ 0 := sub_ne_zero.2 hOA.symm
  rw [← nocol_iff (O := O) hu]; simpa using h

/-- `k z + x u` está del lado de `z` respecto de la recta de `u` si y solo si `k > 0`. -/
theorem lado_comb {K : Type*} {V : Type*} [DivisionRing K] [LinearOrder K] [IsStrictOrderedRing K]
    [AddCommGroup V] [Module K V] {O u z : V} (hz : Ind K u z) {k x : K} (hk0 : k ≠ 0) :
    Lado (Ent K) O (O + u) (O + z) (O + (k • z + x • u)) ↔ 0 < k := by
  have hi : Ind K u z := hz
  have e0 : ∀ p : K × K, par O u z p = O + (p.1 • u + p.2 • z) := fun p => rfl
  have h1 : O = par O u z ((0 : K), (0 : K)) := by rw [e0]; simp
  have h2 : O + u = par O u z ((1 : K), (0 : K)) := by rw [e0]; simp
  have h3 : O + z = par O u z ((0 : K), (1 : K)) := by rw [e0]; simp
  have h4 : O + (k • z + x • u) = par O u z (x, k) := by rw [e0, add_comm (k • z)]
  rw [h4, h3, h2]; nth_rw 1 [h1]
  rw [lado_par hi (by simp)]
  have i1 : Ind K ((1 : K), (0 : K)) ((0 : K), (1 : K)) := fun a b h => by simpa using h
  have i2 : Ind K ((1 : K), (0 : K)) (x, k) := fun a b h => by
    simp only [Prod.smul_mk, smul_eq_mul, mul_one, mul_zero, Prod.mk_add_mk, zero_add,
      Prod.mk_eq_zero] at h
    have hb : b = 0 := (mul_eq_zero.1 h.2).resolve_right hk0
    exact ⟨by simpa [hb] using h.1, hb⟩
  have := lado_iff plano2_KK (O := ((0 : K), (0 : K))) i1 i2
  have e1 : ∀ p : K × K, ((0 : K), (0 : K)) + p = p := fun p => zero_add p
  rw [e1, e1, e1] at this
  rw [this]
  constructor
  · rintro ⟨k', x', hk', e⟩
    have := (Prod.ext_iff.1 e).2
    simp at this
    rw [this]; exact hk'
  · intro h; exact ⟨k, x, h, by simp⟩

namespace Escalar
variable {B : LinearMap.BilinForm K V} (hB : Escalar B)
include hB

theorem comb (x y : K) (u w : V) : B (x • u + y • w) (x • u + y • w) =
    x * x * B u u + 2 * x * y * B u w + y * y * B w w := by
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hB.sim w u]
  ring

theorem comb2 (x y : K) (u w : V) : B u (x • u + y • w) = x * B u u + y * B u w := by
  simp only [map_add, map_smul, smul_eq_mul]

theorem smul (k : K) (v : V) : B (k • v) (k • v) = k * k * B v v := by
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]; ring

theorem neg (v : V) : B (-v) (-v) = B v v := by simp

theorem resta (u w : V) : B (w - u) (w - u) = B w w + B u u - 2 * B u w := by
  simp only [map_sub, LinearMap.sub_apply, hB.sim w u]; ring

theorem cos_sim (u w : V) : cosB B u w = cosB B w u := by
  unfold cosB; rw [hB.sim u w, mul_comm (B u u)]

theorem cos_smul {k : K} (hk : 0 < k) (u w : V) : cosB B (k • u) w = cosB B u w := by
  unfold cosB
  rw [hB.smul, map_smul, LinearMap.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hk,
    show k * B u w * (k * |B u w|) = (k * k) * (B u w * |B u w|) by ring,
    show k * k * B u u * B w w = (k * k) * (B u u * B w w) by ring,
    mul_div_mul_left _ _ (mul_pos hk hk).ne']

theorem cos_smul' {k : K} (hk : 0 < k) (u w : V) : cosB B u (k • w) = cosB B u w := by
  rw [hB.cos_sim, hB.cos_smul hk, hB.cos_sim]

theorem cos_neg (u w : V) : cosB B (-u) w = -cosB B u w := by
  unfold cosB; rw [hB.neg]; simp only [map_neg, LinearMap.neg_apply, abs_neg]; ring

theorem cos_cero {u w : V} (hu : u ≠ 0) (hw : w ≠ 0) : cosB B u w = 0 ↔ B u w = 0 := by
  unfold cosB
  rw [div_eq_zero_iff, or_iff_left (mul_pos (hB.pos u hu) (hB.pos w hw)).ne', mul_eq_zero,
    abs_eq_zero, or_self]

/-- Iguales lados: igual ángulo si y solo si igual producto escalar. -/
theorem cos_igual {u w u' w' : V} (hu : u ≠ 0) (hw : w ≠ 0) (h1 : B u u = B u' u')
    (h2 : B w w = B w' w') : cosB B u w = cosB B u' w' ↔ B u w = B u' w' := by
  unfold cosB
  rw [← h1, ← h2, div_left_inj₀ (mul_pos (hB.pos u hu) (hB.pos w hw)).ne']
  exact ⟨mul_abs_inj, fun h => by rw [h]⟩

/-- Cauchy–Schwarz estricto. -/
theorem cauchy {u w : V} (hi : Ind K u w) : 0 < B u u * B w w - B u w * B u w := by
  have hu := hB.pos u hi.ne_left
  have h := hB.pos (-(B u w) • u + B u u • w) (fun e => hu.ne' (hi _ _ e).2)
  rw [hB.comb] at h
  have : B u u * (B u u * B w w - B u w * B u w) = -(B u w) * -(B u w) * B u u +
    2 * -(B u w) * B u u * B u w + B u u * B u u * B w w := by ring
  rw [← this] at h
  exact pos_of_mul_pos_right h hu.le

/-- **Unicidad del ángulo en un lado.** -/
theorem cos_unico {u w w' : V} (hi : Ind K u w) (hl : MismoLado K u w w')
    (h : cosB B u w = cosB B u w') : ∃ k : K, 0 < k ∧ w' = k • w := by
  obtain ⟨k, x, hk, rfl⟩ := hl
  have hN := hB.pos u hi.ne_left
  have hW := hB.pos w hi.ne_right
  have hw' : k • w + x • u ≠ 0 := fun e => hk.ne' (hi x k (by rw [add_comm]; exact e)).2
  have hW' := hB.pos _ hw'
  have hC := hB.cauchy hi
  have e1 : B u (k • w + x • u) = k * B u w + x * B u u := by
    rw [add_comm, hB.comb2]; ring
  have e2 : B (k • w + x • u) (k • w + x • u) =
      x * x * B u u + 2 * x * k * B u w + k * k * B w w := by rw [add_comm, hB.comb]
  set N := B u u
  set W := B w w
  set p := B u w
  set p' := B u (k • w + x • u)
  set W' := B (k • w + x • u) (k • w + x • u)
  unfold cosB at h
  rw [div_eq_div_iff (mul_pos hN hW).ne' (mul_pos hN hW').ne'] at h
  have h3 : p * |p| * W' = p' * |p'| * W := by
    apply mul_left_cancel₀ hN.ne'; linear_combination h
  -- mismos signos y cuadrados
  have hsq : p * p * W' = p' * p' * W := by
    have := congrArg abs h3
    rwa [abs_mul, abs_mul, abs_mul, abs_mul, abs_abs, abs_abs, abs_mul_abs_self,
      abs_mul_abs_self, abs_of_pos hW, abs_of_pos hW'] at this
  have hsg : 0 ≤ p * p' := by
    by_contra hneg
    push Not at hneg
    rcases lt_trichotomy p 0 with a | a | a
    · have b : 0 < p' := by by_contra hb; push Not at hb; nlinarith
      have h5 : p * |p| * W' < 0 := mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos a (abs_pos.2 a.ne)) hW'
      have h6 : 0 < p' * |p'| * W := mul_pos (mul_pos b (abs_pos.2 b.ne')) hW
      linarith
    · rw [a, zero_mul] at hneg; exact lt_irrefl _ hneg
    · have b : p' < 0 := by by_contra hb; push Not at hb; nlinarith
      have h5 : 0 < p * |p| * W' := mul_pos (mul_pos a (abs_pos.2 a.ne')) hW'
      have h6 : p' * |p'| * W < 0 := mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos b (abs_pos.2 b.ne)) hW
      linarith
  -- `p² W' − p'² W = −x (N W − p²) (x N + 2 k p) … `
  have h7 : x * (x * N + 2 * k * p) = 0 := by
    have : (N * W - p * p) * (x * (x * N + 2 * k * p)) = 0 := by
      rw [e1, e2] at hsq; linear_combination -hsq
    exact (mul_eq_zero.1 this).resolve_left hC.ne'
  refine ⟨k, hk, ?_⟩
  rcases mul_eq_zero.1 h7 with hx | hx
  · rw [hx]; simp
  · -- entonces `p' = −k p`, y el signo da `p = 0`
    have h8 : p' = -(k * p) := by rw [e1]; linear_combination hx
    have h9 : p = 0 := by
      rw [h8] at hsg
      by_contra hp
      have := mul_pos hk (mul_self_pos.2 hp)
      nlinarith
    rw [h9, mul_zero, add_zero] at hx
    rw [(mul_eq_zero.1 hx).resolve_right hN.ne']; simp

/-- Convenciones, III.2, III.3 y III.5: valen en la congruencia de todo producto escalar, sobre todo
cuerpo ordenado. III.4 se pasa como hipótesis `h4`. -/
theorem sin_III4
    (h4 : ∀ {A O C A' O' D' : V}, O ≠ A → ¬ Col (Ent K) O A C → O' ≠ A' → ¬ Col (Ent K) O' A' D' →
      ∃ C', PlK K O' A' D' C' ∧ ¬ Col (Ent K) O' A' C' ∧ Lado (Ent K) O' A' D' C' ∧
        angB B A O C A' O' C') :
    SinTransporteE (Ent K) (PlK K) (segB B) (angB B) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro A C A' C' h
    unfold segB at *; rw [← h, ← neg_sub C A, hB.neg]
  · intro A O C A' O' C' h
    unfold angB at *; rw [hB.cos_sim]; exact h
  · intro A O C A' O' C' Z hOA hr h
    obtain ⟨k, hk, rfl⟩ := (rayo_iff hOA).1 hr
    unfold angB at *
    rw [add_sub_cancel_left, hB.cos_smul hk]; exact h
  · intro A C A' C' X Y _ _ _ h h'; exact h.trans h'.symm
  · rintro A C D A' C' D' ⟨hAC, t, t0, t1, rfl⟩ ⟨hAC', t', t0', t1', rfl⟩ h h'
    unfold segB at *
    have hN := hB.pos _ (sub_ne_zero.2 hAC.symm)
    have hN' := hB.pos _ (sub_ne_zero.2 hAC'.symm)
    have e : ∀ (A C : V) (t : K), C - (A + t • (C - A)) = (1 - t) • (C - A) := by
      intro A C t; module
    rw [add_sub_cancel_left, add_sub_cancel_left, hB.smul, hB.smul] at h
    rw [e, e, hB.smul, hB.smul] at h'
    set n := B (D - A) (D - A)
    set n' := B (D' - A') (D' - A')
    have h3 : (t * (1 - t')) * (t * (1 - t')) * (n * n') =
        (t' * (1 - t)) * (t' * (1 - t)) * (n * n') := by
      linear_combination (1 - t') * (1 - t') * n' * h - t' * t' * n' * h'
    have h5 := mul_right_cancel₀ (mul_pos hN hN').ne' h3
    have h6 := (mul_self_inj (mul_pos t0 (sub_pos.2 t1')).le (mul_pos t0' (sub_pos.2 t1)).le).1 h5
    have h7 : t = t' := by linear_combination h6
    subst h7
    exact mul_left_cancel₀ (mul_pos t0 t0).ne' h
  · intro A O C _ _; exact rfl
  · intro A O C A' O' C' _ _ _ _ _ _ _ _ _ h h'; exact h.trans h'.symm
  · intro A O C A' O' D' h1 h2 h3 h5
    obtain ⟨C', c1, c2, c3, c4⟩ := h4 h1 h2 h3 h5
    refine ⟨C', c1, c2, c3, c4, fun C'' d1 d2 d3 d4 => ?_⟩
    have i := iN h3 h5
    have hl : ∀ {X : V}, PlK K O' A' D' X → ¬ Col (Ent K) O' A' X → Lado (Ent K) O' A' D' X →
        ∃ k x : K, 0 < k ∧ X - O' = k • (D' - O') + x • (A' - O') := by
      rintro X ⟨x, k, e⟩ hn hl
      have hk0 : k ≠ 0 := by
        rintro rfl
        exact hn ((col_iff h3).2 ⟨x, by rw [e]; simp⟩)
      refine ⟨k, x, ?_, by rw [e]; abel⟩
      rw [← lado_comb (O := O') (x := x) i hk0]
      have e1 : O' + (k • (D' - O') + x • (A' - O')) = X := by rw [e]; abel
      rw [e1, add_sub_cancel, add_sub_cancel]; exact hl
    obtain ⟨k, x, hk, e⟩ := hl c1 c2 c3
    obtain ⟨m, y, hm, e'⟩ := hl d1 d2 d3
    have i3 := iN h3 c2
    obtain ⟨r, hr, er⟩ := hB.cos_unico (w' := C'' - O') i3 (by
      refine ⟨m * k⁻¹, y - m * k⁻¹ * x, mul_pos hm (inv_pos.2 hk), ?_⟩
      have h6 : m * k⁻¹ * k = m := by rw [mul_assoc, inv_mul_cancel₀ hk.ne', mul_one]
      rw [e, e', smul_add, smul_smul, smul_smul, h6, sub_smul]; abel) (c4.symm.trans d4)
    have hne : O' ≠ C' := fun h => i3.ne_right (by rw [h]; simp)
    exact (rayo_iff hne).2 ⟨r, hr, by rw [← er]; abel⟩
  · intro A C D A' C' D' hAB hABC hAB' hABC' h1 h3 h
    have i1 := iN hAB hABC
    have i2 := iN hAB' hABC'
    unfold segB at h1 h3
    unfold angB at *
    have hp := (hB.cos_igual i1.ne_left i1.ne_right h1 h3).1 h
    have r : ∀ (A C D : V), A - C = -(C - A) ∧ D - C = (D - A) - (C - A) := fun A C D =>
      ⟨by abel, by abel⟩
    rw [(r A C D).1, (r A C D).2, (r A' C' D').1, (r A' C' D').2]
    refine (hB.cos_igual (neg_ne_zero.2 i1.ne_left) (sub_ne_zero.2 i1.ne.symm) ?_ ?_).2 ?_
    · rw [hB.neg, hB.neg, h1]
    · rw [hB.resta (C - A) (D - A), hB.resta (C' - A') (D' - A'), h1, h3, hp]
    · have q : ∀ u w : V, B (-u) (w - u) = B u u - B u w := fun u w => by
        rw [map_neg, LinearMap.neg_apply, map_sub, neg_sub]
      rw [q, q, h1, hp]

theorem raiz (hq : ∀ v, ∃ z, B v v = z * z) {v : V} (hv : v ≠ 0) : ∃ z, 0 < z ∧ B v v = z * z := by
  obtain ⟨z, hz⟩ := hq v
  have h := hB.pos v hv
  refine ⟨|z|, abs_pos.2 ?_, by rw [abs_mul_abs_self]; exact hz⟩
  rintro rfl; rw [hz] at h; simp at h

/-- **Si todo `B(v,v)` es un cuadrado, el producto escalar cumple todo el grupo III del espacio.** -/
theorem metrica_III (hq : ∀ v, ∃ z, B v v = z * z) :
    HilbertIIIE (Ent K) (PlK K) (segB B) (angB B) := by
  refine ⟨hB.sin_III4 ?_, ?_⟩
  · intro A O C A' O' D' h1 h2 h3 h5
    have i := iN h1 h2
    have i' := iN h3 h5
    set u := A - O
    set w := C - O
    set u' := A' - O' with hu'
    set z := D' - O' with hz'
    obtain ⟨a, ha, ea⟩ := hB.raiz hq i.ne_left
    obtain ⟨b, hb, eb⟩ := hB.raiz hq i.ne_right
    obtain ⟨a', ha', ea'⟩ := hB.raiz hq i'.ne_left
    have hc := hB.cauchy i
    -- `s² = N(u) N(w) − p²`
    obtain ⟨s, hs, es⟩ : ∃ s, 0 < s ∧ a * a * (b * b) - B u w * B u w = s * s := by
      have hm : -(B u w) • u + (a * a) • w ≠ 0 := fun e =>
        (mul_pos ha ha).ne' (i _ _ e).2
      obtain ⟨r, hr, er⟩ := hB.raiz hq hm
      refine ⟨r / a, div_pos hr ha, ?_⟩
      rw [hB.comb, ea, eb] at er
      rw [div_mul_div_comm, ← er]
      field_simp; ring
    -- la perpendicular a `u'` del lado de `z`
    set g := -(B u' z) • u' + (a' * a') • z with hg
    have hg0 : g ≠ 0 := fun e => (mul_pos ha' ha').ne' (i' _ _ e).2
    obtain ⟨h, hh, eh⟩ := hB.raiz hq hg0
    have hug : B u' g = 0 := by rw [hg, hB.comb2, ea']; ring
    set w' := (B u w * h) • u' + (s * a') • g with hw'
    have k0 : 0 < s * a' * (a' * a') := by positivity
    have ew : w' = (s * a' * (a' * a')) • z + (B u w * h - s * a' * B u' z) • u' := by
      rw [hw', hg]; module
    have n1 : B w' w' = (a * b * a' * h) * (a * b * a' * h) := by
      rw [hw', hB.comb, hug, ea', eh]
      linear_combination (-(a' * a' * h * h)) * es
    have n2 : B u' w' = B u w * h * (a' * a') := by rw [hw', hB.comb2, hug, ea']; ring
    have eA : A' = O' + u' := by rw [hu']; abel
    have eD : D' = O' + z := by rw [hz']; abel
    refine ⟨O' + w', ⟨B u w * h - s * a' * B u' z, s * a' * (a' * a'), ?_⟩, ?_, ?_, ?_⟩
    · rw [← hu', ← hz', ew]; abel
    · rw [eA, nocol_iff i'.ne_left, ew]; exact i'.gen k0.ne' _
    · rw [eA, eD, ew]; exact (lado_comb i' k0.ne').2 k0
    · unfold angB
      rw [add_sub_cancel_left]
      show cosB B u w = cosB B u' w'
      unfold cosB
      rw [n1, n2, ea, eb, ea', abs_mul, abs_mul, abs_of_pos hh, abs_of_pos (mul_pos ha' ha')]
      field_simp
  · intro A C A' D' h1 h2
    obtain ⟨a, ha, ea⟩ := hB.raiz hq (sub_ne_zero.2 h1.symm)
    obtain ⟨b, hb, eb⟩ := hB.raiz hq (sub_ne_zero.2 h2.symm)
    refine ⟨A' + (a / b) • (D' - A'), (rayo_iff h2).2 ⟨_, div_pos ha hb, rfl⟩, ?_⟩
    unfold segB
    rw [add_sub_cancel_left, hB.smul, ea, eb]
    field_simp

end Escalar

end Congruencia
