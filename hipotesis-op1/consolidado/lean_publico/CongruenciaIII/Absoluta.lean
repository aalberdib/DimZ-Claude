import CongruenciaIII.Vectorial

/-!
# Del grupo III a las traslaciones: igualdad de segmentos y de ángulos en vectores

Con una congruencia que cumple III.1–III.5 en un plano vectorial sobre un anillo de división
ordenado (no necesariamente conmutativo) se prueba:
criterios LAL y ALA (`sas_ang`, `sas_seg`, `asa`), ángulos suplementarios y opuestos por el
vértice (`suppl`, `vert`), ángulos alternos (`alt`) e invariancia por traslaciones
(`ang_tras`, `seg_tras`).
-/

namespace Congruencia

variable {K : Type*} {V : Type*} [DivisionRing K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup V] [Module K V]

/-- Igualdad de segmentos no degenerados. -/
def SS (seg : V → V → V → V → Prop) (A B C D : V) : Prop := A ≠ B ∧ C ≠ D ∧ seg A B C D

/-- Igualdad de ángulos no degenerados: vértice `O` y direcciones `u, w`; vértice `O'` y
direcciones `u', w'`. -/
def GG (K : Type*) {V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    (ang : V → V → V → V → V → V → Prop) (O u w O' u' w' : V) : Prop :=
  Ind K u w ∧ Ind K u' w' ∧ ang (O + u) O (O + w) (O' + u') O' (O' + w')

variable {seg : V → V → V → V → Prop} {ang : V → V → V → V → V → V → Prop}

theorem SS.cast {A B C D A' B' C' D' : V} (h : SS seg A B C D) (e1 : A = A' := by abel)
    (e2 : B = B' := by abel) (e3 : C = C' := by abel) (e4 : D = D' := by abel) :
    SS seg A' B' C' D' := by subst e1 e2 e3 e4; exact h

theorem GG.cast {O u w O' u' w' P p q P' p' q' : V} (h : GG K ang O u w O' u' w')
    (e1 : O = P := by abel) (e2 : u = p := by abel) (e3 : w = q := by abel)
    (e4 : O' = P' := by abel) (e5 : u' = p' := by abel) (e6 : w' = q' := by abel) :
    GG K ang P p q P' p' q' := by subst e1 e2 e3 e4 e5 e6; exact h

theorem ne_add {A v : V} (hv : v ≠ 0) : A ≠ A + v := by simpa using hv

section
variable (M : HilbertIII (Ent K) seg ang)
include M

theorem HilbertIII.transporte {A B A' v : V} (hAB : A ≠ B) (hv : v ≠ 0) :
    ∃ k : K, 0 < k ∧ SS seg A B A' (A' + k • v) := by
  obtain ⟨B', hr, hs⟩ := M.III1 hAB (ne_add (A := A') hv)
  obtain ⟨k, hk, rfl⟩ := (rayo_iff (ne_add hv)).1 hr
  rw [add_sub_cancel_left] at hs
  exact ⟨k, hk, hAB, ne_add (smul_ne_zero hk.ne' hv), hs⟩

theorem SS.rfl' {A B : V} (h : A ≠ B) : SS seg A B A B := by
  obtain ⟨k, -, h1, h2, h3⟩ := M.transporte (A' := A) h (sub_ne_zero.2 h.symm)
  exact ⟨h, h, M.III2 h h h2 h3 h3⟩

theorem SS.symm {A B C D : V} (h : SS seg A B C D) : SS seg C D A B :=
  ⟨h.2.1, h.1, M.III2 h.2.1 h.1 h.2.1 (SS.rfl' M h.2.1).2.2 h.2.2⟩

theorem SS.trans {A B C D X Y : V} (h : SS seg A B C D) (h' : SS seg C D X Y) :
    SS seg A B X Y :=
  ⟨h.1, h'.2.1, M.III2 h.1 h'.2.1 h.2.1 h.2.2 (SS.symm M h').2.2⟩

theorem SS.flip {A B C D : V} (h : SS seg A B C D) : SS seg B A C D :=
  ⟨h.1.symm, h.2.1, M.seg_sim h.2.2⟩

theorem SS.flip' {A B C D : V} (h : SS seg A B C D) : SS seg A B D C :=
  SS.symm M (SS.flip M (SS.symm M h))

theorem GG.rfl' {O u w : V} (h : Ind K u w) : GG K ang O u w O u w :=
  ⟨h, h, M.III4r (ne_add h.ne_left) ((nocol_iff h.ne_left).2 h)⟩

theorem GG.trans' {O u w P p q Q x y : V} (h : GG K ang O u w Q x y)
    (h' : GG K ang P p q Q x y) : GG K ang O u w P p q :=
  ⟨h.1, h'.1, M.III4t (ne_add h.1.ne_left) ((nocol_iff h.1.ne_left).2 h.1)
    (ne_add h'.1.ne_left) ((nocol_iff h'.1.ne_left).2 h'.1)
    (ne_add h.2.1.ne_left) ((nocol_iff h.2.1.ne_left).2 h.2.1) h.2.2 h'.2.2⟩

theorem GG.symm {O u w P p q : V} (h : GG K ang O u w P p q) : GG K ang P p q O u w :=
  GG.trans' M (GG.rfl' M h.2.1) h

theorem GG.trans {O u w P p q Q x y : V} (h : GG K ang O u w Q x y)
    (h' : GG K ang Q x y P p q) : GG K ang O u w P p q := GG.trans' M h (GG.symm M h')

theorem GG.swap {O u w P p q : V} (h : GG K ang O u w P p q) : GG K ang O w u P p q :=
  ⟨h.1.symm, h.2.1, M.ang_sim h.2.2⟩

theorem GG.swap' {O u w P p q : V} (h : GG K ang O u w P p q) : GG K ang O u w P q p :=
  GG.symm M (GG.swap M (GG.symm M h))

theorem GG.swap2 {O u w P p q : V} (h : GG K ang O u w P p q) : GG K ang O w u P q p :=
  GG.swap M (GG.swap' M h)

theorem GG.r1 {O u w P p q : V} (h : GG K ang O u w P p q) {k : K} (hk : 0 < k) :
    GG K ang O (k • u) w P p q :=
  ⟨h.1.smul_left hk.ne', h.2.1, M.ang_rayo (ne_add h.1.ne_left)
    (rayo_vec h.1.ne_left hk) h.2.2⟩

theorem GG.r2 {O u w P p q : V} (h : GG K ang O u w P p q) {k : K} (hk : 0 < k) :
    GG K ang O u (k • w) P p q := GG.swap M (GG.r1 M (GG.swap M h) hk)

theorem GG.r3 {O u w P p q : V} (h : GG K ang O u w P p q) {k : K} (hk : 0 < k) :
    GG K ang O u w P (k • p) q := GG.symm M (GG.r1 M (GG.symm M h) hk)

theorem GG.r4 {O u w P p q : V} (h : GG K ang O u w P p q) {k : K} (hk : 0 < k) :
    GG K ang O u w P p (k • q) := GG.symm M (GG.r2 M (GG.symm M h) hk)

/-- LAL, ángulos. -/
theorem sas_ang {O u w O' u' w' : V} (h : GG K ang O u w O' u' w')
    (h1 : SS seg O (O + u) O' (O' + u')) (h2 : SS seg O (O + w) O' (O' + w')) :
    GG K ang (O + u) (-u) (w - u) (O' + u') (-u') (w' - u') := by
  refine ⟨h.1.sub_right.neg_left, h.2.1.sub_right.neg_left, ?_⟩
  have := M.III5 (ne_add h.1.ne_left) ((nocol_iff h.1.ne_left).2 h.1)
    (ne_add h.2.1.ne_left) ((nocol_iff h.2.1.ne_left).2 h.2.1) h1.2.2 h2.2.2 h.2.2
  have e : ∀ P p q : V, P + p + -p = P ∧ P + p + (q - p) = P + q := fun P p q =>
    ⟨by abel, by abel⟩
  rw [(e O u w).1, (e O u w).2, (e O' u' w').1, (e O' u' w').2]
  exact this

variable (h2 : Plano2 K V)
include h2

theorem transp {O u w O' u' z' : V} (h : Ind K u w) (h' : Ind K u' z') :
    ∃ w', MismoLado K u' z' w' ∧ GG K ang O u w O' u' w' ∧
      ∀ w'', MismoLado K u' z' w'' → GG K ang O u w O' u' w'' → ∃ k : K, 0 < k ∧ w'' = k • w' := by
  obtain ⟨B', b1, b2, b3, b4⟩ := M.III4 (ne_add (A := O) h.ne_left) ((nocol_iff h.ne_left).2 h)
    (ne_add (A := O') h'.ne_left) ((nocol_iff h'.ne_left).2 h')
  obtain ⟨w', rfl⟩ : ∃ w', B' = O' + w' := ⟨B' - O', by abel⟩
  have hw := (nocol_iff h'.ne_left).1 b1
  refine ⟨w', (lado_iff h2 h' hw).1 b2, ⟨h, hw, b3⟩, fun w'' hl hg => ?_⟩
  exact rayo_vec' hw.ne_right (b4 _ ((nocol_iff h'.ne_left).2 hg.2.1)
    ((lado_iff h2 h' hg.2.1).2 hl) hg.2.2)

theorem uniq {O u w O' u' w1 w2 : V} (h : GG K ang O u w O' u' w1)
    (h' : GG K ang O u w O' u' w2) (hl : MismoLado K u' w1 w2) :
    ∃ k : K, 0 < k ∧ w2 = k • w1 := by
  obtain ⟨w', -, -, hu⟩ := transp M h2 (O := O) (O' := O') h.1 h.2.1
  obtain ⟨k, hk, e⟩ := hu w1 ⟨1, 0, one_pos, by simp⟩ h
  obtain ⟨l, hl, e'⟩ := hu w2 hl h'
  refine ⟨l * k⁻¹, mul_pos hl (inv_pos.2 hk), ?_⟩
  rw [e, e', smul_smul, mul_assoc, inv_mul_cancel₀ hk.ne', mul_one]

omit M in
theorem otro {u : V} (hu : u ≠ 0) : ∃ w, Ind K u w := by
  obtain ⟨⟨a, b, hab⟩, h⟩ := h2
  by_cases ha : Ind K u a
  · exact ⟨a, ha⟩
  by_cases hb : Ind K u b
  · exact ⟨b, hb⟩
  exfalso
  rw [ind_iff hu] at ha hb
  push Not at ha hb
  obtain ⟨k, rfl⟩ := ha
  obtain ⟨l, rfl⟩ := hb
  have hk : k ≠ 0 := by rintro rfl; exact hab.ne_left (zero_smul _ _)
  exact hab.no_mult (l * k⁻¹) (by rw [smul_smul, mul_assoc, inv_mul_cancel₀ hk, mul_one])

/-- Unicidad en III.1. -/
theorem seg_unico {A B A' v : V} {k : K} (hk : 0 < k) (h : SS seg A B A' (A' + v))
    (h' : SS seg A B A' (A' + k • v)) : k = 1 := by
  have hv : v ≠ 0 := by rintro rfl; exact h.2.1 (by simp)
  obtain ⟨w, hw⟩ := otro h2 hv
  have g0 : GG K ang A' w v A' w (k • v) := GG.r4 M (GG.rfl' M hw.symm) hk
  have s0 : SS seg A' (A' + v) A' (A' + k • v) := SS.trans M (SS.symm M h) h'
  have sw : SS seg A' (A' + w) A' (A' + w) := SS.rfl' M (ne_add hw.ne_right)
  have g1 := sas_ang M g0 sw s0
  have g2 : GG K ang (A' + w) (-w) (v - w) (A' + w) (-w) (v - w) := GG.rfl' M g1.1
  obtain ⟨m, hm, e⟩ := uniq M h2 g2 g1 ⟨k, 1 - k, hk, by
    simp only [smul_sub, sub_smul, one_smul, smul_neg]; abel⟩
  have := hw.comb (x := k) (y := -1) (x' := m) (y' := -m) (by
    rw [neg_smul, neg_smul, one_smul, ← sub_eq_add_neg, e, smul_sub, sub_eq_add_neg])
  rw [this.1]; exact (neg_injective this.2).symm

/-- LAL, tercer lado. -/
theorem sas_seg {O u w O' u' w' : V} (h : GG K ang O u w O' u' w')
    (h1 : SS seg O (O + u) O' (O' + u')) (h3 : SS seg O (O + w) O' (O' + w')) :
    SS seg (O + u) (O + w) (O' + u') (O' + w') := by
  have g1 := sas_ang M h h1 h3
  have hne : O + u ≠ O + w := fun e => h.1.ne (add_left_cancel e)
  obtain ⟨k, hk, s⟩ := M.transporte (A' := O' + u') hne g1.2.1.ne_right
  have g2 := GG.r4 M g1 hk
  have g3 := sas_ang M g2 (SS.cast (SS.flip M (SS.flip' M h1))) (SS.cast s)
  have g4 : GG K ang O u w O' u' (k • (w' - u') + u') := GG.cast g3
  obtain ⟨m, hm, e⟩ := uniq M h2 h g4 ⟨k, 1 - k, hk, by
    simp only [smul_sub, sub_smul, one_smul]; abel⟩
  have := h.2.1.comb (x := 1 - k) (y := k) (x' := 0) (y' := m) (by
    rw [zero_smul, zero_add, ← e]; simp only [smul_sub, sub_smul, one_smul]; abel)
  have hk1 : k = 1 := (sub_eq_zero.1 this.1).symm
  subst hk1
  exact SS.cast s (e4 := by rw [one_smul]; abel)

/-- ALA. -/
theorem asa {O u w O' u' w' : V} (h : GG K ang O u w O' u' w')
    (h' : GG K ang (O + u) (-u) (w - u) (O' + u') (-u') (w' - u'))
    (h1 : SS seg O (O + u) O' (O' + u')) : SS seg O (O + w) O' (O' + w') := by
  obtain ⟨k, hk, s⟩ := M.transporte (A' := O') (ne_add (A := O) h.1.ne_right) h.2.1.ne_right
  have g := sas_ang M (GG.r4 M h hk) h1 s
  obtain ⟨m, hm, e⟩ := uniq M h2 h' g ⟨k, 1 - k, hk, by
    simp only [smul_sub, sub_smul, one_smul, smul_neg]; abel⟩
  have := h.2.1.comb (x := -1) (y := k) (x' := -m) (y' := m) (by
    calc (-1 : K) • u' + k • w' = k • w' - u' := by rw [neg_smul, one_smul]; abel
      _ = _ := by rw [e, smul_sub, neg_smul]; abel)
  have hk1 : k = 1 := by rw [this.2]; exact (neg_injective this.1).symm
  subst hk1
  simpa using s

/-- Ángulos suplementarios de ángulos iguales son iguales. -/
theorem suppl {O u w O' u' w' : V} (h : GG K ang O u w O' u' w') :
    GG K ang O (-u) w O' (-u') w' := by
  obtain ⟨k1, hk1, s1⟩ := M.transporte (A' := O') (ne_add (A := O) h.1.ne_left) h.2.1.ne_left
  obtain ⟨k2, hk2, s2⟩ := M.transporte (A' := O') (ne_add (A := O) h.1.ne_right) h.2.1.ne_right
  have g := GG.r4 M (GG.r3 M h hk1) hk2
  set p := k1 • u' with hp
  set q := k2 • w' with hq
  have hnu : -u ≠ 0 := neg_ne_zero.2 h.1.ne_left
  have hnp : -p ≠ 0 := neg_ne_zero.2 g.2.1.ne_left
  obtain ⟨r, hr, s3⟩ := M.transporte (A' := O') (ne_add (A := O) hnu) hnp
  have t0 : (0 : K) < 2⁻¹ := inv_pos.2 two_pos
  have h1r : (0 : K) < 1 + r := add_pos one_pos hr
  have ga := sas_ang M g s1 s2
  -- segmentos `u → -u` y `p → -r p`
  have b1 : Ent K (O + u) O (O + -u) := by
    refine ⟨fun e => ?_, 2⁻¹, t0, inv_lt_one_of_one_lt₀ one_lt_two, ?_⟩
    · have : u = -u := add_left_cancel e
      have h0 : (2 : K) • u = 0 := by rw [two_smul]; nth_rw 1 [this]; abel
      exact h.1.ne_left ((smul_eq_zero.1 h0).resolve_left two_ne_zero)
    · have : O + -u - (O + u) = (2 : K) • (-u) := by rw [two_smul]; abel
      rw [this, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]; abel
  have hd : O' + r • -p - (O' + p) = (1 + r) • -p := by rw [add_smul, one_smul]; abel
  have b2 : Ent K (O' + p) O' (O' + r • -p) := by
    refine ⟨fun e => ?_, (1 + r)⁻¹, inv_pos.2 h1r,
      inv_lt_one_of_one_lt₀ (lt_add_of_pos_right _ hr), ?_⟩
    · rw [← e, sub_self] at hd
      exact hnp ((smul_eq_zero.1 hd.symm).resolve_left h1r.ne')
    · rw [hd, smul_smul, inv_mul_cancel₀ h1r.ne', one_smul]; abel
  have s4 : SS seg (O + u) (O + -u) (O' + p) (O' + r • -p) :=
    ⟨b1.1, b2.1, M.III3 b1 b2 (SS.flip M (SS.flip' M s1)).2.2 s3.2.2⟩
  have s5 := sas_seg M h2 g s1 s2
  have g1 := GG.r3 M (GG.r1 M ga (two_pos (α := K))) h1r
  have g2 := sas_ang M g1 (SS.cast s4 (e2 := by rw [two_smul]; abel)
    (e4 := by rw [add_smul, one_smul]; abel)) (SS.cast s5)
  have g3 := GG.r3 M (GG.r1 M g2 t0) (mul_pos hr (inv_pos.2 h1r))
  have s6 := sas_seg M h2 g1 (SS.cast s4 (e2 := by rw [two_smul]; abel)
    (e4 := by rw [add_smul, one_smul]; abel)) (SS.cast s5)
  have c1 : (2⁻¹ : K) • -((2 : K) • -u) = u := by
    simp only [smul_neg, neg_neg]; rw [smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  have c2 : (r * (1 + r)⁻¹) • -((1 + r) • -p) = r • p := by
    simp only [smul_neg, neg_neg]; rw [smul_smul, mul_assoc, inv_mul_cancel₀ h1r.ne', mul_one]
  have g4 : GG K ang (O + -u) u (w + u) (O' + r • -p) (r • p) (q + r • p) :=
    GG.cast g3 (e1 := by rw [two_smul]; abel) (e2 := c1) (e3 := by rw [two_smul]; abel)
      (e4 := by rw [add_smul, one_smul]; abel) (e5 := c2)
      (e6 := by rw [add_smul, one_smul, smul_neg]; abel)
  have g5 := sas_ang M g4 (SS.cast (SS.flip M (SS.flip' M s3)) (e4 := by rw [smul_neg]; abel))
    (SS.cast s6 (e1 := by rw [two_smul]; abel) (e3 := by rw [add_smul, one_smul]; abel)
      (e4 := by rw [smul_neg]; abel))
  have g6 := GG.r4 M (GG.r3 M g5 (inv_pos.2 (mul_pos hr hk1))) (inv_pos.2 hk2)
  refine GG.cast g6 (e4 := by rw [smul_neg]; abel) (e5 := ?_) (e6 := ?_)
  · rw [hp, smul_smul, smul_neg, smul_smul, inv_mul_cancel₀ (mul_pos hr hk1).ne', one_smul]
  · rw [add_sub_cancel_right, hq, smul_smul, inv_mul_cancel₀ hk2.ne', one_smul]

theorem suppl2 {O u w O' u' w' : V} (h : GG K ang O u w O' u' w') :
    GG K ang O u (-w) O' u' (-w') := GG.swap2 M (suppl M h2 (GG.swap2 M h))

/-- Ángulos opuestos por el vértice. -/
theorem vert {O u w : V} (h : Ind K u w) : GG K ang O u w O (-u) (-w) := by
  have g := suppl M h2 (GG.swap' M (GG.rfl' M (O := O) h.neg_left))
  exact GG.swap' M (GG.cast g)

theorem alt_aux {A b c d : V} {k m : K} (h : GG K ang A b c (A + b) (-b) d)
    (hk : 0 < k) (hm : 0 < m) (hd : d = -(k • c) + m • b) : False := by
  have hc := h.1.ne_right
  have hx : 0 < m⁻¹ * k := mul_pos (inv_pos.2 hm) hk
  have hX : (m⁻¹ * k) • c - b = m⁻¹ • -d := by
    rw [hd, smul_neg, smul_add, smul_neg, smul_smul, smul_smul, inv_mul_cancel₀ hm.ne',
      one_smul]; abel
  obtain ⟨y, hy, s⟩ := M.transporte (A' := A + b) (ne_add (A := A) (smul_ne_zero hx.ne' hc))
    h.2.1.ne_right
  have sb : SS seg A (A + b) (A + b) (A + b + -b) :=
    SS.cast (SS.flip' M (SS.rfl' M (ne_add (A := A) h.1.ne_left)))
  have g := sas_ang M (GG.r4 M (GG.r2 M h hx) hy) sb s
  rw [hX] at g
  have g1 := GG.r2 M g hm
  rw [smul_smul, mul_inv_cancel₀ hm.ne', one_smul] at g1
  have g2 : GG K ang (A + b) (-b) (-d) A b (y • d + b) := GG.cast g1
  have g3 := GG.symm M (suppl2 M h2 h)
  obtain ⟨r, hr, e⟩ := uniq M h2 g3 g2 ⟨y * k, y * m + 1, mul_pos hy hk, by
    rw [hd]; simp only [smul_add, add_smul, smul_neg, smul_smul, one_smul]; abel⟩
  have := h.1.comb (x := y * m + 1) (y := -(y * k)) (x' := 0) (y' := -r) (by
    rw [zero_smul, zero_add, neg_smul, neg_smul, ← smul_neg r, ← e, hd]
    simp only [smul_add, add_smul, smul_neg, smul_smul, one_smul]; abel)
  exact (add_pos (mul_pos hy hm) one_pos).ne' this.1

/-- **Ángulos alternos internos** entre paralelas. -/
theorem alt {A b c : V} (h : Ind K b c) : GG K ang A b c (A + b) (-b) (-c) := by
  obtain ⟨d, ⟨k, x, hk, hd⟩, g, -⟩ := transp M h2 (O := A) (O' := A + b) h
    h.neg_left.neg_right
  rcases lt_trichotomy x 0 with hx | hx | hx
  · exact (alt_aux M h2 g hk (neg_pos.2 hx) (by rw [hd, smul_neg, smul_neg, neg_smul])).elim
  · subst hx
    have := GG.r4 M g (inv_pos.2 hk)
    rwa [hd, zero_smul, add_zero, smul_smul, inv_mul_cancel₀ hk.ne', one_smul] at this
  · exact (alt_aux M h2 (suppl2 M h2 g) hk hx (by
      rw [hd]; simp only [smul_neg, neg_add, neg_neg])).elim

theorem ang_tras1 {A b c : V} (h : Ind K b c) (x : K) : GG K ang A b c (A + x • b) b c := by
  have pos : ∀ (A : V) {x : K}, 0 < x → GG K ang A b c (A + x • b) b c := by
    intro A x hx
    have h' := h.smul_left hx.ne'
    have g := GG.trans M (alt M h2 (A := A) h') (GG.symm M (vert M h2 h'))
    have := GG.r3 M (GG.r1 M g (inv_pos.2 hx)) (inv_pos.2 hx)
    rwa [smul_smul, inv_mul_cancel₀ hx.ne', one_smul] at this
  rcases lt_trichotomy x 0 with hx | hx | hx
  · exact GG.symm M (GG.cast (pos (A + x • b) (neg_pos.2 hx))
      (e4 := by rw [neg_smul]; abel))
  · subst hx; simpa using GG.rfl' M h
  · exact pos A hx

/-- **La igualdad de ángulos es invariante por traslaciones.** -/
theorem ang_tras {u w : V} (h : Ind K u w) (A B : V) : GG K ang A u w B u w := by
  obtain ⟨x, y, e⟩ := h2.2 u w h (B - A)
  have g1 := ang_tras1 M h2 (A := A) h x
  have g2 := GG.swap2 M (ang_tras1 M h2 (A := A + x • u) h.symm y)
  exact GG.cast (GG.trans M g1 g2) (e4 := by rw [add_assoc, ← e]; abel)

theorem seg_tras1 {A b c : V} (h : Ind K b c) : SS seg A (A + b) (A + c) (A + c + b) := by
  have hbc : Ind K (c - b) (-b) := h.sub_right.symm.neg_right
  have hcb : Ind K (b - c) (-c) := h.symm.sub_right.symm.neg_right
  have g1 := alt M h2 (A := A + b) hbc
  have g2 := alt M h2 (A := A + c) hcb
  have s : SS seg (A + b) (A + b + (c - b)) (A + c) (A + c + (b - c)) :=
    SS.cast (SS.flip' M (SS.rfl' M (fun e : A + b = A + c => h.ne (add_left_cancel e))))
  have := asa M h2 (GG.cast g1 : GG K ang (A + b) (c - b) (-b) (A + c) (b - c) b)
    (GG.cast g2) s
  exact SS.flip M (SS.cast this)

/-- **La igualdad de segmentos es invariante por traslaciones.** -/
theorem seg_tras {u : V} (hu : u ≠ 0) (A B : V) : SS seg A (A + u) B (B + u) := by
  by_cases h : Ind K u (B - A)
  · exact SS.cast (seg_tras1 M h2 (A := A) h)
  obtain ⟨c, hc⟩ := otro h2 hu
  rw [ind_iff hu] at h
  push Not at h
  obtain ⟨k, hk⟩ := h
  have h' : Ind K u (B - A - c) := by
    have := hc.neg_right.gen (one_ne_zero (α := K)) k
    rwa [one_smul, ← hk, neg_add_eq_sub] at this
  exact SS.trans M (seg_tras1 M h2 (A := A) hc) (SS.cast (seg_tras1 M h2 (A := A + c) h'))

end

end Congruencia
