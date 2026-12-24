import CongruenciaIII.Absoluta

/-!
# Del grupo III al anillo: conmutativo y pitagórico

`K` es un anillo de división ordenado, no necesariamente conmutativo. Si en el plano hay una
congruencia que cumple III.1–III.5, entonces hay un marco ortonormal `e, f` y

* `K` es **conmutativo** (`conmutativo`), sin usar Arquímedes;
* `K` es **pitagórico** (`pitagorico`): toda suma de dos cuadrados es un cuadrado;
* la congruencia **es la del marco** (`seg_iff_norma`): `AB ≡ CD` si y solo si `B − A` y `D − C`
  tienen la misma norma `x² + y²` en las coordenadas `e, f`.
-/

namespace Congruencia

variable {K : Type*} {V : Type*} [DivisionRing K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup V] [Module K V]
variable {seg : V → V → V → V → Prop} {ang : V → V → V → V → V → V → Prop}

/-- Los vectores `u` y `w` tienen igual longitud. -/
def LL (seg : V → V → V → V → Prop) (u w : V) : Prop := SS seg 0 (0 + u) 0 (0 + w)

/-- `n` y `m` son perpendiculares: `m` forma ángulos iguales con `n` y con `−n`. -/
def Perp (K : Type*) {V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    (ang : V → V → V → V → V → V → Prop) (n m : V) : Prop := GG K ang 0 n m 0 (-n) m

theorem LL.ne1 {u w : V} (h : LL seg u w) : u ≠ 0 := fun e => h.1 (by simp [e])
theorem LL.ne2 {u w : V} (h : LL seg u w) : w ≠ 0 := fun e => h.2.1 (by simp [e])

section
variable (M : HilbertIII (Ent K) seg ang) (h2 : Plano2 K V)
include M

theorem LL.rfl' {u : V} (h : u ≠ 0) : LL seg u u := SS.rfl' M (ne_add h)
theorem LL.symm {u w : V} (h : LL seg u w) : LL seg w u := SS.symm M h
theorem LL.trans {u v w : V} (h : LL seg u v) (h' : LL seg v w) : LL seg u w := SS.trans M h h'

include h2

theorem LL_iff {A B C D : V} (hAB : A ≠ B) (hCD : C ≠ D) :
    seg A B C D ↔ LL seg (B - A) (D - C) := by
  have s1 := SS.cast (seg_tras M h2 (sub_ne_zero.2 hAB.symm) A 0) (e2 := by abel) (B' := B)
    (e3 := rfl) (e4 := rfl) (e1 := rfl)
  have s2 := SS.cast (seg_tras M h2 (sub_ne_zero.2 hCD.symm) C 0) (e2 := by abel) (B' := D)
    (e3 := rfl) (e4 := rfl) (e1 := rfl)
  exact ⟨fun h => SS.trans M (SS.symm M s1) (SS.trans M ⟨hAB, hCD, h⟩ s2),
    fun h => (SS.trans M s1 (SS.trans M h (SS.symm M s2))).2.2⟩

theorem LL_neg {u : V} (h : u ≠ 0) : LL seg u (-u) := by
  have := seg_tras M h2 h (-u) 0
  exact SS.symm M (SS.cast (SS.flip M this))

theorem LL.neg2 {u w : V} (h : LL seg u w) : LL seg u (-w) := LL.trans M h (LL_neg M h2 h.ne2)
theorem LL.neg1 {u w : V} (h : LL seg u w) : LL seg (-u) w :=
  LL.symm M (LL.neg2 M h2 (LL.symm M h))

theorem LL.unico {u : V} {k : K} (hk : 0 < k) (h : LL seg u (k • u)) : k = 1 :=
  seg_unico M h2 hk (SS.rfl' M (ne_add h.ne1)) h

theorem LL_transp {u v : V} (hu : u ≠ 0) (hv : v ≠ 0) : ∃ k : K, 0 < k ∧ LL seg u (k • v) :=
  M.transporte (A' := 0) (ne_add hu) hv

/-- Tercer lado. -/
theorem lal {u w u' w' : V} (h : GG K ang 0 u w 0 u' w') (h1 : LL seg u u') (h3 : LL seg w w') :
    LL seg (w - u) (w' - u') := by
  have s := sas_seg M h2 h h1 h3
  have := (LL_iff M h2 s.1 s.2.1).1 s.2.2
  simpa using this

theorem lal_ang {u w u' w' : V} (h : GG K ang 0 u w 0 u' w') (h1 : LL seg u u')
    (h3 : LL seg w w') : GG K ang 0 (-u) (w - u) 0 (-u') (w' - u') := by
  have g := sas_ang M h h1 h3
  exact GG.trans M (ang_tras M h2 g.1 0 _) (GG.trans M g (ang_tras M h2 g.2.1 _ 0))

theorem ala {u w u' w' : V} (h : GG K ang 0 u w 0 u' w')
    (h' : GG K ang 0 (-u) (w - u) 0 (-u') (w' - u')) (h1 : LL seg u u') : LL seg w w' :=
  asa M h2 h (GG.trans M (ang_tras M h2 h'.1 _ 0)
    (GG.trans M h' (ang_tras M h2 h'.2.1 0 _))) h1

theorem isos {u w : V} (h : LL seg u w) (hi : Ind K u w) :
    GG K ang 0 (-u) (w - u) 0 (-w) (u - w) :=
  lal_ang M h2 (GG.swap' M (GG.rfl' M hi)) h (LL.symm M h)

theorem isos_conv {u w : V} (h : GG K ang 0 (-u) (w - u) 0 (-w) (u - w)) : LL seg u w := by
  have hne : w - u ≠ 0 := h.1.ne_right
  have h1 : LL seg (w - u) (u - w) := by
    have := LL_neg M h2 hne; rwa [neg_sub] at this
  have g2 : GG K ang 0 (-(w - u)) (-u - (w - u)) 0 (-(u - w)) (-w - (u - w)) :=
    GG.cast (GG.swap2 M (GG.symm M h))
  have := LL.neg1 M h2 (LL.neg2 M h2 (ala M h2 (GG.swap2 M h) g2 h1))
  simpa using this

/-- Dos vectores iguales y dependientes son iguales u opuestos. -/
theorem LL.dep {u w : V} (h : LL seg u w) (hi : ¬ Ind K u w) : w = u ∨ w = -u := by
  rw [ind_iff h.ne1] at hi
  push Not at hi
  obtain ⟨k, rfl⟩ := hi
  rcases lt_trichotomy k 0 with hk | hk | hk
  · right
    have h' := LL.neg2 M h2 h
    rw [← neg_smul] at h'
    have := LL.unico M h2 (neg_pos.2 hk) h'
    rw [← neg_neg k, this, neg_smul, one_smul]
  · exact (h.ne2 (by simp [hk])).elim
  · left; rw [LL.unico M h2 hk h, one_smul]

/-- **Las homotecias conservan la igualdad de segmentos.** -/
theorem LL.homot {u w : V} (h : LL seg u w) {k : K} (hk : k ≠ 0) : LL seg (k • u) (k • w) := by
  have pos : ∀ {k : K}, 0 < k → LL seg (k • u) (k • w) := by
    intro k hk
    by_cases hi : Ind K u w
    · have g := GG.r4 M (GG.r3 M (GG.r2 M (GG.r1 M (isos M h2 h hi) hk) hk) hk) hk
      rw [smul_neg, smul_neg, smul_sub, smul_sub] at g
      exact isos_conv M h2 g
    · rcases LL.dep M h2 h hi with rfl | rfl
      · exact LL.rfl' M (smul_ne_zero hk.ne' h.ne1)
      · rw [smul_neg]; exact LL_neg M h2 (smul_ne_zero hk.ne' h.ne1)
  rcases lt_or_gt_of_ne hk with h0 | h0
  · have := LL.neg1 M h2 (LL.neg2 M h2 (pos (neg_pos.2 h0)))
    simpa using this
  · exact pos h0

/-! ## Perpendicularidad -/

theorem Perp.neg2 {n m : V} (h : Perp K ang n m) : Perp K ang n (-m) := suppl2 M h2 h

theorem Perp.neg1 {n m : V} (h : Perp K ang n m) : Perp K ang (-n) m := by
  have := GG.symm M h
  unfold Perp; rwa [neg_neg]

theorem Perp.symm {n m : V} (h : Perp K ang n m) : Perp K ang m n := by
  have g1 := vert M h2 (O := (0 : V)) h.2.1
  rw [neg_neg] at g1
  exact GG.swap2 M (GG.trans M h g1)

theorem Perp.smul1 {n m : V} (h : Perp K ang n m) {k : K} (hk : k ≠ 0) :
    Perp K ang (k • n) m := by
  have pos : ∀ {n : V}, Perp K ang n m → ∀ {k : K}, 0 < k → Perp K ang (k • n) m := by
    intro n h k hk
    have := GG.r3 M (GG.r1 M h hk) hk
    unfold Perp; rwa [← smul_neg]
  rcases lt_or_gt_of_ne hk with h0 | h0
  · have := pos (Perp.neg1 M h2 h) (neg_pos.2 h0)
    simpa using this
  · exact pos h h0

theorem Perp.smul2 {n m : V} (h : Perp K ang n m) {k : K} (hk : k ≠ 0) :
    Perp K ang n (k • m) := Perp.symm M h2 (Perp.smul1 M h2 (Perp.symm M h2 h) hk)

/-- Las diagonales de un rombo son perpendiculares. -/
theorem perp_rombo {u w : V} (h : LL seg u w) (hi : Ind K u w) : Perp K ang (u - w) (u + w) := by
  have t0 : (0 : K) < 2⁻¹ := inv_pos.2 two_pos
  have half : ∀ v : V, v = (2⁻¹ : K) • v + (2⁻¹ : K) • v := by
    intro v; rw [← two_smul K ((2⁻¹ : K) • v), smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul]
  have g := GG.r4 M (GG.r2 M (isos M h2 h hi) t0) t0
  have h1 : LL seg ((2⁻¹ : K) • (w - u)) ((2⁻¹ : K) • (u - w)) := by
    have := LL_neg M h2 (smul_ne_zero t0.ne' hi.sub_right.ne_right)
    rwa [← smul_neg, neg_sub] at this
  have g1 := lal_ang M h2 (GG.swap2 M g) h1 (LL.neg1 M h2 (LL.neg2 M h2 h))
  have e1 : -u - (2⁻¹ : K) • (w - u) = (2⁻¹ : K) • -(u + w) := by
    nth_rw 1 [half u]; simp only [smul_sub, smul_neg, smul_add]; abel
  have e2 : -w - (2⁻¹ : K) • (u - w) = (2⁻¹ : K) • -(u + w) := by
    nth_rw 1 [half w]; simp only [smul_sub, smul_neg, smul_add]; abel
  rw [e1, e2, ← smul_neg, ← smul_neg, neg_sub, neg_sub] at g1
  have g2 := GG.r4 M (GG.r3 M (GG.r2 M (GG.r1 M g1 two_pos) two_pos) two_pos) two_pos
  simp only [smul_smul, mul_inv_cancel₀ (two_ne_zero (α := K)), one_smul] at g2
  have g3 : Perp K ang (u - w) (-(u + w)) := GG.cast g2
  have := Perp.neg2 M h2 g3
  rwa [neg_neg] at this

/-- Si `n ⟂ m`, los vectores `m + x n` y `m − x n` tienen igual longitud. -/
theorem Perp.igual {n m : V} (h : Perp K ang n m) (x : K) :
    LL seg (m + x • n) (m - x • n) := by
  by_cases hx : x = 0
  · subst hx; simpa using LL.rfl' M h.1.ne_right
  have g := Perp.smul1 M h2 h hx
  have := lal M h2 (GG.symm M g) (LL.symm M (LL_neg M h2 (smul_ne_zero hx h.1.ne_left)))
    (LL.rfl' M h.1.ne_right)
  simpa using this

theorem perp_aux {n m : V} {x : K} (h : Perp K ang n m) (h' : Perp K ang n (m + x • n))
    (hx : 0 < x) : False := by
  have hx2 : (0 : K) < 2 * x := mul_pos two_pos hx
  have hi := h.1
  have e2 : (2 * x) • n = x • n + x • n := by rw [two_mul, add_smul]
  have l1 : LL seg (m + (2 * x) • n) m := by
    have := Perp.igual M h2 h' x
    rwa [add_sub_cancel_right, add_assoc, ← e2] at this
  have l2 : LL seg (m - (2 * x) • n) m := LL.trans M (LL.symm M (Perp.igual M h2 h (2 * x))) l1
  have i1 : Ind K m (m + (2 * x) • n) := by
    have := hi.symm.gen hx2.ne' 1; rwa [one_smul, add_comm] at this
  have i2 : Ind K (m - (2 * x) • n) m := by
    have := hi.symm.gen (neg_ne_zero.2 hx2.ne') 1
    rw [one_smul, add_comm, neg_smul, ← sub_eq_add_neg] at this; exact this.symm
  have g2 := isos M h2 l2 i2
  have hc : ∀ v : V, ((2 * x)⁻¹ : K) • ((2 * x) • v) = v := fun v => by
    rw [smul_smul, inv_mul_cancel₀ hx2.ne', one_smul]
  have g2' := GG.r4 M (GG.r2 M g2 (inv_pos.2 hx2)) (inv_pos.2 hx2)
  have c1 : ((2 * x)⁻¹ : K) • (m - (m - (2 * x) • n)) = n := by rw [sub_sub_cancel, hc]
  have c2 : ((2 * x)⁻¹ : K) • (m - (2 * x) • n - m) = -n := by
    rw [sub_sub_cancel_left, smul_neg, hc]
  rw [c1, c2] at g2'
  have g3 := GG.swap2 M (Perp.neg2 M h2 h)
  have g4 := GG.swap2 M (GG.trans M g2' (GG.symm M g3))
  -- ángulo en `m`: `(n, -m)`; en `q`: `(n, -q)`
  obtain ⟨k, hk, e⟩ := uniq M h2 (GG.rfl' M (O := (0 : V)) hi.neg_right) (GG.symm M g4)
    ⟨1, 2 * x, one_pos, by rw [one_smul]; abel⟩
  have := hi.comb (x := 2 * x) (y := -1) (x' := 0) (y' := -k) (by
    rw [neg_smul, neg_smul, one_smul, zero_smul, zero_add, ← smul_neg k, ← e]; abel)
  exact hx2.ne' this.1

/-- **Unicidad de la perpendicular.** -/
theorem perp_unico {n m : V} {x : K} (h : Perp K ang n m) (h' : Perp K ang n (m + x • n)) :
    x = 0 := by
  rcases lt_trichotomy x 0 with hx | hx | hx
  · exact (perp_aux M h2 (Perp.neg1 M h2 h) (x := -x)
      (by rw [smul_neg, neg_smul, neg_neg]; exact Perp.neg1 M h2 h') (neg_pos.2 hx)).elim
  · exact hx
  · exact (perp_aux M h2 h h' hx).elim

theorem perp_unico' {n m m' : V} (h : Perp K ang n m) (h' : Perp K ang n m') :
    ∃ k : K, m' = k • m := by
  obtain ⟨x, k, e⟩ := h2.2 n m h.1 m'
  have hk : k ≠ 0 := by
    rintro rfl
    exact h'.1.no_mult x (by simpa using e)
  have h3 := Perp.smul2 M h2 h' (inv_ne_zero hk)
  have e3 : k⁻¹ • m' = m + (k⁻¹ * x) • n := by
    rw [e, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hk, one_smul, add_comm]
  rw [e3] at h3
  have hx := perp_unico M h2 h h3
  have : x = 0 := (mul_eq_zero.1 hx).resolve_left (inv_ne_zero hk)
  exact ⟨k, by rw [e, this, zero_smul, zero_add]⟩

/-- **Todos los ángulos rectos son iguales.** -/
theorem rectos {n m n' m' : V} (h : Perp K ang n m) (h' : Perp K ang n' m') :
    GG K ang 0 n m 0 n' m' := by
  obtain ⟨w, ⟨k, x, hk, hw⟩, g, -⟩ := transp M h2 (O := (0 : V)) (O' := (0 : V)) h.1 h'.1
  have p : Perp K ang n' w :=
    GG.trans M (GG.symm M g) (GG.trans M h (suppl M h2 g))
  have p' := Perp.smul2 M h2 p (inv_ne_zero hk.ne')
  have e3 : k⁻¹ • w = m' + (k⁻¹ * x) • n' := by
    rw [hw, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hk.ne', one_smul]
  rw [e3] at p'
  have hx := perp_unico M h2 h' p'
  rw [hx, zero_smul, add_zero] at e3
  have := GG.r4 M g (inv_pos.2 hk)
  rwa [e3] at this

/-! ## Marcos ortonormales -/

/-- `e, f` es un marco ortonormal de la congruencia. -/
def Marco (K : Type*) {V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    (seg : V → V → V → V → Prop) (ang : V → V → V → V → V → V → Prop) (e f : V) : Prop :=
  Perp K ang e f ∧ LL seg e f

theorem existe_marco : ∃ e f : V, Marco K seg ang e f := by
  obtain ⟨u, w, h⟩ := h2.1
  obtain ⟨k, hk, hl⟩ := LL_transp M h2 h.ne_left h.ne_right
  have p := perp_rombo M h2 hl (h.smul_right hk.ne')
  obtain ⟨l, hl0, hl'⟩ := LL_transp M h2 p.1.ne_left p.1.ne_right
  exact ⟨_, _, Perp.smul2 M h2 p hl0.ne', hl'⟩

/-- **Movimientos**: dos marcos iguales dan una isometría lineal. -/
theorem isometria {e f e' f' : V} (p : Perp K ang e f) (p' : Perp K ang e' f')
    (h1 : LL seg e e') (h3 : LL seg f f') {x y : K} (hxy : ¬ (x = 0 ∧ y = 0)) :
    LL seg (x • e + y • f) (x • e' + y • f') := by
  by_cases hx : x = 0
  · subst hx
    simpa using LL.homot M h2 h3 (fun hy => hxy ⟨rfl, hy⟩)
  by_cases hy : y = 0
  · subst hy; simpa using LL.homot M h2 h1 hx
  have hy' := neg_ne_zero.2 hy
  have g := rectos M h2 (Perp.symm M h2 (Perp.smul1 M h2 (Perp.smul2 M h2 p hy') hx))
    (Perp.symm M h2 (Perp.smul1 M h2 (Perp.smul2 M h2 p' hy') hx))
  have := lal M h2 g (LL.homot M h2 h3 hy') (LL.homot M h2 h1 hx)
  simpa using this

omit M [IsStrictOrderedRing K] h2 [LinearOrder K] in
theorem lin_ne {e f : V} (h : Ind K e f) {a b : K} (hab : ¬ (a = 0 ∧ b = 0)) :
    a • e + b • f ≠ 0 := fun e0 => hab (h a b e0)

omit M h2 in
theorem ind_giro {e f : V} (h : Ind K e f) {a b : K} (hab : ¬ (a = 0 ∧ b = 0)) :
    Ind K (a • e + b • f) (-b • e + a • f) := by
  intro x y h0
  have h1 := h (x * a - y * b) (x * b + y * a) (by
    rw [← h0]; simp only [smul_add, add_smul, sub_smul, smul_smul, neg_smul, smul_neg]; abel)
  obtain ⟨e1, e2⟩ := h1
  by_cases ha : a = 0
  · have hb : b ≠ 0 := fun hb => hab ⟨ha, hb⟩
    subst ha
    simp only [mul_zero, zero_sub, neg_eq_zero, add_zero] at e1 e2
    exact ⟨(mul_eq_zero.1 e2).resolve_right hb, (mul_eq_zero.1 e1).resolve_right hb⟩
  have hx : x = y * (b * a⁻¹) := by
    rw [← mul_assoc, ← sub_eq_zero.1 e1, mul_assoc, mul_inv_cancel₀ ha, mul_one]
  have h3 : y * ((b * a⁻¹) * (b * a⁻¹) + 1) = 0 := by
    have : y * ((b * a⁻¹) * (b * a⁻¹) + 1) = (x * b + y * a) * a⁻¹ := by
      rw [add_mul, mul_assoc y a, mul_inv_cancel₀ ha, hx]; simp only [mul_add, mul_assoc]
    rw [this, e2, zero_mul]
  have hy : y = 0 := (mul_eq_zero.1 h3).resolve_right
    (add_pos_of_nonneg_of_pos (mul_self_nonneg _) one_pos).ne'
  exact ⟨by rw [hx, hy, zero_mul], hy⟩

/-- El giro de 90° de un vector: igual longitud y perpendicular. -/
theorem giro {e f : V} (B : Marco K seg ang e f) {a b : K} (hab : ¬ (a = 0 ∧ b = 0)) :
    Marco K seg ang (a • e + b • f) (-b • e + a • f) := by
  obtain ⟨p, l⟩ := B
  have p' : Perp K ang f (-e) := Perp.neg2 M h2 (Perp.symm M h2 p)
  have l' : LL seg f (-e) := LL.neg2 M h2 (LL.symm M l)
  have rot : ∀ {x y : K}, ¬ (x = 0 ∧ y = 0) → LL seg (x • e + y • f) (-y • e + x • f) := by
    intro x y hxy
    have := isometria M h2 p p' l l' hxy
    rwa [smul_neg, ← neg_smul, add_comm (x • f)] at this
  refine ⟨?_, rot hab⟩
  have hi := ind_giro p.1 hab
  set w := a • e + b • f with hw
  set z := -b • e + a • f with hz
  have h22 : (2 : K) ≠ 0 := two_ne_zero
  have hi2 : Ind K (w + z) (w - z) := by
    intro x y h0
    have := hi (x + y) (x - y) (by rw [← h0]; simp only [smul_add, add_smul, sub_smul, smul_sub]; abel)
    have h1 : x * 2 = 0 := by rw [mul_two]; calc x + x = (x + y) + (x - y) := by abel
                                              _ = 0 := by rw [this.1, this.2, add_zero]
    have h3 : x = 0 := (mul_eq_zero.1 h1).resolve_right h22
    exact ⟨h3, by simpa [h3] using this.1⟩
  have e1 : w + z = (a - b) • e + (a + b) • f := by
    rw [hw, hz]; simp only [add_smul, sub_smul, neg_smul]; abel
  have e2 : w - z = -(-(a + b) • e + (a - b) • f) := by
    rw [hw, hz]; simp only [add_smul, sub_smul, neg_smul]; abel
  have hne : ¬ (a - b = 0 ∧ a + b = 0) := by
    rintro ⟨h3, h4⟩; exact hi2.ne_left (by rw [e1, h3, h4]; simp)
  have l2 : LL seg (w + z) (w - z) := by rw [e1, e2]; exact LL.neg2 M h2 (rot hne)
  have pr := perp_rombo M h2 l2 hi2
  have e3 : w + z - (w - z) = (2 : K) • z := by rw [two_smul]; abel
  have e4 : w + z + (w - z) = (2 : K) • w := by rw [two_smul]; abel
  rw [e3, e4] at pr
  have := Perp.smul2 M h2 (Perp.smul1 M h2 pr (inv_ne_zero h22)) (inv_ne_zero h22)
  rw [smul_smul, smul_smul, inv_mul_cancel₀ h22, one_smul, one_smul] at this
  exact Perp.symm M h2 this

/-! ## Vectores unitarios y álgebra -/

/-- `(a, b)` son las coordenadas de un vector unitario (igual a `e`). -/
def Uni (seg : V → V → V → V → Prop) (e f : V) (a b : K) : Prop := LL seg e (a • e + b • f)

omit M h2 in
theorem Uni.ne {e f : V} {a b : K} (h : Uni seg e f a b) : ¬ (a = 0 ∧ b = 0) := by
  rintro ⟨rfl, rfl⟩; exact h.ne2 (by simp)

theorem Uni.conj {e f : V} (B : Marco K seg ang e f) {a b : K} (h : Uni seg e f a b) :
    Uni seg e f a (-b) := by
  have := isometria M h2 B.1 (Perp.neg2 M h2 B.1) (LL.rfl' M B.2.ne1) (LL_neg M h2 B.2.ne2) h.ne
  rw [smul_neg, ← neg_smul] at this
  exact LL.trans M h this

theorem Uni.mul {e f : V} (B : Marco K seg ang e f) {a b c d : K} (h : Uni seg e f a b)
    (h' : Uni seg e f c d) : Uni seg e f (a * c - b * d) (a * d + b * c) := by
  have G := giro M h2 B h'.ne
  have := isometria M h2 B.1 G.1 h' (LL.trans M (LL.symm M B.2) (LL.trans M h' G.2)) h.ne
  have h3 := LL.trans M h this
  unfold Uni
  convert h3 using 1
  simp only [smul_add, add_smul, sub_smul, smul_smul, neg_smul, smul_neg, mul_neg]; abel

omit [LinearOrder K] [IsStrictOrderedRing K] M h2 [AddCommGroup V] [Module K V] in
theorem alg1 {a b x : K} (h1 : b = x * (1 + a)) (h3 : 1 - a = x * b) (hn : 1 + x * x ≠ 0) :
    a * b = b * a ∧ a * a + b * b = 1 := by
  have ha : a = 1 - x * b := by rw [← h3]; abel
  have hb : (1 + x * x) * b = 2 * x := by
    have : b = x * 2 - x * (x * b) := by
      nth_rw 1 [h1]; rw [ha, ← mul_sub, ← one_add_one_eq_two]; congr 1; abel
    rw [add_mul, one_mul, mul_assoc]; nth_rw 1 [this]
    rw [sub_add_cancel, mul_two, two_mul]
  have cxx : Commute x (1 + x * x) :=
    (Commute.one_right x).add_right ((Commute.refl x).mul_right (Commute.refl x))
  have hb' : b = (1 + x * x)⁻¹ * (2 * x) := by rw [← hb, ← mul_assoc, inv_mul_cancel₀ hn, one_mul]
  have cxb : Commute x b := by
    rw [hb']
    exact cxx.inv_right₀.mul_right ((Commute.ofNat_right x 2).mul_right (Commute.refl x))
  have cab : Commute a b := by
    rw [ha]; exact (Commute.one_left b).sub_left (cxb.mul_left (Commute.refl b))
  refine ⟨cab.eq, ?_⟩
  have : b * b = 1 - a * a := by
    calc b * b = b * (x * (1 + a)) := by rw [← h1]
      _ = x * b * (1 + a) := by rw [← mul_assoc, cxb.eq]
      _ = (1 - a) * (1 + a) := by rw [h3]
      _ = 1 - a * a := by simp only [sub_mul, mul_add, one_mul, mul_one]; abel
  rw [this]; abel

/-- Las coordenadas de un vector unitario conmutan y sus cuadrados suman uno. -/
theorem Uni.alg {e f : V} (B : Marco K seg ang e f) {a b : K} (h : Uni seg e f a b) :
    a * b = b * a ∧ a * a + b * b = 1 := by
  have hef := B.1.1
  by_cases hi : Ind K e (a • e + b • f)
  · have pr := Perp.symm M h2 (perp_rombo M h2 h hi)
    have e1 : e + (a • e + b • f) = (1 + a) • e + b • f := by rw [add_smul, one_smul, add_assoc]
    rw [e1] at pr
    have hne : ¬ (1 + a = 0 ∧ b = 0) := by
      rintro ⟨h3, h4⟩; exact pr.1.ne_left (by rw [h3, h4]; simp)
    obtain ⟨x, hx⟩ := perp_unico' M h2 (giro M h2 B hne).1 pr
    have := hef.comb (x := 1 - a) (y := -b) (x' := -(x * b)) (y' := x * (1 + a)) (by
      calc (1 - a) • e + -b • f = e - (a • e + b • f) := by
            rw [sub_smul, one_smul, neg_smul]; abel
        _ = _ := by rw [hx, smul_add, smul_smul, smul_smul, mul_neg])
    refine alg1 (x := -x) ?_ ?_ (add_pos_of_pos_of_nonneg one_pos (mul_self_nonneg _)).ne'
    · rw [neg_mul, ← this.2, neg_neg]
    · rw [neg_mul, this.1]
  · have : b = 0 := by
      by_contra hb
      apply hi
      have := hef.gen hb a
      rwa [add_comm] at this
    subst this
    rcases LL.dep M h2 h hi with h0 | h0
    · have := (hef.comb (x := a) (y := 0) (x' := 1) (y' := 0) (by simpa using h0)).1
      subst this; simp
    · have := (hef.comb (x := a) (y := 0) (x' := -1) (y' := 0) (by simpa using h0)).1
      subst this; simp

omit [LinearOrder K] [IsStrictOrderedRing K] M h2 [AddCommGroup V] [Module K V] in
/-- El producto de `(a, b)` y `(c, d)` tiene por inverso el conjugado en el orden contrario. -/
theorem alg2 {a b c d : K} (h1 : a * b = b * a) (n1 : a * a + b * b = 1) (h3 : c * d = d * c)
    (n2 : c * c + d * d = 1)
    (n3 : (a * c - b * d) * (a * c - b * d) + (a * d + b * c) * (a * d + b * c) = 1)
    (h4 : (a * c - b * d) * (a * d + b * c) = (a * d + b * c) * (a * c - b * d)) :
    a * c - b * d = c * a - d * b ∧ a * d + b * c = c * b + d * a := by
  set A := a * c - b * d with hA
  set B := a * d + b * c with hB
  set A' := c * a - d * b with hA'
  set B' := c * b + d * a with hB'
  have p1 : A * A' + B * B' = 1 := by
    calc A * A' + B * B' = a * (c * c + d * d) * a + b * (c * c + d * d) * b
          + (a * (d * c - c * d) * b + b * (c * d - d * c) * a) := by
            rw [hA, hA', hB, hB']; noncomm_ring
      _ = 1 := by rw [n2, h3]; simp [n1]
  have p2 : A * B' = B * A' := by
    have : A * B' - B * A' = a * (c * c + d * d) * b - b * (c * c + d * d) * a
          + (a * (c * d - d * c) * a + b * (c * d - d * c) * b) := by
      rw [hA, hA', hB, hB']; noncomm_ring
    rw [n2, h3] at this
    simp only [mul_one, sub_self, mul_zero, zero_mul, add_zero, h1] at this
    exact sub_eq_zero.1 this
  constructor
  · calc A = A * (A * A' + B * B') := by rw [p1, mul_one]
      _ = A * A * A' + B * (A * B') := by rw [mul_add, ← mul_assoc, ← mul_assoc, h4, mul_assoc B]
      _ = (A * A + B * B) * A' := by rw [p2]; noncomm_ring
      _ = A' := by rw [n3, one_mul]
  · calc B = B * (A * A' + B * B') := by rw [p1, mul_one]
      _ = A * (B * A') + B * B * B' := by
          rw [mul_add, ← mul_assoc, ← mul_assoc, ← h4, mul_assoc A]
      _ = (A * A + B * B) * B' := by rw [← p2]; noncomm_ring
      _ = B' := by rw [n3, one_mul]

omit M h2 [AddCommGroup V] [Module K V] in
theorem dos_cancel {x y : K} (h : x + x = y + y) : x = y := by
  rw [← two_mul, ← two_mul] at h
  exact mul_left_cancel₀ two_ne_zero h

/-- Las coordenadas de dos vectores unitarios conmutan entre sí. -/
theorem Uni.conm {e f : V} (B : Marco K seg ang e f) {a b c d : K} (h : Uni seg e f a b)
    (h' : Uni seg e f c d) : Commute a c ∧ Commute a d ∧ Commute b c ∧ Commute b d := by
  obtain ⟨h1, n1⟩ := h.alg M h2 B
  obtain ⟨h3, n2⟩ := h'.alg M h2 B
  obtain ⟨h4, n3⟩ := (h.mul M h2 B h').alg M h2 B
  obtain ⟨r1, r2⟩ := alg2 h1 n1 h3 n2 n3 h4
  have h'' := h'.conj M h2 B
  obtain ⟨h3', n2'⟩ := h''.alg M h2 B
  obtain ⟨h4', n3'⟩ := (h.mul M h2 B h'').alg M h2 B
  obtain ⟨s1, s2⟩ := alg2 h1 n1 h3' n2' n3' h4'
  simp only [mul_neg, neg_mul, sub_neg_eq_add] at s1 s2
  refine ⟨dos_cancel ?_, dos_cancel ?_, dos_cancel ?_, dos_cancel ?_⟩
  · calc a * c + a * c = (a * c - b * d) + (a * c + b * d) := by abel
      _ = c * a + c * a := by rw [r1, s1]; abel
  · calc a * d + a * d = (a * d + b * c) - (-(a * d) + b * c) := by abel
      _ = d * a + d * a := by rw [r2, s2]; abel
  · calc b * c + b * c = (a * d + b * c) + (-(a * d) + b * c) := by abel
      _ = c * b + c * b := by rw [r2, s2]; abel
  · calc b * d + b * d = (a * c + b * d) - (a * c - b * d) := by abel
      _ = d * b + d * b := by rw [r1, s1]; abel

/-- **El grupo III obliga a que el anillo de coordenadas sea conmutativo** (sin Arquímedes). -/
theorem conmutativo (s t : K) : s * t = t * s := by
  obtain ⟨e, f, B⟩ := existe_marco M h2
  have key : ∀ t : K, ∃ k : K, k ≠ 0 ∧ Uni seg e f k (k * t) := by
    intro t
    have hv : (1 : K) • e + t • f ≠ 0 := lin_ne B.1.1 (by simp)
    obtain ⟨k, hk, h⟩ := LL_transp M h2 B.2.ne1 hv
    refine ⟨k, hk.ne', ?_⟩
    rwa [smul_add, smul_smul, smul_smul, mul_one] at h
  obtain ⟨k, hk, hu⟩ := key s
  obtain ⟨l, hl, hw⟩ := key t
  obtain ⟨c1, c2, c3, c4⟩ := hu.conm M h2 B hw
  have es : s = k⁻¹ * (k * s) := by rw [← mul_assoc, inv_mul_cancel₀ hk, one_mul]
  have et : t = l⁻¹ * (l * t) := by rw [← mul_assoc, inv_mul_cancel₀ hl, one_mul]
  have : Commute s t := by
    rw [es, et]
    exact (c1.inv_left₀.inv_right₀.mul_right c2.inv_left₀).mul_left (c3.inv_right₀.mul_right c4)
  exact this

/-- **El grupo III obliga a que el anillo de coordenadas sea pitagórico.** -/
theorem pitagorico (x y : K) : ∃ z : K, x * x + y * y = z * z := by
  obtain ⟨e, f, B⟩ := existe_marco M h2
  have hc := conmutativo M h2
  by_cases hxy : x = 0 ∧ y = 0
  · exact ⟨0, by simp [hxy.1, hxy.2]⟩
  obtain ⟨k, hk, h⟩ := LL_transp M h2 B.2.ne1 (lin_ne B.1.1 hxy)
  rw [smul_add, smul_smul, smul_smul] at h
  have h1 := (Uni.alg M h2 B h).2
  refine ⟨k⁻¹, ?_⟩
  have e1 : k * k * (x * x + y * y) = 1 := by
    rw [← h1, mul_add]
    congr 1
    · rw [mul_assoc, ← mul_assoc k x x, hc (k * x) x, ← mul_assoc, ← mul_assoc]
    · rw [mul_assoc, ← mul_assoc k y y, hc (k * y) y, ← mul_assoc, ← mul_assoc]
  rw [← mul_inv_rev]
  exact (inv_eq_of_mul_eq_one_right e1).symm

/-- **La congruencia es la del marco**: `x e + y f` y `x' e + y' f` tienen igual longitud si y
solo si `x² + y² = x'² + y'²`. -/
theorem LL_iff_norma {e f : V} (B : Marco K seg ang e f) {x y x' y' : K}
    (h : ¬ (x = 0 ∧ y = 0)) (h' : ¬ (x' = 0 ∧ y' = 0)) :
    LL seg (x • e + y • f) (x' • e + y' • f) ↔ x * x + y * y = x' * x' + y' * y' := by
  have hc := conmutativo M h2
  -- longitud: `z > 0` con `z² = x² + y²` y `x e + y f ≡ z e`
  have key : ∀ {x y : K}, ¬ (x = 0 ∧ y = 0) →
      ∃ z : K, 0 < z ∧ LL seg (z • e) (x • e + y • f) ∧ z * z = x * x + y * y := by
    intro x y hxy
    obtain ⟨k, hk, h⟩ := LL_transp M h2 B.2.ne1 (lin_ne B.1.1 hxy)
    have h' := LL.homot M h2 h (inv_ne_zero hk.ne')
    rw [smul_smul, inv_mul_cancel₀ hk.ne', one_smul] at h'
    refine ⟨k⁻¹, inv_pos.2 hk, h', ?_⟩
    rw [smul_add, smul_smul, smul_smul] at h
    have h1 := (Uni.alg M h2 B h).2
    have e1 : k * k * (x * x + y * y) = 1 := by
      rw [← h1, mul_add]
      congr 1
      · rw [mul_assoc, ← mul_assoc k x x, hc (k * x) x, ← mul_assoc, ← mul_assoc]
      · rw [mul_assoc, ← mul_assoc k y y, hc (k * y) y, ← mul_assoc, ← mul_assoc]
    rw [← mul_inv_rev]
    exact inv_eq_of_mul_eq_one_right e1
  obtain ⟨z, hz, l, n⟩ := key h
  obtain ⟨z', hz', l', n'⟩ := key h'
  rw [← n, ← n']
  constructor
  · intro hl
    have l3 : LL seg (z • e) (z' • e) := LL.trans M l (LL.trans M hl (LL.symm M l'))
    have e1 : z' • e = (z' * z⁻¹) • (z • e) := by
      rw [smul_smul, mul_assoc, inv_mul_cancel₀ hz.ne', mul_one]
    rw [e1] at l3
    have := LL.unico M h2 (mul_pos hz' (inv_pos.2 hz)) l3
    have e2 : z' = z := by
      calc z' = z' * z⁻¹ * z := by rw [mul_assoc, inv_mul_cancel₀ hz.ne', mul_one]
        _ = z := by rw [this, one_mul]
    rw [e2]
  · intro e1
    have e2 : z = z' := (mul_self_inj hz.le hz'.le).1 e1
    subst e2
    exact LL.trans M (LL.symm M l) l'

end

end Congruencia
