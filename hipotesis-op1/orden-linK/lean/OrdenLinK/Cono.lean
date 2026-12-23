import OrdenFinal.Finitud

/-!
# De una separación invariante a un orden del cuerpo (parte abstracta)

Datos (`DatosRecta`): una recta `L` con una separación `T`, sus puntos `X t` (`t ∈ K`) y `Q`
(el punto «∞»), y dos familias de biyecciones de la recta que conservan y reflejan la separación:

* `mul b` (`b ≠ 0`): fija `Q` y manda `X t ↦ X (b t)`;
* `tr c`: fija `Q` y manda `X t ↦ X (t + c)`.

En `Lin K`, sobre el fondo `S n` de todo nivel `n`, ambas familias son proyectividades
(composición de dos perspectividades), así que AxO2 da estas hipótesis.

Con `pos a :⇔ a ≠ 0` y «`X 0` y `Q` no separan a `X 1` de `X a`»:

* `car_ne_dos`: la característica no es `2`;
* `armonico`: `X 0` y `Q` separan a `X 1` de `X (-1)`;
* `pos_neg`, `pos_mul`, `pos_add`: los positivos son un cono de orden;
* `ordenable`: **`K` admite un orden de cuerpo** (con `pos` como positivos).
-/

namespace OrdenLinK

open Orden OrdenFinal

/-- Una recta con separación, sus puntos `X t` y `Q`, multiplicaciones y traslaciones. -/
structure DatosRecta (K P : Type*) [Field K] (L : Set P) (T : P → P → P → P → Prop) where
  X : K → P
  Q : P
  sep : Sep L T
  hX : ∀ t, X t ∈ L
  hQ : Q ∈ L
  inj : Function.Injective X
  ne : ∀ t, X t ≠ Q
  todos : ∀ p ∈ L, p = Q ∨ ∃ t, p = X t
  mul : K → P → P
  mul_Q : ∀ b, b ≠ 0 → mul b Q = Q
  mul_X : ∀ b, b ≠ 0 → ∀ t, mul b (X t) = X (b * t)
  mul_sep : ∀ b, b ≠ 0 → ∀ p ∈ L, ∀ q ∈ L, ∀ r ∈ L, ∀ s ∈ L,
    (T p q r s ↔ T (mul b p) (mul b q) (mul b r) (mul b s))
  tr : K → P → P
  tr_Q : ∀ c, tr c Q = Q
  tr_X : ∀ c t, tr c (X t) = X (t + c)
  tr_sep : ∀ c, ∀ p ∈ L, ∀ q ∈ L, ∀ r ∈ L, ∀ s ∈ L,
    (T p q r s ↔ T (tr c p) (tr c q) (tr c r) (tr c s))

namespace DatosRecta

variable {K P : Type*} [Field K] {L : Set P} {T : P → P → P → P → Prop}
  (D : DatosRecta K P L T)
include D

/-- `X 0` y `Q` separan a `X x` de `X y`. -/
def sep0 (x y : K) : Prop := T (D.X 0) D.Q (D.X x) (D.X y)

/-- `X c` está entre `X a` y `X b` en la carta sin `Q`. -/
def B (c a b : K) : Prop := T (D.X a) (D.X b) (D.X c) D.Q

theorem sep0_iff_B (x y : K) : D.sep0 x y ↔ D.B 0 x y :=
  ⟨fun h => D.sep.simC h, fun h => D.sep.simC h⟩

theorem sep0_symm {x y : K} (h : D.sep0 x y) : D.sep0 y x := Sep.simD D.sep h

theorem sep0_irr (x : K) : ¬ D.sep0 x x := fun h => (D.sep.dist h).2.2.2.2.2 rfl

theorem X_ne {x y : K} (h : x ≠ y) : D.X x ≠ D.X y := fun e => h (D.inj e)

theorem B_mul {k : K} (hk : k ≠ 0) (c a b : K) : D.B c a b ↔ D.B (k * c) (k * a) (k * b) := by
  unfold B
  rw [D.mul_sep k hk _ (D.hX a) _ (D.hX b) _ (D.hX c) _ D.hQ, D.mul_X k hk, D.mul_X k hk,
    D.mul_X k hk, D.mul_Q k hk]

theorem B_tr (d c a b : K) : D.B c a b ↔ D.B (c + d) (a + d) (b + d) := by
  unfold B
  rw [D.tr_sep d _ (D.hX a) _ (D.hX b) _ (D.hX c) _ D.hQ, D.tr_X, D.tr_X, D.tr_X, D.tr_Q]

theorem sep0_mul {k : K} (hk : k ≠ 0) (x y : K) : D.sep0 x y ↔ D.sep0 (k * x) (k * y) := by
  rw [sep0_iff_B, sep0_iff_B, D.B_mul hk, mul_zero]

/-- Si `X 0, Q` separan a `X x, X z` y no a `X x, X y`, separan a `X y, X z`. -/
theorem cambia {x y z : K} (hy : y ≠ 0) (h1 : D.sep0 x z) (h2 : ¬ D.sep0 x y) : D.sep0 y z := by
  by_cases hyx : y = x
  · rw [hyx]; exact h1
  by_cases hyz : y = z
  · rw [hyz] at h2; exact absurd h1 h2
  rcases Sep'.lado D.sep h1 (D.hX y) (D.X_ne hy) (D.ne y) (D.X_ne hyx) with h | h
  · exact absurd h h2
  · exact h

theorem opp {x y z : K} (h1 : D.sep0 x y) (h2 : D.sep0 y z) : ¬ D.sep0 x z :=
  Sep'.opuestos D.sep h1 h2

theorem mismo {x y z : K} (hy : y ≠ 0) (h1 : ¬ D.sep0 x y) (h2 : ¬ D.sep0 y z) :
    ¬ D.sep0 x z := fun h => h2 (D.cambia hy h h1)

/-- Hay un punto `X a` que `X 0, Q` separan de `X 1`. -/
theorem existe_opuesto : ∃ a : K, a ≠ 0 ∧ a ≠ 1 ∧ D.sep0 1 a := by
  have h01 : (0 : K) ≠ 1 := zero_ne_one
  obtain ⟨d, hd⟩ := D.sep.ext (D.hX 0) D.hQ (D.hX 1) (D.ne 0) (D.X_ne h01) (D.ne 1).symm
  obtain ⟨-, -, -, hdL⟩ := D.sep.mem hd
  obtain ⟨-, -, h0d, -, hQd, h1d⟩ := D.sep.dist hd
  rcases D.todos d hdL with rfl | ⟨a, rfl⟩
  · exact absurd rfl hQd
  · exact ⟨a, fun e => h0d (by rw [e]), fun e => h1d (by rw [e]), hd⟩

/-- **La característica no es `2`.** -/
theorem car_ne_dos : (2 : K) ≠ 0 := by
  intro h2
  have hh := D.sep
  obtain ⟨a, -, -, ha⟩ := D.existe_opuesto
  have hc : ∀ x : K, x + x = 0 := fun x => by rw [← two_mul, h2, zero_mul]
  have h1 : D.B 0 1 a := (D.sep0_iff_B 1 a).1 ha
  have h2' : D.B a (1 + a) 0 := by
    have := (D.B_tr a 0 1 a).1 h1; rwa [zero_add, hc] at this
  have h3 : D.B 1 0 (1 + a) := by
    have := (D.B_tr 1 0 1 a).1 h1; rwa [zero_add, hc, add_comm a 1] at this
  unfold B at h1 h2' h3
  exact hh.excl h1 (hh.simC (hh.trans (hh.simA (hh.trans (hh.simA (hh.simC (hh.simA h2')))
    (hh.simA (hh.simC (hh.simA h1))))) (hh.simC (hh.trans (hh.simA (hh.simC h1))
    (hh.simA (hh.simC h3))))))

/-- **Separación armónica**: `X 0, Q` separan a `X 1` de `X (-1)`. -/
theorem armonico : D.sep0 1 (-1) := by
  have hh := D.sep
  have h2 := D.car_ne_dos
  have hm : (-1 : K) ≠ 0 := neg_ne_zero.2 one_ne_zero
  have h1m : (1 : K) ≠ -1 := fun e => h2 (by
    have : (2 : K) = 1 - (-1) := by ring
    rw [this, ← e, sub_self])
  rw [sep0_iff_B]
  unfold B
  have mz : (0 : K) ≠ 1 := zero_ne_one
  rcases hh.tot (D.hX 1) (D.hX (-1)) (D.hX 0) D.hQ (D.X_ne h1m) (D.X_ne (Ne.symm mz))
    (D.ne 1) (D.X_ne hm) (D.ne (-1)) (D.ne 0) with h | h | h
  · exact h
  · have h' := (D.mul_sep (-1) hm _ (D.hX 1) _ (D.hX 0) _ (D.hX (-1)) _ D.hQ).1 h
    rw [D.mul_X _ hm, D.mul_X _ hm, D.mul_X _ hm, D.mul_Q _ hm] at h'
    simp only [mul_one, mul_zero, mul_neg, neg_neg] at h'
    exact absurd (hh.simA h') (hh.excl (hh.simA h))
  · have h' := (D.mul_sep (-1) hm _ (D.hX 1) _ D.hQ _ (D.hX (-1)) _ (D.hX 0)).1 h
    rw [D.mul_X _ hm, D.mul_X _ hm, D.mul_X _ hm, D.mul_Q _ hm] at h'
    simp only [mul_one, mul_zero, mul_neg, neg_neg] at h'
    exact absurd (hh.simA h') (hh.excl (hh.simA h))

/-- Positivos: los del lado de `1`. -/
def pos (a : K) : Prop := a ≠ 0 ∧ ¬ D.sep0 1 a

theorem pos_one : D.pos 1 := ⟨one_ne_zero, D.sep0_irr 1⟩

theorem pos_neg {a : K} (ha : a ≠ 0) : D.pos a ↔ ¬ D.pos (-a) := by
  have hH : D.sep0 a (-a) := by
    have := (D.sep0_mul ha 1 (-1)).1 D.armonico
    rwa [mul_one, mul_neg, mul_one] at this
  have hna : -a ≠ 0 := neg_ne_zero.2 ha
  constructor
  · rintro ⟨-, h⟩ ⟨-, h'⟩
    exact h' (D.cambia one_ne_zero hH (fun e => h (D.sep0_symm e)))
  · intro h
    refine ⟨ha, fun h1 => h ⟨hna, D.opp h1 hH⟩⟩

theorem pos_mul {a b : K} (ha : D.pos a) (hb : D.pos b) : D.pos (a * b) := by
  refine ⟨mul_ne_zero ha.1 hb.1, ?_⟩
  have h : ¬ D.sep0 a (a * b) := by
    have h' := hb.2; rw [D.sep0_mul ha.1 1 b, mul_one] at h'; exact h'
  exact D.mismo ha.1 ha.2 h

theorem pos_add {a b : K} (ha : D.pos a) (hb : D.pos b) : D.pos (a + b) := by
  have hh := D.sep
  have hna : ¬ D.pos (-a) := (D.pos_neg ha.1).1 ha
  have hab : a + b ≠ 0 := by
    intro e
    have : b = -a := by linear_combination e
    exact hna (this ▸ hb)
  refine ⟨hab, ?_⟩
  have step : ¬ D.sep0 a (a + b) := by
    intro hs
    rw [sep0_iff_B, D.B_tr (-a)] at hs
    simp only [zero_add, add_neg_cancel, add_neg_cancel_comm] at hs
    have hnb : ¬ D.sep0 b (-a) := by
      intro h'
      rw [sep0_iff_B] at h'
      unfold B at hs h'
      exact hh.excl h' (hh.simA hs)
    exact hna ⟨neg_ne_zero.2 ha.1, D.mismo hb.1 hb.2 hnb⟩
  exact D.mismo ha.1 ha.2 step

/-- El cono de los no negativos: `0` y los positivos. -/
def cono : Subsemiring K where
  carrier := {x | x = 0 ∨ D.pos x}
  zero_mem' := Or.inl rfl
  one_mem' := Or.inr D.pos_one
  add_mem' := by
    rintro a b (rfl | ha) (rfl | hb)
    · left; simp
    · right; simpa using hb
    · right; simpa using ha
    · right; exact D.pos_add ha hb
  mul_mem' := by
    rintro a b (rfl | ha) (rfl | hb)
    · left; simp
    · left; simp
    · left; simp
    · right; exact D.pos_mul ha hb

theorem mem_cono {x : K} : x ∈ D.cono ↔ x = 0 ∨ D.pos x := Iff.rfl

theorem cono_pointed : D.cono.IsPointed := by
  rw [Subsemiring.isPointed_def]
  intro x hx hnx
  rw [mem_cono] at hx hnx
  rcases hx with h | hx
  · exact h
  rcases hnx with h | h
  · exact neg_eq_zero.1 h
  · exact absurd h ((D.pos_neg hx.1).1 hx)

theorem cono_spanning : D.cono.IsSpanning := by
  rw [Subsemiring.isSpanning_def]
  intro a
  rw [mem_cono, mem_cono]
  by_cases ha : a = 0
  · exact Or.inl (Or.inl ha)
  by_cases hp : D.pos a
  · exact Or.inl (Or.inr hp)
  · exact Or.inr (Or.inr (by by_contra h; exact hp ((D.pos_neg ha).2 h)))

/-- **`K` admite un orden de cuerpo**: el de cono `{0} ∪ pos`. -/
theorem ordenable : ∃ lo : LinearOrder K, @IsStrictOrderedRing K _ lo.toPartialOrder := by
  classical
  letI lo : LinearOrder K := LinearOrder.ofAddSubmonoid D.cono_pointed D.cono_spanning
  have h1 : IsOrderedRing K := IsOrderedRing.ofSubsemiring D.cono_pointed
  exact ⟨lo, IsOrderedRing.toIsStrictOrderedRing K⟩

end DatosRecta

end OrdenLinK
