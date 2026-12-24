import CongruenciaIII.Definicion

/-!
# Semirrectas, rectas y lados en un plano vectorial sobre un anillo de división ordenado

`K` es un anillo de división ordenado (no se supone conmutativo) y `V` un espacio vectorial a
izquierda sobre `K` en el que dos vectores independientes generan todo (`Plano2`).
-/

namespace Congruencia

variable (K : Type*) {V : Type*} [DivisionRing K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup V] [Module K V]

/-- `B` está entre `A` y `C`: `B = A + t (C − A)` con `0 < t < 1`. -/
def Ent (A B C : V) : Prop := A ≠ C ∧ ∃ t : K, 0 < t ∧ t < 1 ∧ B = A + t • (C - A)

/-- `u` y `w` son linealmente independientes. -/
def Ind (u w : V) : Prop := ∀ x y : K, x • u + y • w = 0 → x = 0 ∧ y = 0

/-- Dos vectores independientes cualesquiera generan `V`, y los hay: `V` tiene dimensión 2. -/
def Plano2 (V : Type*) [AddCommGroup V] [Module K V] : Prop :=
  (∃ u w : V, Ind K u w) ∧ ∀ u w : V, Ind K u w → ∀ v, ∃ x y : K, v = x • u + y • w

variable {K}

namespace Ind

variable {u w : V}

theorem comb (h : Ind K u w) {x y x' y' : K} (e : x • u + y • w = x' • u + y' • w) :
    x = x' ∧ y = y' := by
  have := h (x - x') (y - y') (by
    rw [sub_smul, sub_smul, sub_add_sub_comm, e, sub_self])
  exact ⟨sub_eq_zero.1 this.1, sub_eq_zero.1 this.2⟩

theorem symm (h : Ind K u w) : Ind K w u := fun x y e =>
  (h y x (by rw [add_comm]; exact e)).symm

theorem gen (h : Ind K u w) {y : K} (hy : y ≠ 0) (x : K) : Ind K u (y • w + x • u) := by
  intro p q e
  have := h (p + q * x) (q * y) (by
    rw [← e]; simp only [smul_add, add_smul, smul_smul]; abel)
  have hq : q = 0 := (mul_eq_zero.1 this.2).resolve_right hy
  refine ⟨?_, hq⟩
  simpa [hq] using this.1

theorem smul_right (h : Ind K u w) {y : K} (hy : y ≠ 0) : Ind K u (y • w) := by
  simpa using h.gen hy 0

theorem smul_left (h : Ind K u w) {y : K} (hy : y ≠ 0) : Ind K (y • u) w :=
  (h.symm.smul_right hy).symm

theorem neg_right (h : Ind K u w) : Ind K u (-w) := by
  simpa using h.smul_right (neg_ne_zero.2 (one_ne_zero (α := K)))

theorem neg_left (h : Ind K u w) : Ind K (-u) w := h.symm.neg_right.symm

theorem add_right (h : Ind K u w) : Ind K u (w + u) := by
  simpa using h.gen one_ne_zero 1

theorem sub_right (h : Ind K u w) : Ind K u (w - u) := by
  have := h.gen (one_ne_zero (α := K)) (-1)
  simpa [sub_eq_add_neg] using this

theorem ne_left (h : Ind K u w) : u ≠ 0 := by
  rintro rfl
  have := h 1 0 (by simp)
  exact one_ne_zero this.1

theorem ne_right (h : Ind K u w) : w ≠ 0 := h.symm.ne_left

theorem no_mult (h : Ind K u w) (k : K) : w ≠ k • u := by
  rintro rfl
  have := h (-k) 1 (by simp)
  exact one_ne_zero this.2

theorem ne (h : Ind K u w) : u ≠ w := fun e => h.no_mult 1 (by simp [e])

end Ind

theorem ind_iff {u w : V} (hu : u ≠ 0) : Ind K u w ↔ ∀ k : K, w ≠ k • u := by
  refine ⟨fun h => h.no_mult, fun h x y e => ?_⟩
  by_cases hy : y = 0
  · subst hy
    refine ⟨?_, rfl⟩
    simp only [zero_smul, add_zero] at e
    exact (smul_eq_zero.1 e).resolve_right hu
  · exfalso
    apply h (-(y⁻¹ * x))
    have : y • w = -(x • u) := by rw [eq_neg_iff_add_eq_zero, add_comm]; exact e
    rw [neg_smul, mul_smul, ← smul_neg, ← this, smul_smul, inv_mul_cancel₀ hy, one_smul]

/-- La recta `AB` son los puntos `A + k (B − A)`. -/
theorem col_iff {A B X : V} (hAB : A ≠ B) :
    Col (Ent K) A B X ↔ ∃ k : K, X = A + k • (B - A) := by
  constructor
  · rintro (rfl | rfl | ⟨-, t, h0, h1, e⟩ | ⟨-, t, h0, h1, e⟩ | ⟨-, t, h0, h1, e⟩)
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
    · have ht : (1 - t) ≠ 0 := (sub_pos.2 h1).ne'
      refine ⟨-((1 - t)⁻¹ * t), ?_⟩
      have e' : (1 - t) • (X - A) = -(t • (B - A)) := by
        have : X - A = -(t • (B - X)) := by
          have h' : A - X = t • (B - X) := by rw [sub_eq_iff_eq_add']; exact e
          rw [← h']; abel
        rw [sub_smul, one_smul]
        calc X - A - t • (X - A) = -(t • (B - X)) - t • (X - A) := by rw [this]
          _ = -(t • (B - A)) := by simp only [smul_sub]; abel
      rw [neg_smul, mul_smul, ← smul_neg, ← e', smul_smul, inv_mul_cancel₀ ht, one_smul]; abel
    · exact ⟨t, e⟩
    · refine ⟨t⁻¹, ?_⟩
      have : B - A = t • (X - A) := by rw [sub_eq_iff_eq_add']; exact e
      rw [this, smul_smul, inv_mul_cancel₀ h0.ne', one_smul]; abel
  · rintro ⟨k, rfl⟩
    have hv : B - A ≠ 0 := sub_ne_zero.2 hAB.symm
    rcases lt_trichotomy k 0 with hk | hk | hk
    · right; right; left
      have h1 : (0 : K) < 1 - k := by grind
      have h2 : (1 - k)⁻¹ * -k = 1 - (1 - k)⁻¹ := by
        have : -k = (1 - k) - 1 := by abel
        rw [this, mul_sub, inv_mul_cancel₀ h1.ne', mul_one]
      refine ⟨?_, (1 - k)⁻¹ * -k, mul_pos (inv_pos.2 h1) (neg_pos.2 hk), ?_, ?_⟩
      · intro e
        have : (1 - k) • (B - A) = 0 := by
          rw [sub_smul, one_smul]; nth_rw 1 [← e]; abel
        exact hv ((smul_eq_zero.1 this).resolve_left h1.ne')
      · rw [h2]; grind [inv_pos.2 h1]
      · have : B - (A + k • (B - A)) = (1 - k) • (B - A) := by rw [sub_smul, one_smul]; abel
        rw [this, smul_smul, h2, sub_mul, inv_mul_cancel₀ h1.ne', one_mul]
        simp only [sub_smul, one_smul]; abel
    · left; simp [hk]
    · rcases lt_trichotomy k 1 with h1 | h1 | h1
      · right; right; right; left; exact ⟨hAB, k, hk, h1, rfl⟩
      · right; left; simp [h1]
      · right; right; right; right
        refine ⟨?_, k⁻¹, inv_pos.2 hk, inv_lt_one_of_one_lt₀ h1, ?_⟩
        · intro e
          have : k • (B - A) = 0 := by simpa using e
          exact hv ((smul_eq_zero.1 this).resolve_left hk.ne')
        · rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hk.ne', one_smul]; abel

/-- La semirrecta `AB` son los puntos `A + k (B − A)` con `k > 0`. -/
theorem rayo_iff {A B X : V} (hAB : A ≠ B) :
    Rayo (Ent K) A B X ↔ ∃ k : K, 0 < k ∧ X = A + k • (B - A) := by
  have hv : B - A ≠ 0 := sub_ne_zero.2 hAB.symm
  constructor
  · rintro (rfl | ⟨-, t, h0, h1, e⟩ | ⟨-, t, h0, h1, e⟩)
    · exact ⟨1, one_pos, by simp⟩
    · exact ⟨t, h0, e⟩
    · refine ⟨t⁻¹, inv_pos.2 h0, ?_⟩
      have : B - A = t • (X - A) := by rw [sub_eq_iff_eq_add']; exact e
      rw [this, smul_smul, inv_mul_cancel₀ h0.ne', one_smul]; abel
  · rintro ⟨k, hk, rfl⟩
    rcases lt_trichotomy k 1 with h1 | h1 | h1
    · right; left; exact ⟨hAB, k, hk, h1, rfl⟩
    · left; simp [h1]
    · right; right
      refine ⟨?_, k⁻¹, inv_pos.2 hk, inv_lt_one_of_one_lt₀ h1, ?_⟩
      · intro e
        have : k • (B - A) = 0 := by simpa using e
        exact hv ((smul_eq_zero.1 this).resolve_left hk.ne')
      · rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hk.ne', one_smul]; abel

theorem rayo_vec {O u : V} {k : K} (hu : u ≠ 0) (hk : 0 < k) :
    Rayo (Ent K) O (O + u) (O + k • u) :=
  (rayo_iff (by simpa using hu)).2 ⟨k, hk, by simp⟩

theorem rayo_vec' {O u w : V} (hu : u ≠ 0) (h : Rayo (Ent K) O (O + u) (O + w)) :
    ∃ k : K, 0 < k ∧ w = k • u := by
  obtain ⟨k, hk, e⟩ := (rayo_iff (by simpa using hu)).1 h
  exact ⟨k, hk, by simpa using e⟩

theorem nocol_iff {O u w : V} (hu : u ≠ 0) :
    ¬ Col (Ent K) O (O + u) (O + w) ↔ Ind K u w := by
  rw [col_iff (by simpa using hu), ind_iff hu]
  simp

/-- `w` y `z` están del mismo lado de la recta de dirección `u`. -/
def MismoLado (K : Type*) {V : Type*} [DivisionRing K] [LinearOrder K] [AddCommGroup V]
    [Module K V] (u z w : V) : Prop :=
  ∃ k x : K, 0 < k ∧ w = k • z + x • u

theorem lado_iff (h2 : Plano2 K V) {O u z w : V} (hz : Ind K u z) (hw : Ind K u w) :
    Lado (Ent K) O (O + u) (O + z) (O + w) ↔ MismoLado K u z w := by
  have hu := hz.ne_left
  have hOu : O ≠ O + u := by simpa using hu
  obtain ⟨x, k, e⟩ := h2.2 u z hz w
  have hk0 : k ≠ 0 := by
    rintro rfl
    exact hw.no_mult x (by simpa using e)
  constructor
  · intro hl
    refine ⟨k, x, lt_of_le_of_ne (not_lt.1 fun hk => hl ?_) hk0.symm, by rw [e, add_comm]⟩
    have h1 : (0 : K) < 1 - k := by grind
    have hi := inv_pos.2 h1
    refine ⟨O + ((1 - k)⁻¹ * x) • u, (col_iff hOu).2 ⟨(1 - k)⁻¹ * x, by simp⟩, ?_, (1 - k)⁻¹, hi,
      inv_lt_one_of_one_lt₀ (by grind), ?_⟩
    · intro e'
      have e'' : z = w := by simpa using e'
      have := hz.comb (x := 0) (y := 1) (x' := x) (y' := k) (by rw [← e]; simpa using e'')
      grind
    · have hd : O + w - (O + z) = x • u - (1 - k) • z := by
        rw [e, sub_smul, one_smul]; abel
      rw [hd, smul_sub, smul_smul, smul_smul, inv_mul_cancel₀ h1.ne', one_smul]; abel
  · rintro ⟨k', x', hk', e'⟩ ⟨Z, hZ, -, t, t0, t1, eZ⟩
    obtain ⟨m, rfl⟩ := (col_iff hOu).1 hZ
    have e1 : m • u + (0 : K) • z = (t * x') • u + ((1 - t) + t * k') • z := by
      have : m • u = z + t • (w - z) := by
        have : O + m • (O + u - O) = O + (z + t • (w - z)) := by rw [eZ]; simp [add_assoc]
        simpa using this
      rw [zero_smul, add_zero, this, e']
      simp only [smul_sub, smul_add, add_smul, sub_smul, one_smul, smul_smul]; abel
    have := (hz.comb e1).2
    have : 0 < t * k' := mul_pos t0 hk'
    grind

end Congruencia
