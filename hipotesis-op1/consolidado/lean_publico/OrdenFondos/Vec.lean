import Mathlib

/-!
# Vectores de `ℚ³`: producto cruz, determinante y las reglas que usa la construcción

Un punto `u` visto desde otro punto `x` será un vector no nulo de `V = ℚ × ℚ × ℚ`, salvo escala.
-/

namespace OrdenFondos.SinCoh

/-- `ℚ³`. -/
abbrev V := ℚ × ℚ × ℚ

/-- Producto cruz. -/
def cr (a b : V) : V :=
  (a.2.1 * b.2.2 - a.2.2 * b.2.1, a.2.2 * b.1 - a.1 * b.2.2, a.1 * b.2.1 - a.2.1 * b.1)

/-- Determinante. -/
def dt (a b c : V) : ℚ :=
  a.1 * (b.2.1 * c.2.2 - b.2.2 * c.2.1) + a.2.1 * (b.2.2 * c.1 - b.1 * c.2.2) +
    a.2.2 * (b.1 * c.2.1 - b.2.1 * c.1)

theorem vext {a b : V} (h1 : a.1 = b.1) (h2 : a.2.1 = b.2.1) (h3 : a.2.2 = b.2.2) : a = b :=
  Prod.ext h1 (Prod.ext h2 h3)

theorem v0 {a : V} : a = 0 ↔ a.1 = 0 ∧ a.2.1 = 0 ∧ a.2.2 = 0 :=
  ⟨fun h => by subst h; exact ⟨rfl, rfl, rfl⟩, fun h => vext h.1 h.2.1 h.2.2⟩

theorem cr_ne_comm {a b : V} (h : cr a b ≠ 0) : cr b a ≠ 0 := by
  intro e; apply h
  rw [v0] at e ⊢; simp only [cr] at e ⊢
  exact ⟨by linarith [e.1], by linarith [e.2.1], by linarith [e.2.2]⟩

theorem ne_zero_left {a b : V} (h : cr a b ≠ 0) : a ≠ 0 := by
  rintro rfl; exact h (by simp [cr])

theorem ne_zero_right {a b : V} (h : cr a b ≠ 0) : b ≠ 0 := ne_zero_left (cr_ne_comm h)

theorem dt_rot (a b c : V) : dt a b c = dt b c a := by simp only [dt]; ring
theorem dt_sw (a b c : V) : dt a b c = - dt a c b := by simp only [dt]; ring
theorem dt_sw' (a b c : V) : dt a b c = - dt b a c := by simp only [dt]; ring

theorem dt0_sw {a b c : V} (h : dt a b c = 0) : dt a c b = 0 := by rw [dt_sw, h, neg_zero]
theorem dt0_sw' {a b c : V} (h : dt a b c = 0) : dt b a c = 0 := by rw [dt_sw', h, neg_zero]
theorem dt0_rot {a b c : V} (h : dt a b c = 0) : dt b c a = 0 := by rw [← dt_rot, h]

theorem dt_aab (a b : V) : dt a a b = 0 := by simp only [dt]; ring
theorem dt_aba (a b : V) : dt a b a = 0 := by simp only [dt]; ring
theorem dt_baa (a b : V) : dt b a a = 0 := by simp only [dt]; ring

theorem cociente {d s t a b c : ℚ} (hd : d ≠ 0) (h : d * c = s * a + t * b) :
    c = s / d * a + t / d * b := by
  field_simp; linarith

/-- En el plano de dos vectores independientes. -/
theorem comb2 {a b c : V} (h : cr a b ≠ 0) (hd : dt a b c = 0) : ∃ s t : ℚ, c = s • a + t • b := by
  simp only [dt] at hd
  by_cases h1 : a.2.1 * b.2.2 - a.2.2 * b.2.1 = 0
  · by_cases h2 : a.2.2 * b.1 - a.1 * b.2.2 = 0
    · by_cases h3 : a.1 * b.2.1 - a.2.1 * b.1 = 0
      · exact absurd (v0.2 ⟨h1, h2, h3⟩) h
      · refine ⟨(c.1 * b.2.1 - c.2.1 * b.1) / _, (a.1 * c.2.1 - a.2.1 * c.1) / _,
          vext (cociente h3 ?_) (cociente h3 ?_) (cociente h3 ?_)⟩
        · ring
        · ring
        · linear_combination hd
    · refine ⟨(c.2.2 * b.1 - c.1 * b.2.2) / _, (a.2.2 * c.1 - a.1 * c.2.2) / _,
          vext (cociente h2 ?_) (cociente h2 ?_) (cociente h2 ?_)⟩
      · ring
      · linear_combination hd
      · ring
  · refine ⟨(c.2.1 * b.2.2 - c.2.2 * b.2.1) / _, (a.2.1 * c.2.2 - a.2.2 * c.2.1) / _,
          vext (cociente h1 ?_) (cociente h1 ?_) (cociente h1 ?_)⟩
    · linear_combination hd
    · ring
    · ring

theorem dt_comb' (a b : V) (t : ℚ) : dt a b (a + t • b) = 0 := by
  simp only [dt, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

theorem dt_comb (a b : V) (s t : ℚ) : dt a b (s • a + t • b) = 0 := by
  simp only [dt, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

/-- Tres vectores independientes generan todo. -/
theorem comb3 {a b c : V} (h : dt a b c ≠ 0) (w : V) :
    ∃ r s t : ℚ, w = r • a + s • b + t • c := by
  refine ⟨dt w b c / dt a b c, dt a w c / dt a b c, dt a b w / dt a b c, vext ?_ ?_ ?_⟩ <;>
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
    field_simp <;> simp only [dt] <;> ring

theorem cr_ne_of_dt {a b c : V} (h : dt a b c ≠ 0) : cr a b ≠ 0 := by
  intro e; apply h; rw [v0] at e; simp only [cr] at e
  simp only [dt]; linear_combination c.1 * e.1 + c.2.1 * e.2.1 + c.2.2 * e.2.2

theorem smul_of_cr {a b : V} (ha : a ≠ 0) (h : cr a b = 0) : ∃ t : ℚ, b = t • a := by
  rw [v0] at h; simp only [cr] at h
  obtain ⟨h1, h2, h3⟩ := h
  by_cases a1 : a.1 = 0
  · by_cases a2 : a.2.1 = 0
    · by_cases a3 : a.2.2 = 0
      · exact absurd (v0.2 ⟨a1, a2, a3⟩) ha
      · refine ⟨b.2.2 / a.2.2, vext ?_ ?_ ?_⟩ <;>
          simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> field_simp <;> linarith
    · refine ⟨b.2.1 / a.2.1, vext ?_ ?_ ?_⟩ <;>
          simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> field_simp <;> linarith
  · refine ⟨b.1 / a.1, vext ?_ ?_ ?_⟩ <;>
          simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> field_simp <;> linarith

theorem cr_smul_right (a b : V) (t : ℚ) : cr a (t • b) = t • cr a b := by
  apply vext <;> simp only [cr, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring

theorem cr_self (a : V) : cr a a = 0 := by rw [v0]; simp only [cr]; exact ⟨by ring, by ring, by ring⟩

theorem dt_add_right (a b c d : V) (t : ℚ) : dt a b (c + t • d) = dt a b c + t * dt a b d := by
  simp only [dt, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

theorem dt_smul_right (a b c : V) (t : ℚ) : dt a b (t • c) = t * dt a b c := by
  simp only [dt, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

/-- Tres vectores del plano de `a, b` son dependientes. -/
theorem dt_plano {a b u v w : V} (h : cr a b ≠ 0) (hu : dt a b u = 0) (hv : dt a b v = 0)
    (hw : dt a b w = 0) : dt u v w = 0 := by
  obtain ⟨s, t, rfl⟩ := comb2 h hu
  obtain ⟨s', t', rfl⟩ := comb2 h hv
  obtain ⟨s'', t'', rfl⟩ := comb2 h hw
  simp only [dt, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

end OrdenFondos.SinCoh
