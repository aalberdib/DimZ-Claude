import Orden.Separacion

/-!
# (Generalización a un cuerpo ordenado `K` de `Orden/SepVec.lean`.)
# Separación por el signo de la razón doble en coordenadas homogéneas

Puntos de una recta proyectiva dados por un vector de coordenadas `κ X ∈ K²` (definido salvo
escalar). Con `det u v = u₁ v₂ − u₂ v₁`,

`AB // CD  ⇔  det(a,c) det(b,d) · det(a,d) det(b,c) < 0`

(es el signo de la razón doble). `sepVec_sep`: si `κ` distingue puntos (`det = 0 ⇒` mismo punto)
y alcanza toda dirección, esta relación cumple los axiomas de separación de Coxeter.
-/

namespace OrdenFinal.OK

open Orden

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Determinante de dos vectores de `K²`. -/
def det2 (u v : K × K) : K := u.1 * v.2 - u.2 * v.1

/-- Signo de la razón doble: `AB // CD`. -/
def Qsep (a b c d : K × K) : K := det2 a c * det2 b d * (det2 a d * det2 b c)

theorem det2_self (u : K × K) : det2 u u = 0 := by unfold det2; ring

theorem det2_anti (u v : K × K) : det2 v u = - det2 u v := by unfold det2; ring

/-- Relación de Plücker. -/
theorem plucker (a b c d : K × K) :
    det2 a b * det2 c d - det2 a c * det2 b d + det2 a d * det2 b c = 0 := by
  unfold det2; ring

theorem det2_smul_left (t : K) (u v : K × K) : det2 (t • u) v = t * det2 u v := by
  unfold det2; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

theorem det2_smul_right (t : K) (u v : K × K) : det2 u (t • v) = t * det2 u v := by
  unfold det2; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

theorem Qsep_smul (a b c d : K × K) (t : K) : Qsep a b c (t • d) = t ^ 2 * Qsep a b c d := by
  unfold Qsep; rw [det2_smul_right, det2_smul_right]; ring

theorem Qsep_eq1 (a b c d : K × K) :
    Qsep a b c d = (det2 a c * det2 b d) * (det2 a d * det2 b c) := rfl

theorem Qsep_eq2 (a b c d : K × K) :
    Qsep a c b d = -((det2 a b * det2 c d) * (det2 a d * det2 b c)) := by
  unfold Qsep det2; ring

theorem Qsep_eq3 (a b c d : K × K) :
    Qsep a d b c = (det2 a b * det2 c d) * (det2 a c * det2 b d) := by
  unfold Qsep det2; ring

theorem plucker' (a b c d : K × K) :
    det2 a b * det2 c d = det2 a c * det2 b d - det2 a d * det2 b c := by
  have := plucker a b c d; linarith

theorem tri_signo (X Y : K) (hx : X ≠ 0) (hy : Y ≠ 0) (hz : X - Y ≠ 0) :
    X * Y < 0 ∨ -((X - Y) * Y) < 0 ∨ (X - Y) * X < 0 := by
  rcases lt_or_gt_of_ne hx with hx | hx <;> rcases lt_or_gt_of_ne hy with hy | hy <;>
    rcases lt_or_gt_of_ne hz with hz | hz
  · right; left; have := mul_pos_of_neg_of_neg hz hy; linarith
  · right; right; exact mul_neg_of_pos_of_neg hz hx
  · left; exact mul_neg_of_neg_of_pos hx hy
  · left; exact mul_neg_of_neg_of_pos hx hy
  · left; exact mul_neg_of_pos_of_neg hx hy
  · left; exact mul_neg_of_pos_of_neg hx hy
  · right; right; exact mul_neg_of_neg_of_pos hz hx
  · right; left; have := mul_pos hz hy; linarith

/-- Exclusión en coordenadas. -/
theorem Qsep_excl (a b c d : K × K) (h : Qsep a b c d < 0) : ¬ Qsep a c b d < 0 := by
  rw [Qsep_eq1] at h; rw [Qsep_eq2, plucker']
  nlinarith [sq_nonneg (det2 a d * det2 b c)]

/-- Relación de separación inducida por `κ` en `L`. -/
def SepK {P : Type*} (L : Set P) (κ : P → K × K) (a b c d : P) : Prop :=
  a ∈ L ∧ b ∈ L ∧ c ∈ L ∧ d ∈ L ∧ Qsep (κ a) (κ b) (κ c) (κ d) < 0

variable {P : Type*} {L : Set P} {κ : P → K × K}

/-- **Separación por la razón doble**: cumple los axiomas de Coxeter. -/
theorem sepVec_sep (hinj : ∀ X ∈ L, ∀ Y ∈ L, det2 (κ X) (κ Y) = 0 → X = Y)
    (hsurj : ∀ w : K × K, w ≠ 0 → ∃ X ∈ L, ∃ t : K, t ≠ 0 ∧ κ X = t • w) :
    Sep L (SepK L κ) := by
  have hne : ∀ {X Y}, X ∈ L → Y ∈ L → X ≠ Y → det2 (κ X) (κ Y) ≠ 0 :=
    fun hX hY h e => h (hinj _ hX _ hY e)
  refine ⟨fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b c d h
    obtain ⟨-, -, -, -, hq⟩ := h
    unfold Qsep at hq
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rintro rfl
    · nlinarith [sq_nonneg (det2 (κ a) (κ c) * det2 (κ a) (κ d))]
    · rw [det2_self] at hq; simp at hq
    · rw [det2_self] at hq; simp at hq
    · rw [det2_self] at hq; simp at hq
    · rw [det2_self] at hq; simp at hq
    · nlinarith [sq_nonneg (det2 (κ a) (κ c) * det2 (κ b) (κ c))]
  · rintro a b c d ⟨ha, hb, hc, hd, hq⟩
    refine ⟨hb, ha, hc, hd, ?_⟩
    unfold Qsep at *; linarith [hq, show det2 (κ b) (κ c) * det2 (κ a) (κ d) *
      (det2 (κ b) (κ d) * det2 (κ a) (κ c)) = det2 (κ a) (κ c) * det2 (κ b) (κ d) *
      (det2 (κ a) (κ d) * det2 (κ b) (κ c)) by ring]
  · rintro a b c d ⟨ha, hb, hc, hd, hq⟩
    refine ⟨hc, hd, ha, hb, ?_⟩
    have : Qsep (κ c) (κ d) (κ a) (κ b) = Qsep (κ a) (κ b) (κ c) (κ d) := by
      unfold Qsep det2; ring
    rw [this]; exact hq
  · rintro a b c d ⟨-, -, -, -, h1⟩ ⟨-, -, -, -, h2⟩
    exact Qsep_excl _ _ _ _ h1 h2
  · intro a b c d ha hb hc hd hab hac had hbc hbd hcd
    have x0 : det2 (κ a) (κ c) * det2 (κ b) (κ d) ≠ 0 :=
      mul_ne_zero (hne ha hc hac) (hne hb hd hbd)
    have y0 : det2 (κ a) (κ d) * det2 (κ b) (κ c) ≠ 0 :=
      mul_ne_zero (hne ha hd had) (hne hb hc hbc)
    have z0 : det2 (κ a) (κ b) * det2 (κ c) (κ d) ≠ 0 :=
      mul_ne_zero (hne ha hb hab) (hne hc hd hcd)
    rw [plucker'] at z0
    rcases tri_signo _ _ x0 y0 z0 with h | h | h
    · exact Or.inl ⟨ha, hb, hc, hd, by rw [Qsep_eq1]; exact h⟩
    · exact Or.inr (Or.inl ⟨ha, hc, hb, hd, by rw [Qsep_eq2, plucker']; exact h⟩)
    · exact Or.inr (Or.inr ⟨ha, hd, hb, hc, by rw [Qsep_eq3, plucker']; exact h⟩)
  · rintro a b c d e ⟨ha, hb, hc, hd, h1⟩ ⟨-, -, -, he, h2⟩
    refine ⟨ha, hb, hd, he, ?_⟩
    have h3 := Qsep_excl _ _ _ _ h2
    have hbe : b ≠ e := by
      rintro rfl
      unfold Qsep at h2
      nlinarith [sq_nonneg (det2 (κ a) (κ b) * det2 (κ c) (κ b))]
    have hae : a ≠ e := by
      rintro rfl
      unfold Qsep at h2; rw [det2_self] at h2; simp at h2
    have g1 : det2 (κ a) (κ e) * det2 (κ b) (κ e) ≠ 0 :=
      mul_ne_zero (hne ha he hae) (hne hb he hbe)
    -- `G(x) = det(a,x) det(b,x)`
    have e1 : Qsep (κ a) (κ b) (κ c) (κ d) =
        (det2 (κ a) (κ c) * det2 (κ b) (κ c)) * (det2 (κ a) (κ d) * det2 (κ b) (κ d)) := by
      unfold Qsep; ring
    have e2 : Qsep (κ a) (κ b) (κ c) (κ e) =
        (det2 (κ a) (κ c) * det2 (κ b) (κ c)) * (det2 (κ a) (κ e) * det2 (κ b) (κ e)) := by
      unfold Qsep; ring
    have e3 : Qsep (κ a) (κ b) (κ d) (κ e) =
        (det2 (κ a) (κ d) * det2 (κ b) (κ d)) * (det2 (κ a) (κ e) * det2 (κ b) (κ e)) := by
      unfold Qsep; ring
    rw [e1] at h1; rw [e2] at h3; rw [e3]
    push Not at h3
    set Gc := det2 (κ a) (κ c) * det2 (κ b) (κ c)
    set Gd := det2 (κ a) (κ d) * det2 (κ b) (κ d)
    set Ge := det2 (κ a) (κ e) * det2 (κ b) (κ e)
    have hc0 : Gc ≠ 0 := fun h => by rw [h] at h1; simp at h1
    have h4 : 0 < Gc * Ge := lt_of_le_of_ne h3 (Ne.symm (mul_ne_zero hc0 g1))
    have h5 : Gc * Gd * (Gc * Ge) < 0 := mul_neg_of_neg_of_pos h1 h4
    have h6 : 0 < Gc * Gc := mul_self_pos.2 hc0
    by_contra h7
    push Not at h7
    nlinarith [mul_nonneg h6.le h7]
  · intro a b c ha hb hc hab hac hbc
    set u := κ a; set w := κ b
    have hΔ : det2 u w ≠ 0 := hne ha hb hab
    have hG : det2 u (κ c) * det2 w (κ c) ≠ 0 := mul_ne_zero (hne ha hc hac) (hne hb hc hbc)
    obtain ⟨s, hs1, hs⟩ : ∃ s : K, (s = 1 ∨ s = -1) ∧
        0 < s * (det2 u (κ c) * det2 w (κ c)) := by
      rcases lt_or_gt_of_ne hG with h | h
      · exact ⟨-1, Or.inr rfl, by linarith⟩
      · exact ⟨1, Or.inl rfl, by linarith⟩
    have hw0 : u + s • w ≠ 0 := by
      intro h0
      apply hΔ
      have : u = -(s • w) := eq_neg_of_add_eq_zero_left h0
      rw [this]; unfold det2
      simp only [Prod.fst_neg, Prod.snd_neg, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul]; ring
    obtain ⟨X, hX, t, ht, hκ⟩ := hsurj _ hw0
    refine ⟨X, ha, hb, hc, hX, ?_⟩
    rw [hκ, Qsep_smul]
    have e : Qsep u w (κ c) (u + s • w) = -(s * (det2 u (κ c) * det2 w (κ c))) * det2 u w ^ 2 := by
      unfold Qsep det2
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      rcases hs1 with rfl | rfl <;> ring
    rw [e]
    have h1 : 0 < det2 u w ^ 2 := by positivity
    have h2 : 0 < t ^ 2 := by positivity
    have key : t ^ 2 * (-(s * (det2 u (κ c) * det2 w (κ c))) * det2 u w ^ 2) =
        -(t ^ 2 * (s * (det2 u (κ c) * det2 w (κ c))) * det2 u w ^ 2) := by ring
    rw [key]
    exact neg_neg_of_pos (mul_pos (mul_pos h2 hs) h1)

end OrdenFinal.OK
