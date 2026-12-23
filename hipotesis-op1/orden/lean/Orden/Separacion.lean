import Mathlib

/-!
# Separación en una recta (axiomas de Coxeter) y orden de Hilbert en una carta

En la opción 1, dentro de un fondo dos rectas coplanarias siempre se cortan: la geometría sobre un
fondo es **proyectiva** (`Hilbert/Ventana.lean`, `rectas_coplanarias_se_cortan`). En una recta
proyectiva el orden natural no es «entre» (ternario) sino la **separación** `AB // CD` (cuaternaria):
«`C` y `D` separan a `A` y `B`». Este archivo fija los axiomas de separación sobre un conjunto `L`
(los puntos de una recta) y deduce, quitando un punto `X` (el punto impropio de la carta):

* `entre_simetrico` (II.1), `existe_mas_alla` (II.2), `exactamente_uno` (II.3) y
  `existe_entre` (densidad) para `EntreX X A B C := AC // BX`;
* `sep_parte`: si `F, X` separan a `P, R`, todo `Q` queda separado de `P` o de `R`. Es el paso
  unidimensional de Pasch.
* `sepQ`: modelo en `ℚ`, `AB // CD ⇔ (C−A)(C−B)(D−A)(D−B) < 0` (signo de la razón doble).
-/

namespace Orden

variable {P : Type*}

/-- **Axiomas de separación** (Coxeter, *The Real Projective Plane*, 3.11–3.16) sobre el conjunto
`L` de puntos de una recta. -/
structure Sep (L : Set P) (S : P → P → P → P → Prop) : Prop where
  mem : ∀ {a b c d}, S a b c d → a ∈ L ∧ b ∈ L ∧ c ∈ L ∧ d ∈ L
  dist : ∀ {a b c d}, S a b c d → a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d
  simA : ∀ {a b c d}, S a b c d → S b a c d
  simC : ∀ {a b c d}, S a b c d → S c d a b
  excl : ∀ {a b c d}, S a b c d → ¬ S a c b d
  tot : ∀ {a b c d}, a ∈ L → b ∈ L → c ∈ L → d ∈ L →
    a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d → S a b c d ∨ S a c b d ∨ S a d b c
  trans : ∀ {a b c d e}, S a b c d → S a c b e → S a b d e
  ext : ∀ {a b c}, a ∈ L → b ∈ L → c ∈ L → a ≠ b → a ≠ c → b ≠ c → ∃ d, S a b c d

namespace Sep

variable {L : Set P} {S : P → P → P → P → Prop} (h : Sep L S)
include h

theorem simD {a b c d : P} (hs : S a b c d) : S a b d c :=
  h.simC (h.simA (h.simC hs))

/-- Las 8 simetrías: `AB // CD` depende solo de los pares `{A,B}` y `{C,D}`, y del orden de los
pares. -/
theorem simB {a b c d : P} (hs : S a b c d) : S b a d c := h.simA (h.simD hs)

/-- **Paso unidimensional de Pasch**: si `F, X` separan a `P, R` y `Q` es otro punto, entonces
`F, X` separan a `P, Q` o a `Q, R`. -/
theorem sep_parte {f x p r q : P} (hs : S f x p r) (hq : q ∈ L) (hqf : q ≠ f) (hqx : q ≠ x)
    (hqp : q ≠ p) : S f x p q ∨ S f x q r := by
  obtain ⟨hf, hx, hp, -⟩ := h.mem hs
  obtain ⟨h1, h2, -, h4, -, -⟩ := h.dist hs
  by_cases hpq : S f x p q
  · exact Or.inl hpq
  · right
    rcases h.tot hf hx hp hq h1 h2 (Ne.symm hqf) h4 (Ne.symm hqx) (Ne.symm hqp) with
      h' | h' | h'
    · exact absurd h' hpq
    · -- `FP // XQ`
      exact h.simD (h.trans hs h')
    · -- `FQ // XP`
      have h3 : S x p f q := h.simC h'
      have h5 : S x f p r := h.simA hs
      have := h.trans h5 h3
      exact h.simD (h.simA this)

/-! ## Orden de Hilbert en la carta que quita el punto `X` -/

/-- `B` está entre `A` y `C` (respecto del punto impropio `X`): `AC // BX`. -/
def EntreX (S : P → P → P → P → Prop) (x a b c : P) : Prop := S a c b x

omit h in
theorem entreX_def (x a b c : P) : EntreX S x a b c ↔ S a c b x := Iff.rfl

/-- **II.1**: si `B` está entre `A` y `C`, los tres son distintos (y distintos de `X`) y `B` está
entre `C` y `A`. -/
theorem entre_simetrico {x a b c : P} (he : EntreX S x a b c) :
    a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ a ≠ x ∧ b ≠ x ∧ c ≠ x ∧ EntreX S x c b a := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h.dist he
  exact ⟨h2, h1, h4.symm, h3, h6, h5, h.simA he⟩

/-- **II.2**: dados `A ≠ C` (distintos de `X`) hay `B` con `C` entre `A` y `B`. -/
theorem existe_mas_alla {x a c : P} (ha : a ∈ L) (hc : c ∈ L) (hx : x ∈ L) (hac : a ≠ c)
    (hax : a ≠ x) (hcx : c ≠ x) : ∃ b, b ∈ L ∧ b ≠ x ∧ EntreX S x a c b := by
  obtain ⟨d, hd⟩ := h.ext hc hx ha hcx (Ne.symm hac) (Ne.symm hax)
  have hs : S a d c x := h.simC hd
  exact ⟨d, (h.mem hs).2.1, (h.dist hs).2.2.2.2.1, hs⟩

/-- **Densidad**: entre dos puntos distintos de la carta hay otro. -/
theorem existe_entre {x a c : P} (ha : a ∈ L) (hc : c ∈ L) (hx : x ∈ L) (hac : a ≠ c)
    (hax : a ≠ x) (hcx : c ≠ x) : ∃ b, b ∈ L ∧ b ≠ x ∧ EntreX S x a b c := by
  obtain ⟨d, hd⟩ := h.ext ha hc hx hac hax hcx
  have hs : S a c d x := h.simD hd
  exact ⟨d, (h.mem hs).2.2.1, (h.dist hs).2.2.2.2.2, hs⟩

/-- `AB // CD` excluye `AD // BC`. -/
theorem excl' {a b c d : P} (hs : S a b c d) : ¬ S a d b c := by
  intro h'
  exact h.excl (h.simD hs) h'

/-- **II.3**: de tres puntos distintos de la carta, **exactamente uno** está entre los otros dos. -/
theorem exactamente_uno {x a b c : P} (ha : a ∈ L) (hb : b ∈ L) (hc : c ∈ L) (hx : x ∈ L)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hax : a ≠ x) (hbx : b ≠ x) (hcx : c ≠ x) :
    (EntreX S x a b c ∨ EntreX S x b a c ∨ EntreX S x a c b) ∧
      ¬ (EntreX S x a b c ∧ EntreX S x b a c) ∧ ¬ (EntreX S x a b c ∧ EntreX S x a c b) ∧
      ¬ (EntreX S x b a c ∧ EntreX S x a c b) := by
  simp only [EntreX]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases h.tot hx ha hb hc (Ne.symm hax) (Ne.symm hbx) (Ne.symm hcx) hab hac hbc with
      h' | h' | h'
    · -- `XA // BC` ⇒ `BC // AX`: `A` entre `B` y `C`
      exact Or.inr (Or.inl (h.simD (h.simC h')))
    · -- `XB // AC` ⇒ `AC // BX`
      exact Or.inl (h.simD (h.simC h'))
    · -- `XC // AB` ⇒ `AB // CX`
      exact Or.inr (Or.inr (h.simD (h.simC h')))
  · rintro ⟨h1, h2⟩
    -- `AC // BX` y `BC // AX`
    exact h.excl (h.simA h1) (h.simA h2)
  · rintro ⟨h1, h2⟩
    -- `AC // BX` y `AB // CX`
    exact h.excl h2 h1
  · rintro ⟨h1, h2⟩
    -- `BC // AX` y `AB // CX`
    exact h.excl (h.simA h2) h1

end Sep

/-! ## Modelo en `ℚ`: la separación por el signo de la razón doble -/

/-- `AB // CD` en `ℚ`: `(C−A)(C−B)(D−A)(D−B) < 0`, es decir, exactamente uno de `C, D` está en el
intervalo abierto de extremos `A, B`. -/
def sepQ (a b c d : ℚ) : Prop := (c - a) * (c - b) * ((d - a) * (d - b)) < 0

theorem sepQ_sep : Sep (Set.univ : Set ℚ) sepQ := by
  refine ⟨fun _ => ⟨trivial, trivial, trivial, trivial⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b c d hs
    unfold sepQ at hs
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro e <;> subst e
    · nlinarith [sq_nonneg ((c - a) * (d - a))]
    · simp at hs
    · simp at hs
    · simp at hs
    · simp at hs
    · nlinarith [sq_nonneg ((c - a) * (c - b))]
  · intro a b c d hs; unfold sepQ at *; nlinarith
  · intro a b c d hs; unfold sepQ at *; nlinarith
  · intro a b c d hs h2
    unfold sepQ at *
    -- `u = (c−a)(d−b)`, `w = (c−b)(d−a)`, `z = u − w = (b−a)(d−c)`
    have e1 : (c - a) * (c - b) * ((d - a) * (d - b)) = ((c - a) * (d - b)) * ((c - b) * (d - a)) :=
      by ring
    have e2 : (b - a) * (b - c) * ((d - a) * (d - c)) =
        -(((c - a) * (d - b) - (c - b) * (d - a)) * ((c - b) * (d - a))) := by ring
    rw [e1] at hs; rw [e2] at h2
    nlinarith [sq_nonneg ((c - b) * (d - a))]
  · intro a b c d _ _ _ _ hab hac had hbc hbd hcd
    unfold sepQ
    set u := (c - a) * (d - b) with hu
    set w := (c - b) * (d - a) with hw
    have e1 : (c - a) * (c - b) * ((d - a) * (d - b)) = u * w := by rw [hu, hw]; ring
    have e2 : (b - a) * (b - c) * ((d - a) * (d - c)) = -((u - w) * w) := by rw [hu, hw]; ring
    have e3 : (b - a) * (b - d) * ((c - a) * (c - d)) = (u - w) * u := by rw [hu, hw]; ring
    rw [e1, e2, e3]
    have hu0 : u ≠ 0 := mul_ne_zero (sub_ne_zero.2 hac.symm) (sub_ne_zero.2 hbd.symm)
    have hw0 : w ≠ 0 := mul_ne_zero (sub_ne_zero.2 hbc.symm) (sub_ne_zero.2 had.symm)
    have hz0 : u - w ≠ 0 := by
      have : u - w = (b - a) * (d - c) := by rw [hu, hw]; ring
      rw [this]; exact mul_ne_zero (sub_ne_zero.2 hab.symm) (sub_ne_zero.2 hcd.symm)
    rcases lt_or_gt_of_ne hu0 with hu1 | hu1 <;> rcases lt_or_gt_of_ne hw0 with hw1 | hw1 <;>
      rcases lt_or_gt_of_ne hz0 with hz1 | hz1
    all_goals first
      | exact Or.inl (by nlinarith)
      | exact Or.inr (Or.inl (by nlinarith))
      | exact Or.inr (Or.inr (by nlinarith))
  · intro a b c d e h1 h2
    unfold sepQ at *
    -- de `AC // BE` sale `¬ AB // CE`, luego `g(c) g(e) > 0` con `g(x) = (x−a)(x−b)`
    have hce : 0 ≤ (c - a) * (c - b) * ((e - a) * (e - b)) := by
      by_contra hneg
      push Not at hneg
      have e1 : (c - a) * (c - b) * ((e - a) * (e - b)) =
          ((c - a) * (e - b)) * ((c - b) * (e - a)) := by ring
      have e2 : (b - a) * (b - c) * ((e - a) * (e - c)) =
          -(((c - a) * (e - b) - (c - b) * (e - a)) * ((c - b) * (e - a))) := by ring
      rw [e1] at hneg; rw [e2] at h2
      nlinarith [sq_nonneg ((c - b) * (e - a))]
    have hc0 : (c - a) * (c - b) ≠ 0 := by
      intro h0; rw [h0] at h1; simp at h1
    rcases lt_or_gt_of_ne hc0 with hc | hc
    · have hd : 0 < (d - a) * (d - b) := by nlinarith
      have he : (e - a) * (e - b) ≤ 0 := by nlinarith
      have he' : (e - a) * (e - b) ≠ 0 := by
        intro h0
        have e2 : (b - a) * (b - c) * ((e - a) * (e - c)) =
          -(((c - a) * (e - b) - (c - b) * (e - a)) * ((c - b) * (e - a))) := by ring
        rcases mul_eq_zero.1 h0 with h0 | h0 <;>
          · rw [sub_eq_zero.1 h0] at h2; nlinarith [sq_nonneg ((b - a) * (b - c))]
      have : (e - a) * (e - b) < 0 := lt_of_le_of_ne he he'
      nlinarith
    · have hd : (d - a) * (d - b) < 0 := by nlinarith
      have he : 0 ≤ (e - a) * (e - b) := by nlinarith
      have he' : (e - a) * (e - b) ≠ 0 := by
        intro h0
        rcases mul_eq_zero.1 h0 with h0 | h0 <;>
          · rw [sub_eq_zero.1 h0] at h2; nlinarith [sq_nonneg ((b - a) * (b - c))]
      have : 0 < (e - a) * (e - b) := lt_of_le_of_ne he (Ne.symm he')
      nlinarith
  · intro a b c _ _ _ hab hac hbc
    have hg : (c - a) * (c - b) ≠ 0 :=
      mul_ne_zero (sub_ne_zero.2 hac.symm) (sub_ne_zero.2 hbc.symm)
    rcases lt_or_gt_of_ne hg with hg | hg
    · refine ⟨max a b + 1, ?_⟩
      unfold sepQ
      have h1 : 0 < max a b + 1 - a := by have := le_max_left a b; linarith
      have h2 : 0 < max a b + 1 - b := by have := le_max_right a b; linarith
      nlinarith [mul_pos h1 h2]
    · refine ⟨(a + b) / 2, ?_⟩
      unfold sepQ
      have : ((a + b) / 2 - a) * ((a + b) / 2 - b) = -((a - b) / 2) ^ 2 := by ring
      rw [this]
      have : 0 < ((a - b) / 2) ^ 2 := by
        have : a - b ≠ 0 := sub_ne_zero.2 hab
        positivity
      nlinarith

end Orden
