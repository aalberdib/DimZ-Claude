import Dimz.Seccion2


/-!
# Dimensiones en ℤ: modelos de las Secciones 1 y 2

Dos modelos que muestran que la axiomática de las Secciones 1 y 2 (Definición 1, D0, D1, D2
y Ax1) es **consistente**: existe al menos una Estructura de Conglomerado que cumple Ax1.

1. `ZBool`: el modelo más pequeño que se me ocurre, `𝒞 = ℤ × {0,1}`.
2. `QPos`: el **Ejemplo 1** del texto (l. 357, modelo de Marcos Canedo en `ℚ₊`), con
   `δ(a/b) = Ω(a) - Ω(b)` (número de factores primos con multiplicidad) y
   `a t c ⟺ ∃ p primo, c = p·a`. Aquí se verifica D0, D1, D2 **y además Ax1**,
   lo que el texto no hace.
-/

-- Los linters de estilo de Mathlib (`show`, proyecciones numéricas `.1`/`.2`) se desactivan:
-- solo afectan la presentación, no la validez de las pruebas.
set_option linter.style.show false
set_option linter.style.numericProjections false

namespace Dimz

open Conglomerado EstructuraConglomerado

/-! ## Modelo 1: `ℤ × Bool` -/

/-- Tipo del modelo `ℤ × Bool`. -/
def ZBool := ℤ × Bool

instance : EstructuraConglomerado ZBool where
  δ a := a.1
  no_vacio := ⟨((0 : ℤ), true)⟩
  t a b := b.1 = a.1 + 1 ∧ b.2 = a.2
  D0 _ _ h := h.1
  D1 a := ⟨⟨(a.1 + 1, a.2), rfl, rfl, rfl⟩,
    ⟨(a.1 - 1, a.2), rfl, by show a.1 = a.1 - 1 + 1; ring, rfl⟩⟩
  D2 a := ⟨⟨(a.1 + 1, !a.2), rfl, fun h => by cases h' : a.2 <;> simp_all⟩,
           ⟨(a.1 - 1, !a.2), rfl, fun h => by cases h' : a.2 <;> simp_all⟩⟩

instance : Ax1 ZBool where
  ax1 A B C hAB hC hBC hsc := by
    -- `D = (δA - 1, A.2)` está debajo de `A`, así que también de `B`: luego `B.2 = A.2`.
    have h := hsc.2 (A.1 - 1, A.2) rfl ⟨by show A.1 = A.1 - 1 + 1; ring, rfl⟩
    obtain ⟨h₁, h₂⟩ := hBC
    obtain ⟨-, h₃⟩ := h
    exact ⟨hC, by rw [h₂]; exact h₃⟩

/-! ## Modelo 2: el Ejemplo 1 del texto, en `ℚ₊` -/

open ArithmeticFunction ArithmeticFunction.Omega

/-- `δ(q) = Ω(|num q|) - Ω(den q)`, definida en todo `ℚ`. -/
def deltaQ (q : ℚ) : ℤ := (Ω q.num.natAbs : ℤ) - (Ω q.den : ℤ)

/-- `δ` es aditiva: `δ(q·r) = δ(q) + δ(r)` si `q, r ≠ 0`. Esto resuelve que `δ` esté **bien
definida** en el texto: no depende de la fracción `p/q` que se escoja para representar `A`. -/
theorem deltaQ_mul {q r : ℚ} (hq : q ≠ 0) (hr : r ≠ 0) :
    deltaQ (q * r) = deltaQ q + deltaQ r := by
  have hqr : q * r ≠ 0 := mul_ne_zero hq hr
  have e := congrArg Int.natAbs (Rat.mul_num_den' q r)
  simp only [Int.natAbs_mul, Int.natAbs_natCast] at e
  have nq : q.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hq)
  have nr : r.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hr)
  have nqr : (q * r).num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hqr)
  have e2 := congrArg (fun n => Ω n) e
  rw [cardFactors_mul (mul_ne_zero nqr q.den_nz) r.den_nz, cardFactors_mul nqr q.den_nz,
    cardFactors_mul (mul_ne_zero nq nr) (q * r).den_nz, cardFactors_mul nq nr] at e2
  unfold deltaQ
  omega

theorem deltaQ_prime {p : ℕ} (hp : p.Prime) : deltaQ (p : ℚ) = 1 := by
  simp [deltaQ, Rat.num_natCast, Rat.den_natCast, cardFactors_apply_prime hp]

theorem deltaQ_one : deltaQ (1 : ℚ) = 0 := by simp [deltaQ]

theorem deltaQ_inv {q : ℚ} (hq : q ≠ 0) : deltaQ q⁻¹ = - deltaQ q := by
  have := deltaQ_mul hq (inv_ne_zero hq)
  rw [mul_inv_cancel₀ hq, deltaQ_one] at this
  omega

/-- Tipo de los racionales positivos `ℚ₊`. -/
def QPos := {q : ℚ // 0 < q}

/-- La relación `t` del Ejemplo 1: `a t c ⟺ ∃ p ∈ ℙ, c = p·a`. -/
def tQ (a c : QPos) : Prop := ∃ p : ℕ, p.Prime ∧ c.1 = p * a.1

/-- Lema: si `c = p·a`, `c = p'·b` con `a ≠ 0`... aquí basta: ningún primo `p` cumple
`5·p = 6`. -/
theorem no_primo_seis_quintos (p : ℕ) (h : (p : ℚ) * 5 = 6) : False := by
  have : p * 5 = 6 := by exact_mod_cast h
  omega

instance : EstructuraConglomerado QPos where
  δ a := deltaQ a.1
  no_vacio := ⟨⟨1, one_pos⟩⟩
  t := tQ
  D0 a c := by
    rintro ⟨p, hp, hc⟩
    show deltaQ c.1 = deltaQ a.1 + 1
    rw [hc, deltaQ_mul (by exact_mod_cast hp.ne_zero) a.2.ne', deltaQ_prime hp]; ring
  D1 a := by
    have ha : a.1 ≠ 0 := a.2.ne'
    refine ⟨⟨⟨2 * a.1, by have := a.2; positivity⟩, ?_, 2, Nat.prime_two, by simp⟩,
            ⟨⟨2⁻¹ * a.1, by have := a.2; positivity⟩, ?_, 2, Nat.prime_two, ?_⟩⟩
    · show deltaQ (2 * a.1) = deltaQ a.1 + 1
      rw [deltaQ_mul two_ne_zero ha]
      have := deltaQ_prime Nat.prime_two; push_cast at this; rw [this]; ring
    · show deltaQ (2⁻¹ * a.1) = deltaQ a.1 - 1
      rw [deltaQ_mul (inv_ne_zero two_ne_zero) ha, deltaQ_inv two_ne_zero]
      have := deltaQ_prime Nat.prime_two; push_cast at this; rw [this]; ring
    · show a.1 = (2 : ℕ) * (2⁻¹ * a.1); push_cast; field_simp
  D2 a := by
    have ha : a.1 ≠ 0 := a.2.ne'
    have h2 := deltaQ_prime Nat.prime_two
    have h3 := deltaQ_prime Nat.prime_three
    have h5 := deltaQ_prime (show Nat.Prime 5 by norm_num)
    push_cast at h2 h3 h5
    refine ⟨⟨⟨2 * 3 * 5⁻¹ * a.1, by have := a.2; positivity⟩, ?_, ?_⟩,
            ⟨⟨5 * (2 * 3)⁻¹ * a.1, by have := a.2; positivity⟩, ?_, ?_⟩⟩
    · show deltaQ (2 * 3 * 5⁻¹ * a.1) = deltaQ a.1 + 1
      rw [deltaQ_mul (by norm_num) ha, deltaQ_mul (by norm_num) (by norm_num),
        deltaQ_mul (by norm_num) (by norm_num), deltaQ_inv (by norm_num), h2, h3, h5]; ring
    · rintro ⟨p, hp, hc⟩
      apply no_primo_seis_quintos p
      have : (2 * 3 * 5⁻¹ : ℚ) * a.1 = p * a.1 := hc
      have := mul_right_cancel₀ ha this
      linarith [show (2 * 3 * 5⁻¹ : ℚ) * 5 = 6 by norm_num, congrArg (· * (5 : ℚ)) this]
    · show deltaQ (5 * (2 * 3)⁻¹ * a.1) = deltaQ a.1 - 1
      rw [deltaQ_mul (by norm_num) ha, deltaQ_mul (by norm_num) (by norm_num),
        deltaQ_inv (by norm_num), deltaQ_mul (by norm_num) (by norm_num), h2, h3, h5]; ring
    · rintro ⟨p, hp, hc⟩
      apply no_primo_seis_quintos p
      have hc' : a.1 = p * (5 * (2 * 3)⁻¹ * a.1) := hc
      have : (1 : ℚ) * a.1 = (p * 5 * (2 * 3)⁻¹) * a.1 := by
        calc (1 : ℚ) * a.1 = a.1 := one_mul _
          _ = p * (5 * (2 * 3)⁻¹ * a.1) := hc'
          _ = _ := by ring
      have := mul_right_cancel₀ ha this
      field_simp at this
      linarith

/-- En `ℚ₊`, `A ≺ B` implica `A = B`: con `D = A/2` y `D' = A/3` (ambos `t`-debajo de `A`)
se obtiene `B = q·A/2 = q'·A/3` con `q, q'` primos, luego `3q = 2q'`, de donde `q = 2`. -/
theorem QPos_semicong_eq {A B : QPos} (h : A ≺ₜ B) : A.1 = B.1 := by
  rw [semicong_iff_sin_nivel] at h
  have hA : A.1 ≠ 0 := A.2.ne'
  obtain ⟨q, hq, hBq⟩ := h.2 ⟨2⁻¹ * A.1, by have := A.2; positivity⟩
    ⟨2, Nat.prime_two, by show A.1 = (2 : ℕ) * (2⁻¹ * A.1); push_cast; field_simp⟩
  obtain ⟨q', hq', hBq'⟩ := h.2 ⟨3⁻¹ * A.1, by have := A.2; positivity⟩
    ⟨3, Nat.prime_three, by show A.1 = (3 : ℕ) * (3⁻¹ * A.1); push_cast; field_simp⟩
  have e : ((q : ℚ) * 3) * A.1 = ((q' : ℚ) * 2) * A.1 := by
    have h1 : B.1 = q * (2⁻¹ * A.1) := hBq
    have h2 : B.1 = q' * (3⁻¹ * A.1) := hBq'
    have : (q : ℚ) * (2⁻¹ * A.1) = q' * (3⁻¹ * A.1) := h1.symm.trans h2
    linear_combination 6 * this
  have e' : q * 3 = q' * 2 := by exact_mod_cast mul_right_cancel₀ hA e
  have hdvd : 2 ∣ q := by
    have : 2 ∣ q * 3 := ⟨q', by rw [e']; ring⟩
    exact (Nat.Coprime.dvd_mul_right (by norm_num)).1 this
  have hq2 : q = 2 := ((hq.eq_one_or_self_of_dvd 2 hdvd).resolve_left (by norm_num)).symm
  have h1 : B.1 = q * (2⁻¹ * A.1) := hBq
  rw [h1, hq2]; push_cast; field_simp

instance : Ax1 QPos where
  ax1 A B C _ _ hBC hsc := by
    have := QPos_semicong_eq hsc
    obtain ⟨p, hp, hc⟩ := hBC
    exact ⟨p, hp, by rw [hc, ← this]⟩

end Dimz
