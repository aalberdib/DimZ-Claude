import Orden.Niveles
import OrdenII.Pivotal

/-! # Anexo 3: la técnica falla con puntos alabeados, en todo nivel

En `ℤ³` (exponentes de `2, 3, 5` en `ℚ₊`), trasladado al nivel `k`: `P = 2^k`, `B = 2^(k+1)`,
`R = 2^(k+2)`, `Q = 2^(k+2)/15`. `P` y `Q` están en `[k]`, `Q` está bajo `R` y no bajo `B`, y
son alabeados (`δ(P ↓ Q) = k − 2`); `P ↑ Q = R`. Además entre `P` y `R` no hay otro objeto de
nivel `k+1` que `B`: el enunciado mismo falla. -/

namespace OrdenII

open Orden Resto Resto.Valuado

theorem tecnica_falla (k : ℤ) :
    let P := tr k (0, 0, 0); let B := tr k (1, 0, 0); let R := tr k (2, 0, 0)
    let Q := tr k (2, -1, -1)
    v P = k ∧ v B = k + 1 ∧ v R = k + 2 ∧ v Q = k ∧ P ≤ B ∧ B ≤ R ∧ Q ≤ R ∧ ¬ Q ≤ B ∧
      v (P ⊓ Q) = k - 2 ∧ P ⊔ Q = R ∧ ∀ C : Z3, P ≤ C → C ≤ R → v C = k + 1 → C = B := by
  intro P B R Q
  have e1 : ((0, 0, 0) : Z3) ⊓ (2, -1, -1) = (0, -1, -1) := by decide
  have e2 : ((0, 0, 0) : Z3) ⊔ (2, -1, -1) = (2, 0, 0) := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [P, v_tr, v_Z3]; ring
  · simp only [B, v_tr, v_Z3]; ring
  · simp only [R, v_tr, v_Z3]; ring
  · simp only [Q, v_tr, v_Z3]; ring
  · simp only [P, B, tr_le_iff, le_Z3]; omega
  · simp only [B, R, tr_le_iff, le_Z3]; omega
  · simp only [Q, R, tr_le_iff, le_Z3]; omega
  · simp only [Q, B, tr_le_iff, le_Z3]; omega
  · simp only [P, Q, ← tr_inf, e1, v_tr, v_Z3]; ring
  · simp only [P, Q, R, ← tr_sup, e2]
  · rintro ⟨a, b, c⟩ h1 h2 h3
    simp only [P, R, B, tr, le_Z3, v_Z3, Prod.mk.injEq] at h1 h2 h3 ⊢
    omega

end OrdenII
