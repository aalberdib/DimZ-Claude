import OrdenFondos.Etapas

/-!
# La configuración inicial de 13 puntos

Puntos: `x = 0`, `y = 1`, `z = 2`, `q = 3`, `pᵢ = 4 + i`, `sᵢ = 7 + i`, `tᵢ = 10 + i`. Planos de más de
tres puntos: `{x, q, p₀, p₁, p₂}`, `{y, q, s₀, s₁, s₂}`, `{z, q, t₀, t₁, t₂}`, `{x, y, pᵢ, sᵢ}`,
`{y, z, sᵢ, tᵢ}` y `{z, x, tᵢ, p_{i+1}}` (índices módulo 3). La fila `a` de `tabla` da la posición de
cada punto visto desde `a`, en coordenadas enteras. La vuelta por los planos `xy`, `yz`, `zx` lleva
`pᵢ` a `p_{i+1}`: es un ciclo de tres.
-/

namespace OrdenFondos.SinCoh

/-- Posiciones enteras: fila `a`, columna `b` = punto `b` visto desde `a`. -/
def tabla : List (List (ℤ × ℤ × ℤ)) := [
  [(0, 0, 0), (2, 2, 0), (2, -2, 1), (-2, -1, -2), (0, -1, -2), (1, 1, 2), (-4, -1, -2), (1, 2, 2), (3, 3, 2), (-6, -3, -2), (5, -3, 4), (6, -1, 3), (4, -5, 0)],
  [(2, -2, 1), (0, 0, 0), (2, 2, 0), (-2, -1, -2), (4, -5, 0), (5, -3, 4), (6, -1, 3), (0, -1, -2), (1, 1, 2), (-4, -1, -2), (1, 2, 2), (3, 3, 2), (-6, -3, -2)],
  [(2, 2, 0), (2, -2, 1), (0, 0, 0), (-2, -1, -2), (-6, -3, -2), (1, 2, 2), (3, 3, 2), (4, -5, 0), (5, -3, 4), (6, -1, 3), (0, -1, -2), (1, 1, 2), (-4, -1, -2)],
  [(1, 0, 2), (2, -1, -1), (0, -1, 2), (0, 0, 0), (1, -1, 0), (2, -1, 2), (0, -1, -2), (-2, -1, -1), (2, 3, 3), (2, -3, -3), (-2, -1, 0), (-2, -3, 4), (-4, -3, 2)],
  [(3, -2, 3), (3, 0, 2), (-3, 2, 3), (-2, 3, -2), (0, 0, 0), (1, 1, 1), (-1, 1, -1), (-3, -2, -1), (3, -1, -3), (3, 0, -2), (1, -3, -3), (-1, -1, -3), (-3, 2, 1)],
  [(3, -2, 3), (3, 0, 2), (-3, 2, 3), (-2, 3, -2), (-1, 1, -1), (0, 0, 0), (1, 1, 1), (3, 0, -2), (-3, -2, -1), (3, -1, -3), (-3, 2, 1), (1, -3, -3), (-1, -1, -3)],
  [(3, -2, 3), (3, 0, 2), (-3, 2, 3), (-2, 3, -2), (1, 1, 1), (-1, 1, -1), (0, 0, 0), (3, -1, -3), (3, 0, -2), (-3, -2, -1), (-1, -1, -3), (-3, 2, 1), (1, -3, -3)],
  [(-3, 2, 3), (3, -2, 3), (3, 0, 2), (-2, 3, -2), (-3, 2, 1), (1, -3, -3), (-1, -1, -3), (0, 0, 0), (1, 1, 1), (-1, 1, -1), (-3, -2, -1), (3, -1, -3), (3, 0, -2)],
  [(-3, 2, 3), (3, -2, 3), (3, 0, 2), (-2, 3, -2), (-1, -1, -3), (-3, 2, 1), (1, -3, -3), (-1, 1, -1), (0, 0, 0), (1, 1, 1), (3, 0, -2), (-3, -2, -1), (3, -1, -3)],
  [(-3, 2, 3), (3, -2, 3), (3, 0, 2), (-2, 3, -2), (1, -3, -3), (-1, -1, -3), (-3, 2, 1), (1, 1, 1), (-1, 1, -1), (0, 0, 0), (3, -1, -3), (3, 0, -2), (-3, -2, -1)],
  [(3, 0, 2), (-3, 2, 3), (3, -2, 3), (-2, 3, -2), (3, 0, -2), (-3, -2, -1), (3, -1, -3), (-3, 2, 1), (1, -3, -3), (-1, -1, -3), (0, 0, 0), (1, 1, 1), (-1, 1, -1)],
  [(3, 0, 2), (-3, 2, 3), (3, -2, 3), (-2, 3, -2), (3, -1, -3), (3, 0, -2), (-3, -2, -1), (-1, -1, -3), (-3, 2, 1), (1, -3, -3), (-1, 1, -1), (0, 0, 0), (1, 1, 1)],
  [(3, 0, 2), (-3, 2, 3), (3, -2, 3), (-2, 3, -2), (-3, -2, -1), (3, -1, -3), (3, 0, -2), (1, -3, -3), (-1, -1, -3), (-3, 2, 1), (1, 1, 1), (-1, 1, -1), (0, 0, 0)]]

/-- Entrada de la tabla. -/
def ent (a b : ℕ) : ℤ × ℤ × ℤ := ((tabla.getD a []).getD b (0, 0, 0))

/-- Producto cruz entero. -/
def crZ (a b : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  (a.2.1 * b.2.2 - a.2.2 * b.2.1, a.2.2 * b.1 - a.1 * b.2.2, a.1 * b.2.1 - a.2.1 * b.1)

/-- Determinante entero. -/
def dtZ (a b c : ℤ × ℤ × ℤ) : ℤ :=
  a.1 * (b.2.1 * c.2.2 - b.2.2 * c.2.1) + a.2.1 * (b.2.2 * c.1 - b.1 * c.2.2) +
    a.2.2 * (b.1 * c.2.1 - b.2.1 * c.1)

/-- De enteros a racionales. -/
def aQ (a : ℤ × ℤ × ℤ) : V := (a.1, a.2.1, a.2.2)

theorem cr_aQ (a b : ℤ × ℤ × ℤ) : cr (aQ a) (aQ b) = aQ (crZ a b) := by
  apply vext <;> simp [cr, aQ, crZ]

theorem dt_aQ (a b c : ℤ × ℤ × ℤ) : dt (aQ a) (aQ b) (aQ c) = (dtZ a b c : ℚ) := by
  simp [dt, aQ, dtZ]

theorem aQ_ne {a : ℤ × ℤ × ℤ} (h : a ≠ (0, 0, 0)) : aQ a ≠ 0 := by
  intro e
  rw [v0] at e
  simp only [aQ, Int.cast_eq_zero] at e
  exact h (Prod.ext e.1 (Prod.ext e.2.1 e.2.2))

/-- Condición `ind` para tres índices, como prueba finita. -/
def okI (x u v : ℕ) : Bool :=
  x == u || x == v || u == v || !(crZ (ent x u) (ent x v) == (0, 0, 0))

/-- Condición `sim` para cuatro índices, como prueba finita. -/
def okS (x u v w : ℕ) : Bool :=
  x == u || x == v || x == w || u == v || u == w || v == w ||
    !(dtZ (ent x u) (ent x v) (ent x w) == 0) || dtZ (ent u x) (ent u v) (ent u w) == 0

theorem todoI : ∀ x < 13, ∀ u < 13, ∀ v < 13, okI x u v = true := by decide +kernel

theorem todoS : ∀ x < 13, ∀ u < 13, ∀ v < 13, ∀ w < 13, okS x u v w = true := by decide +kernel

theorem tabla_ind : ∀ x < 13, ∀ u < 13, ∀ v < 13, x ≠ u → x ≠ v → u ≠ v →
    crZ (ent x u) (ent x v) ≠ (0, 0, 0) := by
  intro x hx u hu v hv h1 h2 h3
  simpa [okI, h1, h2, h3] using todoI x hx u hu v hv

theorem tabla_sim : ∀ x < 13, ∀ u < 13, ∀ v < 13, ∀ w < 13, x ≠ u → x ≠ v → x ≠ w → u ≠ v →
    u ≠ w → v ≠ w → dtZ (ent x u) (ent x v) (ent x w) = 0 →
    dtZ (ent u x) (ent u v) (ent u w) = 0 := by
  intro x hx u hu v hv w hw h1 h2 h3 h4 h5 h6 h
  simpa [okS, h1, h2, h3, h4, h5, h6, h] using todoS x hx u hu v hv w hw

/-- El estado inicial. -/
def ini : Est where
  N := 13
  f a b := aQ (ent a b)
  tres := by decide
  ind x hx u hu v hv h1 h2 h3 := by
    rw [cr_aQ]; exact aQ_ne (tabla_ind x hx u hu v hv h1 h2 h3)
  sim x hx u hu v hv w hw h1 h2 h3 h4 h5 h6 h := by
    rw [dt_aQ, Int.cast_eq_zero] at h ⊢
    exact tabla_sim x hx u hu v hv w hw h1 h2 h3 h4 h5 h6 h

end OrdenFondos.SinCoh
