import Dimz.Indep.Producto

/-!
# Los órdenes finitos `Q` y los modelos producto de separación

* `Punto` (un elemento): `Punto × ℤ^(ℕ)` cumple todo el sistema (modelo completo).
* `Corbata`: `0 < a, b < c, d < 1`. La pareja `a, b` no tiene supremo: falla **Ax2.b**; vale todo
  lo demás (Ax1, Ax3, Ax4, Ax5).
* `Hexagono`: `0 < a₁ < a₂ < 1`, `0 < b₁ < b₂ < 1` (retículo no modular): falla **Ax4**; vale todo
  lo demás (Ax1, Ax2, Ax3, Ax5).
* `Gancho`: `0 < x < T`, `y < T`. La pareja `0, y` no tiene `m` ni dirección común: falla **Ax5.i**;
  vale todo lo demás (Ax1, Ax2, Ax3, Ax4).

Las propiedades de cada `Q` se comprueban con `decide`.
-/

set_option linter.style.show false
set_option linter.style.numericProjections false

namespace Dimz

open Conglomerado EstructuraConglomerado OrdenGrad Producto

/-! ## Órdenes por tabla -/

/-- `a ≤ b` según una lista de pares estrictos. -/
def leT (p : List (ℕ × ℕ)) {n : ℕ} (a b : Fin n) : Bool := a.val == b.val || p.contains (a.val, b.val)

/-- Rango por lista. -/
def rkT (l : List ℤ) {n : ℕ} (a : Fin n) : ℤ := l.getD a.val 0

/-- Orden parcial dado por tabla (con las pruebas de transitividad y antisimetría). -/
@[reducible] def ordenTabla (n : ℕ) (p : List (ℕ × ℕ))
    (htr : ∀ a b c : Fin n, leT p a b = true → leT p b c = true → leT p a c = true)
    (has : ∀ a b : Fin n, leT p a b = true → leT p b a = true → a = b) : PartialOrder (Fin n) where
  le a b := leT p a b = true
  lt a b := leT p a b = true ∧ ¬ leT p b a = true
  le_refl a := by simp [leT]
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_trans := htr
  le_antisymm := has

/-- Si una propiedad finita vale para `≤` y `¬ ≥`, vale para `<`. -/
theorem lt_dec {α : Type*} [PartialOrder α] {a b : α} (h : a < b) : a ≤ b ∧ ¬ b ≤ a :=
  ⟨h.le, h.not_ge⟩

/-! ## Axioma 5 cuando toda pareja tiene `m` -/

section TodosM

variable {𝒞 : Type*} [EstructuraConglomerado 𝒞]

/-- Si toda pareja tiene cota inferior común, el axioma de dirección vale entero: no hay parejas
disjuntas, las direcciones comunes son las cotas inferiores comunes y `d = m`. -/
theorem axDireccion_de_todos_m (h : ∀ A B : 𝒞, mExiste A B) : AxDireccion 𝒞 where
  existe A B := ⟨_, mVal_mem_dirSet' (h A B)⟩
  con_m A B hex := by
    refine le_antisymm (csSup_le ⟨_, mVal_mem_dirSet' hex⟩ ?_)
      (le_csSup (bddAbove_dirSet A B) (mVal_mem_dirSet' hex))
    rintro z ⟨C, D, hCA, hDB, ⟨hδ, hP⟩, rfl⟩
    rcases hP with hc | ⟨hn, -⟩
    · exact (le_mVal hCA (prop14a hDB hc.symm)).2
    · exact absurd (h C D) hn
  sin_m A B hn := absurd (h A B) hn

end TodosM

/-! ## Punto -/

def Punto : Type := Fin 1

namespace Punto
def p : List (ℕ × ℕ) := []
def l : List ℤ := [0]
def rk (a : Punto) : ℤ := rkT l (n := 1) a
instance : Fintype Punto := inferInstanceAs (Fintype (Fin 1))
instance : DecidableEq Punto := inferInstanceAs (DecidableEq (Fin 1))
instance : PartialOrder Punto := ordenTabla 1 p (by decide) (by decide)
instance : DecidableRel (α := Punto) (· ≤ ·) := fun a b => inferInstanceAs (Decidable (leT p a b = true))
theorem mono' : ∀ a b : Punto, a ≤ b → ¬ b ≤ a → rk a < rk b := by decide
theorem inter' : ∀ a b : Punto, a ≤ b → ¬ b ≤ a → ∃ c, a ≤ c ∧ rk c = rk a + 1 ∧ c ≤ b := by
  decide
instance : QGrad Punto where
  rq := rk
  ne := ⟨(0 : Fin 1)⟩
  mono a b h := mono' a b (lt_dec h).1 (lt_dec h).2
  inter a b h := inter' a b (lt_dec h).1 (lt_dec h).2
theorem supQ : SupQ Punto := by unfold SupQ; decide
theorem infQ : InfQ Punto := by unfold InfQ; decide
theorem modQ : ModQ Punto := by unfold ModQ; decide
theorem fondo : ∀ a b : Punto, ∃ c, c ≤ a ∧ c ≤ b := by decide
end Punto

/-! ## Corbata -/

def Corbata : Type := Fin 6

namespace Corbata
def p : List (ℕ × ℕ) :=
  [(0,1),(0,2),(0,3),(0,4),(0,5),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,5),(4,5)]
def l : List ℤ := [0,1,1,2,2,3]
def rk (a : Corbata) : ℤ := rkT l (n := 6) a
instance : Fintype Corbata := inferInstanceAs (Fintype (Fin 6))
instance : DecidableEq Corbata := inferInstanceAs (DecidableEq (Fin 6))
instance : PartialOrder Corbata := ordenTabla 6 p (by decide) (by decide)
instance : DecidableRel (α := Corbata) (· ≤ ·) :=
  fun a b => inferInstanceAs (Decidable (leT p a b = true))
theorem mono' : ∀ a b : Corbata, a ≤ b → ¬ b ≤ a → rk a < rk b := by decide
theorem inter' : ∀ a b : Corbata, a ≤ b → ¬ b ≤ a →
    ∃ c, a ≤ c ∧ rk c = rk a + 1 ∧ c ≤ b := by decide
instance : QGrad Corbata where
  rq := rk
  ne := ⟨(0 : Fin 6)⟩
  mono a b h := mono' a b (lt_dec h).1 (lt_dec h).2
  inter a b h := inter' a b (lt_dec h).1 (lt_dec h).2
/-- Los dos átomos `a`, `b`. -/
def a : Corbata := (1 : Fin 6)
def b : Corbata := (2 : Fin 6)
theorem sin_sup : ¬ ∃ e : Corbata, a ≤ e ∧ b ≤ e ∧ ∀ q, a ≤ q → b ≤ q → e ≤ q := by decide
theorem modQ : ModQ Corbata := by unfold ModQ; decide
theorem fondo : ∀ x y : Corbata, ∃ c, c ≤ x ∧ c ≤ y := by decide
end Corbata

/-! ## Hexágono -/

def Hexagono : Type := Fin 6

namespace Hexagono
def p : List (ℕ × ℕ) :=
  [(0,1),(0,2),(0,3),(0,4),(0,5),(1,4),(1,5),(2,3),(2,5),(3,5),(4,5)]
def l : List ℤ := [0,1,1,2,2,3]
def rk (a : Hexagono) : ℤ := rkT l (n := 6) a
instance : Fintype Hexagono := inferInstanceAs (Fintype (Fin 6))
instance : DecidableEq Hexagono := inferInstanceAs (DecidableEq (Fin 6))
instance : PartialOrder Hexagono := ordenTabla 6 p (by decide) (by decide)
instance : DecidableRel (α := Hexagono) (· ≤ ·) :=
  fun a b => inferInstanceAs (Decidable (leT p a b = true))
theorem mono' : ∀ a b : Hexagono, a ≤ b → ¬ b ≤ a → rk a < rk b := by decide
theorem inter' : ∀ a b : Hexagono, a ≤ b → ¬ b ≤ a →
    ∃ c, a ≤ c ∧ rk c = rk a + 1 ∧ c ≤ b := by decide
instance : QGrad Hexagono where
  rq := rk
  ne := ⟨(0 : Fin 6)⟩
  mono a b h := mono' a b (lt_dec h).1 (lt_dec h).2
  inter a b h := inter' a b (lt_dec h).1 (lt_dec h).2
def cero : Hexagono := (0 : Fin 6)
def uno : Hexagono := (5 : Fin 6)
def a1 : Hexagono := (1 : Fin 6)
def b1 : Hexagono := (2 : Fin 6)
theorem supQ : SupQ Hexagono := by unfold SupQ; decide
theorem infQ : InfQ Hexagono := by unfold InfQ; decide
theorem fondo : ∀ x y : Hexagono, ∃ c, c ≤ x ∧ c ≤ y := by decide
theorem sup_a1b1 : ∀ q : Hexagono, a1 ≤ q → b1 ≤ q → rk uno ≤ rk q := by decide
theorem inf_a1b1 : ∀ q : Hexagono, q ≤ a1 → q ≤ b1 → rk q ≤ rk cero := by decide
theorem a1_uno : a1 ≤ uno := by decide
theorem b1_uno : b1 ≤ uno := by decide
theorem cero_a1 : cero ≤ a1 := by decide
theorem cero_b1 : cero ≤ b1 := by decide
end Hexagono

/-! ## Gancho -/

def Gancho : Type := Fin 4

namespace Gancho
def p : List (ℕ × ℕ) := [(0,1),(0,3),(1,3),(2,3)]
def l : List ℤ := [0,1,1,2]
def rk (a : Gancho) : ℤ := rkT l (n := 4) a
instance : Fintype Gancho := inferInstanceAs (Fintype (Fin 4))
instance : DecidableEq Gancho := inferInstanceAs (DecidableEq (Fin 4))
instance : PartialOrder Gancho := ordenTabla 4 p (by decide) (by decide)
instance : DecidableRel (α := Gancho) (· ≤ ·) :=
  fun a b => inferInstanceAs (Decidable (leT p a b = true))
theorem mono' : ∀ a b : Gancho, a ≤ b → ¬ b ≤ a → rk a < rk b := by decide
theorem inter' : ∀ a b : Gancho, a ≤ b → ¬ b ≤ a →
    ∃ c, a ≤ c ∧ rk c = rk a + 1 ∧ c ≤ b := by decide
instance : QGrad Gancho where
  rq := rk
  ne := ⟨(0 : Fin 4)⟩
  mono a b h := mono' a b (lt_dec h).1 (lt_dec h).2
  inter a b h := inter' a b (lt_dec h).1 (lt_dec h).2
def cero : Gancho := (0 : Fin 4)
def y : Gancho := (2 : Fin 4)
def T : Gancho := (3 : Fin 4)
theorem supQ : SupQ Gancho := by unfold SupQ; decide
theorem infQ : InfQ Gancho := by unfold InfQ; decide
theorem modQ : ModQ Gancho := by unfold ModQ; decide
theorem sin_cota : ¬ ∃ c : Gancho, c ≤ cero ∧ c ≤ y := by decide
theorem bajo_cero : ∀ q : Gancho, q ≤ cero → q = cero := by decide
theorem bajo_y : ∀ q : Gancho, q ≤ y → q = y := by decide
theorem sobre : ∀ q : Gancho, cero ≤ q → y ≤ q → q = T := by decide
theorem cero_ne_y : cero ≠ y := by decide
theorem cero_T : cero ≤ T := by decide
theorem y_T : y ≤ T := by decide
theorem rk_T : rk T = 2 := by decide
theorem rk_cero : rk cero = 0 := by decide
end Gancho

end Dimz
