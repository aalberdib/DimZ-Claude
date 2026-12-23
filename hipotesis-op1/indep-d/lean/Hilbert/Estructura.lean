import Mathlib

/-!
# Estructura abstracta de la opción 1 (cociente por ≅)

Trabajamos directamente en el cociente del conglomerado por `≅`, donde la relación
`u` (orden) es un orden parcial `≤` y la flecha `⇧` de la opción 1 es el supremo `⊔`.

Cada campo de `EstructuraO` corresponde a un resultado ya formalizado en el proyecto
`dimz` (proyecto dimz-inicio), leído en el cociente:

* `SemilatticeSup`        : Ax2.0 + Ax2.b de la opción 1 (cota superior común y
                            `A ⇧ B` es el menor de ellos: `arriba_specO`, `flechas_duales`).
* `δ_lt`                  : D1 / `prop13c` (si `u(A,B)` entonces `δA < δB`).
* `arriba`, `abajo`       : `prop16a`, `prop16b` (hay objetos de cada nivel por encima /
                            por debajo).
* `inf_ex`                : Ax2.a de la opción 1 / `prop22cO` (si hay cota inferior común,
                            hay máximo de ellas: `A ⇩ B`, cuyo nivel es `m(A,B)`).
* `ax3a`, `ax3b`          : Ax3 de la opción 1 en forma de orden (`ax3O_iff_orden`).
* `ModularO` (aparte)     : Ax4 modular, `M = δA + δB − m` cuando `m` existe.

El puente formal (instancia de `EstructuraO` para el cociente de `dimz`) queda propuesto,
no hecho aquí: este proyecto es independiente para no tocar archivos de dimz-inicio.
-/

namespace Hilbert

/-- Sistema de la opción 1 (sin el axioma de dirección), en el cociente. -/
class EstructuraO (P : Type*) extends SemilatticeSup P where
  δ : P → ℤ
  δ_lt : ∀ {a b : P}, a < b → δ a < δ b
  arriba : ∀ (a : P) (k : ℤ), δ a ≤ k → ∃ b, a ≤ b ∧ δ b = k
  abajo : ∀ (a : P) (k : ℤ), k ≤ δ a → ∃ b, b ≤ a ∧ δ b = k
  inf_ex : ∀ a b c : P, c ≤ a → c ≤ b → ∃ d, IsGLB {a, b} d
  ax3a : ∀ a b : P, a < b → ∀ z : ℤ, z < δ b → ∃ c, δ c = z ∧ a ⊔ c = b
  ax3b : ∀ a b : P, a < b → ∀ w : ℤ, δ a < w → ∃ d, δ d = w ∧ IsGLB {b, d} a

/-- Ax4 (modular) de la opción 1: `δ(A ⇧ B) + m(A,B) = δA + δB` cuando `m` existe. -/
class ModularO (P : Type*) [EstructuraO P] : Prop where
  modular : ∀ a b d : P, IsGLB {a, b} d →
    EstructuraO.δ (a ⊔ b) + EstructuraO.δ d = EstructuraO.δ a + EstructuraO.δ b

open EstructuraO

variable {P : Type*} [EstructuraO P]

/-! ## Lemas básicos -/

lemma δ_mono {a b : P} (h : a ≤ b) : δ a ≤ δ b := by
  rcases h.lt_or_eq with h | h
  · exact (δ_lt h).le
  · rw [h]

lemma eq_of_le_of_δ {a b : P} (h : a ≤ b) (hd : δ b ≤ δ a) : a = b := by
  rcases h.lt_or_eq with h | h
  · exact absurd (δ_lt h) (not_lt.mpr hd)
  · exact h

lemma lt_of_le_of_δ {a b : P} (h : a ≤ b) (hd : δ a < δ b) : a < b :=
  lt_of_le_of_ne h (by rintro rfl; exact lt_irrefl _ hd)

lemma glb_le_left {x y d : P} (h : IsGLB {x, y} d) : d ≤ x :=
  h.1 (Set.mem_insert _ _)

lemma glb_le_right {x y d : P} (h : IsGLB {x, y} d) : d ≤ y :=
  h.1 (Set.mem_insert_of_mem _ (Set.mem_singleton _))

lemma le_glb {x y d z : P} (h : IsGLB {x, y} d) (hx : z ≤ x) (hy : z ≤ y) : z ≤ d :=
  h.2 (by
    intro w hw
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl
    · exact hx
    · exact hy)

/-! ## Nociones de §7: punto, recta, plano, incidencia -/

/-- Tres objetos están en una recta (objeto de nivel 1 por encima de los tres). -/
def Colineales (a b c : P) : Prop := ∃ r, δ r = 1 ∧ a ≤ r ∧ b ≤ r ∧ c ≤ r

/-- Cuatro objetos están en un plano (objeto de nivel 2 por encima de los cuatro). -/
def Coplanarios (a b c d : P) : Prop := ∃ k, δ k = 2 ∧ a ≤ k ∧ b ≤ k ∧ c ≤ k ∧ d ≤ k

lemma existe_punto (x : P) : ∃ a : P, δ a = 0 := by
  rcases le_total 0 (δ x) with h | h
  · obtain ⟨a, -, ha⟩ := abajo x 0 h
    exact ⟨a, ha⟩
  · obtain ⟨a, -, ha⟩ := arriba x 0 h
    exact ⟨a, ha⟩

/-- Dos puntos distintos tienen supremo de nivel al menos 1. -/
lemma uno_le_δ_sup {a b : P} (ha : δ a = 0) (hb : δ b = 0) (hne : a ≠ b) :
    1 ≤ δ (a ⊔ b) := by
  have hlt : a < a ⊔ b := by
    refine lt_of_le_of_ne le_sup_left (fun h => hne ?_)
    have hba : b ≤ a := calc b ≤ a ⊔ b := le_sup_right
      _ = a := h.symm
    exact (eq_of_le_of_δ hba (by omega)).symm
  have := δ_lt hlt
  omega

/-- Si el supremo de dos objetos tiene nivel mayor que `δ x`, no caben ambos bajo `x`. -/
lemma no_ambos_bajo {a c x : P} (h : δ x < δ (a ⊔ c)) : ¬ (a ≤ x ∧ c ≤ x) := by
  rintro ⟨hax, hcx⟩
  have := δ_mono (sup_le hax hcx)
  omega

end Hilbert
