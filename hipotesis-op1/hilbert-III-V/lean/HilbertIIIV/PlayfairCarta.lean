import Orden.Pasch

/-!
# Grupo IV: el postulado de las paralelas en toda carta afín (sin axiomas nuevos)

Marco: el mismo de `Orden.Pasch` (retículo valuado de la opción 1: `v` estrictamente monótona y
modular, es decir, Ax2–Ax4 leídos sobre un fondo). **Todo vale sobre un fondo `o` de cualquier
nivel `v o ∈ ℤ`, también negativo.**

Sobre un fondo, dos rectas de un plano siempre se cortan (`corte`): la geometría de cada ventana es
proyectiva. Al quitar una recta `h` del plano `P` (la recta impropia) queda la carta afín. Dos
rectas afines son *paralelas en la carta* si no tienen ningún punto afín común.

`playfair_carta`: por un punto afín `A` fuera de una recta afín `ℓ` pasa **exactamente una**
recta afín paralela a `ℓ`: `A ⊔ (ℓ ⊓ h)`. Es el axioma IV de Hilbert (unicidad) y además la
existencia, como teorema del sistema mínimo, en todo nivel. No usa orden, congruencia ni
continuidad.
-/

set_option linter.unusedSectionVars false

namespace HilbertIIIV

open Resto Resto.Valuado Orden

variable {α : Type*} [Lattice α] [Valuado α]

/-- Dos rectas son paralelas en la carta afín `(P, h)` si no comparten ningún punto afín. -/
def ParalelaCarta (o P h ℓ ℓ' : α) : Prop :=
  ∀ X, Afin o P h X → X ≤ ℓ → X ≤ ℓ' → False

/-- **Playfair en toda carta afín, sobre todo fondo.** -/
theorem playfair_carta {o P h ℓ A : α} (hP : Pla o P) (hh : Rec o h) (hhP : h ≤ P)
    (hℓ : Rec o ℓ) (hℓP : ℓ ≤ P) (hℓh : ℓ ≠ h) (hA : Afin o P h A) (hAℓ : ¬ A ≤ ℓ) :
    ∃ ℓ', Rec o ℓ' ∧ ℓ' ≤ P ∧ A ≤ ℓ' ∧ ℓ' ≠ h ∧ ParalelaCarta o P h ℓ ℓ' ∧
      ∀ ℓ'', Rec o ℓ'' → ℓ'' ≤ P → A ≤ ℓ'' → ParalelaCarta o P h ℓ ℓ'' → ℓ'' = ℓ' := by
  -- el punto impropio de `ℓ`
  have hX : Pto o (ℓ ⊓ h) := corte hP hℓ hh hℓP hhP hℓh
  set X := ℓ ⊓ h with hXdef
  have hXh : X ≤ h := inf_le_right
  have hXℓ : X ≤ ℓ := inf_le_left
  have hAX : A ≠ X := fun e => hA.2.2 (e ▸ hXh)
  have hrec : Rec o (A ⊔ X) := (pto_inf hA.1 hX hAX).2
  have hAXP : A ⊔ X ≤ P := sup_le hA.2.1 (hXh.trans hhP)
  refine ⟨A ⊔ X, hrec, hAXP, le_sup_left, fun e => hA.2.2 (e ▸ le_sup_left), ?_, ?_⟩
  · -- existencia: la única intersección de `ℓ` y `A ⊔ X` es `X`, que es impropio
    intro Y hY hYℓ hYm
    have hne : ℓ ≠ A ⊔ X := fun e => hAℓ (e ▸ le_sup_left)
    have e1 := corte_eq hP hℓ hrec hℓP hAXP hne hY.1 hYℓ hYm
    have e2 := corte_eq hP hℓ hrec hℓP hAXP hne hX hXℓ le_sup_right
    exact hY.2.2 ((e1.symm.trans e2) ▸ hXh)
  · -- unicidad: toda paralela por `A` pasa por `X`
    intro ℓ'' h'' h''P hA'' hpar
    have hne : ℓ ≠ ℓ'' := fun e => hAℓ (e ▸ hA'')
    have hZ : Pto o (ℓ ⊓ ℓ'') := corte hP hℓ h'' hℓP h''P hne
    have hZh : ℓ ⊓ ℓ'' ≤ h := by
      by_contra hc
      exact hpar _ ⟨hZ, inf_le_left.trans hℓP, hc⟩ inf_le_left inf_le_right
    have hZX : ℓ ⊓ h = ℓ ⊓ ℓ'' := corte_eq hP hℓ hh hℓP hhP hℓh hZ inf_le_left hZh
    have hX'' : X ≤ ℓ'' := hXdef ▸ hZX ▸ inf_le_right
    exact (sup_eq_rec h'' hA.1 hX hA'' hX'' hAX).symm

end HilbertIIIV
