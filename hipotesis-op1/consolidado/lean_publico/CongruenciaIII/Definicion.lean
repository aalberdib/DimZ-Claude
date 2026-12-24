import Mathlib

/-!
# El grupo III de Hilbert (congruencia), como dato sobre una relación «entre»

Definición única para cualquier conjunto `P` de puntos con una relación `E A B C`
(«`B` está entre `A` y `C`»). Se aplicará a los puntos afines de un plano sobre un fondo de
**cualquier nivel** con la relación «entre» del grupo II (`EntreAf`).

* `seg A B C D`: el segmento `AB` es igual (congruente) al segmento `CD`.
* `ang A O B A' O' B'`: el ángulo de vértice `O` y lados `OA`, `OB` es igual al de vértice `O'` y
  lados `O'A'`, `O'B'`.

Los campos `seg_sim`, `ang_sim` y `ang_rayo` solo dicen que un segmento no tiene sentido de
recorrido y que un ángulo es un par (sin orden) de semirrectas. `III1`–`III5` son los de Hilbert.
En `III4` se incluye que todo ángulo es igual a sí mismo (`III4r`), como en Hilbert, y la
transitividad de la igualdad de ángulos (`III4t`), como en su primera edición; en las ediciones
siguientes es un teorema.
-/

namespace Congruencia

variable {P : Type*}

/-- `X` está en la semirrecta de origen `A` que pasa por `B` (sin el origen). -/
def Rayo (E : P → P → P → Prop) (A B X : P) : Prop := X = B ∨ E A X B ∨ E A B X

/-- `X` está en la recta `AB`. -/
def Col (E : P → P → P → Prop) (A B X : P) : Prop :=
  X = A ∨ X = B ∨ E X A B ∨ E A X B ∨ E A B X

/-- `X` e `Y` están del mismo lado de la recta `AB`: el segmento `XY` no la corta. -/
def Lado (E : P → P → P → Prop) (A B X Y : P) : Prop := ¬ ∃ Z, Col E A B Z ∧ E X Z Y

/-- **Grupo III de Hilbert sin III.1** (sin el transporte de segmentos) para la relación «entre»
`E`: convenciones, III.2, III.3, III.4 y III.5. -/
structure SinTransporte (E : P → P → P → Prop) (seg : P → P → P → P → Prop)
    (ang : P → P → P → P → P → P → Prop) : Prop where
  seg_sim : ∀ {A B C D}, seg A B C D → seg B A C D
  ang_sim : ∀ {A O B A' O' B'}, ang A O B A' O' B' → ang B O A A' O' B'
  ang_rayo : ∀ {A O B A' O' B' X}, O ≠ A → Rayo E O A X → ang A O B A' O' B' →
    ang X O B A' O' B'
  /-- Dos segmentos iguales a un tercero son iguales. -/
  III2 : ∀ {A B C D X Y}, A ≠ B → C ≠ D → X ≠ Y → seg A B X Y → seg C D X Y → seg A B C D
  /-- Suma de segmentos. -/
  III3 : ∀ {A B C A' B' C'}, E A B C → E A' B' C' → seg A B A' B' → seg B C B' C' →
    seg A C A' C'
  III4r : ∀ {A O B}, O ≠ A → ¬ Col E O A B → ang A O B A O B
  III4t : ∀ {A O B A' O' B' X Q Y}, O ≠ A → ¬ Col E O A B → O' ≠ A' → ¬ Col E O' A' B' →
    Q ≠ X → ¬ Col E Q X Y → ang A O B X Q Y → ang A' O' B' X Q Y → ang A O B A' O' B'
  /-- Transporte de ángulos, a un lado dado de una semirrecta dada, con unicidad. -/
  III4 : ∀ {A O B A' O' C'}, O ≠ A → ¬ Col E O A B → O' ≠ A' → ¬ Col E O' A' C' →
    ∃ B', ¬ Col E O' A' B' ∧ Lado E O' A' C' B' ∧ ang A O B A' O' B' ∧
      ∀ B'', ¬ Col E O' A' B'' → Lado E O' A' C' B'' → ang A O B A' O' B'' → Rayo E O' B' B''
  /-- Lado–ángulo–lado. -/
  III5 : ∀ {A B C A' B' C'}, A ≠ B → ¬ Col E A B C → A' ≠ B' → ¬ Col E A' B' C' →
    seg A B A' B' → seg A C A' C' → ang B A C B' A' C' → ang A B C A' B' C'

/-- **Grupo III de Hilbert** para la relación «entre» `E`. Es un dato `(seg, ang)`, no un axioma de
la teoría. -/
structure HilbertIII (E : P → P → P → Prop) (seg : P → P → P → P → Prop)
    (ang : P → P → P → P → P → P → Prop) : Prop extends SinTransporte E seg ang where
  /-- Transporte de segmentos. -/
  III1 : ∀ {A B A' C'}, A ≠ B → A' ≠ C' → ∃ B', Rayo E A' C' B' ∧ seg A B A' B'

/-- Existe una congruencia que cumple el grupo III. -/
def TieneIII (E : P → P → P → Prop) : Prop :=
  ∃ (seg : P → P → P → P → Prop) (ang : P → P → P → P → P → P → Prop), HilbertIII E seg ang

end Congruencia
