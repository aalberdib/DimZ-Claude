import HilbertIIIV.PlayfairCarta

/-!
# Línea 2: la igualdad métrica como dato. Ortogonalidad en una carta afín

Marco de `Orden.Pasch` (Ax2–Ax4 sobre un fondo `o` de **cualquier nivel**, también negativo).
Como la igualdad métrica de Hilbert no se puede definir desde `(C, δ, t)` (los automorfismos de
`Lin ℝ` actúan como todo el grupo proyectivo en una ventana), se agrega como **dato**, igual que la
separación del grupo II. El dato mínimo clásico es la *ortogonalidad*: en la recta impropia `h` de
una carta, una involución `ι` sin puntos fijos (la «involución absoluta»). Dos rectas afines son
perpendiculares si la dirección de una es la imagen por `ι` de la dirección de la otra.

Teoremas (todos en toda carta afín, sobre todo fondo):
* `perpendicular_unica`: por todo punto afín pasa **exactamente una** perpendicular a una recta.
* `perp_simetrica`, `perp_irreflexiva`.
* `perp_de_paralelas`: rectas paralelas tienen las mismas perpendiculares.
* `perpendiculares_paralelas`: dos perpendiculares a una misma recta son paralelas o iguales.
-/

set_option linter.unusedSectionVars false

namespace HilbertIIIV

open Resto Resto.Valuado Orden

variable {α : Type*} [Lattice α] [Valuado α]

/-- **Ortogonalidad** en la carta `(P, h)` sobre el fondo `o`: una involución `ι` sin puntos fijos
de los puntos de la recta impropia `h`. Es un dato, no un axioma. -/
structure Ortogonalidad (o h : α) (ι : α → α) : Prop where
  pto : ∀ X, Pto o X → X ≤ h → Pto o (ι X)
  en_h : ∀ X, Pto o X → X ≤ h → ι X ≤ h
  sin_fijos : ∀ X, Pto o X → X ≤ h → ι X ≠ X
  invol : ∀ X, Pto o X → X ≤ h → ι (ι X) = X

/-- `ℓ` y `m` son perpendiculares: la dirección de `m` es la ortogonal de la de `ℓ`. -/
def Perp (h : α) (ι : α → α) (ℓ m : α) : Prop := ι (ℓ ⊓ h) = m ⊓ h

section
variable {o P h : α} {ι : α → α}

/-- **Por todo punto afín pasa exactamente una perpendicular a una recta afín.** -/
theorem perpendicular_unica (hP : Pla o P) (hh : Rec o h) (hhP : h ≤ P) (hι : Ortogonalidad o h ι)
    {ℓ A : α} (hℓ : Rec o ℓ) (hℓP : ℓ ≤ P) (hℓh : ℓ ≠ h) (hA : Afin o P h A) :
    ∃ m, Rec o m ∧ m ≤ P ∧ A ≤ m ∧ m ≠ h ∧ Perp h ι ℓ m ∧
      ∀ m', Rec o m' → m' ≤ P → A ≤ m' → m' ≠ h → Perp h ι ℓ m' → m' = m := by
  have hX : Pto o (ℓ ⊓ h) := corte hP hℓ hh hℓP hhP hℓh
  have hY : Pto o (ι (ℓ ⊓ h)) := hι.pto _ hX inf_le_right
  have hYh : ι (ℓ ⊓ h) ≤ h := hι.en_h _ hX inf_le_right
  set Y := ι (ℓ ⊓ h)
  have hAY : A ≠ Y := fun e => hA.2.2 (e ▸ hYh)
  have hm : Rec o (A ⊔ Y) := (pto_inf hA.1 hY hAY).2
  have hmP : A ⊔ Y ≤ P := sup_le hA.2.1 (hYh.trans hhP)
  have hmh : A ⊔ Y ≠ h := fun e => hA.2.2 (e ▸ le_sup_left)
  refine ⟨A ⊔ Y, hm, hmP, le_sup_left, hmh, ?_, ?_⟩
  · exact (corte_eq hP hm hh hmP hhP hmh hY le_sup_right hYh).symm
  · intro m' hm' hm'P hAm' hm'h hperp
    have hYm' : Y ≤ m' := by
      have : Y = m' ⊓ h := hperp
      rw [this]; exact inf_le_left
    exact (sup_eq_rec hm' hA.1 hY hAm' hYm' hAY).symm

/-- La perpendicularidad es simétrica. -/
theorem perp_simetrica (hP : Pla o P) (hh : Rec o h) (hhP : h ≤ P) (hι : Ortogonalidad o h ι)
    {ℓ m : α} (hℓ : Rec o ℓ) (hℓP : ℓ ≤ P) (hℓh : ℓ ≠ h) (hp : Perp h ι ℓ m) : Perp h ι m ℓ := by
  have hX : Pto o (ℓ ⊓ h) := corte hP hℓ hh hℓP hhP hℓh
  unfold Perp at *
  rw [← hp, hι.invol _ hX inf_le_right]

/-- Ninguna recta afín es perpendicular a sí misma. -/
theorem perp_irreflexiva (hP : Pla o P) (hh : Rec o h) (hhP : h ≤ P) (hι : Ortogonalidad o h ι)
    {ℓ : α} (hℓ : Rec o ℓ) (hℓP : ℓ ≤ P) (hℓh : ℓ ≠ h) : ¬ Perp h ι ℓ ℓ := by
  have hX : Pto o (ℓ ⊓ h) := corte hP hℓ hh hℓP hhP hℓh
  exact hι.sin_fijos _ hX inf_le_right

/-- Dos rectas afines distintas son paralelas en la carta si y solo si tienen la misma dirección
(el mismo punto impropio). Aquí: si tienen la misma dirección, tienen las mismas perpendiculares. -/
theorem perp_de_paralelas {ℓ ℓ' m : α} (hdir : ℓ ⊓ h = ℓ' ⊓ h) (hp : Perp h ι ℓ m) :
    Perp h ι ℓ' m := by
  unfold Perp at *; rw [← hdir]; exact hp

/-- **Dos perpendiculares a una misma recta son paralelas** (no tienen punto afín común) o son
iguales. -/
theorem perpendiculares_paralelas (hP : Pla o P) (hh : Rec o h) (hhP : h ≤ P)
    {ℓ m m' : α} (hm : Rec o m) (hm' : Rec o m') (hmP : m ≤ P) (hm'P : m' ≤ P)
    (hmh : m ≠ h) (hp : Perp h ι ℓ m) (hp' : Perp h ι ℓ m') :
    m = m' ∨ ParalelaCarta o P h m m' := by
  by_cases e : m = m'
  · exact Or.inl e
  · right
    intro X hX hXm hXm'
    -- `m` y `m'` se cortan en un solo punto; su punto impropio común ya es uno
    have hdir : m ⊓ h = m' ⊓ h := by unfold Perp at hp hp'; rw [← hp, ← hp']
    have hZ : Pto o (m ⊓ h) := corte hP hm hh hmP hhP hmh
    have hZm' : m ⊓ h ≤ m' := hdir ▸ inf_le_left
    have e1 := corte_eq hP hm hm' hmP hm'P e hX.1 hXm hXm'
    have e2 := corte_eq hP hm hm' hmP hm'P e hZ inf_le_left hZm'
    exact hX.2.2 ((e1.symm.trans e2) ▸ inf_le_right)

end

end HilbertIIIV
