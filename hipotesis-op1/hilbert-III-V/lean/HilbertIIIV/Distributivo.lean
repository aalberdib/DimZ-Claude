import Orden.Pasch

/-!
# En un modelo distributivo, cada recta tiene a lo sumo dos puntos

Marco de `Orden.Pasch` (retículo valuado, fondo `o` de cualquier nivel, también negativo).
Si el retículo es distributivo (como `ℚ₊`, los exponentes, los ortantes y el monoidal), una recta
sobre cualquier fondo no tiene tres puntos distintos. Como los axiomas de separación (S6) piden al
menos cuatro, esos modelos no admiten orden y, por lo tanto, tampoco los grupos III y V de Hilbert,
que se apoyan en el orden. Los grupos II, III y V viven en ventanas no distributivas (tipo `Lin K`).
-/

set_option linter.unusedSectionVars false

namespace HilbertIIIV

open Resto Resto.Valuado Orden

variable {α : Type*} [DistribLattice α] [Valuado α]

theorem distributivo_dos_puntos {o ℓ p q r : α} (hℓ : Rec o ℓ) (hp : Pto o p) (hq : Pto o q)
    (hr : Pto o r) (hpℓ : p ≤ ℓ) (hqℓ : q ≤ ℓ) (hrℓ : r ≤ ℓ) (hpq : p ≠ q) (hpr : p ≠ r)
    (hqr : q ≠ r) : False := by
  have e1 : q ⊔ r = ℓ := sup_eq_rec hℓ hq hr hqℓ hrℓ hqr
  have e2 : p ⊓ q = o := (pto_inf hp hq hpq).1
  have e3 : p ⊓ r = o := (pto_inf hp hr hpr).1
  have hd : p ⊓ (q ⊔ r) = (p ⊓ q) ⊔ (p ⊓ r) := inf_sup_left p q r
  rw [e1, inf_eq_left.mpr hpℓ, e2, e3, sup_idem] at hd
  have := hp.2
  rw [hd] at this
  omega

end HilbertIIIV
