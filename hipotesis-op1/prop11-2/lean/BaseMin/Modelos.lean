import BaseMin.Base
import Canedo.Ortante
import Transitividad.Minimo

/-!
# La base mínima en los modelos, con todos los niveles negativos

Cada modelo cumple la base mínima (D★ y el sistema mínimo), su `t` ya está normalizada y tiene
objetos en todo nivel entero. Casos: Canedo (`ℚ₊`, exponentes), DFU, LibreP (con paralelas),
`Lin ℝ`, `Lin ℚ`, el modelo afín, `DosH` (paralelismo no transitivo) y el conglomerado monoidal
de Canedo como ortante (`X₊`, `X₋` infinitos). Más el separador de un solo nivel en `d = -3`.
-/

set_option linter.style.show false

namespace Dimz.IndepD

open Dimz Conglomerado EstructuraConglomerado

/-- Resumen de un modelo: base mínima, `t` normalizada, todo nivel entero ocupado. -/
def ModeloBase (𝒞 : Type*) [EstructuraConglomerado 𝒞] : Prop :=
  (pre 𝒞).BaseMinima ∧ (pre 𝒞).norm = pre 𝒞 ∧ ∀ z : ℤ, ∃ X : 𝒞, δ X = z

theorem base_canedo : ModeloBase (Libre ℕ Unit) := modelo_base minimo_canedo
theorem base_dfu : ModeloBase (Libre ℕ Bool) := modelo_base minimo_dfu.1
theorem base_libreP : ModeloBase LibreP := modelo_base minimo_libreP.1
theorem base_linR : ModeloBase (Sato.Lin ℝ) := modelo_base (minimo_lineal ℝ).1
theorem base_linQ : ModeloBase (Sato.Lin ℚ) := modelo_base (minimo_lineal ℚ).1
theorem base_afin : ModeloBase (Sato.Afin ℚ) := modelo_base minimo_afin.1
theorem base_dosH : ModeloBase (Sato.DosH ℚ) := modelo_base Sato.minimo_dosH

/-! ### El conglomerado monoidal de Canedo, como ortante `ℕ ⊕ ℕ` -/

namespace OrtanteC

open Dimz.Ortante

variable {P N : Type*} [Infinite P] [Infinite N]

instance : Rico (tipoCanedo (P := P) (N := N)) :=
  ⟨⟨Sum.inl (Classical.arbitrary P), Sum.inr (Classical.arbitrary N), Sum.inl_ne_inr,
    by simp [tipoCanedo], by simp [tipoCanedo]⟩⟩

/-- **Conglomerado monoidal de Canedo** con `X₊ = P`, `X₋ = N` infinitos. -/
theorem base_canedo_monoidal : ModeloBase (Ort (tipoCanedo (P := P) (N := N))) := by
  refine modelo_base (caracterizacion.2 ⟨?_, ?_⟩)
  · rw [(canedo_U (P := P) (N := N)).1]
    exact Set.infinite_range_of_injective Sum.inr_injective
  · rw [(canedo_U (P := P) (N := N)).2]
    exact Set.infinite_range_of_injective Sum.inl_injective

/-- El caso `X₊ = X₋ = ℕ`. -/
example : ModeloBase (Ort (tipoCanedo (P := ℕ) (N := ℕ))) := base_canedo_monoidal

end OrtanteC

/-- El separador de D★ en el nivel `-3`: D0 y sistema mínimo, sin la base mínima. -/
example : (Pre.nivelUnico (-3)).D0 ∧ (Pre.nivelUnico (-3)).SistemaMinimo ∧
    ¬ (Pre.nivelUnico (-3)).BaseMinima :=
  Pre.base_independiente (-3)

end Dimz.IndepD
