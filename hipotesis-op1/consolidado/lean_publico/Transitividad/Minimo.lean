import Transitividad.Niveles
import Consolidado.Sistema

/-!
# `DosH ℚ` en el sistema mínimo, grupo I de Hilbert y resumen

* `minimo_dosH`: `DosH ℚ` cumple el **sistema mínimo** de la opción 1 (D0–D2, Ax1, Ax2.b,
  Ax3.a, Ax3.b, Ax4, Ax5.i).
* `hilbert_dosH`: en todo nivel entero hay un fondo y un espacio generado de dimensión 3 donde
  valen GI1–GI8 (el contraejemplo no toca el grupo I de Hilbert generalizado).
* `resumen_dosH`: sistema mínimo y, a la vez, fallan las dos formulaciones de transitividad.
-/

set_option linter.style.show false
set_option linter.deprecated false
set_option linter.style.numericProjections false
set_option linter.style.longLine false

namespace Dimz

open Conglomerado EstructuraConglomerado

namespace Sato

/-- **Sistema mínimo** de la opción 1 en `DosH ℚ`. -/
theorem minimo_dosH : SistemaMinimo (DosH ℚ) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := sistema_dosH (K := ℚ)
  exact completo_iff_minimo.1 ⟨h1, h2, h3, h4, h5⟩

instance : Nonempty (DosH ℚ) := ⟨⟨S ℚ 2, S2_dosH⟩⟩

/-- **Resumen**: `DosH ℚ` cumple el sistema mínimo y en todo nivel falla la transitividad, en
el mismo nivel y en cadena. -/
theorem resumen_dosH : SistemaMinimo (DosH ℚ) ∧ ¬ TransMismoNivel (DosH ℚ) ∧
    ¬ TransCadena (DosH ℚ) := by
  refine ⟨minimo_dosH, fun h => ?_, fun h => ?_⟩
  · obtain ⟨ℓ₁, ℓ₂, ℓ₃, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, p12, p23, n13, -⟩ :=
      no_transitivo (K := ℚ) 0
    exact n13 (h _ _ _ p12 p23)
  · obtain ⟨A, B, C, hA, hB, hC, p1, p2, n⟩ := cadena_falla (K := ℚ) 0
    exact n (h A B C (by rw [hA, hB]; omega) (by rw [hB, hC]; omega) p1 p2)

end Sato

end Dimz

/-! ## Grupo I de Hilbert en `DosH ℚ` -/

namespace Hilbert.Consolidado

open Dimz Dimz.Conglomerado Dimz.EstructuraConglomerado Dimz.Sato Hilbert.Puente

set_option warn.classDefReducibility false in
attribute [local instance] EstructuraConglomerado.congSetoid

/-- En `DosH ℚ`, en todo nivel entero `d` hay un fondo y un espacio generado de dimensión 3 donde
valen GI1–GI8: el contraejemplo no rompe el grupo I de Hilbert generalizado. -/
theorem hilbert_dosH (d : ℤ) :
    ∃ _i2 : Ax2O (DosH ℚ), ∃ _i3 : Ax3O (DosH ℚ),
      ∃ o Ω : ClaseO (DosH ℚ), EstructuraO.δ o = d ∧ EspacioN o 3 Ω ∧ Separa o Ω :=
  hilbert_grupo_I minimo_dosH d

end Hilbert.Consolidado
