import Dimz.Indep.Tabla
import Dimz.ModeloAfin
import Dimz.Lineal
import Dimz.Exponentes
import Dimz.ModeloLibreP
import Dimz.SistemaOpcion1
import Hilbert.Modelos

/-!
# Documento consolidado de la opción 1: sistema mínimo, axiomas derivados, modelos y Hilbert

Este archivo no prueba nada nuevo en lo matemático: **reúne** los resultados de las tareas del
proyecto «hipótesis-opción-1» (independencia, Ax4/Ax5, LibreP, representación, Hilbert generalizado)
en los enunciados que cita el documento LaTeX consolidado.

* `Ax2bLibre`: Ax2.b sin presuponer `M(A,B)` (se deduce `δE = M(A,B)`).
* `SistemaMinimo`: Ax1, Ax2.b, Ax3.a, Ax3.b, Ax4, Ax5.i (sobre D0–D2, que son la estructura).
* `completo_iff_minimo`: el sistema completo (Ax1, Ax2O, Ax3O, Ax4, Ax5) equivale al mínimo.
* `axiomas_derivados`: Ax2.0, Ax2.a, Ax5.ii, Ax5.iii pasan a teoremas.
* Modelos: Canedo, DFU, LibreP, `Lin K`, afín cumplen el sistema mínimo.
* `hilbert_grupo_I`: en todo modelo del sistema mínimo hay, en todo nivel entero, un espacio
  generado de dimensión 3 (donde valen GI1–GI8).
-/

namespace Dimz

open Conglomerado EstructuraConglomerado

namespace EstructuraConglomerado

variable {𝒞 : Type*} [EstructuraConglomerado 𝒞]

/-- **Ax2.b (forma libre)** para una pareja: hay un objeto `E` de nivel `≥ max(δA, δB)` cuyas
cotas superiores, desde el nivel `max(δA, δB)`, son exactamente las cotas superiores comunes de
`A` y `B`. No menciona `M(A,B)`; el teorema `ax2bLibre_iff` muestra que entonces `δE = M(A,B)`. -/
def Ax2bLibre (A B : 𝒞) : Prop :=
  ∃ E : 𝒞, max (δ A) (δ B) ≤ δ E ∧ ∀ z, max (δ A) (δ B) ≤ z → uSup2 A B z = uSup E z

/-- La forma libre de Ax2.b equivale a la forma con `δE = M(A,B)` usada en Lean (`Ax2bPar`). -/
theorem ax2bLibre_iff {A B : 𝒞} : Ax2bLibre A B ↔ Ax2bPar A B := by
  constructor
  · rintro ⟨E, hmax, heq⟩
    have hE2 : E ∈ uSup2 A B (δ E) := by rw [heq _ hmax]; exact ⟨rfl, prop15a E⟩
    obtain ⟨-, hAE, hBE⟩ := mem_uSup2.1 hE2
    have hsup : EsSupU E A B := by
      refine ⟨hAE, hBE, fun X hAX hBX => ?_⟩
      have hX : X ∈ uSup2 A B (δ X) := mem_uSup2.2 ⟨rfl, hAX, hBX⟩
      rw [heq _ (max_le hAX.1 hBX.1)] at hX
      exact hX.2
    exact ⟨E, (MValO_of_sup hsup).symm, heq⟩
  · rintro ⟨E, hE, heq⟩
    obtain ⟨F, hF, hEF⟩ := prop16a E (y := max (max (δ A) (δ B)) (δ E)) (le_max_right _ _)
    have hF2 : F ∈ uSup2 A B (max (max (δ A) (δ B)) (δ E)) := by
      rw [heq _ (le_max_left _ _)]; exact ⟨hF, hEF⟩
    obtain ⟨-, hAF, hBF⟩ := mem_uSup2.1 hF2
    have hc : (orbSup2 A B).Nonempty := ⟨F, mem_orbSup2.2 ⟨hAF, hBF⟩⟩
    have hmax : max (δ A) (δ B) ≤ δ E := by
      rw [hE]; exact max_le (le_MValO hc).1 (le_MValO hc).2
    exact ⟨E, hmax, heq⟩

/-- **Sistema mínimo e independiente de la opción 1** (sobre D0–D2):
Ax1, Ax2.b, Ax3.a, Ax3.b (en forma de orden), Ax4 (modular) y Ax5.i. -/
def SistemaMinimo (𝒞 : Type*) [EstructuraConglomerado 𝒞] : Prop :=
  Ax1 𝒞 ∧ (∀ A B : 𝒞, Ax2bLibre A B) ∧ Ax3a 𝒞 ∧ Ax3b 𝒞 ∧ ModularO 𝒞 ∧ Ax5i 𝒞

/-- El sistema completo de la opción 1. (`Ax3O` necesita `Ax2O` para escribirse con `⇧`, `⇩`.) -/
def SistemaCompleto (𝒞 : Type*) [EstructuraConglomerado 𝒞] : Prop :=
  Ax1 𝒞 ∧ ∃ _ : Ax2O 𝒞, Ax3O 𝒞 ∧ ModularO 𝒞 ∧ AxDireccion 𝒞

/-- **El sistema completo equivale al sistema mínimo.** -/
theorem completo_iff_minimo : SistemaCompleto 𝒞 ↔ SistemaMinimo 𝒞 := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    have h3' := (ax3Orden_iff 𝒞).1 (ax3O_iff_ax3Orden.1 h3)
    exact ⟨h1, fun A B => ax2bLibre_iff.2 (ax2O_iff_ax2b.1 h2 A B), h3'.1, h3'.2, h4,
      axDireccion_iff_ax5i.1 h5⟩
  · rintro ⟨h1, h2, h3a, h3b, h4, h5⟩
    have i2 : Ax2O 𝒞 := ax2O_iff_ax2b.2 fun A B => ax2bLibre_iff.1 (h2 A B)
    exact ⟨h1, i2, ax3O_iff_ax3Orden.2 ((ax3Orden_iff 𝒞).2 ⟨h3a, h3b⟩), h4,
      axDireccion_iff_ax5i.2 h5⟩

/-- **Los axiomas redundantes, como teoremas del sistema mínimo**: Ax2.0 (cota superior común),
Ax2.a (ínfimo con igualdad), Ax5.ii (`d = m`) y Ax5.iii (`M = δA + δB − d + 1` sin `m`). -/
theorem axiomas_derivados (h : SistemaMinimo 𝒞) :
    (∀ A B : 𝒞, (orbSup2 A B).Nonempty) ∧ (∀ A B : 𝒞, Ax2aPar A B) ∧
      (∃ _ : Ax2O 𝒞, Ax5ii 𝒞 ∧ Ax5iii 𝒞) := by
  obtain ⟨-, h2, -, -, h4, -⟩ := h
  have h2' : ∀ A B : 𝒞, Ax2bPar A B := fun A B => ax2bLibre_iff.1 (h2 A B)
  obtain ⟨c, a, i2⟩ := dep_ax2 h2'
  exact ⟨c, a, i2, ax5ii_de, ax5iii_de⟩

/-- **Fórmula unificada** en todo modelo del sistema mínimo:
`δ(A ↑ B) = δA + δB − m` con `m`, y `= δA + δB − d + 1` sin `m`. -/
theorem formula_unificada_minimo (h : SistemaMinimo 𝒞) (A B : 𝒞) :
    (mExiste A B → MValO A B = δ A + δ B - mVal A B) ∧
      (¬ mExiste A B → MValO A B = δ A + δ B - dComun A B + 1) := by
  obtain ⟨-, i2, -, i4, i5⟩ := (completo_iff_minimo.2 h)
  exact ⟨ModularO.modular A B, i5.sin_m A B⟩

/-- El sistema oficial (Ax1, Ax2, Ax3 del paper) implica el sistema mínimo de la opción 1. -/
theorem oficial_implica_minimo [Ax1 𝒞] [Ax2 𝒞] [Ax3 𝒞] : SistemaMinimo 𝒞 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := oficial_implica_opcion1 (𝒞 := 𝒞)
  exact completo_iff_minimo.1 ⟨h1, h2, h3, h4, h5⟩

end EstructuraConglomerado

/-! ## Modelos del sistema mínimo -/

section Modelos

open EstructuraConglomerado

private theorem minimo_de {𝒞 : Type*} [EstructuraConglomerado 𝒞] [Ax2O 𝒞]
    (h : Ax1 𝒞 ∧ Ax2O 𝒞 ∧ Ax3O 𝒞 ∧ ModularO 𝒞 ∧ AxDireccion 𝒞) : SistemaMinimo 𝒞 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  exact completo_iff_minimo.1 ⟨h1, h2, h3, h4, h5⟩

/-- **Canedo** (`ℚ₊` con divisibilidad, exponentes `ℕ →₀ ℤ`): todo par tiene `m`. -/
theorem minimo_canedo : SistemaMinimo (Libre ℕ Unit) := minimo_de consistencia_sistema_opcion1

/-- **DFU** (dos copias por coordenada): congruencia sin igualdad. -/
theorem minimo_dfu : SistemaMinimo (Libre ℕ Bool) ∧ ∃ A B : Libre ℕ Bool, A ≅ₜ B ∧ A ≠ B :=
  ⟨minimo_de consistencia_sistema_opcion1_dfu.1, consistencia_sistema_opcion1_dfu.2⟩

/-- **LibreP** (en `ℚ₊`: `2s`, `3s`, `6s` con `s` coprimo con 6): hay parejas sin `m`. -/
theorem minimo_libreP : SistemaMinimo LibreP ∧ ∃ A B : LibreP, ¬ mExiste A B := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := consistencia_sistema_opcion1_con_paralelas
  exact ⟨minimo_de ⟨h1, h2, h3, h4, h5⟩, h6⟩

/-- **`Lin K`** (subespacios conmensurables, `δ` = dimensión relativa): no es de exponentes. -/
theorem minimo_lineal (K : Type*) [Field K] :
    SistemaMinimo (Sato.Lin K) ∧ ∀ A B : Sato.Lin K, mExiste A B :=
  ⟨minimo_de (Sato.sistema_lineal (K := K)).1, (Sato.sistema_lineal (K := K)).2⟩

/-- **Modelo afín** de dimensión relativa sobre `ℚ`: hay parejas sin `m` (paralelas). -/
theorem minimo_afin : SistemaMinimo (Sato.Afin ℚ) ∧ ∃ A B : Sato.Afin ℚ, ¬ mExiste A B :=
  ⟨minimo_de Sato.consistencia_afin.1, Sato.consistencia_afin.2⟩

end Modelos

end Dimz

/-! ## Grupo I de Hilbert generalizado en todo modelo del sistema mínimo -/

namespace Hilbert.Consolidado

open Dimz Dimz.Conglomerado Dimz.EstructuraConglomerado Hilbert.Puente

set_option warn.classDefReducibility false in
attribute [local instance] EstructuraConglomerado.congSetoid

/-- **Grupo I generalizado.** En todo modelo (no vacío) del sistema mínimo, para cada entero `d`
hay un fondo `o` de nivel `d` y un espacio generado `Ω` de dimensión 3 sobre `o`; en él valen
GI1–GI8 (`GI1`…`GI5` sobre todo fondo, `GI6`, `GI7_recta`, `GI7_plano`, `GI8` en espacios
generados). Los objetos son clases de congruencia (`ClaseO 𝒞`). -/
theorem hilbert_grupo_I {𝒞 : Type*} [EstructuraConglomerado 𝒞] [Nonempty 𝒞]
    (h : SistemaMinimo 𝒞) (d : ℤ) :
    ∃ i2 : Ax2O 𝒞, ∃ i3 : Ax3O 𝒞,
      ∃ o Ω : ClaseO 𝒞, EstructuraO.δ o = d ∧ EspacioN o 3 Ω ∧ Separa o Ω := by
  obtain ⟨-, i2, i3, i4, -⟩ := completo_iff_minimo.2 h
  refine ⟨i2, i3, ?_⟩
  have : Nonempty (ClaseO 𝒞) := ⟨⟦Classical.arbitrary 𝒞⟧⟩
  exact espacio_hilbert_en_todo_nivel d

end Hilbert.Consolidado
