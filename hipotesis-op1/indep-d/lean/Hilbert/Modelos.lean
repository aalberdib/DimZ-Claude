import Hilbert.Generalizado
import Hilbert.Puente
import Hilbert.Ventana
import Hilbert.Exponentes
import Dimz.ModeloLibreP
import Dimz.Lineal

/-!
# El grupo I generalizado en los modelos: Canedo (exponentes), LibreP y `Lin K` (`ℝⁿ`)

* **Canedo / exponentes** (`E = ℕ →₀ ℤ`, isomorfo a `ℚ₊`): hay espacios generados en todo nivel,
  pero no toda ventana es generada (`degenerada_no_generada`).
* **LibreP** (modelo con paralelas, código de dimz, vía el puente): el grupo I generalizado vale
  en todo nivel (`libreP_hilbert`), aunque hay parejas sin `m`.
* **`Lin K`** (subespacios conmensurables; con `K = ℝ` contiene los `ℝⁿ`): **toda** ventana es
  generada (`lin_separa`), así que GI1–GI8 valen en cualquier ventana de altura 4.
* **Alternativa B** (`ComplementosRelativos`: toda ventana generada): vale en `Lin K` y falla en
  Canedo (`canedo_no_complementos`).
-/

namespace Hilbert.Modelos

open Dimz Dimz.Conglomerado Dimz.EstructuraConglomerado Hilbert.Puente

set_option warn.classDefReducibility false in
attribute [local instance] EstructuraConglomerado.congSetoid

/-- Axioma candidato de la alternativa B: **toda** ventana es generada por sus puntos
(complementos relativos). -/
def ComplementosRelativos (P : Type*) [EstructuraO P] : Prop := ∀ o x : P, Separa o x

/-- Con complementos relativos, **toda** ventana de altura 4 cumple GI1–GI8. -/
theorem toda_ventana_generada {P : Type*} [EstructuraO P] (h : ComplementosRelativos P)
    (o Ω : P) : Separa o Ω := h o Ω

/-! ## Puente con las ventanas de la primera ronda -/

/-- Una ventana `[o, Ω]` con `δo = −1`, `δΩ = 3` es un espacio de dimensión 3 sobre `o`. -/
theorem ventana_espacio {P : Type*} [EstructuraO P] (W : Ventana P) : EspacioN W.o 3 W.Ω :=
  ⟨W.hoΩ, by rw [W.ho, W.hΩ]; norm_num⟩

/-- Si la ventana es generada, cumple I7 para rectas en la forma de la primera ronda. -/
theorem I7Rectas_de_separa {P : Type*} [EstructuraO P] [ModularO P] (W : Ventana P)
    (h : Separa W.o W.Ω) : W.I7Rectas := by
  intro r hr hWr
  obtain ⟨p, q, hp, hq, hne, hpr, hqr⟩ :=
    GI7_recta h ⟨hWr.1, by rw [hr, W.ho]; norm_num⟩ hWr.2
  refine ⟨p, q, ?_, ?_, hne, ⟨hp.1, hpr.trans hWr.2⟩, ⟨hq.1, hqr.trans hWr.2⟩, hpr, hqr⟩
  · rw [hp.2, W.ho]; norm_num
  · rw [hq.2, W.ho]; norm_num

/-! ## La relación `t`: punto sobre `o` = objeto `t`-adyacente a `o` -/

/-- **Relación `t`.** Con Ax1, `p` es un punto sobre el fondo `o` si y solo si `t(o, p)`. Así
los puntos de cada espacio de Hilbert son exactamente los objetos `t`-adyacentes a su fondo. -/
theorem punto_iff_t {𝒞 : Type*} [EstructuraConglomerado 𝒞] [Ax1 𝒞] [Ax2O 𝒞] [Ax3O 𝒞]
    (o p : 𝒞) : Punto (⟦o⟧ : ClaseO 𝒞) ⟦p⟧ ↔ t o p := by
  constructor
  · rintro ⟨h1, h2⟩
    exact (prop13_nota h2).1 h1
  · intro h
    exact ⟨prop13a h, EstructuraConglomerado.D0 o p h⟩

/-! ## Canedo (exponentes) -/

/-- **Canedo:** la ventana degenerada `[o, o + 4e₁]` no es generada. -/
theorem degenerada_no_generada :
    ¬ Separa Exponentes.degenerada.o Exponentes.degenerada.Ω := fun h =>
  Exponentes.no_I7_degenerada (I7Rectas_de_separa _ h)

/-- **Canedo no cumple la alternativa B.** -/
theorem canedo_no_complementos : ¬ ComplementosRelativos Exponentes.E := fun h =>
  degenerada_no_generada (h _ _)

/-- **Canedo cumple el grupo I generalizado en todo nivel** (espacios generados). -/
theorem canedo_hilbert (d : ℤ) :
    ∃ o Ω : Exponentes.E, EstructuraO.δ o = d ∧ EspacioN o 3 Ω ∧ Separa o Ω :=
  espacio_hilbert_en_todo_nivel d

/-! ## LibreP (con paralelas), por el puente -/

instance : Nonempty (ClaseO LibreP) := ⟨⟦LibreP.P2⟧⟩

/-- **LibreP cumple el grupo I generalizado en todo nivel**, y tiene parejas sin `m`. -/
theorem libreP_hilbert (d : ℤ) :
    (∃ o Ω : ClaseO LibreP, EstructuraO.δ o = d ∧ EspacioN o 3 Ω ∧ Separa o Ω) ∧
      ∃ A B : LibreP, ¬ mExiste A B :=
  ⟨espacio_hilbert_en_todo_nivel d, LibreP.P2, LibreP.P3, LibreP.P2_P3_sin_m⟩

/-! ## `Lin K`: toda ventana es generada (`ℝⁿ` con `K = ℝ`) -/

section Lineal

open Dimz.Sato

variable {K : Type*} [Field K]

instance : Nonempty (ClaseO (Lin K)) := ⟨⟦(RedModular.no_vacio (P := Lin K)).some⟧⟩

/-- **En `Lin K` toda ventana es generada** (complementos relativos): dado `o ≤ y < x`, un
vector de `x` fuera de `y` da el punto `o + ⟨v⟩`. -/
theorem lin_separa (o x : ClaseO (Lin K)) : Separa o x := by
  induction o using Quotient.inductionOn with
  | h O =>
  induction x using Quotient.inductionOn with
  | h X =>
  intro y hoy hyx hne
  induction y using Quotient.inductionOn with
  | h Y =>
  have hOY : O ≤ Y := RedModular.u_iff.1 hoy
  have hYX : Y ≤ X := RedModular.u_iff.1 hyx
  have hXY : ¬ X.1 ≤ Y.1 := fun h => hne (congrArg _ (le_antisymm hYX h))
  obtain ⟨a, b, -, hO, hY, hX⟩ := ventana3 O.2 Y.2 X.2
  obtain ⟨v, hvX, hvW, hvY⟩ := elige hY hX hXY
  have hvO : v ∉ O.1 := fun h => hvY (hOY h)
  refine ⟨⟦O.mas hO hvW hvO⟧, ⟨RedModular.u_iff.2 (Lin.le_mas O hO hvW hvO), ?_⟩,
    RedModular.u_iff.2 (Lin.mas_le O X hO hvW hvO (hOY.trans hYX) hvX), ?_⟩
  · exact Lin.mas_dim O hO hvW hvO
  · intro h
    exact hvY (RedModular.u_iff.1 h (Lin.mem_mas O hO hvW hvO))

/-- **`Lin K` cumple la alternativa B.** -/
theorem lin_complementos : ComplementosRelativos (ClaseO (Lin K)) := lin_separa

/-- **`ℝⁿ`:** en `Lin ℝ`, **toda** ventana de altura 4 sobre cualquier fondo es un espacio de
Hilbert (GI1–GI8), y hay ventanas así con fondo de cualquier nivel entero. -/
theorem lin_hilbert (d : ℤ) :
    (∀ o Ω : ClaseO (Lin K), EspacioN o 3 Ω → Separa o Ω) ∧
      ∃ o Ω : ClaseO (Lin K), EstructuraO.δ o = d ∧ EspacioN o 3 Ω :=
  ⟨fun o Ω _ => lin_separa o Ω, by
    obtain ⟨o, Ω, h1, h2, -⟩ := espacio_hilbert_en_todo_nivel (P := ClaseO (Lin K)) d
    exact ⟨o, Ω, h1, h2⟩⟩

end Lineal

end Hilbert.Modelos
