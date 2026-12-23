import HilbertIIIV.OrdenAnillo
import HilbertIIIV.Continuidad

/-!
# Continuidad (Hilbert V) en coordenadas

Con el orden geométrico del anillo de coordenadas (`OrdenAnillo.lean`), las dos formas de
continuidad se enuncian en la recta `L = O ⊔ E` sin congruencia, como **propiedades** (no axiomas):

* `Arq`: **Arquímedes**. Llevando el segmento `O a` (con `a` positivo) `n` veces a partir de `O`
  por traslaciones se sobrepasa cualquier punto `b`.
* `Completa`: **Dedekind**. Todo conjunto no vacío de puntos de `L` acotado hacia el lado de `E`
  tiene una menor cota.

Resultados, en cualquier nivel: con Arquímedes el anillo es conmutativo (teorema de Hilbert) y se
sumerge en `ℝ` conservando suma, producto y orden; con Dedekind, además, es isomorfo a `ℝ`.
-/

namespace HilbertIIIV

open Resto Resto.Valuado Orden

variable {α : Type*} [Lattice α] [Valuado α]
variable {S : α → α → α → α → Prop} {o π h O E : α}

namespace Carta

/-- `x ≤ y` en el orden geométrico de `L`: son iguales o `y − x` es positivo. -/
def Le (S : α → α → α → α → Prop) (H : Carta o π h) (C : Coord o π h O E)
    (x y : Lin o π h O E) : Prop :=
  letI := H.anillo C; x = y ∨ Pos S o π h O E (y - x)

/-- **Arquímedes en la recta**: para `a` positivo y cualquier `b` hay `n` con `b ≤ n · a`. -/
def Arq (S : α → α → α → α → Prop) (H : Carta o π h) (C : Coord o π h O E) : Prop :=
  letI := H.anillo C
  ∀ a b : Lin o π h O E, Pos S o π h O E a → ∃ n : ℕ, Le S H C b (n • a)

/-- **Dedekind en la recta**: todo conjunto no vacío acotado superiormente tiene supremo. -/
def Completa (S : α → α → α → α → Prop) (H : Carta o π h) (C : Coord o π h O E) : Prop :=
  ∀ s : Set (Lin o π h O E), s.Nonempty → (∃ u, ∀ x ∈ s, Le S H C x u) →
    ∃ m, (∀ x ∈ s, Le S H C x m) ∧ ∀ u, (∀ x ∈ s, Le S H C x u) → Le S H C m u

section
variable (h1 : AxO1 S) (h2 : AxO2 S) (H : Carta o π h) (C : Coord o π h O E)
include h1 h2

/-- El orden lineal de `anillo_ordenado` es el orden geométrico `Le`. -/
private theorem orden_geo : letI := H.anillo C; ∃ _ : LinearOrder (Lin o π h O E),
    IsStrictOrderedRing (Lin o π h O E) ∧ (∀ r : Lin o π h O E, 0 < r ↔ Pos S o π h O E r) ∧
      ∀ x y : Lin o π h O E, x ≤ y ↔ Le S H C x y := by
  letI := H.anillo C
  obtain ⟨lo, hs, hp⟩ := anillo_ordenado h1 h2 H C
  refine ⟨lo, hs, hp, fun x y => ?_⟩
  rw [le_iff_lt_or_eq, ← sub_pos, hp, Le, or_comm]

/-- Con el orden geométrico, Arquímedes en la recta es la propiedad arquimediana del anillo. -/
private theorem arq_inst (hA : Arq S H C) : letI := H.anillo C; ∃ _ : LinearOrder (Lin o π h O E),
    ∃ _ : IsStrictOrderedRing (Lin o π h O E), Archimedean (Lin o π h O E) ∧
      ∀ x y : Lin o π h O E, x ≤ y ↔ Le S H C x y := by
  letI := H.anillo C
  obtain ⟨lo, hs, hp, hle⟩ := orden_geo h1 h2 H C
  refine ⟨lo, hs, ⟨fun x y hy => ?_⟩, hle⟩
  obtain ⟨n, hn⟩ := hA y x ((hp y).1 hy)
  exact ⟨n, (hle _ _).2 hn⟩

/-- **Hilbert V.1 en coordenadas.** Con Arquímedes, el anillo de la recta es **conmutativo** (un
cuerpo) y se sumerge en `ℝ` conservando suma, producto y orden. -/
theorem campo_de_arq (hA : Arq S H C) : letI := H.anillo C;
    (∀ x y : Lin o π h O E, x * y = y * x) ∧
      ∃ f : Lin o π h O E →+* ℝ, Function.Injective f ∧
        ∀ x y, Le S H C x y ↔ f x ≤ f y := by
  letI := H.anillo C
  obtain ⟨lo, hs, ha, hle⟩ := arq_inst h1 h2 H C hA
  obtain ⟨hc, f, hf, hfo⟩ := Continuidad.real_de_arq (R := Lin o π h O E)
  exact ⟨hc, f, hf, fun x y => (hle x y).symm.trans (hfo x y)⟩

/-- **Hilbert V completo en coordenadas.** Con Dedekind en la recta, el anillo es conmutativo y
es **isomorfo a `ℝ`** como cuerpo ordenado (y Arquímedes vale como teorema). -/
theorem real_de_completa (hD : Completa S H C) : letI := H.anillo C;
    Arq S H C ∧ (∀ x y : Lin o π h O E, x * y = y * x) ∧
      ∃ f : Lin o π h O E →+* ℝ, Function.Bijective f ∧
        ∀ x y, Le S H C x y ↔ f x ≤ f y := by
  letI := H.anillo C
  obtain ⟨lo, hs, hp, hle⟩ := orden_geo h1 h2 H C
  have hC : ∀ s : Set (Lin o π h O E), s.Nonempty → BddAbove s → ∃ m, IsLUB s m := by
    intro s hne ⟨u, hu⟩
    obtain ⟨m, hm1, hm2⟩ := hD s hne ⟨u, fun x hx => (hle x u).1 (hu hx)⟩
    refine ⟨m, fun x hx => (hle x m).2 (hm1 x hx), fun u hu => (hle m u).2 (hm2 u ?_)⟩
    exact fun x hx => (hle x u).1 (hu hx)
  haveI := Continuidad.arq_de_completo hC
  refine ⟨fun a b ha => ?_, ?_⟩
  · obtain ⟨n, hn⟩ := Archimedean.arch b ((hp a).2 ha)
    exact ⟨n, (hle _ _).1 hn⟩
  obtain ⟨hc, f, hf, hfo⟩ := Continuidad.real_de_completo hC
  exact ⟨hc, f, hf, fun x y => (hle x y).symm.trans (hfo x y)⟩

end

end Carta

/-- **En ventanas, en todo nivel.** En una ventana generada de altura ≥ 4 con tres puntos por recta,
con AxO1 y AxO2, la carta del plano existe sin más hipótesis, y en ella Arquímedes da un cuerpo
dentro de `ℝ` y Dedekind da `ℝ`. -/
theorem continuidad_en_ventana {Ω : α} (hg : Generada o Ω) (h3 : TresPuntos o Ω)
    (h4 : v o + 4 ≤ v Ω) (hπ : Pla o π) (hπΩ : π ≤ Ω) (hh : Rec o h) (hhπ : h ≤ π)
    (h1 : AxO1 S) (h2 : AxO2 S) (C : Carta.Coord o π h O E) :
    ∃ H : Carta o π h,
      (Carta.Arq S H C → letI := H.anillo C; (∀ x y : Carta.Lin o π h O E, x * y = y * x) ∧
        ∃ f : Carta.Lin o π h O E →+* ℝ, Function.Injective f ∧
          ∀ x y, Carta.Le S H C x y ↔ f x ≤ f y) ∧
      (Carta.Completa S H C → letI := H.anillo C; (∀ x y : Carta.Lin o π h O E, x * y = y * x) ∧
        ∃ f : Carta.Lin o π h O E →+* ℝ, Function.Bijective f ∧
          ∀ x y, Carta.Le S H C x y ↔ f x ≤ f y) := by
  have H := Carta.de_puntos hπ hh hhπ (desPl_de_ventana hg h3 h4 hπ hπΩ) ⟨O, C.hO⟩
    (infinitas_de_orden hg h3 hπΩ h1 8)
  exact ⟨H, fun hA => Carta.campo_de_arq h1 h2 H C hA,
    fun hD => (Carta.real_de_completa h1 h2 H C hD).2⟩

end HilbertIIIV
