import AnillosFondos.Ventana
import AnillosFondos.Global
import OrdenCongruenciaKn.Espacio

/-!
# Un solo anillo, una sola respuesta para la igualdad métrica del espacio

Marco: un retículo valuado `α` (el de `OrdenCongruenciaKn`) y una separación `R` con AxO1 y AxO2.

* `coord_Kc`: la ventana de un espacio afín `S : EspAf o Ω I` es el retículo de subespacios de `Kⁿ⁺¹`,
  con `K = Kc S C` su anillo de coordenadas.
* `anillo_Kc`: si la ventana está coordenada por `D` (`Coord D N o Ω`), `Kc S C ≅ D`.
* `espacio_III_anillo`: la ventana admite igualdad métrica del espacio si y solo si `D` es conmutativo y
  pitagórico.
* `misma_respuesta`: dos espacios afines con anillos isomorfos admiten los dos, o ninguno, igualdad
  métrica del espacio.
* `todas_o_ninguna`: si un anillo `K` coordena todas las ventanas generadas (la conclusión de
  `anillo_del_modelo`, leída en `α`), entonces o todos los espacios afines del modelo, sobre cualquier
  fondo y en cualquier nivel, admiten igualdad métrica del espacio, o ninguno.
* `todas_o_ninguna_solape`: lo mismo para dos espacios afines cualesquiera, si la ventana
  `[o₁ ⊓ o₂, Ω₁ ⊔ Ω₂]` que los contiene es generada y tiene tres puntos por recta.
* `tres_de_grueso`, `todas_o_ninguna_grueso`: en un modelo grueso (`Grueso`, con el nivel `v`) toda
  ventana tiene tres puntos por recta, así que basta con que `[o₁ ⊓ o₂, Ω₁ ⊔ Ω₂]` sea generada.

En cualquier nivel, también negativo. No se agrega ningún axioma.
-/

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false

namespace AnillosFondos

open Module Resto Resto.Valuado HilbertIIIV Orden Congruencia

universe u

variable {α : Type u} [Lattice α] [Valuado α] {R : α → α → α → α → Prop} {o Ω I O E : α}

/-- **La ventana de un espacio afín es el retículo de subespacios de `Kⁿ⁺¹`**, con `K` su anillo de
coordenadas. -/
theorem coord_Kc (S : EspAf o Ω I) (C : Carta.Coord o Ω I O E) {n : ℕ} (hn : v Ω = v o + 1 + n) :
    Coord (Kc S C) (n + 1) o Ω := by
  obtain ⟨hf, hd⟩ := EspAf.dim_total (S := S) (C := C) hn
  refine ⟨(S.isoTotal C).trans (Submodule.orderIsoMapComap (LinearEquiv.ofFinrankEq _ _ ?_))⟩
  rw [Module.finrank_prod, finrank_self, hd, finrank_fin_fun, add_comm]

/-- **El anillo de coordenadas de un espacio afín es el anillo de su ventana.** -/
theorem anillo_Kc (S : EspAf o Ω I) (C : Carta.Coord o Ω I O E) {D : Type*} [DivisionRing D]
    {N : ℕ} (h : Coord D N o Ω) : Nonempty (Kc S C ≃+* D) := by
  obtain ⟨n, hn2, hn, -, -⟩ := S.hay_base C
  exact (coord_Kc S C hn).unico h (by omega)

/-- **Igualdad métrica del espacio según el anillo de la ventana.** Si la ventana de `S` está coordenada
por `D`, admite igualdad métrica del espacio (III.1–III.5) si y solo si `D` es conmutativo y
pitagórico. -/
theorem espacio_III_anillo (S : EspAf o Ω I) (h1 : AxO1 R) (h2 : AxO2 R) {D : Type*}
    [DivisionRing D] {N : ℕ} (h : Coord D N o Ω) :
    TieneIIIE (EntreP R o Ω I) (PlP o Ω I) ↔ (∀ s t : D, s * t = t * s) ∧ Pitagorico D := by
  obtain ⟨O, E, C⟩ := S.hay_coord
  obtain ⟨f⟩ := anillo_Kc S C h
  rw [S.espacio_III C h1 h2]
  have := pitagorico_iso f
  exact and_congr this.1 this.2

/-- **Mismo anillo, misma respuesta.** Dos espacios afines del modelo, sobre fondos cualesquiera, con
anillos isomorfos: o los dos admiten igualdad métrica del espacio, o ninguno. -/
theorem misma_respuesta {o₁ Ω₁ I₁ o₂ Ω₂ I₂ : α} (S₁ : EspAf o₁ Ω₁ I₁) (S₂ : EspAf o₂ Ω₂ I₂)
    (h1 : AxO1 R) (h2 : AxO2 R) {D₁ D₂ : Type*} [DivisionRing D₁] [DivisionRing D₂] {N₁ N₂ : ℕ}
    (c₁ : Coord D₁ N₁ o₁ Ω₁) (c₂ : Coord D₂ N₂ o₂ Ω₂) (f : D₁ ≃+* D₂) :
    TieneIIIE (EntreP R o₁ Ω₁ I₁) (PlP o₁ Ω₁ I₁) ↔ TieneIIIE (EntreP R o₂ Ω₂ I₂) (PlP o₂ Ω₂ I₂) := by
  rw [espacio_III_anillo S₁ h1 h2 c₁, espacio_III_anillo S₂ h1 h2 c₂]
  have := pitagorico_iso f
  exact and_congr this.1 this.2

/-- **Todas o ninguna.** Si un mismo anillo `K` coordena todas las ventanas generadas del modelo, sobre
cualquier fondo y de cualquier altura (la forma de `anillo_del_modelo`), entonces dos espacios afines
cualesquiera del modelo admiten los dos igualdad métrica del espacio, o ninguno; y la admiten si y solo
si `K` es conmutativo y pitagórico. -/
theorem todas_o_ninguna {K : Type*} [DivisionRing K]
    (hK : ∀ (o Ω : α) (N : ℕ), o ≤ Ω → v Ω = v o + N → Generada o Ω → Coord K N o Ω)
    (h1 : AxO1 R) (h2 : AxO2 R) {o₁ Ω₁ I₁ o₂ Ω₂ I₂ : α} (S₁ : EspAf o₁ Ω₁ I₁)
    (S₂ : EspAf o₂ Ω₂ I₂) :
    (TieneIIIE (EntreP R o₁ Ω₁ I₁) (PlP o₁ Ω₁ I₁) ↔ TieneIIIE (EntreP R o₂ Ω₂ I₂) (PlP o₂ Ω₂ I₂)) ∧
    (TieneIIIE (EntreP R o₁ Ω₁ I₁) (PlP o₁ Ω₁ I₁) ↔ (∀ s t : K, s * t = t * s) ∧ Pitagorico K) := by
  have c : ∀ {o Ω I : α}, EspAf o Ω I → Coord K (v Ω - v o).toNat o Ω := fun {o Ω I} S => by
    have := S.alt
    exact hK o Ω _ (S.oI.trans S.hI) (by omega) S.gen
  exact ⟨misma_respuesta S₁ S₂ h1 h2 (c S₁) (c S₂) (RingEquiv.refl K),
    espacio_III_anillo S₁ h1 h2 (c S₁)⟩

/-- **Todas o ninguna, por solape.** Dos espacios afines cuya ventana común `[o₁ ⊓ o₂, Ω₁ ⊔ Ω₂]` es
generada y tiene tres puntos por recta tienen el mismo anillo, así que admiten los dos igualdad métrica
del espacio, o ninguno. -/
theorem todas_o_ninguna_solape (h1 : AxO1 R) (h2 : AxO2 R) {o₁ Ω₁ I₁ o₂ Ω₂ I₂ : α}
    (S₁ : EspAf o₁ Ω₁ I₁) (S₂ : EspAf o₂ Ω₂ I₂) (hg : Generada (o₁ ⊓ o₂) (Ω₁ ⊔ Ω₂))
    (ht : TresPuntos (o₁ ⊓ o₂) (Ω₁ ⊔ Ω₂)) :
    TieneIIIE (EntreP R o₁ Ω₁ I₁) (PlP o₁ Ω₁ I₁) ↔ TieneIIIE (EntreP R o₂ Ω₂ I₂) (PlP o₂ Ω₂ I₂) := by
  have l₁ : o₁ ≤ Ω₁ := S₁.oI.trans S₁.hI
  have l₂ : o₂ ≤ Ω₂ := S₂.oI.trans S₂.hI
  have hle : o₁ ⊓ o₂ ≤ Ω₁ ⊔ Ω₂ := inf_le_left.trans (l₁.trans le_sup_left)
  have a₁ := S₁.alt
  have a₂ := S₂.alt
  have m₁ := v_mono (inf_le_left : o₁ ⊓ o₂ ≤ o₁)
  have m₂ := v_mono (inf_le_right : o₁ ⊓ o₂ ≤ o₂)
  have n₁ := v_mono (le_sup_left : Ω₁ ≤ Ω₁ ⊔ Ω₂)
  have n₂ := v_mono (le_sup_right : Ω₂ ≤ Ω₁ ⊔ Ω₂)
  by_cases h4 : v (o₁ ⊓ o₂) + 4 ≤ v (Ω₁ ⊔ Ω₂)
  · obtain ⟨K, _, hK⟩ := coord_de_ventana hle (N := (v (Ω₁ ⊔ Ω₂) - v (o₁ ⊓ o₂)).toNat) (by omega)
      (by omega) hg ht
    obtain ⟨M₁, q₁⟩ := hK.sub inf_le_left l₁ le_sup_left
    obtain ⟨M₂, q₂⟩ := hK.sub inf_le_right l₂ le_sup_right
    exact misma_respuesta S₁ S₂ h1 h2 q₁ q₂ (RingEquiv.refl K)
  · -- las dos ventanas son la misma
    have e₁ : o₁ ⊓ o₂ = o₁ := eq_of_le_v inf_le_left (by omega)
    have e₂ : o₁ ⊓ o₂ = o₂ := eq_of_le_v inf_le_right (by omega)
    have f₁ : Ω₁ = Ω₁ ⊔ Ω₂ := eq_of_le_v le_sup_left (by omega)
    have f₂ : Ω₂ = Ω₁ ⊔ Ω₂ := eq_of_le_v le_sup_right (by omega)
    obtain ⟨O, E, C⟩ := S₂.hay_coord
    obtain ⟨n, -, hn, -, -⟩ := S₂.hay_base C
    have c₂ := coord_Kc S₂ C hn
    have c₁ : Coord (Kc S₂ C) (n + 1) o₁ Ω₁ := by
      rw [← e₁, e₂, f₁, ← f₂]; exact c₂
    exact misma_respuesta S₁ S₂ h1 h2 c₁ c₂ (RingEquiv.refl _)

/-- En un modelo grueso, toda ventana tiene tres puntos por recta. -/
theorem tres_de_grueso (hG : Grueso (P := α) v) (o Ω : α) : TresPuntos o Ω :=
  fun a b ha hb _ _ hab => hG o a b ha hb hab

/-- **Todas o ninguna, en un modelo grueso.** Con separación compatible (AxO1, AxO2) en un modelo grueso,
dos espacios afines cuya ventana común `[o₁ ⊓ o₂, Ω₁ ⊔ Ω₂]` es generada tienen el mismo anillo, así que
admiten los dos igualdad métrica del espacio, o ninguno. -/
theorem todas_o_ninguna_grueso (hG : Grueso (P := α) v) (h1 : AxO1 R) (h2 : AxO2 R)
    {o₁ Ω₁ I₁ o₂ Ω₂ I₂ : α} (S₁ : EspAf o₁ Ω₁ I₁) (S₂ : EspAf o₂ Ω₂ I₂)
    (hg : Generada (o₁ ⊓ o₂) (Ω₁ ⊔ Ω₂)) :
    TieneIIIE (EntreP R o₁ Ω₁ I₁) (PlP o₁ Ω₁ I₁) ↔ TieneIIIE (EntreP R o₂ Ω₂ I₂) (PlP o₂ Ω₂ I₂) :=
  todas_o_ninguna_solape h1 h2 S₁ S₂ hg (tres_de_grueso hG _ _)

end AnillosFondos
