import OrdenFinal.Modelos
import Transitividad.Modelo

/-!
# El orden es local: se transporta por isomorfismos de los conjuntos superiores

AxO1, AxO2 y los axiomas II.1–II.4 hablan solo de objetos por encima de un fondo. Por eso:

* `AxO1_iso`, `AxO2_iso`: un isomorfismo de orden que respeta el nivel transporta AxO1 y AxO2.
* `afin_arriba`, `dosH_arriba`: en `Af K` y en `Dos K`, **todo** subespacio conmensurable que
  contiene a un objeto del modelo es un objeto del modelo. El conjunto superior de un fondo es el
  mismo que en `Lin K`, y las intersecciones de objetos por encima del fondo son las de `Lin K`.
  Así `Af K` y `Dos K` tienen, sobre cada fondo, exactamente la geometría de `Lin K`.
-/

set_option linter.unusedSectionVars false

namespace OrdenFinal

open Orden Resto Resto.Valuado Dimz Dimz.Sato

section Iso

variable {α β : Type*} [Lattice α] [Valuado α] [Lattice β] [Valuado β] (φ : α ≃o β)
  (hv : ∀ x, v (φ x) = v x)
include hv

theorem pto_iso {o X : α} : Pto (φ o) (φ X) ↔ Pto o X := by
  unfold Pto; rw [φ.le_iff_le, hv, hv]

theorem rec_iso {o X : α} : Rec (φ o) (φ X) ↔ Rec o X := by
  unfold Rec; rw [φ.le_iff_le, hv, hv]

theorem pla_iso {o X : α} : Pla (φ o) (φ X) ↔ Pla o X := by
  unfold Pla; rw [φ.le_iff_le, hv, hv]

theorem ptos_iso {o ℓ X : α} : φ X ∈ Ptos (φ o) (φ ℓ) ↔ X ∈ Ptos o ℓ := by
  unfold Ptos; simp only [Set.mem_setOf_eq]; rw [pto_iso φ hv, φ.le_iff_le]

/-- **AxO1 se transporta por un isomorfismo que respeta el nivel.** -/
theorem AxO1_iso {S : β → β → β → β → Prop} (h : AxO1 S) :
    AxO1 (fun a b c d => S (φ a) (φ b) (φ c) (φ d)) := by
  intro o ℓ hℓ
  have hs := h (φ o) (φ ℓ) ((rec_iso φ hv).2 hℓ)
  have hc := Sep.comap hs φ (fun X hX => (ptos_iso φ hv).2 hX)
    (fun X _ Y _ e => φ.injective e)
    (fun Y hY => ⟨φ.symm Y, (ptos_iso φ hv).1 (by rwa [φ.apply_symm_apply]), φ.apply_symm_apply Y⟩)
  convert hc using 1
  funext a b c d
  apply propext
  unfold SepEn
  constructor
  · rintro ⟨h0, ha, hb, hc', hd⟩
    exact ⟨ha, hb, hc', hd, h0, (ptos_iso φ hv).2 ha, (ptos_iso φ hv).2 hb, (ptos_iso φ hv).2 hc',
      (ptos_iso φ hv).2 hd⟩
  · rintro ⟨ha, hb, hc', hd, h0, -⟩
    exact ⟨h0, ha, hb, hc', hd⟩

/-- **AxO2 se transporta por un isomorfismo que respeta el nivel.** -/
theorem AxO2_iso {S : β → β → β → β → Prop} (h : AxO2 S) :
    AxO2 (fun a b c d => S (φ a) (φ b) (φ c) (φ d)) := by
  intro o P ℓ m Z hP hℓ hm hℓP hmP hZ hZP hZℓ hZm a b c d hs
  obtain ⟨h0, ha, hb, hc, hd⟩ := hs
  have := h (φ o) (φ P) (φ ℓ) (φ m) (φ Z) ((pla_iso φ hv).2 hP) ((rec_iso φ hv).2 hℓ)
    ((rec_iso φ hv).2 hm) (φ.le_iff_le.2 hℓP) (φ.le_iff_le.2 hmP) ((pto_iso φ hv).2 hZ)
    (φ.le_iff_le.2 hZP) (fun e => hZℓ (φ.le_iff_le.1 e)) (fun e => hZm (φ.le_iff_le.1 e))
    (φ a) (φ b) (φ c) (φ d)
    ⟨h0, (ptos_iso φ hv).2 ha, (ptos_iso φ hv).2 hb, (ptos_iso φ hv).2 hc, (ptos_iso φ hv).2 hd⟩
  simp only [← map_sup, ← map_inf] at this
  obtain ⟨h1, h2, h3, h4, h5⟩ := this
  exact ⟨h1, (ptos_iso φ hv).1 h2, (ptos_iso φ hv).1 h3, (ptos_iso φ hv).1 h4,
    (ptos_iso φ hv).1 h5⟩

end Iso

section Afin

variable {K : Type*} [Field K]

/-- **En `Af K` el conjunto superior de un objeto es el de `Lin K`.** -/
theorem afin_arriba {o W : Submodule K (ℤ →₀ K)} (ho : EsAfin o) (hW : Conm W) (h : o ≤ W) :
    EsAfin W := by
  obtain ⟨-, f, hf, hf0⟩ := ho
  exact ⟨hW, f, h hf, hf0⟩

/-- Las intersecciones por encima de un objeto de `Af K` están en `Af K`. -/
theorem afin_inf {o W W' : Submodule K (ℤ →₀ K)} (ho : EsAfin o) (hW : Conm W) (hW' : Conm W')
    (h : o ≤ W) (h' : o ≤ W') : EsAfin (W ⊓ W') :=
  afin_arriba ho (conm_inf K hW hW') (le_inf h h')

/-- **En `Dos K` el conjunto superior de un objeto es el de `Lin K`.** -/
theorem dosH_arriba {o W : Submodule K (ℤ →₀ K)} (ho : EsDosH o) (hW : Conm W) (h : o ≤ W) :
    EsDosH W := by
  obtain ⟨-, f, hf, hf0, hf1⟩ := ho
  exact ⟨hW, f, h hf, hf0, hf1⟩

theorem dosH_inf {o W W' : Submodule K (ℤ →₀ K)} (ho : EsDosH o) (hW : Conm W) (hW' : Conm W')
    (h : o ≤ W) (h' : o ≤ W') : EsDosH (W ⊓ W') :=
  dosH_arriba ho (conm_inf K hW hW') (le_inf h h')

end Afin

end OrdenFinal
