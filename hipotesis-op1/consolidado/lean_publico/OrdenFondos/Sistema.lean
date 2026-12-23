import OrdenFondos.Coherencia
import OrdenFinal.Rectas

/-!
# Las mismas dos ideas en un modelo cualquiera del sistema (también con pares sin `m`)

* `compatible_porFondoS`: una separación por fondo, cada una compatible sobre el suyo, da una
  separación compatible en el modelo.
* `CoherenteS`, `AxO2S_de_coherenteS`: coherencia entre niveles, leída sobre cada cota `L`; con
  (O1) implica (O2).
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace OrdenFondos

open Orden OrdenFinal Resto Resto.Valuado Hilbert Hilbert.EstructuraO

variable {P : Type*} [EstructuraO P] [ModularO P]

/-- La relación que sobre cada fondo `o` del modelo usa `T o`. -/
def porFondoS (T : P → P → P → P → P → Prop) (a b c d : P) : Prop :=
  ∃ o, o ≤ a ∧ o ≤ b ∧ δ a = δ o + 1 ∧ δ b = δ o + 1 ∧ a ≠ b ∧ T o a b c d

theorem sepEn_porFondoS {T : P → P → P → P → P → Prop} {L : P} {o ℓ a b c d : Arriba L} :
    SepEn (enArr (porFondoS T)) o ℓ a b c d ↔ a ≠ b ∧ SepEn (enArr (T o.1)) o ℓ a b c d := by
  constructor
  · rintro ⟨⟨o', ha', hb', hva, hvb, hne, ht⟩, ha, hb, hc, hd⟩
    have hne' : a ≠ b := fun e => hne (congrArg Subtype.val e)
    have hinf := (pto_inf ha.1 hb.1 hne').1
    have hglb : IsGLB {a.1, b.1} o.1 := hinf ▸ Arriba.isGLB_inf a b
    have hle : o' ≤ o.1 := le_glb hglb ha' hb'
    have hva2 : δ a.1 = δ o.1 + 1 := ha.1.2
    have : o' = o.1 := eq_of_le_of_δ hle (by omega)
    subst this
    exact ⟨hne', ht, ha, hb, hc, hd⟩
  · rintro ⟨hne, ht, ha, hb, hc, hd⟩
    exact ⟨⟨o.1, ha.1.1, hb.1.1, ha.1.2, hb.1.2, fun e => hne (Subtype.ext e), ht⟩, ha, hb, hc, hd⟩

/-- **En todo modelo del sistema, (O1) y (O2) no relacionan fondos distintos.** -/
theorem compatible_porFondoS {T : P → P → P → P → P → Prop}
    (h1 : ∀ (L : P) (o : Arriba L), O1Fondo (enArr (T o.1)) o)
    (h2 : ∀ (L : P) (o : Arriba L), O2Fondo (enArr (T o.1)) o) :
    AxO1S (porFondoS T) ∧ AxO2S (porFondoS T) := by
  have key : ∀ (L : P) (o ℓ : Arriba L), Rec o ℓ →
      SepEn (enArr (porFondoS T)) o ℓ = SepEn (enArr (T o.1)) o ℓ := by
    intro L o ℓ hℓ
    funext a b c d
    exact propext ⟨fun hs => (sepEn_porFondoS.1 hs).2,
      fun hs => sepEn_porFondoS.2 ⟨((h1 L o ℓ hℓ).dist hs).1, hs⟩⟩
  constructor
  · intro L o ℓ hℓ
    rw [key L o ℓ hℓ]; exact h1 L o ℓ hℓ
  · intro L o Q ℓ m Z hP hℓ hm hℓP hmP hZ hZP hZℓ hZm a b c d hs
    rw [key L o ℓ hℓ] at hs
    rw [key L o m hm]
    exact h2 L o Q ℓ m Z hP hℓ hm hℓP hmP hZ hZP hZℓ hZm a b c d hs

/-- Coherencia entre niveles en un modelo del sistema, sobre cada cota. -/
def CoherenteS (S : P → P → P → P → Prop) : Prop := ∀ L : P, Coherente (enArr (L := L) S)

/-- **(O1) y la coherencia implican (O2) en todo modelo del sistema.** -/
theorem AxO2S_de_coherenteS {S : P → P → P → P → Prop} (h1 : AxO1S S) (hc : CoherenteS S) :
    AxO2S S := fun L => AxO2_de_coherente (h1 L) (hc L)

/-- Si sobre toda cota `D ≡ 0`, la separación vacía es coherente. -/
theorem vacia_coherenteS : CoherenteS (P := P) (fun _ _ _ _ => False) := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h
  exact h.1.elim

end OrdenFondos

namespace OrdenFondos

open Orden Resto Resto.Valuado Dimz Dimz.Conglomerado Dimz.EstructuraConglomerado Hilbert.Puente

set_option warn.classDefReducibility false in
attribute [local instance] EstructuraConglomerado.congSetoid

section Escalon

variable {𝒞 : Type*} [EstructuraConglomerado 𝒞]

/-- Si `A u B` y `δ A < δ B`, hay `C` de nivel `δ A + 1` con `A u C` y `C u B`. -/
theorem u_intermedio {A B : 𝒞} (h : A ≤ᵤ B) (hlt : δ A < δ B) :
    ∃ C : 𝒞, δ C = δ A + 1 ∧ A ≤ᵤ C ∧ C ≤ᵤ B := by
  obtain ⟨-, D, hDδ, hDA, hDB, hDt⟩ := h
  have hC : δ (D (δ A + 1)) = δ A + 1 := hDδ _ (by omega) (by omega)
  refine ⟨D (δ A + 1), hC, prop14a (prop13a (hDt (δ A) le_rfl hlt)) hDA, ?_⟩
  refine ⟨by omega, D, fun i h1 h2 => hDδ i (by omega) h2, ?_, hDB,
    fun i h1 h2 => hDt i (by omega) h2⟩
  rw [hC]; exact cong_refl _

/-- **Todo modelo del sistema es escalonado sobre cada cota**: entre un fondo y un objeto mayor hay
un punto sobre el fondo. Sale de que `u` se forma con pasos de `t`. -/
theorem sistema_escalonado [Ax2O 𝒞] [Ax3O 𝒞] [Hilbert.ModularO (ClaseO 𝒞)] (L : ClaseO 𝒞) :
    Escalonado (Arriba L) := by
  rintro ⟨o, ho⟩ ⟨o', ho'⟩ h
  have hlt : o < o' := lt_of_le_of_ne h.le fun e => h.ne (Subtype.ext e)
  have hd := δ_lt_cociente hlt
  induction o using Quotient.inductionOn with
  | h A =>
  induction o' using Quotient.inductionOn with
  | h B =>
    obtain ⟨C, hC, hAC, hCB⟩ := u_intermedio (A := A) (B := B) hlt.le hd
    exact ⟨⟨⟦C⟧, ho.trans hAC⟩, ⟨hAC, hC⟩, hCB⟩

end Escalon

end OrdenFondos
