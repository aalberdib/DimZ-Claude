import OrdenFondos.Local

/-!
# Traer una separación compatible por una inmersión, sobre un solo fondo

`ι` conserva y refleja el orden por encima de `o`, conserva las diferencias de nivel, y toda recta
sobre `o` con tres puntos va a dar a la recta completa. Entonces la separación traída por `ι` cumple
(O1) y (O2) sobre el fondo `o`. No se pide nada de los demás fondos.
-/

set_option linter.style.longLine false

namespace OrdenFondos.SinCoh

open Orden OrdenFinal Resto Resto.Valuado

variable {α β : Type*} [Lattice α] [Valuado α] [Lattice β] [Valuado β]

/-- Inmersión por encima del fondo `o`. -/
structure Inm (o : α) (ι : α → β) : Prop where
  le : ∀ X Y : α, o ≤ X → o ≤ Y → (ι X ≤ ι Y ↔ X ≤ Y)
  niv : ∀ X : α, o ≤ X → v (ι X) = v (ι o) + (v X - v o)
  llena : ∀ ℓ : α, Rec o ℓ → ∀ a ∈ Ptos o ℓ, ∀ b ∈ Ptos o ℓ, ∀ c ∈ Ptos o ℓ, a ≠ b → a ≠ c → b ≠ c →
    ∀ Y : β, Pto (ι o) Y → Y ≤ ι ℓ → ∃ X ∈ Ptos o ℓ, ι X = Y

namespace Inm

variable {o : α} {ι : α → β} (h : Inm o ι)
include h

theorem inj {X Y : α} (hX : o ≤ X) (hY : o ≤ Y) (e : ι X = ι Y) : X = Y :=
  le_antisymm ((h.le X Y hX hY).1 e.le) ((h.le Y X hY hX).1 e.ge)

theorem pto {X : α} (hX : Pto o X) : Pto (ι o) (ι X) :=
  ⟨(h.le o X le_rfl hX.1).2 hX.1, by rw [h.niv X hX.1, hX.2]; ring⟩

theorem recta {X : α} (hX : Rec o X) : Rec (ι o) (ι X) :=
  ⟨(h.le o X le_rfl hX.1).2 hX.1, by rw [h.niv X hX.1, hX.2]; ring⟩

theorem pla {X : α} (hX : Pla o X) : Pla (ι o) (ι X) :=
  ⟨(h.le o X le_rfl hX.1).2 hX.1, by rw [h.niv X hX.1, hX.2]; ring⟩

theorem ptos {ℓ X : α} (hℓ : Rec o ℓ) (hX : X ∈ Ptos o ℓ) : ι X ∈ Ptos (ι o) (ι ℓ) :=
  ⟨h.pto hX.1, (h.le X ℓ hX.1.1 hℓ.1).2 hX.2⟩

theorem ssup {X Y : α} (hX : Pto o X) (hY : Pto o Y) (hne : X ≠ Y) : ι (X ⊔ Y) = ι X ⊔ ι Y := by
  have hr := (pto_inf hX hY hne).2
  have hr' := (pto_inf (h.pto hX) (h.pto hY) fun e => hne (h.inj hX.1 hY.1 e)).2
  refine (rec_eq hr' (h.recta hr) (sup_le ?_ ?_)).symm
  · exact (h.le _ _ hX.1 hr.1).2 le_sup_left
  · exact (h.le _ _ hY.1 hr.1).2 le_sup_right

theorem iinf' {P k m : α} (hP : Pla o P) (hk : Rec o k) (hm : Rec o m) (hkP : k ≤ P) (hmP : m ≤ P)
    (hne : k ≠ m) : ι (k ⊓ m) = ι k ⊓ ι m := by
  have hp := corte hP hk hm hkP hmP hne
  have hp' := corte (h.pla hP) (h.recta hk) (h.recta hm) ((h.le _ _ hk.1 hP.1).2 hkP)
    ((h.le _ _ hm.1 hP.1).2 hmP) fun e => hne (h.inj hk.1 hm.1 e)
  refine pto_eq (h.pto hp) hp' (le_inf ?_ ?_)
  · exact (h.le _ _ hp.1 hk.1).2 inf_le_left
  · exact (h.le _ _ hp.1 hm.1).2 inf_le_right

theorem sep {S : β → β → β → β → Prop} {ℓ a b c d : α} (hℓ : Rec o ℓ) :
    SepEn (fun a b c d => S (ι a) (ι b) (ι c) (ι d)) o ℓ a b c d ↔
      a ∈ Ptos o ℓ ∧ b ∈ Ptos o ℓ ∧ c ∈ Ptos o ℓ ∧ d ∈ Ptos o ℓ ∧
        SepEn S (ι o) (ι ℓ) (ι a) (ι b) (ι c) (ι d) :=
  ⟨fun ⟨hs, ha, hb, hc, hd⟩ => ⟨ha, hb, hc, hd, hs, h.ptos hℓ ha, h.ptos hℓ hb, h.ptos hℓ hc,
    h.ptos hℓ hd⟩, fun ⟨ha, hb, hc, hd, hs⟩ => ⟨hs.1, ha, hb, hc, hd⟩⟩

/-- **(O1) se trae por la inmersión.** -/
theorem O1 {S : β → β → β → β → Prop} (hS : AxO1 S) :
    O1Fondo (fun a b c d => S (ι a) (ι b) (ι c) (ι d)) o := by
  intro ℓ hℓ
  have T := hS _ _ (h.recta hℓ)
  have ne : ∀ {X Y : α}, X ∈ Ptos o ℓ → Y ∈ Ptos o ℓ → X ≠ Y → ι X ≠ ι Y :=
    fun hX hY hne e => hne (h.inj hX.1.1 hY.1.1 e)
  constructor
  · intro a b c d hs; exact ⟨hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2⟩
  · intro a b c d hs
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := T.dist ((h.sep hℓ).1 hs).2.2.2.2
    have n : ∀ {X Y : α}, ι X ≠ ι Y → X ≠ Y := fun h e => h (congrArg ι e)
    exact ⟨n h1, n h2, n h3, n h4, n h5, n h6⟩
  · intro a b c d hs
    obtain ⟨ha, hb, hc, hd, hs⟩ := (h.sep hℓ).1 hs
    exact (h.sep hℓ).2 ⟨hb, ha, hc, hd, T.simA hs⟩
  · intro a b c d hs
    obtain ⟨ha, hb, hc, hd, hs⟩ := (h.sep hℓ).1 hs
    exact (h.sep hℓ).2 ⟨hc, hd, ha, hb, T.simC hs⟩
  · intro a b c d hs hs'
    exact T.excl ((h.sep hℓ).1 hs).2.2.2.2 ((h.sep hℓ).1 hs').2.2.2.2
  · intro a b c d ha hb hc hd h1 h2 h3 h4 h5 h6
    rcases T.tot (h.ptos hℓ ha) (h.ptos hℓ hb) (h.ptos hℓ hc) (h.ptos hℓ hd) (ne ha hb h1)
      (ne ha hc h2) (ne ha hd h3) (ne hb hc h4) (ne hb hd h5) (ne hc hd h6) with hs | hs | hs
    · exact Or.inl ((h.sep hℓ).2 ⟨ha, hb, hc, hd, hs⟩)
    · exact Or.inr (Or.inl ((h.sep hℓ).2 ⟨ha, hc, hb, hd, hs⟩))
    · exact Or.inr (Or.inr ((h.sep hℓ).2 ⟨ha, hd, hb, hc, hs⟩))
  · intro a b c d e hs hs'
    obtain ⟨ha, hb, hc, hd, hs⟩ := (h.sep hℓ).1 hs
    obtain ⟨-, -, -, he, hs'⟩ := (h.sep hℓ).1 hs'
    exact (h.sep hℓ).2 ⟨ha, hb, hd, he, T.trans hs hs'⟩
  · intro a b c ha hb hc h1 h2 h3
    obtain ⟨Y, hY⟩ := T.ext (h.ptos hℓ ha) (h.ptos hℓ hb) (h.ptos hℓ hc) (ne ha hb h1)
      (ne ha hc h2) (ne hb hc h3)
    obtain ⟨X, hX, rfl⟩ := h.llena ℓ hℓ a ha b hb c hc h1 h2 h3 Y hY.2.2.2.2.1 hY.2.2.2.2.2
    exact ⟨X, (h.sep hℓ).2 ⟨ha, hb, hc, hX, hY⟩⟩

/-- **(O2) se trae por la inmersión.** -/
theorem O2 {S : β → β → β → β → Prop} (hS : AxO2 S) :
    O2Fondo (fun a b c d => S (ι a) (ι b) (ι c) (ι d)) o := by
  intro P ℓ m Z hP hℓ hm hℓP hmP hZ hZP hZℓ hZm a b c d hs
  obtain ⟨ha, hb, hc, hd, hs⟩ := (h.sep hℓ).1 hs
  have key : ∀ {X : α}, X ∈ Ptos o ℓ → ι ((Z ⊔ X) ⊓ m) = (ι Z ⊔ ι X) ⊓ ι m := by
    intro X hX
    have hne : Z ≠ X := fun e => hZℓ (e ▸ hX.2)
    have hk := (pto_inf hZ hX.1 hne).2
    rw [h.iinf' hP hk hm (sup_le hZP (hX.2.trans hℓP)) hmP fun e => hZm (e ▸ le_sup_left),
      h.ssup hZ hX.1 hne]
  have p := fun {X} (hX : X ∈ Ptos o ℓ) => proy_pto hP hℓ hm hℓP hmP hZ hZP hZℓ hZm hX
  refine (h.sep hm).2 ⟨p ha, p hb, p hc, p hd, ?_⟩
  rw [key ha, key hb, key hc, key hd]
  exact hS _ _ _ _ _ (h.pla hP) (h.recta hℓ) (h.recta hm) ((h.le _ _ hℓ.1 hP.1).2 hℓP)
    ((h.le _ _ hm.1 hP.1).2 hmP) (h.pto hZ) ((h.le _ _ hZ.1 hP.1).2 hZP)
    (fun e => hZℓ ((h.le _ _ hZ.1 hℓ.1).1 e)) (fun e => hZm ((h.le _ _ hZ.1 hm.1).1 e)) _ _ _ _ hs

end Inm

end OrdenFondos.SinCoh
