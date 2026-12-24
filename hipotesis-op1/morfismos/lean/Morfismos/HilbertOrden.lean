import Morfismos.Rigidez
import Hilbert.Generalizado
import Hilbert.Puente
import OrdenFinal.Finitud
import Orden.Pasch

/-!
# Lo que una incrustación conserva del grupo I de Hilbert y del orden

`Incl f s`: `f` conserva y refleja `≤`, traslada `δ` en `s` y conserva `⊔`. Una incrustación entre
modelos del sistema induce una entre los cocientes (`Incrustacion.incl`).

* `Incl.punto … cop`: puntos, rectas, planos, espacios, colinealidad y coplanaridad se conservan y
  se reflejan; `Incl.separa`: las ventanas generadas van a ventanas generadas.
* `retro_sep`, `AxO2_retro`: el orden se trae hacia atrás. El retroceso cumple todos los axiomas de
  separación salvo la densidad (`ext`), y AxO2.
-/

set_option linter.style.show false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Dimz.Morfismos

open Hilbert Hilbert.EstructuraO

section Uno

variable {P Q : Type*} [EstructuraO P] [EstructuraO Q]

/-- Incrustación entre cocientes. -/
structure Incl (f : P → Q) (s : ℤ) : Prop where
  le_iff : ∀ a b, a ≤ b ↔ f a ≤ f b
  nivel : ∀ a, δ (f a) = δ a + s
  sup : ∀ a b, f (a ⊔ b) = f a ⊔ f b

namespace Incl

variable {f : P → Q} {s : ℤ} (h : Incl f s)
include h

theorem punto (o p : P) : Hilbert.Punto o p ↔ Hilbert.Punto (f o) (f p) := by
  unfold Hilbert.Punto; rw [h.le_iff, h.nivel, h.nivel]
  constructor <;> rintro ⟨a, b⟩ <;> exact ⟨a, by omega⟩

theorem recta (o p : P) : Recta o p ↔ Recta (f o) (f p) := by
  unfold Recta; rw [h.le_iff, h.nivel, h.nivel]
  constructor <;> rintro ⟨a, b⟩ <;> exact ⟨a, by omega⟩

theorem plano (o p : P) : Plano o p ↔ Plano (f o) (f p) := by
  unfold Plano; rw [h.le_iff, h.nivel, h.nivel]
  constructor <;> rintro ⟨a, b⟩ <;> exact ⟨a, by omega⟩

theorem espacio (o : P) (n : ℕ) (Ω : P) : EspacioN o n Ω ↔ EspacioN (f o) n (f Ω) := by
  unfold EspacioN; rw [h.le_iff, h.nivel, h.nivel]
  constructor <;> rintro ⟨a, b⟩ <;> exact ⟨a, by omega⟩

theorem inj {a b : P} (e : f a = f b) : a = b :=
  le_antisymm ((h.le_iff _ _).2 e.le) ((h.le_iff _ _).2 e.ge)

/-- Tres puntos no colineales van a tres puntos no colineales, y recíprocamente. -/
theorem col [ModularO P] [ModularO Q] {o p q x : P} (hp : Hilbert.Punto o p) (hq : Hilbert.Punto o q)
    (hx : Hilbert.Punto o x) (hne : p ≠ q) :
    ColSobre o p q x ↔ ColSobre (f o) (f p) (f q) (f x) := by
  constructor
  · rintro ⟨r, hr, h1, h2, h3⟩
    exact ⟨f r, (h.recta _ _).1 hr, (h.le_iff _ _).1 h1, (h.le_iff _ _).1 h2, (h.le_iff _ _).1 h3⟩
  · rintro ⟨r, hr, h1, h2, h3⟩
    have k := GI1 hp hq hne
    have hne' : f p ≠ f q := fun e => hne (h.inj e)
    have e : r = f p ⊔ f q := GI2 ((h.punto _ _).1 hp) ((h.punto _ _).1 hq) hne' hr h1 h2
    refine ⟨p ⊔ q, k.1, k.2.1, k.2.2, (h.le_iff _ _).2 ?_⟩
    rw [h.sup, ← e]; exact h3

/-- **Las ventanas generadas van a ventanas generadas.** -/
theorem separa [ModularO P] {o Ω : P} (ho : o ≤ Ω) (hΩ : Separa o Ω) : Separa (f o) (f Ω) := by
  have key : ∀ n : ℕ, ∀ x, o ≤ x → x ≤ Ω → δ Ω - δ x = n → Separa (f o) (f x) →
      Separa (f o) (f Ω) := by
    intro n
    induction n with
    | zero =>
      intro x hox hx hn hs
      have : x = Ω := eq_of_le_of_δ hx (by push_cast at hn; omega)
      exact this ▸ hs
    | succ n ih =>
      intro x hox hx hn hs
      have hne : x ≠ Ω := by rintro rfl; push_cast at hn; omega
      obtain ⟨q, hq, hqΩ, hqx⟩ := hΩ x hox hx hne
      refine ih (x ⊔ q) (hox.trans le_sup_left) (sup_le hx hqΩ) ?_ ?_
      · rw [δ_sup_punto hq hox hqx]; push_cast at hn; omega
      · rw [h.sup]
        exact separa_sup hs ((h.le_iff _ _).1 hox) ((h.punto _ _).1 hq)
  have := δ_mono ho
  exact key (δ Ω - δ o).toNat o le_rfl ho (by omega) (separa_fondo _)

end Incl
end Uno

/-! ## De los modelos a los cocientes -/

section Puente

open Dimz.EstructuraConglomerado Hilbert.Puente

variable {𝒞 𝒜 : Type*} [EstructuraConglomerado 𝒞] [EstructuraConglomerado 𝒜]
  [Ax2O 𝒞] [Ax3O 𝒞] [EstructuraConglomerado.ModularO 𝒞] [Ax2O 𝒜] [Ax3O 𝒜]
  [EstructuraConglomerado.ModularO 𝒜]

/-- La aplicación entre cocientes que induce una c-función. -/
def mapC (φ : 𝒞 → 𝒜) (h : EsC φ) : ClaseO 𝒞 → ClaseO 𝒜 :=
  Quotient.map' φ fun _ _ e => h _ _ e

/-- **Una incrustación induce una incrustación entre los cocientes.** -/
theorem Incrustacion.incl (h5 : Ax5i 𝒞) {φ : 𝒞 → 𝒜} (h : Incrustacion φ) :
    ∃ s, Incl (mapC φ h.esC) s := by
  obtain ⟨s, hs, hu, -, -, hA, -⟩ := h.conserva h5
  refine ⟨s, fun a b => ?_, fun a => ?_, fun a b => ?_⟩
  · induction a using Quotient.inductionOn; induction b using Quotient.inductionOn
    exact hu _ _
  · induction a using Quotient.inductionOn
    exact hs _
  · induction a using Quotient.inductionOn; induction b using Quotient.inductionOn
    exact mk_eq.2 (hA _ _)

end Puente

/-! ## El orden se trae hacia atrás -/

section Orden

open Orden Resto Resto.Valuado

variable {α β : Type*} [Lattice α] [Valuado α] [Lattice β] [Valuado β] {f : α → β} {s : ℤ}

/-- Incrustación de retículos con nivel (las secciones `𝒞_{≥L}` de un modelo). -/
structure InclR (f : α → β) (s : ℤ) : Prop where
  le_iff : ∀ a b, a ≤ b ↔ f a ≤ f b
  nivel : ∀ a, v (f a) = v a + s
  sup : ∀ a b, f (a ⊔ b) = f a ⊔ f b
  inf : ∀ a b, f (a ⊓ b) = f a ⊓ f b

namespace InclR

variable (h : InclR f s)
include h

theorem inj {a b : α} (e : f a = f b) : a = b :=
  le_antisymm ((h.le_iff _ _).2 e.le) ((h.le_iff _ _).2 e.ge)

theorem pto (o x : α) : Pto (f o) (f x) ↔ Pto o x := by
  unfold Pto; rw [← h.le_iff, h.nivel, h.nivel]
  constructor <;> rintro ⟨a, b⟩ <;> exact ⟨a, by omega⟩

theorem recta (o x : α) : Rec (f o) (f x) ↔ Rec o x := by
  unfold Rec; rw [← h.le_iff, h.nivel, h.nivel]
  constructor <;> rintro ⟨a, b⟩ <;> exact ⟨a, by omega⟩

theorem pla (o x : α) : Pla (f o) (f x) ↔ Pla o x := by
  unfold Pla; rw [← h.le_iff, h.nivel, h.nivel]
  constructor <;> rintro ⟨a, b⟩ <;> exact ⟨a, by omega⟩

theorem ptos (o l x : α) : f x ∈ Ptos (f o) (f l) ↔ x ∈ Ptos o l := by
  show Pto _ _ ∧ _ ↔ Pto _ _ ∧ _
  rw [h.pto, ← h.le_iff]

/-- La separación que se trae por `f`. -/
def retro (f : α → β) (S : β → β → β → β → Prop) (a b c d : α) : Prop := S (f a) (f b) (f c) (f d)

omit h in
theorem _root_.Dimz.Morfismos.retro_def (f : α → β) (S : β → β → β → β → Prop) (a b c d : α) :
    InclR.retro f S a b c d ↔ S (f a) (f b) (f c) (f d) := Iff.rfl

theorem sepEn (S : β → β → β → β → Prop) (o l a b c d : α) :
    SepEn (retro f S) o l a b c d ↔ SepEn S (f o) (f l) (f a) (f b) (f c) (f d) := by
  unfold SepEn; rw [h.ptos, h.ptos, h.ptos, h.ptos]; rfl

/-- **AxO2 se conserva hacia atrás, sin ninguna condición más.** -/
theorem AxO2_retro {S : β → β → β → β → Prop} (hS : AxO2 S) : AxO2 (retro f S) := by
  intro o P l m Z hP hl hm hlP hmP hZ hZP hZl hZm a b c d hs
  rw [h.sepEn] at hs ⊢
  simp only [h.sup, h.inf]
  exact hS (f o) (f P) (f l) (f m) (f Z) ((h.pla _ _).2 hP) ((h.recta _ _).2 hl) ((h.recta _ _).2 hm)
    ((h.le_iff _ _).1 hlP) ((h.le_iff _ _).1 hmP) ((h.pto _ _).2 hZ) ((h.le_iff _ _).1 hZP)
    (fun e => hZl ((h.le_iff _ _).2 e)) (fun e => hZm ((h.le_iff _ _).2 e)) _ _ _ _ hs

/-- **AxO1 hacia atrás.** Todos los axiomas de separación pasan salvo el de densidad; el retroceso
cumple AxO1 si y solo si cumple el de densidad en cada recta. -/
theorem AxO1_retro {S : β → β → β → β → Prop} (hS : AxO1 S) :
    AxO1 (retro f S) ↔ ∀ o l : α, Rec o l → ∀ a b c, a ∈ Ptos o l → b ∈ Ptos o l → c ∈ Ptos o l →
      a ≠ b → a ≠ c → b ≠ c → ∃ d ∈ Ptos o l, S (f a) (f b) (f c) (f d) := by
  constructor
  · intro H o l hl a b c ha hb hc h1 h2 h3
    obtain ⟨d, hd⟩ := (H o l hl).ext ha hb hc h1 h2 h3
    exact ⟨d, hd.2.2.2.2, hd.1⟩
  · intro H o l hl
    have hs := hS (f o) (f l) ((h.recta _ _).2 hl)
    have m := fun x => (h.ptos o l x).2
    refine ⟨fun k => k.2, fun {a b c d} k => ?_, fun k => ?_, fun k => ?_, fun k k' => ?_,
      fun {a b c d} ha hb hc hd h1 h2 h3 h4 h5 h6 => ?_, fun k k' => ?_,
      fun {a b c} ha hb hc h1 h2 h3 => ?_⟩
    · obtain ⟨p1, p2, p3, p4, p5, p6⟩ := hs.dist ((h.sepEn S _ _ _ _ _ _).1 k)
      exact ⟨fun e => p1 (e ▸ rfl), fun e => p2 (e ▸ rfl), fun e => p3 (e ▸ rfl),
        fun e => p4 (e ▸ rfl), fun e => p5 (e ▸ rfl), fun e => p6 (e ▸ rfl)⟩
    · exact (h.sepEn S _ _ _ _ _ _).2 (hs.simA ((h.sepEn S _ _ _ _ _ _).1 k))
    · exact (h.sepEn S _ _ _ _ _ _).2 (hs.simC ((h.sepEn S _ _ _ _ _ _).1 k))
    · exact hs.excl ((h.sepEn S _ _ _ _ _ _).1 k) ((h.sepEn S _ _ _ _ _ _).1 k')
    · have i := fun {x y : α} (e : x ≠ y) => (fun e' => e (h.inj e') : f x ≠ f y)
      rcases hs.tot (m a ha) (m b hb) (m c hc) (m d hd) (i h1) (i h2) (i h3) (i h4) (i h5) (i h6)
        with k | k | k
      · exact Or.inl ((h.sepEn S _ _ _ _ _ _).2 k)
      · exact Or.inr (Or.inl ((h.sepEn S _ _ _ _ _ _).2 k))
      · exact Or.inr (Or.inr ((h.sepEn S _ _ _ _ _ _).2 k))
    · exact (h.sepEn S _ _ _ _ _ _).2
        (hs.trans ((h.sepEn S _ _ _ _ _ _).1 k) ((h.sepEn S _ _ _ _ _ _).1 k'))
    · obtain ⟨d, hd, k⟩ := H o l hl a b c ha hb hc h1 h2 h3
      exact ⟨d, k, ha, hb, hc, hd⟩

end InclR

/-- Si una recta tiene exactamente tres puntos, ningún retroceso (ni ninguna separación) cumple la
densidad en ella: AxO1 falla. -/
theorem tres_puntos_no_AxO1 {S : α → α → α → α → Prop} {o l a b c : α} (hl : Rec o l)
    (ha : a ∈ Ptos o l) (hb : b ∈ Ptos o l) (hc : c ∈ Ptos o l) (h1 : a ≠ b) (h2 : a ≠ c)
    (h3 : b ≠ c) (hall : ∀ x ∈ Ptos o l, x = a ∨ x = b ∨ x = c) : ¬ AxO1 S := fun H => by
  obtain ⟨d, hd⟩ := (H o l hl).ext ha hb hc h1 h2 h3
  have k := (H o l hl).dist hd
  rcases hall d hd.2.2.2.2 with e | e | e
  · exact k.2.2.1 e.symm
  · exact k.2.2.2.2.1 e.symm
  · exact k.2.2.2.2.2 e.symm

end Orden

end Dimz.Morfismos
