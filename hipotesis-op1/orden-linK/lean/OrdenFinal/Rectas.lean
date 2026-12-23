import OrdenFinal.Finitud
import Orden.Pasch
import Resto.Absorcion

/-!
# AxO1 recta por recta: cuándo existe una separación

Marco: retículo con valuación (Ax4), fondos de cualquier nivel `v o ∈ ℤ`.

* `recta_unica`: dos puntos distintos determinan el fondo (`a ⊓ b`) y la recta (`a ⊔ b`). Por eso
  AxO1 se puede pedir recta por recta: `AxO1_pegar` arma una relación global a partir de una
  separación en cada recta.
* `existe_AxO1_iff`: **hay una relación que cumple AxO1 si y solo si cada recta, sobre cada fondo,
  tiene a lo sumo dos puntos o infinitos puntos.**
* `carta_dos_afines`: si una carta tiene dos puntos afines distintos, su recta tiene un tercer
  punto (el impropio). `carta_un_afin`: con rectas de a lo sumo dos puntos, cada carta tiene a lo
  sumo un punto afín y los axiomas II.1–II.4 se cumplen de manera vacía.
* `distrib_orden_trivial`: con `D ≡ 0` (retículo distributivo) toda separación compatible es vacía
  en las rectas, la vacía cumple AxO1 y AxO2, y cada carta tiene a lo sumo un punto afín.
* `AxO1S`, `AxO2S`: los mismos axiomas para un modelo cualquiera del sistema (con pares sin `m`),
  leídos sobre cada cota `L` en el retículo con valuación `Arriba L`.
-/

set_option linter.unusedSectionVars false

namespace OrdenFinal

open Orden Resto Resto.Valuado

section Reticulo

variable {α : Type*} [Lattice α] [Valuado α]

/-- **Dos puntos distintos determinan fondo y recta.** -/
theorem recta_unica {o ℓ o' ℓ' a b : α} (hℓ : Rec o ℓ) (hℓ' : Rec o' ℓ')
    (ha : a ∈ Ptos o ℓ) (hb : b ∈ Ptos o ℓ) (ha' : a ∈ Ptos o' ℓ') (hb' : b ∈ Ptos o' ℓ')
    (hne : a ≠ b) : o = o' ∧ ℓ = ℓ' := by
  refine ⟨(pto_inf ha.1 hb.1 hne).1.symm.trans (pto_inf ha'.1 hb'.1 hne).1, ?_⟩
  exact (sup_eq_rec hℓ ha.1 hb.1 ha.2 hb.2 hne).symm.trans
    (sup_eq_rec hℓ' ha'.1 hb'.1 ha'.2 hb'.2 hne)

/-- Relación global hecha con una relación `T o ℓ` en cada recta. -/
def pegar (T : α → α → α → α → α → α → Prop) : α → α → α → α → Prop :=
  fun a b c d => ∃ o ℓ, Rec o ℓ ∧ T o ℓ a b c d

theorem sepEn_pegar {T : α → α → α → α → α → α → Prop}
    (hT : ∀ o ℓ, Rec o ℓ → Sep (Ptos o ℓ) (T o ℓ)) {o ℓ : α} (hℓ : Rec o ℓ) :
    SepEn (pegar T) o ℓ = T o ℓ := by
  funext a b c d
  apply propext
  constructor
  · rintro ⟨⟨o', ℓ', hℓ', ht⟩, ha, hb, -, -⟩
    obtain ⟨ha', hb', -, -⟩ := (hT o' ℓ' hℓ').mem ht
    obtain ⟨hne, -⟩ := (hT o' ℓ' hℓ').dist ht
    obtain ⟨rfl, rfl⟩ := recta_unica hℓ hℓ' ha hb ha' hb' hne
    exact ht
  · intro ht
    obtain ⟨ha, hb, hc, hd⟩ := (hT o ℓ hℓ).mem ht
    exact ⟨⟨o, ℓ, hℓ, ht⟩, ha, hb, hc, hd⟩

/-- **AxO1 se pide recta por recta.** -/
theorem AxO1_pegar {T : α → α → α → α → α → α → Prop}
    (hT : ∀ o ℓ, Rec o ℓ → Sep (Ptos o ℓ) (T o ℓ)) : AxO1 (pegar T) := fun o ℓ hℓ => by
  rw [sepEn_pegar hT hℓ]; exact hT o ℓ hℓ

/-- A lo sumo dos puntos. -/
def DosPuntos (o ℓ : α) : Prop :=
  ∀ a ∈ Ptos o ℓ, ∀ b ∈ Ptos o ℓ, ∀ c ∈ Ptos o ℓ, a = b ∨ a = c ∨ b = c

/-- En un conjunto con a lo sumo dos puntos la relación vacía es una separación. -/
theorem sep_vacia_dos {P : Type*} {L : Set P}
    (h2 : ∀ a ∈ L, ∀ b ∈ L, ∀ c ∈ L, a = b ∨ a = c ∨ b = c) :
    Sep L (fun _ _ _ _ => False) := by
  refine ⟨False.elim, False.elim, False.elim, False.elim, fun h => h.elim, ?_, False.elim, ?_⟩
  · intro a b c d ha hb hc _ hab hac _ hbc _ _
    rcases h2 a ha b hb c hc with e | e | e
    · exact absurd e hab
    · exact absurd e hac
    · exact absurd e hbc
  · intro a b c ha hb hc hab hac hbc
    rcases h2 a ha b hb c hc with e | e | e
    · exact absurd e hab
    · exact absurd e hac
    · exact absurd e hbc

/-- **Caracterización de AxO1**: hay una relación que cumple AxO1 si y solo si toda recta, sobre
todo fondo, tiene a lo sumo dos puntos o infinitos puntos. -/
theorem existe_AxO1_iff :
    (∃ S : α → α → α → α → Prop, AxO1 S) ↔
      ∀ o ℓ : α, Rec o ℓ → (Ptos o ℓ).Infinite ∨ DosPuntos o ℓ := by
  constructor
  · rintro ⟨S, hS⟩ o ℓ hℓ
    by_cases hi : (Ptos o ℓ).Infinite
    · exact Or.inl hi
    · right
      intro a ha b hb c hc
      by_contra hn
      push Not at hn
      exact sep_finito (Set.not_infinite.1 hi) (hS o ℓ hℓ) ha hb hc hn.1 hn.2.1 hn.2.2
  · intro h
    classical
    let T : α → α → α → α → α → α → Prop := fun o ℓ =>
      if hi : (Ptos o ℓ).Infinite then (sep_infinito hi).choose else fun _ _ _ _ => False
    refine ⟨pegar T, AxO1_pegar fun o ℓ hℓ => ?_⟩
    by_cases hi : (Ptos o ℓ).Infinite
    · have : T o ℓ = (sep_infinito hi).choose := dif_pos hi
      rw [this]; exact (sep_infinito hi).choose_spec
    · have : T o ℓ = fun _ _ _ _ => False := dif_neg hi
      rw [this]
      exact sep_vacia_dos ((h o ℓ hℓ).resolve_left hi)

/-- Si una carta tiene dos puntos afines distintos, su recta tiene tres puntos distintos. -/
theorem carta_dos_afines {o P h A C : α} (hP : Pla o P) (hh : Rec o h) (hhP : h ≤ P)
    (hA : Afin o P h A) (hC : Afin o P h C) (hAC : A ≠ C) :
    Rec o (A ⊔ C) ∧ A ∈ Ptos o (A ⊔ C) ∧ C ∈ Ptos o (A ⊔ C) ∧
      (A ⊔ C) ⊓ h ∈ Ptos o (A ⊔ C) ∧ (A ⊔ C) ⊓ h ≠ A ∧ (A ⊔ C) ⊓ h ≠ C := by
  obtain ⟨hr, -, -, hx, h1, h2⟩ := recta_afin hP hh hhP hA hC hAC
  exact ⟨hr, ⟨hA.1, le_sup_left⟩, ⟨hC.1, le_sup_right⟩, ⟨hx, inf_le_left⟩, h1, h2⟩

/-- **Con rectas de a lo sumo dos puntos, cada carta tiene a lo sumo un punto afín.** -/
theorem carta_un_afin (h2 : ∀ o ℓ : α, Rec o ℓ → DosPuntos o ℓ) {o P h A C : α}
    (hP : Pla o P) (hh : Rec o h) (hhP : h ≤ P) (hA : Afin o P h A) (hC : Afin o P h C) :
    A = C := by
  by_contra hAC
  obtain ⟨hr, ha, hc, hx, h1, h2'⟩ := carta_dos_afines hP hh hhP hA hC hAC
  rcases h2 o _ hr _ ha _ hc _ hx with e | e | e
  · exact hAC e
  · exact h1 e.symm
  · exact h2' e.symm

/-- **Con `D ≡ 0` el orden es trivial en todo nivel**: rectas de a lo sumo dos puntos, toda
relación que cumpla AxO1 es vacía en las rectas, la relación vacía cumple AxO1 y AxO2, y cada
carta tiene a lo sumo un punto afín (II.1–II.4 valen de manera vacía). -/
theorem distrib_orden_trivial (hD : ∀ a b c : α, D a b c = 0) :
    (∀ o ℓ : α, Rec o ℓ → DosPuntos o ℓ) ∧
    (∀ S : α → α → α → α → Prop, AxO1 S → ∀ o ℓ a b c d : α, Rec o ℓ → ¬ SepEn S o ℓ a b c d) ∧
    (AxO1 (α := α) (fun _ _ _ _ => False) ∧ AxO2 (α := α) (fun _ _ _ _ => False)) ∧
    (∀ o P h A C : α, Pla o P → Rec o h → h ≤ P → Afin o P h A → Afin o P h C → A = C) := by
  have h2 : ∀ o ℓ : α, Rec o ℓ → DosPuntos o ℓ := fun o ℓ hℓ a ha b hb c hc =>
    dos_puntos_si_D0 hℓ ha hb hc (hD a b c)
  refine ⟨h2, ?_, orden_vacio_si_D0 (fun _ _ a b c _ _ _ _ => hD a b c),
    fun o P h A C hP hh hhP hA hC => carta_un_afin h2 hP hh hhP hA hC⟩
  intro S hS o ℓ a b c d hℓ hs
  obtain ⟨ha, hb, hc, -⟩ := (hS o ℓ hℓ).mem hs
  obtain ⟨hab, hac, -, hbc, -, -⟩ := (hS o ℓ hℓ).dist hs
  rcases h2 o ℓ hℓ a ha b hb c hc with e | e | e
  · exact hab e
  · exact hac e
  · exact hbc e

end Reticulo

/-! ## En un modelo cualquiera del sistema (también con pares sin `m`) -/

section Sistema

open Hilbert Hilbert.EstructuraO

variable {P : Type*} [EstructuraO P] [ModularO P]

/-- Restricción de una relación de `P` al retículo `Arriba L`. -/
def enArr {L : P} (S : P → P → P → P → Prop) : Arriba L → Arriba L → Arriba L → Arriba L → Prop :=
  fun a b c d => S a.1 b.1 c.1 d.1

/-- **AxO1 en un modelo del sistema**: sobre toda cota `L`, de cualquier nivel. -/
def AxO1S (S : P → P → P → P → Prop) : Prop := ∀ L : P, AxO1 (enArr (L := L) S)

/-- **AxO2 en un modelo del sistema.** -/
def AxO2S (S : P → P → P → P → Prop) : Prop := ∀ L : P, AxO2 (enArr (L := L) S)

/-- Un modelo del sistema con `D ≡ 0` sobre toda cota: la separación vacía es compatible, toda
separación compatible es vacía en las rectas y cada carta tiene a lo sumo un punto afín. -/
theorem sistema_distrib_orden_trivial (hD : ∀ (L : P) (a b c : Arriba L), D a b c = 0) :
    AxO1S (P := P) (fun _ _ _ _ => False) ∧ AxO2S (P := P) (fun _ _ _ _ => False) ∧
    (∀ S : P → P → P → P → Prop, AxO1S S → ∀ (L : P) (o ℓ a b c d : Arriba L), Rec o ℓ →
      ¬ SepEn (enArr S) o ℓ a b c d) ∧
    (∀ (L : P) (o Q h A C : Arriba L), Pla o Q → Rec o h → h ≤ Q → Afin o Q h A →
      Afin o Q h C → A = C) := by
  refine ⟨fun L => (distrib_orden_trivial (hD L)).2.2.1.1,
    fun L => (distrib_orden_trivial (hD L)).2.2.1.2, ?_, ?_⟩
  · intro S hS L
    exact (distrib_orden_trivial (hD L)).2.1 _ (hS L)
  · intro L
    exact (distrib_orden_trivial (hD L)).2.2.2

end Sistema

end OrdenFinal
