import Resto.Pivotal

/-!
# Regularidad pivotal en el cociente de la opción 1 («Axiomas de Orden, Parte II», §2–§3)

Definiciones tal como están en ese documento (iguales a la §15 del paper):
* par 1-pivotal `(A, R)`: `δR = δA + 1`, existe `m(A,R)` y `δ(R ↑ A) = δR + 1`;
* 1-pivote derecho `[A;R⟩ = {B ≤ R : δB = δA, δ(A ↑ B) = δR}`.

En `EstructuraO` + `ModularO` (todo sistema de la opción 1, con o sin paralelas) se prueban
las cuatro proposiciones de la §3 de ese documento:
* `existe_par_izq`, `existe_par_der` (existencia de par pivotal desde cada objeto: la
  «regularidad pivotal» que usa la §6 de ese documento);
* `flecha_abajo_pivote` (existencia de `↓` en pivotes: `A ↓ B ≅ A ↓ R`);
* `flecha_abajo_finita` (versión con finitos objetos del pivote);
* `caracterizacion` (todo objeto está en algún 1-pivote derecho).
-/

set_option linter.unusedSectionVars false

namespace Resto

open Hilbert Hilbert.EstructuraO

variable {P : Type*} [EstructuraO P] [ModularO P]

/-- Par 1-pivotal en el cociente (con `m(A,R)` explícito). -/
def ParPivO (A R : P) : Prop :=
  δ R = δ A + 1 ∧ (∃ d, IsGLB {A, R} d) ∧ δ (R ⊔ A) = δ R + 1

/-- 1-pivote derecho en el cociente. -/
def PivDerO (A R : P) : Set P := {B | B ≤ R ∧ δ B = δ A ∧ δ (A ⊔ B) = δ R}

/-- **Existencia de par pivotal a partir del objeto izquierdo.** -/
theorem existe_par_izq (A : P) : ∃ R, ParPivO A R := by
  obtain ⟨p, hpA, hp⟩ := abajo A (δ A - 1) (by omega)
  have hlt : p < A := lt_of_le_of_δ hpA (by omega)
  obtain ⟨R, hR, hglb⟩ := ax3b p A hlt (δ A + 1) (by omega)
  have hm := ModularO.modular A R p hglb
  refine ⟨R, hR, ⟨p, hglb⟩, ?_⟩
  rw [sup_comm]
  omega

/-- **Existencia de par pivotal a partir del objeto derecho.** -/
theorem existe_par_der (R : P) : ∃ A, ParPivO A R := by
  obtain ⟨p, hpR, hp⟩ := abajo R (δ R - 2) (by omega)
  have hlt : p < R := lt_of_le_of_δ hpR (by omega)
  obtain ⟨A, hA, hglb⟩ := ax3b p R hlt (δ R - 1) (by omega)
  have hm := ModularO.modular R A p hglb
  refine ⟨A, by omega, ⟨p, by rwa [Set.pair_comm]⟩, by omega⟩

theorem δ_glb_par {A R d₀ : P} (h : ParPivO A R) (hd₀ : IsGLB {A, R} d₀) : δ d₀ = δ A - 1 := by
  have hm := ModularO.modular A R d₀ hd₀
  rw [sup_comm] at hm
  have := h.1; have := h.2.2
  omega

/-- **Existencia de `↓` en pivotes**: si `B ∈ [A;R⟩`, entonces `m(A,B)` existe y es
`A ↓ R`. -/
theorem flecha_abajo_pivote {A R B d₀ : P} (h : ParPivO A R) (hd₀ : IsGLB {A, R} d₀)
    (hB : B ∈ PivDerO A R) : IsGLB {A, B} d₀ := by
  have hd₀B : d₀ ≤ B :=
    pivote_sobre_glb hd₀ h.1 h.2.2 hB.1 hB.2.1 hB.2.2
  obtain ⟨d, hd⟩ := inf_ex A B d₀ (glb_le_left hd₀) hd₀B
  have h1 : d₀ ≤ d := le_glb hd (glb_le_left hd₀) hd₀B
  have hm := ModularO.modular A B d hd
  have := δ_glb_par h hd₀
  have := hB.2.1; have := hB.2.2; have := h.1
  have : d₀ = d := eq_of_le_of_δ h1 (by omega)
  rw [this]
  exact hd

/-- **Existencia de `↓` de finitos objetos del pivote**: para cualquier familia no vacía de
objetos de `[A;R⟩`, `A ↓ B₁ ↓ ⋯ ↓ B_k` existe y es `A ↓ R` (de nivel `δA − 1`). -/
theorem flecha_abajo_finita {ι : Type*} [Nonempty ι] {A R d₀ : P} (h : ParPivO A R)
    (hd₀ : IsGLB {A, R} d₀) (Bs : ι → P) (hB : ∀ i, Bs i ∈ PivDerO A R) :
    IsGLB (insert A (Set.range Bs)) d₀ ∧ δ d₀ = δ A - 1 := by
  refine ⟨⟨?_, ?_⟩, δ_glb_par h hd₀⟩
  · rintro x (rfl | ⟨i, rfl⟩)
    · exact glb_le_left hd₀
    · exact glb_le_right (flecha_abajo_pivote h hd₀ (hB i))
  · intro x hx
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact le_glb (flecha_abajo_pivote h hd₀ (hB i)) (hx (Set.mem_insert _ _))
      (hx (Set.mem_insert_of_mem _ ⟨i, rfl⟩))

/-- **Caracterización**: todo objeto está en el 1-pivote derecho de algún par 1-pivotal. -/
theorem caracterizacion (B : P) : ∃ A R, ParPivO A R ∧ B ∈ PivDerO A R := by
  obtain ⟨p, hpB, hp⟩ := abajo B (δ B - 1) (by omega)
  obtain ⟨R, hBR, hR⟩ := arriba B (δ B + 1) (by omega)
  have hlt : p < R := lt_of_le_of_δ (hpB.trans hBR) (by omega)
  obtain ⟨A, hA, hglb⟩ := ax3b p R hlt (δ B) (by omega)
  have hm := ModularO.modular R A p hglb
  have hpA : p ≤ A := glb_le_right hglb
  obtain ⟨d, hd⟩ := inf_ex A B p hpA hpB
  have e : d = p :=
    le_antisymm (le_glb hglb ((glb_le_right hd).trans hBR) (glb_le_left hd)) (le_glb hd hpA hpB)
  have hm2 := ModularO.modular A B d hd
  rw [e] at hm2
  exact ⟨A, R, ⟨by omega, ⟨p, by rwa [Set.pair_comm]⟩, by omega⟩, hBR, by omega, by omega⟩

end Resto
