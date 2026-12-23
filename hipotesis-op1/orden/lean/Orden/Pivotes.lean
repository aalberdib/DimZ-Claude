import Resto.Pivotal

/-!
# Axiomas de Orden, Parte II (§2–§3) en la opción 1: pivotes, fondo y ternas triangulizables

Objetivo: revisión del documento
«Axiomas de Orden, Parte II» conforme la opción 1.

Se trabaja en un retículo con valuación (`Resto.Valuado`): es la forma del cociente `𝒞/≅` de la
opción 1 sobre cualquier familia con cota inferior común (`Resto/Absorcion.lean`), y los
modelos sin paralelas (Canedo, `Lin K`) lo son en todo el retículo. `≅` es la igualdad,
`↑ = ⊔`, `↓ = ⊓`, `δ = v`. Las definiciones `ParPivotal`, `PivDer`, `PivIzq` y las Props. 94–98
son de `Resto/Pivotal.lean` (coinciden con las de §2 de Parte II) y aquí solo se citan.

* `mem_pivDer_iff`: el 1-pivote derecho `[A;R⟩` son los **puntos de la recta `R` sobre el fondo
  `o = A ↓ R`** (`o ≤ B ≤ R`, `δB = δo + 1`). Depende de `A` solo a través de `o`.
* `triang_de_pivote`: dos objetos distintos del pivote forman con `A` una terna triangulizable,
  sin hipótesis extra («admite ternas triangulizables» es automático si se pide `B ≇ C`).
* `admite_literal_falla`: con la cuantificación literal (incluye `B = C`) nunca se cumple.
* `equiv_ternas`: la Prop. «Equivalencia de ternas triangulizables» vale.
-/

set_option linter.unusedSectionVars false

namespace Orden

open Resto Resto.Valuado

variable {α : Type*} [Lattice α] [Valuado α]

/-- Puntos de la recta `R` sobre el fondo `o`. -/
def Puntos (o R : α) : Set α := {B | o ≤ B ∧ B ≤ R ∧ v B = v o + 1}

theorem v_fondo {A R : α} (h : ParPivotal A R) : v (A ⊓ R) = v A - 1 := by
  rw [inf_comm]; exact (prop94 h).2

/-- **El 1-pivote derecho son los puntos de `R` sobre el fondo `A ↓ R`.** -/
theorem mem_pivDer_iff {A R B : α} (h : ParPivotal A R) :
    B ∈ PivDer A R ↔ A ⊓ R ≤ B ∧ B ≤ R ∧ v B = v A := by
  constructor
  · rintro ⟨hBR, hvB, hvAB⟩
    refine ⟨?_, hBR, hvB⟩
    have hle : A ⊓ B ≤ A ⊓ R := inf_le_inf_left A hBR
    have h1 := v_mod A B
    have h2 := v_fondo h
    have h3 := h.1
    have e : A ⊓ B = A ⊓ R := eq_of_le_v hle (by linarith)
    rw [← e]; exact inf_le_right
  · rintro ⟨hoB, hBR, hvB⟩
    refine ⟨hBR, hvB, ?_⟩
    have e : A ⊓ B = A ⊓ R := le_antisymm (inf_le_inf_left A hBR) (le_inf inf_le_left hoB)
    have h1 := v_mod A B
    rw [e] at h1
    have h2 := v_fondo h
    have h3 := h.1
    linarith

theorem pivDer_eq_puntos {A R : α} (h : ParPivotal A R) : PivDer A R = Puntos (A ⊓ R) R := by
  ext B
  rw [mem_pivDer_iff h]
  simp only [Puntos, Set.mem_setOf_eq, v_fondo h]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, by omega⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, by omega⟩

/-- Dos pares pivotales con la misma recta y el mismo fondo tienen el mismo pivote. -/
theorem pivDer_eq_of_inf_eq {A A' R : α} (h : ParPivotal A R) (h' : ParPivotal A' R)
    (e : A ⊓ R = A' ⊓ R) : PivDer A R = PivDer A' R := by
  rw [pivDer_eq_puntos h, pivDer_eq_puntos h', e]

/-! ## Ternas 1-m-acotadas y triangulizables -/

/-- Terna `{A, B, C} ⊂ [δA]` 1-m-acotada (en el cociente `≇` es `≠`). -/
def Acotada1 (A B C : α) : Prop :=
  A ≠ B ∧ A ≠ C ∧ B ≠ C ∧ v B = v A ∧ v C = v A ∧ v (A ⊓ B ⊓ C) = v A - 1

/-- `Δ{A, B, C}`: terna 1-m-acotada con `(A, B ↑ C)` 1-pivotal. -/
def Triang (A B C : α) : Prop := Acotada1 A B C ∧ ParPivotal A (B ⊔ C)

theorem not_le_of_parPivotal {A R : α} (h : ParPivotal A R) : ¬ A ≤ R := (prop94 h).1

/-- **Dos objetos distintos de un 1-pivote derecho forman una terna triangulizable con `A`.** -/
theorem triang_de_pivote {A R B C : α} (h : ParPivotal A R) (hB : B ∈ PivDer A R)
    (hC : C ∈ PivDer A R) (hne : B ≠ C) : Triang A B C := by
  have hBC : B ⊔ C = R := prop96a h hB hC hne
  obtain ⟨hoB, hBR, hvB⟩ := (mem_pivDer_iff h).1 hB
  obtain ⟨hoC, hCR, hvC⟩ := (mem_pivDer_iff h).1 hC
  have hA := not_le_of_parPivotal h
  have e : A ⊓ B ⊓ C = A ⊓ R :=
    le_antisymm (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans hCR))
      (le_inf (le_inf inf_le_left hoB) hoC)
  refine ⟨⟨fun e' => hA (e' ▸ hBR), fun e' => hA (e' ▸ hCR), hne, hvB, hvC, ?_⟩, ?_⟩
  · rw [e]; exact v_fondo h
  · rw [hBC]; exact h

/-- «Admite ternas triangulizables» con la cuantificación literal del documento (para todo
`B, C` del pivote, incluso `B = C`). -/
def AdmiteLiteral (α : Type*) [Lattice α] [Valuado α] : Prop :=
  ∀ A R : α, ParPivotal A R → ∀ B ∈ PivDer A R, ∀ C ∈ PivDer A R, Triang A B C

/-- Con `B ≇ C`, la condición es un teorema. -/
theorem admite_con_distintos (A R : α) (h : ParPivotal A R) :
    ∀ B ∈ PivDer A R, ∀ C ∈ PivDer A R, B ≠ C → Triang A B C :=
  fun _ hB _ hC hne => triang_de_pivote h hB hC hne

/-- La versión literal falla en cuanto algún 1-pivote derecho es no vacío. -/
theorem admite_literal_falla {A R B : α} (h : ParPivotal A R) (hB : B ∈ PivDer A R) :
    ¬ AdmiteLiteral α := fun hL => (hL A R h B hB B hB).1.2.2.1 rfl

/-- **Prop. «Equivalencia de ternas triangulizables»** (vale en la opción 1). -/
theorem equiv_ternas {A B C : α} (h : Triang A B C) : Triang B A C ∧ Triang C A B := by
  obtain ⟨⟨hAB, hAC, hBC, hvB, hvC, hvo⟩, hp1, hp2⟩ := h
  -- `v(A ⊓ B) = v(A ⊓ C) = v A - 1`
  have lado : ∀ {X : α}, A ≠ X → v X = v A → A ⊓ B ⊓ C ≤ A ⊓ X → v (A ⊓ X) = v A - 1 := by
    intro X hX hvX hle
    have hlt : A ⊓ X < A := by
      refine lt_of_le_of_ne inf_le_left fun e => hX ?_
      exact eq_of_le_v (e ▸ inf_le_right) hvX.symm
    have := v_lt hlt
    have := v_mono hle
    omega
  have hAB' := lado hAB hvB (le_inf (inf_le_left.trans inf_le_left) (inf_le_left.trans inf_le_right))
  have hAC' := lado hAC hvC (le_inf (inf_le_left.trans inf_le_left) inf_le_right)
  have mAB := v_mod A B
  have mAC := v_mod A C
  have e3 : B ⊔ C ⊔ A = A ⊔ B ⊔ C := by
    rw [sup_comm, sup_assoc]
  have e4 : A ⊔ C ⊔ B = A ⊔ B ⊔ C := by
    rw [sup_assoc, sup_comm C B, ← sup_assoc]
  have e5 : A ⊔ B ⊔ C = A ⊔ B ⊔ C := rfl
  rw [e3] at hp2
  refine ⟨⟨⟨hAB.symm, hBC, hAC, by omega, by omega, ?_⟩, by omega, ?_⟩,
    ⟨⟨hAC.symm, hBC.symm, hAB, by omega, by omega, ?_⟩, by omega, ?_⟩⟩
  · rw [inf_comm B A]; omega
  · rw [e4]; omega
  · have : C ⊓ A ⊓ B = A ⊓ B ⊓ C := by
      rw [inf_comm C A, inf_assoc, inf_comm C B, ← inf_assoc]
    rw [this]; omega
  · rw [e5]; omega

end Orden
