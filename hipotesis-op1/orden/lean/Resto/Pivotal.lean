import Resto.Absorcion

/-!
# Regularidad pivotal (§15) en la opción 1

En un retículo con valuación (Ax4) se prueban las Props. 94–97 tal como están y la Prop. 98
con una hipótesis que falta en el paper (`B ≠ C`); sin ella es falsa (`prop98_falla`).
`pivote_sobre_glb` muestra que en el cociente de la opción 1 (con o sin paralelas) todo el
pivote vive sobre `m(A, R)`, de modo que estos resultados valen en cualquier modelo.
`ejemplo_Z3` da un par 1-pivotal con dos elementos en cada pivote en `ℤ³` (exponentes de
`2, 3, 5` en `ℚ₊`).
-/

set_option linter.unusedSectionVars false

namespace Resto

open Valuado

variable {α : Type*} [Lattice α] [Valuado α]

/-- Par 1-pivotal `(A, R)`: `δR = δA + 1` y `δ(R ↑ A) = δR + 1` (`m(A,R)` existe siempre en un
retículo). -/
def ParPivotal (A R : α) : Prop := v R = v A + 1 ∧ v (R ⊔ A) = v R + 1

/-- Pivote derecho `[A; R⟩`: objetos `B` incidentes con `R`, de nivel `δA`, con `δ(A ↑ B) = δR`. -/
def PivDer (A R : α) : Set α := {B | B ≤ R ∧ v B = v A ∧ v (A ⊔ B) = v R}

/-- Pivote izquierdo `⟨A; R]`: objetos `S` sobre `A`, de nivel `δR`, con `δ(R ↓ S) = δA`. -/
def PivIzq (A R : α) : Set α := {S | A ≤ S ∧ v S = v R ∧ v (R ⊓ S) = v A}

variable {A R : α}

/-- **Prop. 94.** -/
theorem prop94 (h : ParPivotal A R) : ¬ A ≤ R ∧ v (R ⊓ A) = v A - 1 := by
  obtain ⟨h1, h2⟩ := h
  have := v_mod R A
  refine ⟨fun hAR => ?_, by omega⟩
  rw [sup_eq_left.2 hAR] at h2
  omega

theorem v_R_inf (h : ParPivotal A R) {B : α} (hB : B ∈ PivDer A R) :
    v (R ⊓ (A ⊔ B)) = v A := by
  have e : R ⊔ (A ⊔ B) = R ⊔ A :=
    le_antisymm (sup_le le_sup_left (sup_le le_sup_right (hB.1.trans le_sup_left)))
      (sup_le le_sup_left (le_sup_left.trans le_sup_right))
  have := v_mod R (A ⊔ B)
  rw [e] at this
  have := h.1; have := h.2; have := hB.2.2
  omega

theorem v_A_sup (h : ParPivotal A R) {S : α} (hS : S ∈ PivIzq A R) :
    v (A ⊔ (R ⊓ S)) = v R := by
  have e : A ⊓ (R ⊓ S) = R ⊓ A :=
    le_antisymm (le_inf (inf_le_right.trans inf_le_left) inf_le_left)
      (le_inf inf_le_right (le_inf inf_le_left (inf_le_right.trans hS.1)))
  have := v_mod A (R ⊓ S)
  rw [e] at this
  have := (prop94 h).2; have := h.1; have := hS.2.2
  omega

/-- **Prop. 95 a) (Lema C-regularidad).** -/
theorem lema95a (h : ParPivotal A R) {B : α} (hB : B ∈ PivDer A R) : B = R ⊓ (A ⊔ B) :=
  eq_of_le_v (le_inf hB.1 le_sup_right) (by rw [v_R_inf h hB, hB.2.1])

/-- **Prop. 95 b) (Lema C-regularidad).** -/
theorem lema95b (h : ParPivotal A R) {S : α} (hS : S ∈ PivIzq A R) : S = A ⊔ (R ⊓ S) :=
  (eq_of_le_v (sup_le hS.1 inf_le_right) (by rw [v_A_sup h hS, hS.2.1])).symm

/-- **Prop. 96 a).** Dos objetos distintos del pivote derecho generan `R`. -/
theorem prop96a (h : ParPivotal A R) {B B' : α} (hB : B ∈ PivDer A R) (hB' : B' ∈ PivDer A R)
    (hne : B ≠ B') : B ⊔ B' = R := by
  have hlt : B ⊓ B' < B := by
    refine lt_of_le_of_ne inf_le_left fun e => hne (eq_of_le_v ?_ (by rw [hB.2.1, hB'.2.1]))
    rw [← e]; exact inf_le_right
  have h1 := v_lt hlt
  have h2 := v_mod B B'
  have := hB.2.1; have := hB'.2.1; have := h.1
  exact eq_of_le_v (sup_le hB.1 hB'.1) (le_antisymm (v_mono (sup_le hB.1 hB'.1)) (by omega))

/-- **Prop. 96 b).** Dos objetos distintos del pivote izquierdo se cortan en `A`. -/
theorem prop96b (h : ParPivotal A R) {S S' : α} (hS : S ∈ PivIzq A R) (hS' : S' ∈ PivIzq A R)
    (hne : S ≠ S') : S ⊓ S' = A := by
  have hlt : S < S ⊔ S' := by
    refine lt_of_le_of_ne le_sup_left fun e =>
      hne (eq_of_le_v (a := S') (b := S) ?_ (by rw [hS'.2.1, hS.2.1])).symm
    rw [e]; exact le_sup_right
  have h1 := v_lt hlt
  have h2 := v_mod S S'
  have := hS.2.1; have := hS'.2.1; have := h.1
  exact (eq_of_le_v (le_inf hS.1 hS'.1)
    (le_antisymm (v_mono (le_inf hS.1 hS'.1)) (by omega))).symm

/-- **Prop. 97.** `B ↦ A ↑ B` es una biyección del pivote derecho en el izquierdo, con inversa
`S ↦ R ↓ S`. -/
theorem prop97 (h : ParPivotal A R) :
    Set.BijOn (fun B => A ⊔ B) (PivDer A R) (PivIzq A R) ∧
      Set.InvOn (fun S => R ⊓ S) (fun B => A ⊔ B) (PivDer A R) (PivIzq A R) := by
  have inv : Set.InvOn (fun S => R ⊓ S) (fun B => A ⊔ B) (PivDer A R) (PivIzq A R) :=
    ⟨fun B hB => (lema95a h hB).symm, fun S hS => (lema95b h hS).symm⟩
  have m1 : Set.MapsTo (fun B => A ⊔ B) (PivDer A R) (PivIzq A R) := fun B hB =>
    ⟨le_sup_left, hB.2.2, v_R_inf h hB⟩
  have m2 : Set.MapsTo (fun S => R ⊓ S) (PivIzq A R) (PivDer A R) := fun S hS =>
    ⟨inf_le_left, hS.2.2, v_A_sup h hS⟩
  exact ⟨inv.bijOn m1 m2, inv⟩

/-- **Prop. 98 (corregida).** Si `B ≠ C` están en el pivote derecho, `S = A ↑ B` y
`T = A ↑ C`, entonces `(C, S)` y `(B, T)` son pares 1-pivotales. -/
theorem prop98 (h : ParPivotal A R) {B C : α} (hB : B ∈ PivDer A R) (hC : C ∈ PivDer A R)
    (hne : B ≠ C) : ParPivotal C (A ⊔ B) ∧ ParPivotal B (A ⊔ C) := by
  have hBC := prop96a h hB hC hne
  have e1 : A ⊔ B ⊔ C = R ⊔ A := by rw [sup_assoc, hBC, sup_comm]
  have e2 : A ⊔ C ⊔ B = R ⊔ A := by rw [sup_assoc, sup_comm C B, hBC, sup_comm]
  have := h.1; have := h.2; have := hB.2.1; have := hB.2.2; have := hC.2.1; have := hC.2.2
  refine ⟨⟨by omega, ?_⟩, ⟨by omega, ?_⟩⟩
  · rw [e1]; omega
  · rw [e2]; omega

/-- **La Prop. 98 del paper es falsa sin `B ≠ C`**: con `B = C`, `(B, A ↑ B)` nunca es
1-pivotal (porque `(A ↑ B) ↑ B = A ↑ B`). -/
theorem prop98_falla {B : α} : ¬ ParPivotal B (A ⊔ B) := by
  rintro ⟨-, h2⟩
  rw [sup_assoc, sup_idem] at h2
  omega

/-! ## En el cociente de la opción 1: el pivote vive sobre `m(A, R)` -/

section Cociente

open Hilbert Hilbert.EstructuraO

variable {P : Type*} [EstructuraO P] [ModularO P]

/-- En el cociente de la opción 1, si `(A, R)` es 1-pivotal con `m(A,R) = d₀`, todo `B` del
pivote derecho está sobre `d₀` (y todo `S` del izquierdo también, porque `A ≤ S`). Así el
pivote completo vive en el retículo con valuación `Arriba d₀`, donde valen las Props. 94–98. -/
theorem pivote_sobre_glb {A R B d₀ : P} (hd₀ : IsGLB {A, R} d₀) (hR : δ R = δ A + 1)
    (hRA : δ (R ⊔ A) = δ R + 1) (hBR : B ≤ R) (hB : δ B = δ A) (hAB : δ (A ⊔ B) = δ R) :
    d₀ ≤ B := by
  obtain ⟨d, hd⟩ := inf_ex R (A ⊔ B) B hBR le_sup_right
  have h1 : d₀ ≤ d := le_glb hd (glb_le_right hd₀) ((glb_le_left hd₀).trans le_sup_left)
  have h2 : B ≤ d := le_glb hd hBR le_sup_right
  have e : R ⊔ (A ⊔ B) = R ⊔ A :=
    le_antisymm (sup_le le_sup_left (sup_le le_sup_right (hBR.trans le_sup_left)))
      (sup_le le_sup_left (le_sup_left.trans le_sup_right))
  have h3 := ModularO.modular R (A ⊔ B) d hd
  rw [e] at h3
  have : B = d := eq_of_le_of_δ h2 (by omega)
  rw [this]
  exact h1

end Cociente

/-! ## Un modelo con pivotes no triviales: `ℤ³` (exponentes de 2, 3, 5) -/

instance : Valuado (ℤ × ℤ × ℤ) where
  v x := x.1 + x.2.1 + x.2.2
  v_lt {a b} h := by
    rcases a with ⟨a1, a2, a3⟩
    rcases b with ⟨b1, b2, b3⟩
    have hle := h.le
    have hne := h.ne
    simp only [Prod.mk_le_mk] at hle
    simp only [ne_eq, Prod.mk.injEq] at hne
    show a1 + a2 + a3 < b1 + b2 + b3
    omega
  v_mod a b := by
    rcases a with ⟨a1, a2, a3⟩
    rcases b with ⟨b1, b2, b3⟩
    show max a1 b1 + max a2 b2 + max a3 b3 + (min a1 b1 + min a2 b2 + min a3 b3) =
      a1 + a2 + a3 + (b1 + b2 + b3)
    omega

/-- `A = 2` (exponentes `(1,0,0)`), `R = 15` (`(0,1,1)`): par 1-pivotal; `3` y `5` están en el
pivote derecho, `6` y `10` en el izquierdo. -/
theorem ejemplo_Z3 :
    ParPivotal ((1, 0, 0) : ℤ × ℤ × ℤ) (0, 1, 1) ∧
      ((0, 1, 0) : ℤ × ℤ × ℤ) ∈ PivDer ((1, 0, 0) : ℤ × ℤ × ℤ) (0, 1, 1) ∧
      ((0, 0, 1) : ℤ × ℤ × ℤ) ∈ PivDer ((1, 0, 0) : ℤ × ℤ × ℤ) (0, 1, 1) ∧
      ((1, 1, 0) : ℤ × ℤ × ℤ) ∈ PivIzq ((1, 0, 0) : ℤ × ℤ × ℤ) (0, 1, 1) ∧
      ((1, 0, 1) : ℤ × ℤ × ℤ) ∈ PivIzq ((1, 0, 0) : ℤ × ℤ × ℤ) (0, 1, 1) := by
  simp only [ParPivotal, PivDer, PivIzq, Set.mem_ofPred_eq]
  decide

end Resto
