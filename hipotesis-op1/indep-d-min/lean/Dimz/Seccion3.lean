import Dimz.Seccion2

/-!
# Dimensiones en ℤ, Sección 3: Relación `u` y operadores `u^*`, `u_*`

Formalización de la Sección 3 de *Dimensiones en ℤ* v6.1 (líneas 625 a 796 del .tex).

## Decisiones de representación

* **Definición 10 (`u`).** El texto escribe
  `(∀ i ∈ {x,…,y})(∃ D_i ∈ [i])(D_x ≅ A ∧ D_y ≅ B ∧ (… ⟹ D_i t D_{i+1}))`, con los
  cuantificadores en un orden que elige cada `D_i` por separado. Aquí se usa la lectura
  pretendida: **existe una sucesión** `D : ℤ → 𝒞` con `D i ∈ [i]` para `x ≤ i ≤ y`,
  `D x ≅ A`, `D y ≅ B` y `D i t D (i+1)` para `x ≤ i < y`.
* `u^*(A)_y`, `u_*(A)_z` y sus versiones para varios objetos son `Set 𝒞`. Para varios
  objetos se usa una **familia indexada** `A : Fin (n+1) → 𝒞` (no un subconjunto, para que
  `u^*(A,A)` tenga sentido).
* **Obs 3.14** se corrige: `u_*(A)_{δA}` es la clase de `≅` de `A`, no `{A}`.

## Hallazgo

La transitividad de `u` (Proposición 15.c) **no necesita Ax1**: basta con empalmar las dos
sucesiones en el nivel `x` usando el objeto de la segunda (`E_x`) y no `A`, como hace el
texto. En cambio, la nota al pie de la Proposición 13.a (`AuB ⟺ AtB` entre niveles
consecutivos) **sí necesita Ax1**.
-/

set_option linter.style.show false
set_option linter.style.numericProjections false

namespace Dimz

namespace EstructuraConglomerado

open Conglomerado

variable {𝒞 : Type*} [EstructuraConglomerado 𝒞]

/-! ## Herramientas sobre `≅` -/

theorem cong_refl (A : 𝒞) : A ≅ₜ A := prop10_cong_equivalencia.refl A

theorem Cong.symm {A B : 𝒞} (h : A ≅ₜ B) : B ≅ₜ A := prop10_cong_equivalencia.symm h

theorem Cong.trans {A B C : 𝒞} (h₁ : A ≅ₜ B) (h₂ : B ≅ₜ C) : A ≅ₜ C :=
  prop10_cong_equivalencia.trans h₁ h₂

/-- Por la definición de `≅` (sin Ax1): si `A ≅ B`, todo `C` con `CtA` cumple `CtB`. -/
theorem Cong.t_izq {A B C : 𝒞} (h : A ≅ₜ B) (hCA : t C A) : t C B :=
  ((cong_iff_sin_nivel A B).1 h).2 C |>.1 hCA

/-! ## Definición de `u` -/

/-- **Definición 10** (l. 633). `AuB`: `δ(A) ≤ δ(B)` y existe una sucesión `(D_i)` de
`[δ A]` a `[δ B]`, con `D_{δA} ≅ A`, `D_{δB} ≅ B` y `D_i t D_{i+1}`. -/
def U (A B : 𝒞) : Prop :=
  δ A ≤ δ B ∧ ∃ D : ℤ → 𝒞, (∀ i, δ A ≤ i → i ≤ δ B → δ (D i) = i) ∧
    D (δ A) ≅ₜ A ∧ D (δ B) ≅ₜ B ∧ (∀ i, δ A ≤ i → i < δ B → t (D i) (D (i + 1)))

@[inherit_doc] scoped infix:50 " ≤ᵤ " => EstructuraConglomerado.U

/-- **Obs 3.1** (l. 645). `AuB ⟹ δ(A) ≤ δ(B)`. -/
theorem obs3_1 {A B : 𝒞} (h : A ≤ᵤ B) : δ A ≤ δ B := h.1

/-! ## Propiedades -/

/-- **Proposición 13.a** (l. 659). `AtB ⟹ AuB`. -/
theorem prop13a {A B : 𝒞} (h : t A B) : A ≤ᵤ B := by
  have hB := D0 A B h
  classical
  refine ⟨by omega, fun i => if i = δ A then A else B, ?_, ?_, ?_, ?_⟩
  · intro i h₁ h₂
    by_cases hi : i = δ A
    · simp [hi]
    · simp only [hi, ite_false]; omega
  · simpa using cong_refl A
  · simpa [show δ B ≠ δ A by omega] using cong_refl B
  · intro i h₁ h₂
    have hi : i = δ A := by omega
    simp [hi, h]

/-- **Proposición 13.b** (l. 660). `A ≅ B ⟹ AuB`. -/
theorem prop13b {A B : 𝒞} (h : A ≅ₜ B) : A ≤ᵤ B := by
  refine ⟨le_of_eq h.1, fun _ => A, ?_, cong_refl A, h, ?_⟩
  · intro i h₁ h₂; have := h.1; show δ A = i; omega
  · intro i h₁ h₂; have := h.1; omega

/-- **Proposición 13.c** (l. 661). `(δ A = δ B ∧ AuB) ⟺ A ≅ B`. -/
theorem prop13c {A B : 𝒞} : (δ A = δ B ∧ A ≤ᵤ B) ↔ A ≅ₜ B := by
  constructor
  · rintro ⟨hAB, -, D, -, hDA, hDB, -⟩
    rw [hAB] at hDA
    exact hDA.symm.trans hDB
  · intro h
    exact ⟨h.1, prop13b h⟩

/-- **Proposición 13.d** (l. 662). `AuB ∧ BuA ⟺ A ≅ B`. -/
theorem prop13d {A B : 𝒞} : (A ≤ᵤ B ∧ B ≤ᵤ A) ↔ A ≅ₜ B := by
  constructor
  · rintro ⟨h₁, h₂⟩
    exact prop13c.1 ⟨le_antisymm h₁.1 h₂.1, h₁⟩
  · intro h
    exact ⟨prop13b h, prop13b h.symm⟩

/-- **Nota al pie de la Proposición 13.a** (l. 659): entre niveles consecutivos,
`AuB ⟺ AtB`. El texto no lo prueba; la prueba **usa Ax1** (vía Proposición 9.a).
(La otra afirmación de la nota, "`t = u`", es falsa: `u` también relaciona niveles iguales
y niveles a distancia mayor que 1.) -/
theorem prop13_nota [Ax1 𝒞] {A B : 𝒞} (hB : δ B = δ A + 1) : A ≤ᵤ B ↔ t A B := by
  refine ⟨fun h => ?_, prop13a⟩
  obtain ⟨-, D, hDδ, hDA, hDB, hDt⟩ := h
  have h1 : t (D (δ A)) (D (δ A + 1)) := hDt (δ A) le_rfl (by omega)
  rw [← hB] at h1
  have h2 : t (D (δ A)) B := hDB.t_izq h1
  exact prop9a (by omega) h2 hDA.symm

/-- **Proposición 14.a** (l. 692). `(AuD ∧ A ≅ B) ⟹ BuD`. -/
theorem prop14a {A B D : 𝒞} (h : A ≤ᵤ D) (hAB : A ≅ₜ B) : B ≤ᵤ D := by
  obtain ⟨hle, E, hEδ, hEA, hED, hEt⟩ := h
  have hδ : δ A = δ B := hAB.1
  rw [hδ] at hle hEδ hEA hEt
  exact ⟨hle, E, hEδ, hEA.trans hAB, hED, hEt⟩

/-- **Proposición 14.b** (l. 693). `(CuA ∧ A ≅ B) ⟹ CuB`. -/
theorem prop14b {A B C : 𝒞} (h : C ≤ᵤ A) (hAB : A ≅ₜ B) : C ≤ᵤ B := by
  obtain ⟨hle, D, hDδ, hDC, hDA, hDt⟩ := h
  have hδ : δ A = δ B := hAB.1
  rw [hδ] at hle hDδ hDA hDt
  exact ⟨hle, D, hDδ, hDC, hDA.trans hAB, hDt⟩

/-- **Proposición 15.a** (l. 708). `u` es reflexiva. -/
theorem prop15a (A : 𝒞) : A ≤ᵤ A := prop13b (cong_refl A)

/-- **Proposición 15.b** (l. 709). `u` es antisimétrica módulo `≅`. -/
theorem prop15b {A B : 𝒞} (h₁ : A ≤ᵤ B) (h₂ : B ≤ᵤ A) : A ≅ₜ B := prop13d.1 ⟨h₁, h₂⟩

/-- **Proposición 15.c** (l. 711). `u` es transitiva: `CuA ∧ AuB ⟹ CuB`.

**Nota.** El texto empalma las sucesiones poniendo `F_x := A`; eso exige `A t E_{x+1}`, que
solo sale de Ax1. Aquí se pone `F_x := E_x` y el empalme `D_{x-1} t E_x` sale de la
definición de `≅` (`D_x ≅ A ≅ E_x`), **sin Ax1**. -/
theorem prop15c {A B C : 𝒞} (h₁ : C ≤ᵤ A) (h₂ : A ≤ᵤ B) : C ≤ᵤ B := by
  classical
  obtain ⟨hCA, D, hDδ, hDC, hDA, hDt⟩ := h₁
  obtain ⟨hAB, E, hEδ, hEA, hEB, hEt⟩ := h₂
  have hDE : D (δ A) ≅ₜ E (δ A) := hDA.trans hEA.symm
  refine ⟨le_trans hCA hAB, fun i => if i < δ A then D i else E i, ?_, ?_, ?_, ?_⟩
  · intro i h₁ h₂
    by_cases hi : i < δ A
    · simp only [hi, ite_true]; exact hDδ i h₁ (by omega)
    · simp only [hi, ite_false]; exact hEδ i (by omega) h₂
  · by_cases hzx : δ C < δ A
    · simp only [hzx, ite_true]; exact hDC
    · have hzx' : δ C = δ A := by omega
      simp only [hzx, ite_false]
      rw [hzx'] at hDC ⊢
      exact hDE.symm.trans hDC
  · have : ¬ δ B < δ A := by omega
    simp only [this, ite_false]; exact hEB
  · intro i h₁ h₂
    by_cases hi : i + 1 < δ A
    · simp only [hi, show i < δ A by omega, ite_true]; exact hDt i h₁ (by omega)
    · by_cases hi' : i < δ A
      · have hix : i + 1 = δ A := by omega
        simp only [hi', hi, ite_true, ite_false]
        rw [hix]
        have := hDt i h₁ (by omega)
        rw [hix] at this
        exact hDE.t_izq this
      · simp only [hi', hi, ite_false]; exact hEt i (by omega) h₂

/-- **Proposición 16.a** (l. 742). Si `δ A ≤ y`, existe `B ∈ [y]` con `AuB`. -/
theorem prop16a (A : 𝒞) {y : ℤ} (hy : δ A ≤ y) : ∃ B : 𝒞, δ B = y ∧ A ≤ᵤ B := by
  rcases hy.lt_or_eq with hlt | heq
  · obtain ⟨B, hB, D, hD0, hDy, hDδ, hDt⟩ := prop7_escala_arriba hlt (A := A) rfl
    refine ⟨B, hB, ⟨by rw [show δ B = y from hB]; exact hy, D, ?_, ?_, ?_, ?_⟩⟩
    · intro i h₁ h₂; exact hDδ i h₁ (by rw [← show δ B = y from hB]; exact h₂)
    · rw [hD0]; exact cong_refl A
    · rw [show δ B = y from hB, hDy]; exact cong_refl B
    · intro i h₁ h₂; exact hDt i h₁ (by rw [← show δ B = y from hB]; exact h₂)
  · exact ⟨A, heq, prop15a A⟩

/-- **Proposición 16.b** (l. 743). Si `z ≤ δ A`, existe `C ∈ [z]` con `CuA`. -/
theorem prop16b (A : 𝒞) {z : ℤ} (hz : z ≤ δ A) : ∃ C : 𝒞, δ C = z ∧ C ≤ᵤ A := by
  rcases hz.lt_or_eq with hlt | heq
  · obtain ⟨C, hC, E, hEz, hEx, hEδ, hEt⟩ := prop8_escala_abajo hlt (A := A) rfl
    have hC' : δ C = z := hC
    refine ⟨C, hC', ⟨by omega, E, ?_, ?_, ?_, ?_⟩⟩
    · intro i h₁ h₂; exact hEδ i (by omega) h₂
    · rw [hC', hEz]; exact cong_refl C
    · rw [hEx]; exact cong_refl A
    · intro i h₁ h₂; exact hEt i (by omega) h₂
  · exact ⟨A, heq.symm, prop15a A⟩

/-! ## Operadores `u^*` y `u_*` -/

/-- **Definición 11** (l. 765). `u^*(A)_y = {B ∈ [y] : AuB}`. -/
def uSup (A : 𝒞) (y : ℤ) : Set 𝒞 := {B | δ B = y ∧ A ≤ᵤ B}

/-- **Definición 11** (l. 766). `u_*(A)_z = {C ∈ [z] : CuA}`. -/
def uInf (A : 𝒞) (z : ℤ) : Set 𝒞 := {C | δ C = z ∧ C ≤ᵤ A}

/-- **Definición 11** (l. 770). Versión para una familia `A_0, …, A_n`:
`u^*(A_i : 0 ≤ i ≤ n)_y = ⋂ u^*(A_i)_y`. -/
def uSupF {n : ℕ} (A : Fin (n + 1) → 𝒞) (y : ℤ) : Set 𝒞 := ⋂ i, uSup (A i) y

/-- **Definición 11** (l. 771). `u_*(A_i : 0 ≤ i ≤ n)_z = ⋂ u_*(A_i)_z`. -/
def uInfF {n : ℕ} (A : Fin (n + 1) → 𝒞) (z : ℤ) : Set 𝒞 := ⋂ i, uInf (A i) z

/-- Caso de dos objetos, `u^*(A,B)_y` (Obs 3.9). -/
def uSup2 (A B : 𝒞) (y : ℤ) : Set 𝒞 := uSup A y ∩ uSup B y

/-- Caso de dos objetos, `u_*(A,B)_z` (Obs 3.9). -/
def uInf2 (A B : 𝒞) (z : ℤ) : Set 𝒞 := uInf A z ∩ uInf B z

/-- **Definición 12** (l. 776). Órbita superior `u^*(A) = ⋃_z u^*(A)_z`. -/
def orbSup (A : 𝒞) : Set 𝒞 := ⋃ z, uSup A z

/-- **Definición 12** (l. 777). Órbita inferior `u_*(A) = ⋃_z u_*(A)_z`. -/
def orbInf (A : 𝒞) : Set 𝒞 := ⋃ z, uInf A z

/-- **Definición 12**: órbitas de dos objetos. -/
def orbSup2 (A B : 𝒞) : Set 𝒞 := ⋃ z, uSup2 A B z

/-- **Definición 12**: órbitas de dos objetos. -/
def orbInf2 (A B : 𝒞) : Set 𝒞 := ⋃ z, uInf2 A B z

/-- **Definición 12** (l. 780): órbitas de una familia. -/
def orbSupF {n : ℕ} (A : Fin (n + 1) → 𝒞) : Set 𝒞 := ⋃ z, uSupF A z

/-- **Definición 12** (l. 781): órbitas de una familia. -/
def orbInfF {n : ℕ} (A : Fin (n + 1) → 𝒞) : Set 𝒞 := ⋃ z, uInfF A z

theorem mem_orbSup {A B : 𝒞} : B ∈ orbSup A ↔ A ≤ᵤ B := by
  simp [orbSup, uSup]

theorem mem_orbInf {A C : 𝒞} : C ∈ orbInf A ↔ C ≤ᵤ A := by
  simp [orbInf, uInf]

theorem mem_orbSup2 {A B C : 𝒞} : C ∈ orbSup2 A B ↔ A ≤ᵤ C ∧ B ≤ᵤ C := by
  simp [orbSup2, uSup2, uSup]

theorem mem_orbInf2 {A B C : 𝒞} : C ∈ orbInf2 A B ↔ C ≤ᵤ A ∧ C ≤ᵤ B := by
  simp [orbInf2, uInf2, uInf]

theorem mem_uSup2 {A B C : 𝒞} {y : ℤ} : C ∈ uSup2 A B y ↔ δ C = y ∧ A ≤ᵤ C ∧ B ≤ᵤ C := by
  simp only [uSup2, uSup, Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto

theorem mem_uInf2 {A B C : 𝒞} {z : ℤ} : C ∈ uInf2 A B z ↔ δ C = z ∧ C ≤ᵤ A ∧ C ≤ᵤ B := by
  simp only [uInf2, uInf, Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto

/-! ## Observaciones -/

/-- **Obs 3.5** (l. 787). Si `y ≥ δ A`, `u^*(A)_y ≠ ∅`; si `z ≤ δ A`, `u_*(A)_z ≠ ∅`. -/
theorem obs3_5 (A : 𝒞) {y z : ℤ} (hy : δ A ≤ y) (hz : z ≤ δ A) :
    (uSup A y).Nonempty ∧ (uInf A z).Nonempty :=
  ⟨prop16a A hy, prop16b A hz⟩

/-- **Obs 3.6** (l. 789). `u^*(A)_y ⊂ [y]` y `u_*(A)_z ⊂ [z]`. -/
theorem obs3_6 (A : 𝒞) (y z : ℤ) : uSup A y ⊆ Zesp y ∧ uInf A z ⊆ Zesp z :=
  ⟨fun _ h => h.1, fun _ h => h.1⟩

/-- **Obs 3.7** (l. 790). `u^*(A,A)_y = u^*(A)_y` y `u_*(A,A)_z = u_*(A)_z`. -/
theorem obs3_7 (A : 𝒞) (y z : ℤ) : uSup2 A A y = uSup A y ∧ uInf2 A A z = uInf A z :=
  ⟨Set.inter_self _, Set.inter_self _⟩

/-- **Obs 3.8** (l. 793). Si `δ A > y`, `u^*(A)_y = ∅`; si `z > δ A`, `u_*(A)_z = ∅`. -/
theorem obs3_8 (A : 𝒞) {y z : ℤ} : (y < δ A → uSup A y = ∅) ∧ (δ A < z → uInf A z = ∅) := by
  refine ⟨fun hy => ?_, fun hz => ?_⟩ <;>
  · ext B
    simp only [uSup, uInf, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hB h
    have := h.1
    omega

/-- **Obs 3.10** (l. 799). `u^*(X,Y)_k ≠ ∅ ⟹ max(δX, δY) ≤ k` y
`u_*(X,Y)_k ≠ ∅ ⟹ k ≤ min(δX, δY)`. -/
theorem obs3_10 (X Y : 𝒞) (k : ℤ) :
    ((uSup2 X Y k).Nonempty → max (δ X) (δ Y) ≤ k) ∧
    ((uInf2 X Y k).Nonempty → k ≤ min (δ X) (δ Y)) := by
  constructor
  · rintro ⟨C, hC⟩
    obtain ⟨hk, h₁, h₂⟩ := mem_uSup2.1 hC
    have := h₁.1; have := h₂.1
    omega
  · rintro ⟨C, hC⟩
    obtain ⟨hk, h₁, h₂⟩ := mem_uInf2.1 hC
    have := h₁.1; have := h₂.1
    omega

/-- **Obs 3.12** (l. 805). Si `A ≅ A'`, `u^*(A,A')_k = u^*(A)_k` y `u_*(A,A')_k = u_*(A)_k`. -/
theorem obs3_12 {A A' : 𝒞} (h : A ≅ₜ A') (k : ℤ) :
    uSup2 A A' k = uSup A k ∧ uInf2 A A' k = uInf A k := by
  constructor
  · ext B
    exact ⟨fun hB => hB.1, fun hB => ⟨hB, hB.1, prop14a hB.2 h⟩⟩
  · ext C
    exact ⟨fun hC => hC.1, fun hC => ⟨hC, hC.1, prop14b hC.2 h⟩⟩

/-- **Obs 3.13** (l. 808). Si algún `δ(A_i) > y`, `u^*(A_i)_y = ∅`; si algún `δ(A_i) < z`,
`u_*(A_i)_z = ∅`. -/
theorem obs3_13 {n : ℕ} (A : Fin (n + 1) → 𝒞) {y z : ℤ} :
    ((∃ i, y < δ (A i)) → uSupF A y = ∅) ∧ ((∃ i, δ (A i) < z) → uInfF A z = ∅) := by
  constructor
  · rintro ⟨i, hi⟩
    apply Set.eq_empty_of_subset_empty
    intro B hB
    rw [← (obs3_8 (A i) (z := z)).1 hi]
    exact Set.mem_iInter.1 hB i
  · rintro ⟨i, hi⟩
    apply Set.eq_empty_of_subset_empty
    intro B hB
    rw [← (obs3_8 (A i) (y := y)).2 hi]
    exact Set.mem_iInter.1 hB i

/-- **Obs 3.14** (l. 794), **corregida**. El texto afirma `u_*(A)_{δA} = {A}`; lo correcto es
que `u_*(A)_{δA}` y `u^*(A)_{δA}` son la clase de `≅` de `A`. Coinciden con `{A}` solo si
`≅` es la igualdad, lo que ningún axioma impone. -/
theorem obs3_14 (A : 𝒞) :
    uInf A (δ A) = {C | C ≅ₜ A} ∧ uSup A (δ A) = {B | A ≅ₜ B} := by
  constructor
  · ext C
    exact ⟨fun ⟨h₁, h₂⟩ => prop13c.1 ⟨h₁, h₂⟩, fun h => ⟨h.1, prop13b h⟩⟩
  · ext B
    exact ⟨fun ⟨h₁, h₂⟩ => prop13c.1 ⟨h₁.symm, h₂⟩, fun h => ⟨h.1.symm, prop13b h⟩⟩

end EstructuraConglomerado

end Dimz
