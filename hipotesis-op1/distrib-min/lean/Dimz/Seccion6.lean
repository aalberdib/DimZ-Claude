import Dimz.Cociente

/-!
# Dimensiones en ℤ, Sección 6: Axioma de Construcción (Ax3)

Formalización de la Sección 6 de *Dimensiones en ℤ* v6.1 (líneas 1459 a 1523 del .tex), sobre
la base acordada: Ax2 con igualdades, Ax1c corregido y `↑`/`↓` en el cociente `𝒞/≅`.

## Decisiones de representación

* `Ax3` es una clase sobre `Ax2` (necesita `↑`). En Ax3.b el texto escribe `A ≅ (B ↓ D)` sin
  decir que exista `m(B,D)`; la Obs 6.6 lo deduce. Aquí la existencia va explícita en el
  axioma, y `obs6_6_texto` prueba que la forma del texto ya la obliga (si no existiera
  `m(B,D)`, `B ↓ D` sería `B`, y `A ≅ B` es imposible porque `δ(A) < δ(B)`).
* Las formas en el cociente (`ax3a_cociente`, `ax3b_cociente`, `prop37_cociente`) dan los
  mismos enunciados con igualdad de clases.

## Hallazgos

* Con Ax3 se completa la **Proposición 37** (`u` cumple D2) para todo nivel, no solo los
  adyacentes; no necesita Ax1.
* El modelo `ℤ × ℤ`, que probaba la consistencia de Ax1 + Ax2, **no cumple Ax3**
  (`ZZ_no_ax3`): con `A = (0,0)` y `B = (1,1)` no hay `C ∈ [1]` con `B ≅ A ↑ C`.
-/

set_option linter.style.show false

namespace Dimz

namespace EstructuraConglomerado

open Conglomerado

variable {𝒞 : Type*} [EstructuraConglomerado 𝒞]

/-! ## Axioma 3 -/

/-- **Axioma 3 (de Construcción)** (l. 1466). Sean `x < y`, `A ∈ [x]`, `B ∈ [y]` con `AuB`:
* a) `(∀ z < y)(∃ C ∈ [z])(B ≅ A ↑ C)`;
* b) `(∀ w > x)(∃ D ∈ [w])(A ≅ B ↓ D)`, con `m(B,D)` existente (Obs 6.6). -/
class Ax3 (𝒞 : Type*) [EstructuraConglomerado 𝒞] [Ax2 𝒞] : Prop where
  ax3a : ∀ A B : 𝒞, δ A < δ B → A ≤ᵤ B → ∀ z, z < δ B → ∃ C : 𝒞, δ C = z ∧ B ≅ₜ A ↟ C
  ax3b : ∀ A B : 𝒞, δ A < δ B → A ≤ᵤ B → ∀ w, δ A < w →
    ∃ D : 𝒞, δ D = w ∧ mExiste B D ∧ A ≅ₜ B ↡ D

/-! ## Observaciones 6.1 a 6.6 -/

/-- **Obs 6.1** (l. 1476). En Ax3.a, `CuB`. -/
theorem obs6_1 [Ax2 𝒞] {A B C : 𝒞} (h : B ≅ₜ A ↟ C) : C ≤ᵤ B :=
  prop14b (prop29b A C).2 h.symm

/-- **Obs 6.2** (l. 1477). En Ax3.b, `AuD`. -/
theorem obs6_2 {A B D : 𝒞} (hm : mExiste B D) (h : A ≅ₜ B ↡ D) : A ≤ᵤ D :=
  prop14a (prop30b hm).2 h.symm

/-- **Obs 6.3** (l. 1478). En Ax3, ni `{C, B}` ni `{D, A}` están en un mismo `ℤ`-espacio
(`{A, B}` tampoco, por hipótesis). -/
theorem obs6_3 {A B C D : 𝒞} {z w : ℤ} (hz : z < δ B) (hw : δ A < w) (hC : δ C = z)
    (hD : δ D = w) : δ C ≠ δ B ∧ δ D ≠ δ A := by
  omega

/-- **Obs 6.6** (l. 1481), en la forma del texto: si `δ(A) ≠ δ(B)` y `A ≅ B ↓ D`, entonces
existe `m(B,D)`. -/
theorem obs6_6_texto {A B D : 𝒞} (hδ : δ A ≠ δ B) (h : A ≅ₜ B ↡ D) : mExiste B D := by
  by_contra hm
  rw [Clase.flechaAbajo_of_not hm] at h
  exact hδ h.1

/-! ## Proposiciones 41 a 43 -/

/-- **Proposición 41.a** (l. 1487). Si `x < y` y `AuB`, existe `C ∈ [x]` con `B ≅ A ↑ C` y
`A ≇ C`. -/
theorem prop41a [Ax2 𝒞] [Ax3 𝒞] {A B : 𝒞} (hxy : δ A < δ B) (hAB : A ≤ᵤ B) :
    ∃ C : 𝒞, δ C = δ A ∧ B ≅ₜ A ↟ C ∧ ¬ A ≅ₜ C := by
  obtain ⟨C, hC, hB⟩ := Ax3.ax3a A B hxy hAB (δ A) hxy
  refine ⟨C, hC, hB, fun hAC => ?_⟩
  have h1 : A ↟ C ≅ₜ A := (Clase.arriba_congr (cong_refl A) hAC.symm).trans (prop29a A)
  have := (hB.trans h1).1
  omega

/-- **Proposición 41.b** (l. 1488). Si `x < y` y `AuB`, existe `D ∈ [y]` con `A ≅ B ↓ D` y
`B ≇ D`. -/
theorem prop41b [Ax2 𝒞] [Ax3 𝒞] {A B : 𝒞} (hxy : δ A < δ B) (hAB : A ≤ᵤ B) :
    ∃ D : 𝒞, δ D = δ B ∧ mExiste B D ∧ A ≅ₜ B ↡ D ∧ ¬ B ≅ₜ D := by
  obtain ⟨D, hD, hm, hA⟩ := Ax3.ax3b A B hxy hAB (δ B) hxy
  refine ⟨D, hD, hm, hA, fun hBD => ?_⟩
  have h1 : B ↡ D ≅ₜ B := (Clase.abajo_congr (cong_refl B) hBD.symm).trans (prop30a B)
  have := (hA.trans h1).1
  omega

/-- **Proposición 42** (l. 1505). Para todo `A` y todo `y`, existe `B ∈ [y]` con `∃ m(A,B)`. -/
theorem prop42 [Ax2 𝒞] [Ax3 𝒞] (A : 𝒞) (y : ℤ) : ∃ B : 𝒞, δ B = y ∧ mExiste A B := by
  obtain ⟨C, hC, hCA⟩ := prop16b A (z := min (δ A) y - 1) (by omega)
  obtain ⟨B, hB, hm, -⟩ := Ax3.ax3b C A (by omega) hCA y (by omega)
  exact ⟨B, hB, hm⟩

/-- **Proposición 43** (l. 1516). Si `x < y`, `x < z` y `δ(A) = x`, existen `B ∈ [y]` y
`C ∈ [z]` con `A ≅ B ↓ C`. -/
theorem prop43 [Ax2 𝒞] [Ax3 𝒞] (A : 𝒞) {y z : ℤ} (hy : δ A < y) (hz : δ A < z) :
    ∃ B C : 𝒞, δ B = y ∧ δ C = z ∧ mExiste B C ∧ A ≅ₜ B ↡ C := by
  obtain ⟨B, hB, hAB⟩ := prop16a A (y := y) hy.le
  obtain ⟨C, hC, hm, hA⟩ := Ax3.ax3b A B (by omega) hAB z hz
  exact ⟨B, C, hB, hC, hm, hA⟩

/-! ## Proposición 37 completa -/

/-- **Proposición 37.a** (l. 1388). Para todo `y > δ(A)` existe `B ∈ [y]` con `¬ AuB`. -/
theorem prop37a [Ax2 𝒞] [Ax3 𝒞] (A : 𝒞) {y : ℤ} (hy : δ A < y) :
    ∃ B : 𝒞, δ B = y ∧ ¬ A ≤ᵤ B := by
  obtain ⟨C, hC, hAC⟩ := prop16a A (y := y + 1) (by omega)
  obtain ⟨B, hB, hcong⟩ := Ax3.ax3a A C (by omega) hAC y (by omega)
  refine ⟨B, hB, fun hAB => ?_⟩
  have := (hcong.trans (prop29c.1 hAB)).1
  omega

/-- **Proposición 37.b** (l. 1390). Para todo `y < δ(A)` existe `B ∈ [y]` con `¬ BuA`. -/
theorem prop37b [Ax2 𝒞] [Ax3 𝒞] (A : 𝒞) {y : ℤ} (hy : y < δ A) :
    ∃ B : 𝒞, δ B = y ∧ ¬ B ≤ᵤ A := by
  obtain ⟨C, hC, hCA⟩ := prop16b A (z := y - 1) (by omega)
  obtain ⟨B, hB, hm, hcong⟩ := Ax3.ax3b C A (by omega) hCA y (by omega)
  refine ⟨B, hB, fun hBA => ?_⟩
  have hm' : mExiste B A := (obs4_10 A B).1.1 hm
  have h1 : A ↡ B ≅ₜ B := (prop30d hm).trans ((prop30c hm').1 hBA)
  have := (hcong.trans h1).1
  omega

/-- **Proposición 37** completa: `u` cumple D2 en todos los niveles. -/
theorem prop37 [Ax2 𝒞] [Ax3 𝒞] (A : 𝒞) :
    (∀ y, δ A < y → ∃ B : 𝒞, δ B = y ∧ ¬ A ≤ᵤ B) ∧
      (∀ y, y < δ A → ∃ B : 𝒞, δ B = y ∧ ¬ B ≤ᵤ A) :=
  ⟨fun _ hy => prop37a A hy, fun _ hy => prop37b A hy⟩

end EstructuraConglomerado

/-! ## Formas en el cociente `𝒞/≅` -/

namespace Clase

open Conglomerado EstructuraConglomerado

set_option warn.classDefReducibility false in
attribute [local instance] EstructuraConglomerado.congSetoid

variable {𝒞 : Type*} [EstructuraConglomerado 𝒞]

/-- **Ax3.a en el cociente.** Si `δa < δb` y `a ≤ b`, para todo `z < δb` hay `c` con
`δc = z` y `b = a ↑ c`. -/
theorem ax3a_cociente [Ax2 𝒞] [Ax3 𝒞] {a b : Clase 𝒞} (hδ : δC a < δC b) (hab : a ≤ b) {z : ℤ}
    (hz : z < δC b) : ∃ c : Clase 𝒞, δC c = z ∧ b = a ⊔ c := by
  induction a using Quotient.inductionOn
  induction b using Quotient.inductionOn
  rename_i A B
  obtain ⟨C, hC, h⟩ := Ax3.ax3a A B hδ hab z hz
  exact ⟨⟦C⟧, hC, mk_eq.2 h⟩

/-- **Ax3.b en el cociente.** Si `δa < δb` y `a ≤ b`, para todo `w > δa` hay `d` con
`δd = w`, `b ↓ d` existente y `a = b ↓ d`. -/
theorem ax3b_cociente [Ax2 𝒞] [Ax3 𝒞] {a b : Clase 𝒞} (hδ : δC a < δC b) (hab : a ≤ b) {w : ℤ}
    (hw : δC a < w) : ∃ d : Clase 𝒞, δC d = w ∧ ExisteInf b d ∧ a = abajo b d := by
  induction a using Quotient.inductionOn
  induction b using Quotient.inductionOn
  rename_i A B
  obtain ⟨D, hD, hm, h⟩ := Ax3.ax3b A B hδ hab w hw
  exact ⟨⟦D⟧, hD, existeInf_mk.2 hm, mk_eq.2 h⟩

/-- **Proposición 37 en el cociente.** -/
theorem prop37_cociente [Ax2 𝒞] [Ax3 𝒞] (a : Clase 𝒞) :
    (∀ y, δC a < y → ∃ b : Clase 𝒞, δC b = y ∧ ¬ a ≤ b) ∧
      (∀ y, y < δC a → ∃ b : Clase 𝒞, δC b = y ∧ ¬ b ≤ a) := by
  induction a using Quotient.inductionOn
  rename_i A
  refine ⟨fun y hy => ?_, fun y hy => ?_⟩
  · obtain ⟨B, hB, h⟩ := prop37a A hy
    exact ⟨⟦B⟧, hB, h⟩
  · obtain ⟨B, hB, h⟩ := prop37b A hy
    exact ⟨⟦B⟧, hB, h⟩

end Clase

/-! ## `ℤ × ℤ` no cumple Ax3 -/

open Conglomerado EstructuraConglomerado in
/-- El modelo `ℤ × ℤ` (Ax1 + Ax2) **no cumple Ax3**: con `A = (0,0)`, `B = (1,1)` y `z = 1`
no existe `C ∈ [1]` con `B ≅ A ↑ C`. -/
theorem ZZ_no_ax3 : ¬ Ax3 ZZ := by
  intro h
  have hAB : (⟨0, 0⟩ : ZZ) ≤ᵤ ⟨1, 1⟩ := (ZZ.u_iff _ _).2 ⟨by decide, by decide⟩
  obtain ⟨C, hC, hcong⟩ := h.ax3a ⟨0, 0⟩ ⟨1, 1⟩ (by decide) hAB 1 (by decide)
  have hCB := (ZZ.u_iff _ _).1 (obs6_1 hcong)
  have hC' : C.x + C.y = 1 := hC
  dsimp only at hCB
  have hAC : (⟨0, 0⟩ : ZZ) ≤ᵤ C := (ZZ.u_iff _ _).2 ⟨by dsimp only; omega, by dsimp only; omega⟩
  have := (hcong.trans (prop29c.1 hAC)).1
  have h2 : δ (⟨1, 1⟩ : ZZ) = 2 := rfl
  omega

end Dimz
