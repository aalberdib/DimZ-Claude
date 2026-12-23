import Dimz.Seccion6

/-!
# Dimensiones en ℤ: la Observación 6.5 bajo Ax2 (con igualdad) y Ax3

La **Obs 6.5** (l. 1480) afirma que puede haber parejas `A, B` sin `m(A,B)`. La nota al pie
de la **Prop 42** (l. 1513) explica por qué eso no la contradice.

## Resultado

Con Ax2 (con igualdad; en realidad basta Ax2.b con `AuE` y `BuE`) y Ax3.b, `m(A,B)` existe
**siempre** (`mExiste_siempre`). No hace falta Ax1 ni Ax3.a. Por tanto la Obs 6.5 es falsa
bajo los axiomas adoptados, y `↓` es total en el cociente (`existeInf_siempre`).

## Idea de la prueba

1. `L1`: si no existe `m(P,Q)`, `δ(P ↑ Q) = max(δP, δQ) + 1` (Def. 14 y Prop 29.b).
2. `L2`: si no existe `m(P,Q)` y `w > δP`, sea `E = P ↑ Q`. Ax3.b sobre `(P, E, w)` da `D`
   con `δD = w`, `P ≅ E ↓ D`. Entonces tampoco existe `m(D,Q)` (toda cota inferior común
   de `D` y `Q` lo es de `E ↓ D`, luego de `P`), y `δ(D ↑ Q) ≥ δD + δE − δP`.
3. `mismo_nivel`: aplicando `L2` con `w = max(δP, δQ) + 1` y luego `L1` a `(D, Q)` sale
   `δP ≥ δQ`; por simetría `δP = δQ`.
4. Si faltara `m(A,B)`, `L2` con `w = δA + 1` da `D` sin `m(D,B)`, así que
   `δA + 1 = δD = δB = δA`, absurdo.
-/

set_option linter.style.show false

namespace Dimz

namespace EstructuraConglomerado

open Conglomerado

variable {𝒞 : Type*} [EstructuraConglomerado 𝒞]

/-- `∃ m(A,B)` es simétrico. -/
theorem mExiste_comm {A B : 𝒞} (h : mExiste A B) : mExiste B A := by
  obtain ⟨C, hC⟩ := h
  rw [mem_orbInf2] at hC
  exact (le_mVal hC.2 hC.1).1

/-- **L1**. Sin `m(P,Q)`, `δ(P ↑ Q) = max(δP, δQ) + 1`. -/
theorem delta_arriba_sin_m [Ax2 𝒞] {P Q : 𝒞} (h : ¬ mExiste P Q) :
    δ (P ↟ Q) = max (δ P) (δ Q) + 1 := by
  rw [(arriba_spec P Q).1, prop20a h]

/-- **L2**. Sin `m(P,Q)` y con `w > δP`, hay `D ∈ [w]` sin `m(D,Q)` y con
`δ(D ↑ Q) ≥ δD + δ(P ↑ Q) − δP`. -/
theorem paso_sin_m [Ax2 𝒞] [Ax3 𝒞] {P Q : 𝒞} (h : ¬ mExiste P Q) {w : ℤ} (hw : δ P < w) :
    ∃ D : 𝒞, δ D = w ∧ ¬ mExiste D Q ∧ δ D + δ (P ↟ Q) - δ P ≤ δ (D ↟ Q) := by
  set E := P ↟ Q with hE
  have hPE : P ≤ᵤ E := (prop29b P Q).1
  have hQE : Q ≤ᵤ E := (prop29b P Q).2
  have hlt : δ P < δ E := by
    rw [hE, delta_arriba_sin_m h]; omega
  obtain ⟨D, hD, hm, hcong⟩ := Ax3.ax3b P E hlt hPE w hw
  refine ⟨D, hD, ?_, ?_⟩
  · -- toda cota inferior común de `D` y `Q` lo sería de `P` y `Q`
    rintro ⟨X, hX⟩
    rw [mem_orbInf2] at hX
    have hXE : X ≤ᵤ E := prop15c hX.2 hQE
    have hXED : X ≤ᵤ E ↡ D := prop34b hm hXE hX.1
    have hXP : X ≤ᵤ P := prop14b hXED hcong.symm
    exact h (le_mVal hXP hX.2).1
  · -- `E ↑ D ≤ D ↑ Q`, y `δ(E ↑ D) = δE + δD − δP`
    have hPD : P ≤ᵤ D := obs6_2 hm hcong
    have hPF : P ≤ᵤ D ↟ Q := prop15c hPD (prop29b D Q).1
    have hEF : E ≤ᵤ D ↟ Q := prop34a hPF (prop29b D Q).2
    have hEDF : E ↟ D ≤ᵤ D ↟ Q := prop34a hEF (prop29b D Q).1
    have h1 : δ (E ↟ D) = δ E + δ D - mVal E D := by
      rw [(arriba_spec E D).1, prop20b hm]
    have h2 : mVal E D = δ P := by
      rw [← (abajo_spec hm).1]; exact hcong.1.symm
    have h3 := obs3_1 hEDF
    omega

/-- Sin `m(P,Q)`, `P` y `Q` están en el mismo nivel. -/
theorem mismo_nivel_sin_m [Ax2 𝒞] [Ax3 𝒞] {P Q : 𝒞} (h : ¬ mExiste P Q) : δ P = δ Q := by
  have key : ∀ {P Q : 𝒞}, ¬ mExiste P Q → δ Q ≤ δ P := by
    intro P Q h
    obtain ⟨D, hD, hDQ, hle⟩ :=
      paso_sin_m h (w := max (δ P) (δ Q) + 1) (by omega)
    rw [delta_arriba_sin_m h, delta_arriba_sin_m hDQ, hD] at hle
    omega
  exact le_antisymm (key fun h' => h (mExiste_comm h')) (key h)

/-- **Obs 6.5 refutada.** Con Ax2 (con igualdad) y Ax3, `m(A,B)` existe para toda pareja. -/
theorem mExiste_siempre [Ax2 𝒞] [Ax3 𝒞] (A B : 𝒞) : mExiste A B := by
  by_contra h
  obtain ⟨D, hD, hDB, -⟩ := paso_sin_m h (w := δ A + 1) (by omega)
  have h1 := mismo_nivel_sin_m h
  have h2 := mismo_nivel_sin_m hDB
  omega

/-- **Prop 42 sin la nota al pie**: con Ax2 y Ax3, `δ(A ↓ B) = m(A,B)`, `(A ↓ B)uA` y
`(A ↓ B)uB` para toda pareja. -/
theorem abajo_spec_siempre [Ax2 𝒞] [Ax3 𝒞] (A B : 𝒞) :
    δ (A ↡ B) = mVal A B ∧ A ↡ B ≤ᵤ A ∧ A ↡ B ≤ᵤ B :=
  abajo_spec (mExiste_siempre A B)

set_option warn.classDefReducibility false in
attribute [local instance] EstructuraConglomerado.congSetoid

/-- En el cociente `𝒞/≅`, toda pareja de clases tiene ínfimo: `↓` es total. -/
theorem Clase.existeInf_siempre [Ax2 𝒞] [Ax3 𝒞] (a b : Clase 𝒞) : Clase.ExisteInf a b := by
  induction a using Quotient.inductionOn
  induction b using Quotient.inductionOn
  exact (Clase.existeInf_mk).2 (mExiste_siempre _ _)

end EstructuraConglomerado

end Dimz
