import Ax3Debil.Equivalencia

/-!
# La propiedad fundamental de la congruencia con el Ax3 por predecesores y sucesores

* `cong_de_uSup_suc`: la vuelta hacia arriba (mismas cotas superiores en **algún** nivel mayor
  implica congruencia) usa solo Ax2 y el Ax3.b por sucesores (`Ax3bSuc`), sin el Ax3.a.
* `cong_de_uInf_pred`: la vuelta hacia abajo usa solo Ax2 y el Ax3.a por predecesores (`Ax3aPred`).
* `fundamental_pred`: las cuatro formas de la congruencia, con Ax2, `Ax3aPred` y `Ax3bSuc`.

Vale en todos los niveles, positivos y negativos.
-/

set_option linter.style.show false

namespace Dimz.EstructuraConglomerado

open Conglomerado

variable {𝒞 : Type*} [EstructuraConglomerado 𝒞]

/-- Vuelta hacia arriba: si `A` y `B` tienen el mismo nivel y las mismas cotas superiores en algún
nivel `z > δA`, son congruentes. Usa solo Ax2 y el Ax3.b por sucesores. -/
theorem cong_de_uSup_suc [Ax2O 𝒞] (h3 : Ax3bSuc 𝒞) {A B : 𝒞} (hAB : δ A = δ B)
    (h : ∃ z > δ A, ∀ X : 𝒞, δ X = z → (A ≤ᵤ X ↔ B ≤ᵤ X)) : A ≅ₜ B := by
  obtain ⟨z, hz, hX⟩ := h
  have hb : Ax3b 𝒞 := ax3b_de_uno (unob_de_suc h3)
  obtain ⟨E, hE, hAE⟩ := prop16a A (y := z) hz.le
  obtain ⟨D, hD, hAD, hinf⟩ := hb A E (by omega) hAE z hz
  have hBA : B ≤ᵤ A := hinf B ((hX E hE).1 hAE) ((hX D hD).1 hAD)
  exact (prop13c.1 ⟨hAB.symm, hBA⟩).symm

/-- Vuelta hacia abajo: mismas cotas inferiores en algún nivel `w < δA`. Usa solo Ax2 y el Ax3.a por
predecesores. -/
theorem cong_de_uInf_pred [Ax2O 𝒞] (h3 : Ax3aPred 𝒞) {A B : 𝒞} (hAB : δ A = δ B)
    (h : ∃ w < δ A, ∀ X : 𝒞, δ X = w → (X ≤ᵤ A ↔ X ≤ᵤ B)) : A ≅ₜ B := by
  obtain ⟨w, hw, hX⟩ := h
  refine cong_por_un_nivel (uno_de_pred h3) hAB hw ?_
  ext X
  exact ⟨fun hx => ⟨hx.1, (hX X hx.1).1 hx.2⟩, fun hx => ⟨hx.1, (hX X hx.1).2 hx.2⟩⟩

/-- Propiedad fundamental con el Ax3 por predecesores y sucesores: para `δA = δB` son equivalentes
`A ≅ B`, mismas cotas superiores en algún nivel mayor y mismas cotas inferiores en algún nivel
menor. -/
theorem fundamental_pred [Ax2O 𝒞] (ha : Ax3aPred 𝒞) (hb : Ax3bSuc 𝒞) {A B : 𝒞} (hAB : δ A = δ B) :
    (A ≅ₜ B ↔ ∃ z > δ A, ∀ X : 𝒞, δ X = z → (A ≤ᵤ X ↔ B ≤ᵤ X)) ∧
    (A ≅ₜ B ↔ ∃ w < δ A, ∀ X : 𝒞, δ X = w → (X ≤ᵤ A ↔ X ≤ᵤ B)) :=
  ⟨⟨fun hc => ⟨δ A + 1, by omega, fun _ _ => ⟨fun h => prop14a h hc, fun h => prop14a h hc.symm⟩⟩,
      cong_de_uSup_suc hb hAB⟩,
    ⟨fun hc => ⟨δ A - 1, by omega, fun _ _ => ⟨fun h => prop14b h hc, fun h => prop14b h hc.symm⟩⟩,
      cong_de_uInf_pred ha hAB⟩⟩

end Dimz.EstructuraConglomerado
