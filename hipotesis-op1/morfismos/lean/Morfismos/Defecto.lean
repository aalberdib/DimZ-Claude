import Morfismos.Rigidez

/-! # Una incrustación conserva el defecto de distributividad -/

set_option linter.style.show false
set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Dimz.Morfismos

open Conglomerado EstructuraConglomerado

variable {𝒞 𝒜 : Type*} [EstructuraConglomerado 𝒞] [EstructuraConglomerado 𝒜]

/-- `D(A,B,C)`, para ternas con cota inferior común. -/
noncomputable def defecto [Ax2O 𝒞] (A B C : 𝒞) : ℤ :=
  δ (A ⇧ B) + δ (A ⇧ C) + δ (B ⇧ C) - δ A - δ B - δ C - δ ((A ⇧ B) ⇧ C) + δ ((A ⇩ B) ⇩ C)

theorem arriba_cong [Ax2O 𝒜] {X X' Y : 𝒜} (e : X ≅ₜ X') : δ (X ⇧ Y) = δ (X' ⇧ Y) :=
  le_antisymm
    (prop34aO (prop15c (prop13b e) (prop29bO X' Y).1) (prop29bO X' Y).2).1
    (prop34aO (prop15c (prop13b e.symm) (prop29bO X Y).1) (prop29bO X Y).2).1

theorem abajo_cong [Ax2O 𝒜] {X X' Y : 𝒜} (e : X ≅ₜ X') (h : mExiste X Y) :
    δ (X ⇩ Y) = δ (X' ⇩ Y) := by
  have s := abajo_specO h
  have h' : mExiste X' Y := prop22c (prop15c s.2.1 (prop13b e)) s.2.2
  have s' := abajo_specO h'
  exact le_antisymm (prop34bO h' (prop15c s.2.1 (prop13b e)) s.2.2).1
    (prop34bO h (prop15c s'.2.1 (prop13b e.symm)) s'.2.2).1

/-- **El defecto se conserva**: si `A`, `B`, `C` tienen cota inferior común `Z` y `φ` es una
incrustación, `D(φA, φB, φC) = D(A, B, C)`. -/
theorem defecto_conserva [Ax2O 𝒞] [ModularO 𝒞] [Ax2O 𝒜] [ModularO 𝒜] (h5 : Ax5i 𝒞)
    {φ : 𝒞 → 𝒜} (h : Incrustacion φ) {A B C Z : 𝒞} (hA : Z ≤ᵤ A) (hB : Z ≤ᵤ B) (hC : Z ≤ᵤ C) :
    defecto (φ A) (φ B) (φ C) = defecto A B C := by
  obtain ⟨s, hs, hu, hc, hM, hsup, hinf⟩ := h.conserva h5
  have up : ∀ X Y, δ (φ X ⇧ φ Y) = δ (X ⇧ Y) + s := fun X Y => by rw [← (hsup X Y).1, hs]
  have m1 : mExiste A B := prop22c hA hB
  have m2 : mExiste (A ⇩ B) C := prop22c (prop34bO m1 hA hB) hC
  have m2' := (hinf _ _ m2).1
  have e1 : δ ((φ A ⇧ φ B) ⇧ φ C) = δ ((A ⇧ B) ⇧ C) + s := by
    rw [← arriba_cong (hsup A B), up]
  have e2 : δ ((φ A ⇩ φ B) ⇩ φ C) = δ ((A ⇩ B) ⇩ C) + s := by
    rw [← abajo_cong (hinf A B m1).2.2 m2', ← ((hinf _ _ m2).2.2).1, hs]
  unfold defecto
  rw [up, up, up, e1, e2, hs, hs, hs]
  ring

end Dimz.Morfismos
