import EspacioKn.Real
import HilbertIIIV.AnilloLin

/-!
# Las ventanas de `Lin K` cumplen el teorema, en todo nivel

No vacuidad: para todo cuerpo `K`, todo nivel `m ∈ ℤ` (también negativo) y toda altura `N`, `Lin K`
tiene una ventana de altura `N` sobre un fondo de nivel `m`, y si `N ≥ 4` es el retículo de
subespacios de un `D^N`. El anillo es `K` (`HilbertIIIV/AnilloLin.lean`), así que los puntos afines de
la ventana son `Kⁿ` (`lin_espacio_Kn`); con `K = ℝ`, son `ℝⁿ`.
-/

namespace HilbertIIIV

open Dimz Dimz.Sato Orden Resto

universe u

theorem lin_ventana_Kn {K : Type u} [Field K] {o Ω : Sato.Lin K} (hoΩ : o ≤ Ω) {N : ℕ}
    (hN4 : 4 ≤ N) (hN : Valuado.v Ω = Valuado.v o + N) :
    ∃ (D : Type u) (_ : DivisionRing D),
      Nonempty (Set.Icc o Ω ≃o Submodule D (Fin N → D)) :=
  (veblen_young hoΩ hN4 hN).1 ⟨lin_generada o Ω, lin_tresPuntos o Ω⟩

/-- En todo nivel `m`, también negativo, hay ventanas de cualquier altura. -/
theorem lin_ventanas_en_todo_nivel (K : Type u) [Field K] (m : ℤ) (N : ℕ) :
    ∃ o Ω : Sato.Lin K, o ≤ Ω ∧ Valuado.v o = m ∧ Valuado.v Ω = m + N := by
  obtain ⟨o, -, -, -, -, ho, -⟩ := planos_en_todo_nivel K m
  have : ∀ N : ℕ, ∃ Ω : Sato.Lin K, o ≤ Ω ∧ Valuado.v Ω = m + N := by
    intro N
    induction N with
    | zero => exact ⟨o, le_rfl, by simpa using ho⟩
    | succ N ih =>
      obtain ⟨A, hA, hAv⟩ := ih
      obtain ⟨B, h1, h2, -⟩ := RedModular.fuera A A le_rfl
      have h2' : Valuado.v B = Valuado.v A + 1 := h2
      exact ⟨B, hA.trans h1, by rw [h2', hAv]; push_cast; ring⟩
  obtain ⟨Ω, h1, h2⟩ := this N
  exact ⟨o, Ω, h1, ho, h2⟩

/-- **En `Lin K` los puntos afines de una ventana son `Kⁿ`**, con `K` el cuerpo del modelo, en todo
nivel: ventana de altura `n + 1 ≥ 4`, hiperplano `I` cualquiera, puntos afines `O ≠ E`. -/
theorem lin_espacio_Kn {K : Type u} [Field K] {o Ω I O E : Sato.Lin K} (hoI : o ≤ I) (hI : I ≤ Ω)
    (hvI : Valuado.v I + 1 = Valuado.v Ω) (C : Carta.Coord o Ω I O E) {n : ℕ} (hn3 : 3 ≤ n)
    (hn : Valuado.v Ω = Valuado.v o + 1 + n) :
    ∃ (S : EspAf o Ω I) (f : Kc S C ≃+* K) (Ψ : Vc S C ≃+ (Fin n → K)),
      (∀ (a : Kc S C) (P : Vc S C), Ψ (a • P) = f a • Ψ P) ∧
      (∀ X P Z : Vc S C, X ≠ P →
        (Z.1 ≤ X.1 ⊔ P.1 ↔ ∃ t : K, Ψ Z = Ψ X + t • (Ψ P - Ψ X))) ∧
      (∀ y : EspAf.Obj o Ω I, ∃ W : AffineSubspace K (Fin n → K),
        (W : Set (Fin n → K)).Nonempty ∧ ∀ P, Ψ P ∈ W ↔ P.1 ≤ y.1) ∧
      (∀ W : AffineSubspace K (Fin n → K), (W : Set (Fin n → K)).Nonempty →
        ∃ y : EspAf.Obj o Ω I, ∀ P, Ψ P ∈ W ↔ P.1 ≤ y.1) := by
  have S : EspAf o Ω I :=
    .de_altura (lin_generada o Ω) (lin_tresPuntos o Ω) (by omega) hoI hI hvI
  obtain ⟨π, hπ, hπΩ, c, e, -⟩ := S.plano3 C.hO C.hE C.hE
  have hh := S.rec_inf hπ hπΩ fun h => C.hO.2.2 (c.trans h)
  obtain ⟨H, ⟨g⟩⟩ := anillo_lin_K hπ hh inf_le_left (EspAf.bajaC C c e)
  let _ := H.anillo (EspAf.bajaC C c e)
  let f : Kc S C ≃+* K := (S.eqAnillo C hπ hπΩ c e).trans g.symm
  exact ⟨S, f, S.espacio_de_anillo C f hn⟩

end HilbertIIIV
