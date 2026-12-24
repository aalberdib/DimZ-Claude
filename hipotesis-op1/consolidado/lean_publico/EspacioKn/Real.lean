import EspacioKn.Unico
import HilbertIIIV.ContinuidadAnillo

/-!
# Con orden y continuidad, el espacio es `ℝⁿ`

Si valen AxO1 y AxO2 y la recta `O ⊔ E` cumple Dedekind (`Carta.Completa`, propiedad, no axioma),
el anillo `K` de la ventana es `ℝ` y los puntos afines son `ℝⁿ` con sus rectas afines, en
cualquier nivel.
-/

set_option linter.unusedSectionVars false

namespace HilbertIIIV

open Resto Resto.Valuado Orden

variable {α : Type*} [Lattice α] [Valuado α]
variable {o Ω I O E : α}

/-- La identificación de `K` con el anillo de la carta de un plano `π` por `O ⊔ E`. -/
noncomputable def EspAf.eqAnillo (S : EspAf o Ω I) (C : Carta.Coord o Ω I O E) {π : α}
    (hπ : Pla o π) (hπΩ : π ≤ Ω) (c : O ≤ π) (e : E ≤ π) :
    letI := (S.carta hπ hπΩ C.hO c).anillo (EspAf.bajaC C c e)
    Kc S C ≃+* Carta.Lin o π (π ⊓ I) O E :=
  letI := (S.carta hπ hπΩ C.hO c).anillo (EspAf.bajaC C c e)
  { EspAf.eqL S C hπΩ c e with
    map_mul' := fun a b => Subtype.ext (S.Kc_mul C hπ hπΩ c e a b)
    map_add' := fun a b => Subtype.ext (S.Kc_add C hπ hπΩ c e a b) }

/-- **Cambio de anillo.** Si `K` es isomorfo a `F`, los puntos afines son `Fⁿ`, con las rectas y los
objetos en correspondencia con las rectas y los subespacios afines de `Fⁿ`. -/
theorem EspAf.espacio_de_anillo {F : Type*} [DivisionRing F] (S : EspAf o Ω I)
    (C : Carta.Coord o Ω I O E) (f : Kc S C ≃+* F) {n : ℕ} (hn : v Ω = v o + 1 + n) :
    ∃ Ψ : Vc S C ≃+ (Fin n → F),
      (∀ (a : Kc S C) (P : Vc S C), Ψ (a • P) = f a • Ψ P) ∧
      (∀ X P Z : Vc S C, X ≠ P →
        (Z.1 ≤ X.1 ⊔ P.1 ↔ ∃ t : F, Ψ Z = Ψ X + t • (Ψ P - Ψ X))) ∧
      (∀ y : EspAf.Obj o Ω I, ∃ W : AffineSubspace F (Fin n → F),
        (W : Set (Fin n → F)).Nonempty ∧ ∀ P, Ψ P ∈ W ↔ P.1 ≤ y.1) ∧
      (∀ W : AffineSubspace F (Fin n → F), (W : Set (Fin n → F)).Nonempty →
        ∃ y : EspAf.Obj o Ω I, ∀ P, Ψ P ∈ W ↔ P.1 ≤ y.1) := by
  obtain ⟨Φ, -, -, -, -, -, -, -⟩ := S.espacio_Kn C hn
  let Ψ : Vc S C ≃+ (Fin n → F) :=
    Φ.toAddEquiv.trans (AddEquiv.piCongrRight fun _ => f.toAddEquiv)
  have hs (a : Kc S C) (P : Vc S C) : Ψ (a • P) = f a • Ψ P := by
    funext i
    show f (Φ (a • P) i) = f a * f (Φ P i)
    rw [map_smul, Pi.smul_apply, smul_eq_mul, map_mul]
  refine ⟨Ψ, hs, fun X P Z hXP => ?_, fun y => ?_, fun W hW => ?_⟩
  · rw [EspAf.rectasE hXP]
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨f a, by rw [map_add, hs, map_sub]⟩
    · rintro ⟨t, ht⟩
      refine ⟨f.symm t, Ψ.injective ?_⟩
      rw [ht, map_add, hs, map_sub, RingEquiv.apply_symm_apply]
  · let W : AffineSubspace F (Fin n → F) :=
      { carrier := {q | Ψ.symm q ∈ S.subesp C y.1}
        smul_vsub_vadd_mem' := fun c q₁ q₂ q₃ h₁ h₂ h₃ => by
          have h := (S.subesp C y.1).smul_vsub_vadd_mem (f.symm c) h₁ h₂ h₃
          have e : Ψ.symm (c • (q₁ -ᵥ q₂) +ᵥ q₃) =
              f.symm c • (Ψ.symm q₁ -ᵥ Ψ.symm q₂) +ᵥ Ψ.symm q₃ := by
            apply Ψ.injective
            simp only [vsub_eq_sub, vadd_eq_add]
            rw [AddEquiv.apply_symm_apply, map_add, hs, map_sub, RingEquiv.apply_symm_apply,
              AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
          show Ψ.symm (c • (q₁ -ᵥ q₂) +ᵥ q₃) ∈ S.subesp C y.1
          rw [e]; exact h }
    have hm (P : Vc S C) : Ψ P ∈ W ↔ P.1 ≤ y.1 := by
      show Ψ.symm (Ψ P) ∈ S.subesp C y.1 ↔ _
      rw [AddEquiv.symm_apply_apply]; exact Iff.rfl
    obtain ⟨P, hP, hPy⟩ := S.hay_afin y.2.1 y.2.2.1 y.2.2.2
    exact ⟨W, ⟨Ψ (S.pt C hP), (hm _).2 hPy⟩, hm⟩
  · let W' : AffineSubspace (Kc S C) (Vc S C) :=
      { carrier := {P | Ψ P ∈ W}
        smul_vsub_vadd_mem' := fun c p₁ p₂ p₃ h₁ h₂ h₃ => by
          have h := W.smul_vsub_vadd_mem (f c) h₁ h₂ h₃
          show Ψ (c • (p₁ - p₂) + p₃) ∈ W
          rw [map_add, hs, map_sub]; exact h }
    obtain ⟨q, hq⟩ := hW
    have hW' : (W' : Set (Vc S C)).Nonempty :=
      ⟨Ψ.symm q, show Ψ (Ψ.symm q) ∈ W by rw [AddEquiv.apply_symm_apply]; exact hq⟩
    obtain ⟨y, h1, h2, h3, h4⟩ := EspAf.subesp_sobre hW'
    refine ⟨⟨y, h1, h2, h3⟩, fun P => ?_⟩
    have h5 : P ∈ S.subesp C y ↔ P ∈ W' := by rw [h4]
    exact h5.symm

/-- **El espacio es `ℝⁿ`.** Con AxO1, AxO2 y Dedekind en la recta `O ⊔ E` (leído en la carta de un
plano `π` que la contiene), el anillo de la ventana es `ℝ`. Con `espacio_de_anillo`, los puntos
afines son `ℝⁿ`, con sus rectas y sus subespacios afines. -/
theorem espacio_Rn {R : α → α → α → α → Prop} (h1 : AxO1 R) (h2 : AxO2 R) (S : EspAf o Ω I)
    (C : Carta.Coord o Ω I O E) {π : α} (hπ : Pla o π) (hπΩ : π ≤ Ω) (c : O ≤ π) (e : E ≤ π)
    (hD : Carta.Completa R (S.carta hπ hπΩ C.hO c) (EspAf.bajaC C c e)) {n : ℕ}
    (hn : v Ω = v o + 1 + n) :
    ∃ (f : Kc S C ≃+* ℝ) (Ψ : Vc S C ≃+ (Fin n → ℝ)),
      (∀ (a : Kc S C) (P : Vc S C), Ψ (a • P) = f a • Ψ P) ∧
      (∀ X P Z : Vc S C, X ≠ P →
        (Z.1 ≤ X.1 ⊔ P.1 ↔ ∃ t : ℝ, Ψ Z = Ψ X + t • (Ψ P - Ψ X))) ∧
      (∀ y : EspAf.Obj o Ω I, ∃ W : AffineSubspace ℝ (Fin n → ℝ),
        (W : Set (Fin n → ℝ)).Nonempty ∧ ∀ P, Ψ P ∈ W ↔ P.1 ≤ y.1) ∧
      (∀ W : AffineSubspace ℝ (Fin n → ℝ), (W : Set (Fin n → ℝ)).Nonempty →
        ∃ y : EspAf.Obj o Ω I, ∀ P, Ψ P ∈ W ↔ P.1 ≤ y.1) := by
  letI := (S.carta hπ hπΩ C.hO c).anillo (EspAf.bajaC C c e)
  obtain ⟨-, -, g, hg, -⟩ := Carta.real_de_completa h1 h2 _ _ hD
  let f : Kc S C ≃+* ℝ := (S.eqAnillo C hπ hπΩ c e).trans (RingEquiv.ofBijective g hg)
  exact ⟨f, S.espacio_de_anillo C f hn⟩

end HilbertIIIV
