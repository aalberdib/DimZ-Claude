import Congruencia.Familias

/-!
# El teorema de incidencia con tres objetos equivale al Ax4

Con solo Ax2O. La familia `X, X ⇧ Z, Z` convierte el teorema de incidencia en
`M(X,Z) + m(X,Z) = δX + δZ`. Con dos objetos el enunciado es una identidad.
-/

namespace Dimz
namespace Congruencia

open Conglomerado EstructuraConglomerado

variable {𝒞 : Type*} [EstructuraConglomerado 𝒞]

/-- El enunciado del teorema de incidencia para la familia `A 0, …, A n`. -/
def Incide [Ax2O 𝒞] (A : ℕ → 𝒞) (n : ℕ) : Prop :=
  δ (supIt A n) - δ (infIt A n) =
    ∑ k ∈ Finset.range n, (δ (infIt A k ⇧ A (k + 1)) - δ (supIt A k ⇩ A (k + 1)))

/-- Con dos objetos (`n = 1`) el enunciado es una identidad: no dice nada. -/
theorem incide_dos [Ax2O 𝒞] (A : ℕ → 𝒞) : Incide A 1 := by
  simp [Incide, supIt, infIt]

/-- La familia `X, X ⇧ Z, Z` (constante `Z` desde el índice 2). -/
noncomputable def terna [Ax2O 𝒞] (X Z : 𝒞) : ℕ → 𝒞
  | 0 => X
  | 1 => X ⇧ Z
  | _ + 2 => Z

/-- Con solo Ax2O: el teorema para la terna `X, X ⇧ Z, Z` es el Ax4 del par `X, Z`. -/
theorem incide_terna_iff [Ax2O 𝒞] {X Z : 𝒞} (h : mExiste X Z) :
    Incide (terna X Z) 2 ↔ MValO X Z = δ X + δ Z - mVal X Z := by
  obtain ⟨hX, hZ⟩ := prop29bO X Z
  have hmX : mExiste X (X ⇧ Z) := prop22cO (prop15a X) hX
  have hmZ : mExiste (X ⇧ Z) Z := prop22cO hZ (prop15a Z)
  -- S₁ ≅ X⇧Z, S₂ ≅ X⇧Z
  have s1 : X ⇧ (X ⇧ Z) ≅ₜ X ⇧ Z := prop29cO.1 hX
  have s2 : (X ⇧ (X ⇧ Z)) ⇧ Z ≅ₜ X ⇧ Z :=
    (prop29dO _ _).trans (prop29cO.1 (prop14b hZ s1.symm) |>.trans s1)
  -- I₁ ≅ X, I₂ ≅ X⇩Z
  have i1 : X ⇩ (X ⇧ Z) ≅ₜ X := (prop30cO hmX).1 hX
  have hm1 : mExiste (X ⇩ (X ⇧ Z)) Z := by
    obtain ⟨a, b⟩ := prop30bO h
    exact prop22cO (prop14b a i1.symm) b
  have i2 : (X ⇩ (X ⇧ Z)) ⇩ Z ≅ₜ X ⇩ Z := prop31aO i1 hm1
  have u1 : (X ⇩ (X ⇧ Z)) ⇧ Z ≅ₜ X ⇧ Z := prop31bO i1
  have hs : Z ≤ᵤ X ⇧ (X ⇧ Z) := prop14b hZ s1.symm
  have d1 : (X ⇧ (X ⇧ Z)) ⇩ Z ≅ₜ Z := by
    have hm : mExiste Z (X ⇧ (X ⇧ Z)) := prop22cO (prop15a Z) hs
    exact (prop30dO (prop22cO hs (prop15a Z))).trans ((prop30cO hm).1 hs)
  have e : Incide (terna X Z) 2 ↔
      δ ((X ⇧ (X ⇧ Z)) ⇧ Z) - δ ((X ⇩ (X ⇧ Z)) ⇩ Z) =
        (δ (X ⇧ (X ⇧ Z)) - δ (X ⇩ (X ⇧ Z))) +
          (δ ((X ⇩ (X ⇧ Z)) ⇧ Z) - δ ((X ⇧ (X ⇧ Z)) ⇩ Z)) := by
    unfold Incide
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    rfl
  rw [e, s2.1, i2.1, s1.1, i1.1, u1.1, d1.1, (arriba_specO X Z).1, (abajo_specO h).1]
  constructor <;> intro <;> omega

/-- **El teorema de incidencia equivale al Ax4** (con Ax2O): vale para toda familia finita con
cota inferior común si y solo si vale el Ax4; y basta pedirlo para tres objetos. -/
theorem incidencia_iff_ax4 [Ax2O 𝒞] :
    List.TFAE [ModularO 𝒞,
      ∀ (A : ℕ → 𝒞) (n : ℕ), (∃ L : 𝒞, ∀ i ≤ n, L ≤ᵤ A i) → Incide A n,
      ∀ A : ℕ → 𝒞, (∃ L : 𝒞, ∀ i ≤ 2, L ≤ᵤ A i) → Incide A 2] := by
  tfae_have 1 → 2 := fun h A n hc => by
    haveI := h
    exact incidencia A n hc
  tfae_have 2 → 3 := fun h A hc => h A 2 hc
  tfae_have 3 → 1 := fun h => by
    refine ⟨fun X Z hm => (incide_terna_iff hm).1 (h _ ⟨X ⇩ Z, ?_⟩)⟩
    obtain ⟨a, b⟩ := prop30bO hm
    intro i hi
    match i, hi with
    | 0, _ => exact a
    | 1, _ => exact prop15c a (prop29bO X Z).1
    | 2, _ => exact b
  tfae_finish

end Congruencia
end Dimz
