import Abiertos.Abiertos
import Consolidado.Sistema

/-! # Los tres resultados, enunciados para todo modelo del sistema mínimo -/

namespace Dimz

namespace EstructuraConglomerado

variable {𝒞 : Type*} [EstructuraConglomerado 𝒞]

/-- `|t_*(A)|_c ≥ ℵ₀` en todo modelo del sistema mínimo. -/
theorem tInf_infinito_minimo (h : SistemaMinimo 𝒞) (A : 𝒞) :
    ∃ f : ℕ → 𝒞, (∀ n, f n ∈ tInf A) ∧ ∀ i j, f i ≅ₜ f j → i = j := by
  obtain ⟨_, i2, i3, _, i5⟩ := completo_iff_minimo.2 h
  exact @tInf_infinito 𝒞 _ i2 i3 i5 A

/-- En todo modelo del sistema mínimo: `(A)_C` tiene un elemento `B ≇ A` si y solo si
no `CuA`. -/
theorem clase_completa_minimo (h : SistemaMinimo 𝒞) (A C : 𝒞) :
    ∃ _ : Ax2O 𝒞, ((∃ B ∈ claseE A C, ¬ B ≅ₜ A) ↔ ¬ C ≤ᵤ A) := by
  obtain ⟨_, i2, i3, _, i5⟩ := completo_iff_minimo.2 h
  exact ⟨i2, @clase_completa 𝒞 _ i2 i3 i5 A C⟩

end EstructuraConglomerado

end Dimz
