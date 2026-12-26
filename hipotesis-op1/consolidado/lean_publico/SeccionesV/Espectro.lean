import SeccionesV.Vigente

/-!
# Valores de `M(A,B)` y `m(A,B)` con `B` en un nivel cualquiera

`{M(A,B) : B ∈ [z]} = {y : y ≥ máx(δA, z)}` y
`{m(A,B) : B ∈ [z], existe m(A,B)} = {y : y ≤ mín(δA, z)}`, para todos los enteros `δA`, `z`.
-/

namespace Dimz.EstructuraConglomerado

open Conglomerado

variable {𝒞 : Type*} [EstructuraConglomerado 𝒞]

theorem espectroM_niveles [Ax2O 𝒞] [Ax3O 𝒞] (A : 𝒞) (z y : ℤ) :
    (∃ B : 𝒞, δ B = z ∧ MValO A B = y) ↔ max (δ A) z ≤ y := by
  constructor
  · rintro ⟨B, rfl, rfl⟩
    have := le_MValO ⟨A ⇧ B, mem_orbSup2.2 (prop29bO A B)⟩
    exact max_le this.1 this.2
  · intro hy
    have h1 : δ A ≤ y := le_trans (le_max_left _ _) hy
    have h2 : z ≤ y := le_trans (le_max_right _ _) hy
    by_cases hz : z < y
    · by_cases hA : δ A < y
      · obtain ⟨G, hG, hAG⟩ := prop16a A (y := y) h1
        obtain ⟨C, hC, hGC⟩ := Ax3O.ax3a A G (by omega) hAG z (by omega)
        refine ⟨C, hC, ?_⟩
        rw [← (arriba_specO A C).1, ← hGC.1, hG]
      · obtain ⟨C, hC, hCA⟩ := prop16b A (z := z) (by omega)
        refine ⟨C, hC, ?_⟩
        rw [MValO_comm, (obs4_8O hCA).2.2]
        omega
    · obtain ⟨B, hB, hAB⟩ := prop16a A (y := z) (by omega)
      exact ⟨B, hB, by rw [(obs4_8O hAB).2.2]; omega⟩

theorem espectro_m_niveles [Ax2O 𝒞] [Ax3O 𝒞] (A : 𝒞) (z y : ℤ) :
    (∃ B : 𝒞, δ B = z ∧ mExiste A B ∧ mVal A B = y) ↔ y ≤ min (δ A) z := by
  constructor
  · rintro ⟨B, rfl, hm, rfl⟩
    exact le_min (mVal_leO hm).1 (mVal_leO hm).2
  · intro hy
    have h1 : y ≤ δ A := le_trans hy (min_le_left _ _)
    have h2 : y ≤ z := le_trans hy (min_le_right _ _)
    by_cases hz : y < z
    · by_cases hA : y < δ A
      · obtain ⟨L, hL, hLA⟩ := prop16b A (z := y) h1
        obtain ⟨D, hD, hmD, hLD⟩ := Ax3O.ax3b L A (by omega) hLA z (by omega)
        refine ⟨D, hD, hmD, ?_⟩
        rw [← (abajo_specO hmD).1, ← hLD.1, hL]
      · obtain ⟨B, hB, hAB⟩ := prop16a A (y := z) (by omega)
        obtain ⟨hm, hv, -⟩ := obs4_8O hAB
        exact ⟨B, hB, hm, by omega⟩
    · obtain ⟨B, hB, hBA⟩ := prop16b A (z := z) (by omega)
      obtain ⟨hm, hv, -⟩ := obs4_8O hBA
      refine ⟨B, hB, (obs4_10O B A).1.1 hm, ?_⟩
      rw [← (obs4_10O B A).2.1, hv]
      omega

/-- Las dos fórmulas en todo modelo del sistema mínimo. -/
theorem espectros_minimo (h : SistemaMinimo 𝒞) :
    ∃ _ : Ax2O 𝒞, ∀ (A : 𝒞) (z y : ℤ),
      ((∃ B : 𝒞, δ B = z ∧ MValO A B = y) ↔ max (δ A) z ≤ y) ∧
      ((∃ B : 𝒞, δ B = z ∧ mExiste A B ∧ mVal A B = y) ↔ y ≤ min (δ A) z) := by
  obtain ⟨_, i2, i3, _, _⟩ := completo_iff_minimo.2 h
  exact ⟨i2, fun A z y => ⟨@espectroM_niveles 𝒞 _ i2 i3 A z y,
    @espectro_m_niveles 𝒞 _ i2 i3 A z y⟩⟩

/-- `pred_infinito` con el Ax3 en su forma vigente (predecesores y sucesores). -/
theorem pred_infinito_pred (h : SistemaPred 𝒞) (A B : 𝒞) :
    ∃ f : ℕ → 𝒞, (∀ n, f n ∈ predU B ∧ ¬ A ≤ᵤ f n) ∧ ∀ i j, f i ≅ₜ f j → i = j :=
  pred_infinito (minimo_iff_pred.2 h) A B

/-- `suc_infinito` en todo modelo del sistema mínimo con el Ax3 vigente. -/
theorem suc_infinito_pred (h : SistemaPred 𝒞) (A B : 𝒞) :
    ∃ f : ℕ → 𝒞, (∀ n, f n ∈ sucU A ∧ ¬ f n ≤ᵤ B) ∧ ∀ i j, f i ≅ₜ f j → i = j := by
  obtain ⟨_, h2, _, h3b, _, _⟩ := h
  have : Ax2O 𝒞 := ax2O_de_libre h2
  exact suc_infinito h3b A B

end Dimz.EstructuraConglomerado
