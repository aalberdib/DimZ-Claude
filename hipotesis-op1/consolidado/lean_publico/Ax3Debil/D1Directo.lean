import Ax3Debil.Base

/-!
# D1 y D2 directamente del Ax3 por predecesores y sucesores

* `d1_de_ax3`: D1 sale de Ax1 y del Ax3 (por predecesores y sucesores); la mitad de abajo, solo
  del Ax3.a (`d1_abajo_de_pred`).
* `d2_de_ax3`: D2 sale solo del Ax3.

No se usan Ax2, Ax4 ni Ax5. Todo vale en cualquier nivel.
-/

namespace Dimz.IndepD

variable {𝒞 : Type*}

namespace Pre

variable {S : Pre 𝒞}

/-- D1 hacia abajo con solo el Ax3.a: el predecesor que da el Ax3.a, en su sucesión, da un objeto
de `t_*(A)`. -/
theorem d1_abajo_de_pred (ha : S.Ax3aPred) (A : 𝒞) : ∃ C, S.δ C = S.δ A - 1 ∧ S.t C A := by
  obtain ⟨C, hC, hCA, -⟩ := ha A A
  obtain ⟨-, D, hDδ, -, hDA, hDt⟩ := hCA
  refine ⟨D (S.δ A - 1), hDδ _ (by omega) (by omega), ?_⟩
  have ht := hDt (S.δ A - 1) (by omega) (by omega)
  rw [show S.δ A - 1 + 1 = S.δ A by ring] at ht
  have hl : S.δ (D (S.δ A - 1)) = S.δ (D (S.δ A)) - 1 := by
    rw [hDδ _ (by omega) (by omega), hDδ _ (by omega) le_rfl]
  exact (hDA.2 _ hl).1 ht

/-- D1 hacia arriba con Ax1 y el Ax3.b. -/
theorem d1_arriba_de_suc (h1 : S.Ax1) (hb : S.Ax3bSuc) (A : 𝒞) :
    ∃ B, S.δ B = S.δ A + 1 ∧ S.t A B := by
  obtain ⟨E, hE, hAE, -⟩ := hb A A
  obtain ⟨-, D, hDδ, hDA, -, hDt⟩ := hAE
  have e0 : S.δ (D (S.δ A)) = S.δ A := hDδ _ le_rfl (by omega)
  have e1 : S.δ (D (S.δ A + 1)) = S.δ A + 1 := hDδ _ (by omega) (by omega)
  have ht := hDt (S.δ A) le_rfl (by omega)
  have hc := cong_symm hDA
  refine ⟨D (S.δ A + 1), e1, h1 A (D (S.δ A)) _ e0.symm (by omega) ht ⟨hc.1, fun X hX => (hc.2 X hX).1⟩⟩

/-- **D1** de Ax1 y del Ax3, sin Ax2, Ax4 ni Ax5. -/
theorem d1_de_ax3 (h1 : S.Ax1) (ha : S.Ax3aPred) (hb : S.Ax3bSuc) : S.D1 := fun A =>
  ⟨d1_arriba_de_suc h1 hb A, d1_abajo_de_pred ha A⟩

/-- **D2** solo del Ax3: dos sucesores dan un objeto dos niveles arriba y el Ax3.a da un predecesor
suyo que no está sobre `A`; abajo es dual. -/
theorem d2_de_ax3 (ha : S.Ax3aPred) (hb : S.Ax3bSuc) : S.D2 := fun A => by
  constructor
  · obtain ⟨A₁, h1, -⟩ := hb A A
    obtain ⟨B, h2, -⟩ := hb A₁ A₁
    obtain ⟨C, hC, -, hn⟩ := ha A B
    exact ⟨C, by omega, fun ht => hn (U_uno (by omega) ht)⟩
  · obtain ⟨A₁, h1, -⟩ := ha A A
    obtain ⟨X, h2, -⟩ := ha A₁ A₁
    obtain ⟨D, hD, -, hn⟩ := hb X A
    exact ⟨D, by omega, fun ht => hn (U_uno (by omega) ht)⟩

end Pre

end Dimz.IndepD
