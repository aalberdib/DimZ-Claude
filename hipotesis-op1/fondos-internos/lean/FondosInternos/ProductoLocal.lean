import Dimz.RedGraduada
import Dimz.RedModular

/-!
# Producto de una geometría local con un modelo modular

`RedLocal G`: un semirretículo superior con un rango entero que sube de a uno, ínfimos cuando hay
cota inferior común con la ley modular, y un «ínfimo ideal» `μ a b = r a + r b - r (a ⊔ b)`
monótono, estricto y con pares paralelos. No pide objetos debajo ni salidas: puede ser acotado y
no ser retículo.

`producto`: si `G` es `RedLocal` y `Q` es un modelo graduado modular (por ejemplo `Lin ℚ`), el
producto `G × Q` es un `RedAfin`; por eso cumple el sistema completo de la opción 1 (Ax1, Ax2, Ax3,
Ax4 modular y Ax5 de dirección), con niveles en todo `ℤ`. Los pares sin cota inferior común de
`G` siguen sin ella en el producto.
-/

set_option linter.style.show false
set_option linter.unusedSectionVars false

namespace Dimz.SinEnvolvente

open EstructuraConglomerado

/-- Geometría local graduada (puede ser acotada y no ser retículo). -/
class RedLocal (G : Type*) [SemilatticeSup G] where
  r : G → ℤ
  no_vacio : Nonempty G
  mono : ∀ a b : G, a < b → r a < r b
  intermedio : ∀ a b : G, a ≤ b → r a < r b → ∃ c, a ≤ c ∧ c ≤ b ∧ r c = r a + 1
  cubre : ∀ b' b c' : G, b' ≤ b → r b = r b' + 1 → c' ≤ b' →
    ∃ c, c' ≤ c ∧ c ≤ b ∧ r c = r c' + 1 ∧ ¬ c ≤ b'
  inf_cond : ∀ a b d : G, d ≤ a → d ≤ b → ∃ i, i ≤ a ∧ i ≤ b ∧ ∀ x, x ≤ a → x ≤ b → x ≤ i
  modular : ∀ a b i : G, i ≤ a → i ≤ b → (∀ x, x ≤ a → x ≤ b → x ≤ i) →
    r (a ⊔ b) + r i = r a + r b
  mu_mono : ∀ a b c d : G, c ≤ a → d ≤ b → r c + r d - r (c ⊔ d) ≤ r a + r b - r (a ⊔ b)
  mu_estricto : ∀ a b c d : G, c ≤ a → d ≤ b → (∃ e, e ≤ a ∧ e ≤ b) →
    ¬ (∃ e, e ≤ c ∧ e ≤ d) → r c + r d - r (c ⊔ d) < r a + r b - r (a ⊔ b)
  mu_par : ∀ a b : G, ¬ (∃ e, e ≤ a ∧ e ≤ b) → ∃ c d, c ≤ a ∧ d ≤ b ∧
    r c = r a + r b - r (a ⊔ b) + 1 ∧ r d = r a + r b - r (a ⊔ b) + 1 ∧
    ¬ (∃ e, e ≤ c ∧ e ≤ d) ∧ r (c ⊔ d) = r a + r b - r (a ⊔ b) + 2

namespace RedLocal

variable {G : Type*} [SemilatticeSup G] [RedLocal G]

theorem r_le {a b : G} (h : a ≤ b) : r a ≤ r b := by
  rcases h.lt_or_eq with h | h
  · exact (mono a b h).le
  · rw [h]

theorem r_eq {a b : G} (h : a ≤ b) (hv : r a = r b) : a = b := by
  rcases h.lt_or_eq with h | h
  · exact absurd hv (mono a b h).ne
  · exact h

end RedLocal

section Producto

variable {G Q : Type*} [SemilatticeSup G] [RedLocal G] [Lattice Q] [RedModular Q]

open RedLocal

/-- **El producto de una geometría local con un modelo graduado modular es un `RedAfin`.** -/
noncomputable instance producto : RedAfin (G × Q) where
  δr x := RedLocal.r x.1 + RedModular.δr x.2
  no_vacio := by
    obtain ⟨p⟩ := (RedLocal.no_vacio : Nonempty G)
    obtain ⟨q⟩ := (RedModular.no_vacio : Nonempty Q)
    exact ⟨(p, q)⟩
  mono A B h := by
    rcases Prod.lt_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have := RedLocal.mono _ _ h1
      have := RedModular.delta_le h2
      omega
    · have := r_le h1
      have := RedModular.mono _ _ h2
      omega
  intermedio A B hAB hlt := by
    rcases hAB.2.lt_or_eq with h2 | h2
    · obtain ⟨c, h1c, hc2, hc⟩ := RedModular.intermedio _ _ hAB.2 (RedModular.mono _ _ h2)
      exact ⟨(A.1, c), ⟨le_rfl, h1c⟩, ⟨hAB.1, hc2⟩, by dsimp only; omega⟩
    · have hv : RedLocal.r A.1 < RedLocal.r B.1 := by
        rw [h2] at hlt; omega
      obtain ⟨c, h1c, hc2, hc⟩ := RedLocal.intermedio _ _ hAB.1 hv
      exact ⟨(c, A.2), ⟨h1c, le_rfl⟩, ⟨hc2, h2.le⟩, by dsimp only; omega⟩
  abajo A := by
    obtain ⟨c, hc, hcv⟩ := RedModular.abajo A.2
    exact ⟨(A.1, c), ⟨le_rfl, hc⟩, by dsimp only; omega⟩
  cubre B' B C' hB hv hC := by
    rcases hB.2.lt_or_eq with h2 | h2
    · have h1 := r_le hB.1
      have h2' := RedModular.mono _ _ h2
      have e1 : B'.1 = B.1 := r_eq hB.1 (by omega)
      obtain ⟨c, hc1, hc2, hcv, hcn⟩ := RedModular.cubre B'.2 B.2 C'.2 hB.2 (by omega) hC.2
      refine ⟨(C'.1, c), ⟨le_rfl, hc1⟩, ⟨hC.1.trans e1.le, hc2⟩, by dsimp only; omega, ?_⟩
      exact fun h => hcn h.2
    · rw [h2] at hv
      obtain ⟨c, hc1, hc2, hcv, hcn⟩ := RedLocal.cubre B'.1 B.1 C'.1 hB.1 (by omega) hC.1
      refine ⟨(c, C'.2), ⟨hc1, le_rfl⟩, ⟨hc2, hC.2.trans h2.le⟩, by dsimp only; omega, ?_⟩
      exact fun h => hcn h.1
  fuera E D hDE := by
    obtain ⟨d, hd, hdv, hdx⟩ := RedModular.fuera E.2 D.2 hDE.2
    refine ⟨(D.1, d), ⟨le_rfl, hd⟩, by dsimp only; omega, fun X hXE hXD => ⟨hXD.1, ?_⟩⟩
    exact hdx X.2 hXE.2 hXD.2
  inf_cond A B D hDA hDB := by
    obtain ⟨i, hiA, hiB, hi⟩ := RedLocal.inf_cond A.1 B.1 D.1 hDA.1 hDB.1
    exact ⟨(i, A.2 ⊓ B.2), ⟨hiA, inf_le_left⟩, ⟨hiB, inf_le_right⟩,
      fun X hXA hXB => ⟨hi X.1 hXA.1 hXB.1, le_inf hXA.2 hXB.2⟩⟩
  μ A B := RedLocal.r A.1 + RedLocal.r B.1 - RedLocal.r (A.1 ⊔ B.1) +
    RedModular.δr (A.2 ⊓ B.2)
  μ_sup A B := by
    have := RedModular.modular A.2 B.2
    simp only [Prod.fst_sup, Prod.snd_sup]
    omega
  μ_inf A B I hIA hIB hI := by
    have hG : ∀ x, x ≤ A.1 → x ≤ B.1 → x ≤ I.1 := fun x hxA hxB =>
      (hI (x, I.2) ⟨hxA, hIA.2⟩ ⟨hxB, hIB.2⟩).1
    have hQ : I.2 = A.2 ⊓ B.2 := le_antisymm (le_inf hIA.2 hIB.2)
      (hI (I.1, A.2 ⊓ B.2) ⟨hIA.1, inf_le_left⟩ ⟨hIB.1, inf_le_right⟩).2
    have := RedLocal.modular A.1 B.1 I.1 hIA.1 hIB.1 hG
    rw [hQ]
    omega
  μ_mono A B C D hCA hDB := by
    have h1 := RedLocal.mu_mono A.1 B.1 C.1 D.1 hCA.1 hDB.1
    have h2 := RedModular.delta_le (inf_le_inf hCA.2 hDB.2)
    omega
  μ_estricto A B C D hCA hDB hAB hCD := by
    have hG : ∃ e, e ≤ A.1 ∧ e ≤ B.1 := by
      obtain ⟨E, hEA, hEB⟩ := hAB
      exact ⟨E.1, hEA.1, hEB.1⟩
    have hG' : ¬ ∃ e, e ≤ C.1 ∧ e ≤ D.1 := by
      rintro ⟨e, heC, heD⟩
      exact hCD ⟨(e, C.2 ⊓ D.2), ⟨heC, inf_le_left⟩, ⟨heD, inf_le_right⟩⟩
    have h1 := RedLocal.mu_estricto A.1 B.1 C.1 D.1 hCA.1 hDB.1 hG hG'
    have h2 := RedModular.delta_le (inf_le_inf hCA.2 hDB.2)
    omega
  μ_par A B hAB := by
    have hG : ¬ ∃ e, e ≤ A.1 ∧ e ≤ B.1 := by
      rintro ⟨e, heA, heB⟩
      exact hAB ⟨(e, A.2 ⊓ B.2), ⟨heA, inf_le_left⟩, ⟨heB, inf_le_right⟩⟩
    obtain ⟨c, d, hca, hdb, hc, hd, hcd, hsup⟩ := RedLocal.mu_par A.1 B.1 hG
    refine ⟨(c, A.2 ⊓ B.2), (d, A.2 ⊓ B.2), ⟨hca, inf_le_left⟩, ⟨hdb, inf_le_right⟩,
      ?_, ?_, ?_, ?_⟩
    · dsimp only; omega
    · dsimp only; omega
    · rintro ⟨E, hEc, hEd⟩
      exact hcd ⟨E.1, hEc.1, hEd.1⟩
    · simp only [Prod.fst_sup, Prod.snd_sup, sup_idem]
      omega

theorem delta_prod (x : G × Q) :
    Conglomerado.δ x = RedLocal.r x.1 + RedModular.δr x.2 := rfl

/-- En el producto hay cota inferior común exactamente cuando la hay en `G`. -/
theorem cota_prod {A B : G × Q} :
    (∃ E, E ≤ A ∧ E ≤ B) ↔ ∃ e, e ≤ A.1 ∧ e ≤ B.1 := by
  constructor
  · rintro ⟨E, hEA, hEB⟩
    exact ⟨E.1, hEA.1, hEB.1⟩
  · rintro ⟨e, heA, heB⟩
    exact ⟨(e, A.2 ⊓ B.2), ⟨heA, inf_le_left⟩, ⟨heB, inf_le_right⟩⟩

/-- El producto cumple el sistema completo de la opción 1. -/
theorem producto_sistema :
    Ax1 (G × Q) ∧ Ax2O (G × Q) ∧ Ax3O (G × Q) ∧ ModularO (G × Q) ∧ AxDireccion (G × Q) :=
  RedGraduada.sistema_opcion1

end Producto

end Dimz.SinEnvolvente
