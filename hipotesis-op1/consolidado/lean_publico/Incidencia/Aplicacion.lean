import Incidencia.Capas
import Incidencia.ErrorIE
import Incidencia.Ideal
import Resto.Absorcion

/-!
# Aplicación a la opción 1

* Sobre una cota inferior común `L` (de cualquier nivel entero) los objetos forman un retículo con
  valuación (`Arriba L`): ahí valen la cota por capas y el criterio de una sola cuenta.
* Con envolvente modular valen para toda familia finita, tenga o no cota inferior común.
-/

set_option linter.unusedSectionVars false

namespace Dimz
namespace Incidencia

open Resto Resto.Capas Finset EstructuraConglomerado Hilbert Hilbert.Puente

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

section Cota

variable {𝒞 : Type*} [EstructuraConglomerado 𝒞] [Ax2O 𝒞] [Ax3O 𝒞] [ModularO 𝒞]

/-- Cota por capas en la opción 1, para familias con cota inferior común `L`. -/
theorem capas_opcion1 (L : ClaseO 𝒞) (f : ι → Arriba L) :
    Valuado.v (univ.sup' univ_nonempty f) ≤ suma f := v_le_capas f

/-- Criterio en la opción 1: sin rombos en lo que genera la familia si y solo si la suma de capas da
el nivel del supremo. -/
theorem criterio_opcion1 (L : ClaseO 𝒞) (f : ι → Arriba L) :
    ¬ TieneRombo (generado (Set.range f)) ↔
      Valuado.v (univ.sup' univ_nonempty f) = suma f := by
  rw [← distribEn_iff_sin_rombo, criterio_capas]

end Cota

section Envolvente

variable {𝒞 : Type*} [EstructuraConglomerado 𝒞] [Ax2O 𝒞] {L : Type*} [Lattice L]

/-- La envolvente modular es un retículo con valuación. -/
abbrev valuadoEnv (E : EnvolventeModular 𝒞 L) : Valuado L := ⟨E.v, E.v_lt, E.v_mod⟩

/-- Cota por capas y criterio para **toda** familia finita de un modelo con envolvente modular; los
ínfimos que faltan se leen en la envolvente. -/
theorem capas_envolvente (E : EnvolventeModular 𝒞 L) (A : ι → 𝒞) :
    letI := valuadoEnv E
    E.v (univ.sup' univ_nonempty fun i => E.φ (A i)) ≤ suma (fun i => E.φ (A i)) ∧
      (¬ TieneRombo (generado (Set.range fun i => E.φ (A i))) ↔
        E.v (univ.sup' univ_nonempty fun i => E.φ (A i)) = suma (fun i => E.φ (A i))) := by
  letI := valuadoEnv E
  refine ⟨v_le_capas _, ?_⟩
  rw [← distribEn_iff_sin_rombo, criterio_capas]
  rfl

/-- El nivel del supremo de la familia en el modelo es el de la envolvente. -/
theorem sup_envolvente (E : EnvolventeModular 𝒞 L) (A : ℕ → 𝒞) (n : ℕ) :
    E.φ (Congruencia.supIt A n) =
      (univ : Finset (Fin (n + 1))).sup' univ_nonempty fun i => E.φ (A i) := by
  refine le_antisymm ?_ (sup'_le _ _ fun i _ =>
    E.u_iff.1 (Congruencia.le_supIt A n i (by have := i.2; omega)))
  have key : ∀ k ≤ n, E.φ (Congruencia.supIt A k) ≤
      (univ : Finset (Fin (n + 1))).sup' univ_nonempty fun i => E.φ (A i) := by
    intro k
    induction k with
    | zero => intro _; exact le_sup' (fun i : Fin (n + 1) => E.φ (A i)) (mem_univ ⟨0, by omega⟩)
    | succ k ih =>
      intro hk
      show E.φ (Congruencia.supIt A k ⇧ A (k + 1)) ≤ _
      rw [E.φ_sup]
      exact sup_le (ih (by omega))
        (le_sup' (fun i : Fin (n + 1) => E.φ (A i)) (mem_univ ⟨k + 1, by omega⟩))
  exact key n le_rfl

end Envolvente

end Incidencia
end Dimz
