import Consolidado.Sistema

/-!
# Línea 4: la métrica de niveles ρ en el sistema mínimo del consolidado

`ρ(A,B) = 2·M(A,B) − δA − δB`, para objetos de cualquier nivel, con o sin `m`.

`rho_mu`: en todo modelo del sistema mínimo, `ρ(A,B) = (δA − μ) + (δB − μ)`, con `μ` el ínfimo
ideal (`infimoIdeal`): la distancia es lo que hay que bajar desde cada objeto hasta su corte
(real o ideal). Vale en todo nivel, también negativo.
-/

namespace Dimz
open Conglomerado EstructuraConglomerado
namespace EstructuraConglomerado
variable {𝒞 : Type*} [EstructuraConglomerado 𝒞]

/-- Distancia de niveles. -/
noncomputable def rhoN (A B : 𝒞) : ℤ := 2 * MValO A B - δ A - δ B

theorem rho_mu (h : SistemaMinimo 𝒞) (A B : 𝒞) :
    rhoN A B = (δ A - infimoIdeal A B) + (δ B - infimoIdeal A B) := by
  obtain ⟨hm1, hm2⟩ := formula_unificada_minimo h A B
  obtain ⟨-, -, -, -, i5⟩ := (completo_iff_minimo.2 h)
  unfold rhoN infimoIdeal
  by_cases hm : mExiste A B
  · rw [if_pos hm, i5.con_m A B hm, hm1 hm]; ring
  · rw [if_neg hm, hm2 hm]; ring

end EstructuraConglomerado
end Dimz
#print axioms Dimz.EstructuraConglomerado.rho_mu
