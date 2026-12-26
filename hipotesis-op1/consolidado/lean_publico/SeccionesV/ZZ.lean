import Ax3Debil.Equivalencia
import Dimz.SistemaOpcion1

/-! `ℤ²` (los números `2^a 3^b` de `ℚ₊`) no cumple el Ax3 vigente. -/

namespace Dimz

open Conglomerado EstructuraConglomerado

/-- `ℤ²` cumple Ax1, Ax2, Ax4 y Ax5 y no cumple el Ax3 en su forma vigente. -/
theorem ZZ_no_ax3pred : ¬ (Ax3aPred ZZ ∧ Ax3bSuc ZZ) := by
  rintro ⟨ha, hb⟩
  obtain ⟨_, _, _, i5, hno⟩ := ZZ_opcion1
  have h5 : Ax5i ZZ := axDireccion_iff_ax5i.1 i5
  have a := ax3a_de_uno h5 (uno_de_pred ha)
  have b := ax3b_de_uno (unob_de_suc hb)
  exact hno (ax3O_iff_ax3Orden.2 ((ax3Orden_iff ZZ).2 ⟨a, b⟩))

end Dimz
