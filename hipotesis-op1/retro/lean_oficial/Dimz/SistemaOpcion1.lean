import Dimz.Negativos
import Dimz.Ax2Debil

/-!
# Sistema completo de la opción 1 y sus modelos

Pregunta: con `M` definido por el orden, ¿siguen
funcionando los modelos que tenemos?

Sistema de la opción 1: `Ax1` (sin cambio), `Ax2O`, `Ax3O`, `ModularO`, `AxDireccion`.

* `oficial_implica_opcion1`: todo modelo del sistema oficial `Ax1 + Ax2 + Ax3` es modelo del
  sistema completo de la opción 1. Cambiar `M` no hace perder ningún modelo con Ax3.
* `consistencia_sistema_opcion1`: el modelo de exponentes de Canedo (`Libre ℕ Unit`, ℚ₊) cumple
  los cinco axiomas; `consistencia_sistema_opcion1_dfu`: también con `≅` distinta de la igualdad
  (`Libre ℕ Bool`, el caso ℤ del artículo de 2020).
* Por modelo: `ZZ` cumple todo salvo Ax3O; `ZBool` e `Y` fallan Ax2O (no toda pareja tiene cota
  superior común); `Bloques` cumple todo salvo AxDireccion.
-/

set_option linter.style.show false
set_option linter.deprecated false

namespace Dimz

namespace EstructuraConglomerado

open Conglomerado

variable {𝒞 : Type*} [EstructuraConglomerado 𝒞]

/-- Con el Ax2 oficial, el `M` por el orden coincide con el `M` de la Def. 14. -/
theorem MValO_eq_MVal [h : Ax2 𝒞] (A B : 𝒞) : MValO A B = MVal A B := by
  rw [MValO_eq_MSup']; exact (ax2_iff_sinFormula.1 h).2 A B

/-- **Ax2 ⟹ Ax2O.** -/
instance (priority := 10) ax2O_de_ax2 [h : Ax2 𝒞] : Ax2O 𝒞 :=
  ax2O_iff_sinFormula.2 (ax2_iff_sinFormula.1 h).1

/-- **Ax2 ⟹ axioma modular.** -/
instance (priority := 10) modularO_de_ax2 [Ax2 𝒞] : ModularO 𝒞 where
  modular A B h := by rw [MValO_eq_MVal, MVal, if_pos h]

/-- **Ax2 + Ax3 ⟹ Ax3O.** -/
instance (priority := 10) ax3O_de_ax3 [Ax2 𝒞] [h : Ax3 𝒞] : Ax3O 𝒞 :=
  ax3O_iff_orden.2 (ax3_iff_orden.1 h)

/-- Si `m(A,B)` existe para toda pareja, el axioma de dirección vale (con `d = m`). -/
theorem axDireccion_de_m_siempre (hm : ∀ A B : 𝒞, mExiste A B) : AxDireccion 𝒞 where
  existe A B := ⟨_, mVal_mem_dirSet (hm A B)⟩
  con_m A B h := by
    refine le_antisymm (csSup_le ⟨_, mVal_mem_dirSet h⟩ fun z hz => ?_) (mVal_le_dComun h)
    obtain ⟨C, D, hCA, hDB, ⟨-, hP⟩, rfl⟩ := hz
    rcases hP with hc | ⟨hn, -⟩
    · exact (le_mVal hCA (prop14a hDB (prop10_cong_equivalencia.symm hc))).2
    · exact absurd (hm C D) hn
  sin_m A B h := absurd (hm A B) h

/-- **Ax2 + Ax3 ⟹ axioma de dirección** (porque `m` existe siempre, Obs 6.5 refutada). -/
instance (priority := 10) axDireccion_de_ax3 [Ax2 𝒞] [Ax3 𝒞] : AxDireccion 𝒞 :=
  axDireccion_de_m_siempre mExiste_siempre

/-- **Todo modelo del sistema oficial es modelo del sistema completo de la opción 1.** -/
theorem oficial_implica_opcion1 [Ax1 𝒞] [Ax2 𝒞] [Ax3 𝒞] :
    Ax1 𝒞 ∧ Ax2O 𝒞 ∧ Ax3O 𝒞 ∧ ModularO 𝒞 ∧ AxDireccion 𝒞 :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩

end EstructuraConglomerado

open Conglomerado EstructuraConglomerado

/-! ## Modelos -/

/-- **Consistencia del sistema completo de la opción 1**: el modelo de exponentes de Canedo
(ℚ₊) cumple Ax1, Ax2O, Ax3O, el axioma modular y el axioma de dirección. -/
theorem consistencia_sistema_opcion1 :
    Ax1 (Libre ℕ Unit) ∧ Ax2O (Libre ℕ Unit) ∧ Ax3O (Libre ℕ Unit) ∧
      ModularO (Libre ℕ Unit) ∧ AxDireccion (Libre ℕ Unit) :=
  oficial_implica_opcion1

/-- Lo mismo con dos unidades (el caso de ℤ, artículo de 2020), donde `≅` no es la igualdad. -/
theorem consistencia_sistema_opcion1_dfu :
    (Ax1 (Libre ℕ Bool) ∧ Ax2O (Libre ℕ Bool) ∧ Ax3O (Libre ℕ Bool) ∧
      ModularO (Libre ℕ Bool) ∧ AxDireccion (Libre ℕ Bool)) ∧
      ∃ A B : Libre ℕ Bool, A ≅ₜ B ∧ A ≠ B :=
  ⟨oficial_implica_opcion1, cong_sin_igualdad⟩

/-- `ℤ × ℤ` cumple Ax1, Ax2O, el modular y el de dirección, pero no Ax3O. -/
theorem ZZ_opcion1 :
    Ax1 ZZ ∧ Ax2O ZZ ∧ ModularO ZZ ∧ AxDireccion ZZ ∧ ¬ Ax3O ZZ :=
  ⟨inferInstance, inferInstance, inferInstance,
    axDireccion_de_m_siempre fun A B => (ZZ.mExiste_mVal A B).1,
    fun h => ZZ_no_ax3 (ax3_iff_orden.2 (ax3O_iff_orden.1 h))⟩

/-- `ZBool` (ℤ × {0,1}) no cumple Ax2O: dos objetos de ramas distintas no tienen cota superior
común. -/
theorem ZBool_no_ax2O : ¬ Ax2O ZBool := fun h =>
  ZBoolModelo.sin_cota_superior (h.cota _ _)

/-- El modelo `Y` no cumple Ax2O: la rama 2 no tiene cotas superiores comunes con la rama 0. -/
theorem Y_no_ax2O : ¬ Ax2O Y := fun h => by
  obtain ⟨E, hE⟩ := h.cota (Y.v 0 0 (by omega) (by omega)) (Y.v 0 2 (by omega) (by omega))
  obtain ⟨hA, hB⟩ := mem_orbSup2.1 hE
  rw [Y.u_iff] at hA hB
  have h1 := hA.2; have h2 := hB.2
  dsimp only [Y.v] at h1 h2
  omega

/-- `Bloques` cumple Ax1, Ax2O, Ax3O y el modular, tiene parejas sin `m`, y no cumple el axioma
de dirección. -/
theorem Bloques_opcion1 :
    Ax1 Bloques ∧ Ax2O Bloques ∧ Ax3O Bloques ∧ ModularO Bloques ∧
      (∃ A B : Bloques, ¬ mExiste A B) ∧ ¬ AxDireccion Bloques :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance, ⟨_, _, Bloques.paralelas⟩,
    Bloques.no_axDireccion⟩

end Dimz
