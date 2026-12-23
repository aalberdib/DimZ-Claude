import Dimz.Indep.Duplicado

/-!
# Tabla de independencia del sistema de la opción 1

Sistema mínimo e independiente (sobre D0–D2, que son parte de la estructura):
**Ax1, Ax2.b, Ax3.a, Ax3.b, Ax4, Ax5.i**. El resto se deduce:

* Ax2.0 y Ax2.a se deducen de Ax2.b (`ax2b_cota`, `ax2b_ax2a`, `ax2O_iff_ax2b`).
* Ax5.ii y Ax5.iii se deducen de Ax2 y Ax4 (`ax5ii_de`, `ax5iii_de`).

Cada axioma del sistema mínimo tiene un modelo que cumple todos los demás y falla ese:

| Falla      | Modelo                                  | Teorema       |
|------------|-----------------------------------------|---------------|
| Ax1        | `Punto × ℤ^(ℕ)` con `(p,0)` duplicado    | `tabla_ax1`   |
| Ax2.b      | `Corbata × ℤ^(ℕ)`                        | `tabla_ax2b`  |
| Ax3.a      | caja `v₂, v₃, … ≥ 0`                     | `tabla_ax3a`  |
| Ax3.b      | caja `v₂, v₃, … ≤ 0`                     | `tabla_ax3b`  |
| Ax4        | `Hexágono × ℤ^(ℕ)`                       | `tabla_ax4`   |
| Ax5.i      | `Gancho × ℤ^(ℕ)`                         | `tabla_ax5i`  |

y `Punto × ℤ^(ℕ)` cumple todo (`tabla_consistencia`).
-/

set_option linter.style.show false

namespace Dimz

open Conglomerado EstructuraConglomerado

section Partes

variable {𝒞 : Type*} [EstructuraConglomerado 𝒞]

/-- **Ax3.a** tal como está en el texto (usa `⇧`, presupone Ax2). -/
def Ax3Oa (𝒞 : Type*) [EstructuraConglomerado 𝒞] [Ax2O 𝒞] : Prop :=
  ∀ A B : 𝒞, δ A < δ B → A ≤ᵤ B → ∀ z, z < δ B → ∃ C : 𝒞, δ C = z ∧ B ≅ₜ A ⇧ C

/-- **Ax3.b** tal como está en el texto (usa `⇩`, presupone Ax2). -/
def Ax3Ob (𝒞 : Type*) [EstructuraConglomerado 𝒞] [Ax2O 𝒞] : Prop :=
  ∀ A B : 𝒞, δ A < δ B → A ≤ᵤ B → ∀ w, δ A < w →
    ∃ D : 𝒞, δ D = w ∧ mExiste B D ∧ A ≅ₜ B ⇩ D

theorem ax3Oa_iff [Ax2O 𝒞] : Ax3Oa 𝒞 ↔ Ax3a 𝒞 := by
  constructor
  · intro h A B hlt hAB z hz
    obtain ⟨C, hC, hcong⟩ := h A B hlt hAB z hz
    obtain ⟨hδ, hAE, hCE⟩ := arriba_specO A C
    refine ⟨C, hC, prop14b hCE hcong.symm, fun X hAX hCX => ?_⟩
    obtain ⟨E, hE⟩ := sup_of_ax2O A C
    have h1 : E ≤ᵤ A ⇧ C := hE.2.2 _ hAE hCE
    have h2 : E ≅ₜ A ⇧ C := prop13c.1 ⟨by rw [← MValO_of_sup hE, hδ], h1⟩
    exact prop14a (hE.2.2 X hAX hCX) (h2.trans hcong.symm)
  · intro h A B hlt hAB z hz
    obtain ⟨C, hC, hCB, hlub⟩ := h A B hlt hAB z hz
    obtain ⟨hδ, hAE, hCE⟩ := arriba_specO A C
    have h1 : B ≤ᵤ A ⇧ C := hlub _ hAE hCE
    have h2 : δ (A ⇧ C) ≤ δ B := hδ ▸ MValO_le hAB hCB
    exact ⟨C, hC, prop13c.1 ⟨le_antisymm h1.1 h2, h1⟩⟩

theorem ax3Ob_iff [Ax2O 𝒞] : Ax3Ob 𝒞 ↔ Ax3b 𝒞 := by
  constructor
  · intro h A B hlt hAB w hw
    obtain ⟨D, hD, hm, hcong⟩ := h A B hlt hAB w hw
    obtain ⟨hδ, hGB, hGD⟩ := abajo_specO hm
    refine ⟨D, hD, prop14a hGD hcong.symm, fun X hXB hXD => ?_⟩
    obtain ⟨I, hI⟩ := inf_of_ax2O hm
    have h1 : B ⇩ D ≤ᵤ I := hI.2.2 _ hGB hGD
    have h2 : B ⇩ D ≅ₜ I := prop13c.1 ⟨by rw [← mVal_of_inf hI, hδ], h1⟩
    exact prop14b (hI.2.2 X hXB hXD) (h2.symm.trans hcong.symm)
  · intro h A B hlt hAB w hw
    obtain ⟨D, hD, hAD, hglb⟩ := h A B hlt hAB w hw
    have hm : mExiste B D := prop22c hAB hAD
    obtain ⟨hδ, hGB, hGD⟩ := abajo_specO hm
    have h1 : B ⇩ D ≤ᵤ A := hglb _ hGB hGD
    have h2 : δ A ≤ δ (B ⇩ D) := hδ ▸ (le_mVal hAB hAD).2
    exact ⟨D, hD, hm, (prop13c.1 ⟨le_antisymm h1.1 h2, h1⟩).symm⟩

theorem ax3O_iff_partes [Ax2O 𝒞] : Ax3O 𝒞 ↔ Ax3Oa 𝒞 ∧ Ax3Ob 𝒞 := by
  rw [ax3O_iff_ax3Orden, ax3Orden_iff, ax3Oa_iff, ax3Ob_iff]

/-! ## Dependencias -/

/-- Ax2.b (para todas las parejas) da Ax2.0, Ax2.a y por tanto Ax2 completo. -/
theorem dep_ax2 (h : ∀ A B : 𝒞, Ax2bPar A B) :
    (∀ A B : 𝒞, (orbSup2 A B).Nonempty) ∧ (∀ A B : 𝒞, Ax2aPar A B) ∧ Ax2O 𝒞 :=
  ⟨fun A B => ax2b_cota (h A B), ax2b_ax2a h, ax2O_iff_ax2b.2 h⟩

/-- Ax2 y Ax4 dan Ax5.ii y Ax5.iii; con ellos, Ax5 equivale a Ax5.i. -/
theorem dep_ax5 [Ax2O 𝒞] [ModularO 𝒞] : Ax5ii 𝒞 ∧ Ax5iii 𝒞 ∧ (AxDireccion 𝒞 ↔ Ax5i 𝒞) :=
  ⟨ax5ii_de, ax5iii_de, axDireccion_iff_ax5i⟩

end Partes

/-! ## Modelos -/

open Separador1

theorem tabla_consistencia :
    Ax1 MPunto ∧ Ax2O MPunto ∧ Ax3O MPunto ∧ ModularO MPunto ∧ AxDireccion MPunto :=
  punto_completo

theorem tabla_ax1 :
    ¬ Ax1 MDup ∧ Ax2O MDup ∧ Ax3O MDup ∧ ModularO MDup ∧ AxDireccion MDup :=
  ⟨dup_falla_ax1, dup_resto⟩

theorem tabla_ax2b :
    ¬ (∀ A B : MCorbata, Ax2bPar A B) ∧ Ax1 MCorbata ∧ (∀ A B : MCorbata, (orbSup2 A B).Nonempty) ∧
      Ax3Orden MCorbata ∧ ModularO MCorbata ∧ AxDireccion MCorbata :=
  ⟨fun h => corbata_falla_ax2b (h _ _), corbata_resto⟩

theorem tabla_ax3a :
    ¬ Ax3Oa SMas ∧ Ax1 SMas ∧ Ax2O SMas ∧ Ax3Ob SMas ∧ ModularO SMas ∧
      AxDireccion SMas := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := sMas_resto
  exact ⟨fun h => sMas_falla_ax3a (ax3Oa_iff.1 h), h1, h2, ax3Ob_iff.2 h3, h4, h5⟩

theorem tabla_ax3b :
    ¬ Ax3Ob SMenos ∧ Ax1 SMenos ∧ Ax2O SMenos ∧ Ax3Oa SMenos ∧
      ModularO SMenos ∧ AxDireccion SMenos := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := sMenos_resto
  exact ⟨fun h => sMenos_falla_ax3b (ax3Ob_iff.1 h), h1, h2, ax3Oa_iff.2 h3, h4, h5⟩

theorem tabla_ax4 :
    ¬ ModularO MHex ∧ Ax1 MHex ∧ Ax2O MHex ∧ Ax3O MHex ∧ AxDireccion MHex :=
  ⟨hex_falla_ax4, hex_resto⟩

theorem tabla_ax5i :
    ¬ Ax5i MGancho ∧ Ax1 MGancho ∧ Ax2O MGancho ∧ Ax3O MGancho ∧ ModularO MGancho ∧
      Ax5ii MGancho ∧ Ax5iii MGancho :=
  ⟨gancho_falla_ax5i, gancho_resto⟩

end Dimz

#print axioms Dimz.dep_ax2
#print axioms Dimz.dep_ax5
#print axioms Dimz.ax3O_iff_partes
#print axioms Dimz.tabla_consistencia
#print axioms Dimz.tabla_ax1
#print axioms Dimz.tabla_ax2b
#print axioms Dimz.tabla_ax3a
#print axioms Dimz.tabla_ax3b
#print axioms Dimz.tabla_ax4
#print axioms Dimz.tabla_ax5i
