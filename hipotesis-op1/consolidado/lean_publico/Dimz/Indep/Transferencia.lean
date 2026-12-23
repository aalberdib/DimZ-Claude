import Dimz.Indep.Caja

/-!
# Transferencia por una proyección que conserva `δ` y `u`

Si `π : 𝒞 → 𝒟` es sobreyectiva, conserva `δ` y refleja y conserva `≤ᵤ`, todo lo que se define con
`δ` y `≤ᵤ` (congruencia, `m`, `M`, paralelismo, direcciones comunes) pasa de `𝒟` a `𝒞`, y con ello
Ax2, Ax3 (forma de orden), Ax4 y Ax5. Ax1 **no** pasa: depende de `t`, no solo de `u`. Eso es lo
que usa el modelo duplicado.
-/

set_option linter.style.show false
set_option linter.style.numericProjections false

namespace Dimz

open Conglomerado EstructuraConglomerado

namespace Transferencia

variable {𝒞 𝒟 : Type*} [EstructuraConglomerado 𝒞] [EstructuraConglomerado 𝒟]
  (π : 𝒞 → 𝒟) (hδ : ∀ x, δ (π x) = δ x) (hu : ∀ x y, x ≤ᵤ y ↔ π x ≤ᵤ π y)
  (hs : Function.Surjective π)

include hu in
theorem cong_iff (x y : 𝒞) : x ≅ₜ y ↔ π x ≅ₜ π y := by
  rw [← prop13d, ← prop13d, hu, hu]

include hu hs in
theorem mExiste_iff (x y : 𝒞) : mExiste x y ↔ mExiste (π x) (π y) := by
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨h1, h2⟩ := mem_orbInf2.1 hz
    exact ⟨π z, mem_orbInf2.2 ⟨(hu _ _).1 h1, (hu _ _).1 h2⟩⟩
  · rintro ⟨w, hw⟩
    obtain ⟨z, rfl⟩ := hs w
    obtain ⟨h1, h2⟩ := mem_orbInf2.1 hw
    exact ⟨z, mem_orbInf2.2 ⟨(hu _ _).2 h1, (hu _ _).2 h2⟩⟩

include hδ hu hs in
theorem deltaIm_sup (x y : 𝒞) : deltaIm (orbSup2 x y) = deltaIm (orbSup2 (π x) (π y)) := by
  ext n
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨h1, h2⟩ := mem_orbSup2.1 hz
    exact ⟨π z, mem_orbSup2.2 ⟨(hu _ _).1 h1, (hu _ _).1 h2⟩, hδ z⟩
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨z, rfl⟩ := hs w
    obtain ⟨h1, h2⟩ := mem_orbSup2.1 hw
    exact ⟨z, mem_orbSup2.2 ⟨(hu _ _).2 h1, (hu _ _).2 h2⟩, (hδ z).symm⟩

include hδ hu hs in
theorem deltaIm_inf (x y : 𝒞) : deltaIm (orbInf2 x y) = deltaIm (orbInf2 (π x) (π y)) := by
  ext n
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨h1, h2⟩ := mem_orbInf2.1 hz
    exact ⟨π z, mem_orbInf2.2 ⟨(hu _ _).1 h1, (hu _ _).1 h2⟩, hδ z⟩
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨z, rfl⟩ := hs w
    obtain ⟨h1, h2⟩ := mem_orbInf2.1 hw
    exact ⟨z, mem_orbInf2.2 ⟨(hu _ _).2 h1, (hu _ _).2 h2⟩, (hδ z).symm⟩

include hδ hu hs in
theorem MValO_eq (x y : 𝒞) : MValO x y = MValO (π x) (π y) := by
  unfold MValO; rw [deltaIm_sup π hδ hu hs]

include hδ hu hs in
theorem mVal_eq (x y : 𝒞) : mVal x y = mVal (π x) (π y) := by
  unfold mVal; rw [deltaIm_inf π hδ hu hs]

include hδ hu hs in
theorem paralelo_iff (x y : 𝒞) : ParaleloO x y ↔ ParaleloO (π x) (π y) := by
  unfold ParaleloO
  rw [cong_iff π hu, mExiste_iff π hu hs, MValO_eq π hδ hu hs, hδ, hδ]

include hδ hu hs in
theorem dirSet_eq (x y : 𝒞) : dirSet x y = dirSet (π x) (π y) := by
  ext n
  constructor
  · rintro ⟨C, D, hC, hD, hP, rfl⟩
    exact ⟨π C, π D, (hu _ _).1 hC, (hu _ _).1 hD, (paralelo_iff π hδ hu hs C D).1 hP, hδ C⟩
  · rintro ⟨C', D', hC, hD, hP, rfl⟩
    obtain ⟨C, rfl⟩ := hs C'
    obtain ⟨D, rfl⟩ := hs D'
    exact ⟨C, D, (hu _ _).2 hC, (hu _ _).2 hD, (paralelo_iff π hδ hu hs C D).2 hP, (hδ C).symm⟩

include hu hs in
theorem esSupU_iff (e x y : 𝒞) : EsSupU e x y ↔ EsSupU (π e) (π x) (π y) := by
  unfold EsSupU
  rw [hu, hu]
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun h X' h1 h2 => ?_, fun h X h1 h2 => ?_⟩
  · obtain ⟨X, rfl⟩ := hs X'
    exact (hu _ _).1 (h X ((hu _ _).2 h1) ((hu _ _).2 h2))
  · exact (hu _ _).2 (h (π X) ((hu _ _).1 h1) ((hu _ _).1 h2))

include hu hs in
theorem esInfU_iff (i x y : 𝒞) : EsInfU i x y ↔ EsInfU (π i) (π x) (π y) := by
  unfold EsInfU
  rw [hu, hu]
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun h X' h1 h2 => ?_, fun h X h1 h2 => ?_⟩
  · obtain ⟨X, rfl⟩ := hs X'
    exact (hu _ _).1 (h X ((hu _ _).2 h1) ((hu _ _).2 h2))
  · exact (hu _ _).2 (h (π X) ((hu _ _).1 h1) ((hu _ _).1 h2))

include hu hs in
theorem ax2O [Ax2O 𝒟] : Ax2O 𝒞 := by
  apply ax2O_of
  · intro x y
    obtain ⟨E', hE⟩ := sup_of_ax2O (π x) (π y)
    obtain ⟨e, rfl⟩ := hs E'
    exact ⟨e, (esSupU_iff π hu hs _ _ _).2 hE⟩
  · intro x y hex
    obtain ⟨I', hI⟩ := inf_of_ax2O ((mExiste_iff π hu hs x y).1 hex)
    obtain ⟨i, rfl⟩ := hs I'
    exact ⟨i, (esInfU_iff π hu hs _ _ _).2 hI⟩

include hδ hu hs in
theorem ax3Orden [Ax3Orden 𝒟] : Ax3Orden 𝒞 where
  ax3a x y hlt hxy z hz := by
    rw [← hδ, ← hδ] at hlt; rw [← hδ] at hz
    obtain ⟨C', hC, hCy, hX⟩ := Ax3Orden.ax3a (π x) (π y) hlt ((hu _ _).1 hxy) z hz
    obtain ⟨c, rfl⟩ := hs C'
    refine ⟨c, by rw [← hδ, hC], (hu _ _).2 hCy, fun X h1 h2 => (hu _ _).2 ?_⟩
    exact hX (π X) ((hu _ _).1 h1) ((hu _ _).1 h2)
  ax3b x y hlt hxy w hw := by
    rw [← hδ, ← hδ] at hlt; rw [← hδ] at hw
    obtain ⟨D', hD, hxD, hX⟩ := Ax3Orden.ax3b (π x) (π y) hlt ((hu _ _).1 hxy) w hw
    obtain ⟨d, rfl⟩ := hs D'
    refine ⟨d, by rw [← hδ, hD], (hu _ _).2 hxD, fun X h1 h2 => (hu _ _).2 ?_⟩
    exact hX (π X) ((hu _ _).1 h1) ((hu _ _).1 h2)

include hδ hu hs in
theorem modularO [ModularO 𝒟] : ModularO 𝒞 where
  modular x y hex := by
    rw [MValO_eq π hδ hu hs, mVal_eq π hδ hu hs, ← hδ x, ← hδ y]
    exact ModularO.modular _ _ ((mExiste_iff π hu hs x y).1 hex)

include hδ hu hs in
theorem axDireccion [AxDireccion 𝒟] : AxDireccion 𝒞 where
  existe x y := by rw [dirSet_eq π hδ hu hs]; exact AxDireccion.existe _ _
  con_m x y hex := by
    unfold dComun
    rw [dirSet_eq π hδ hu hs, mVal_eq π hδ hu hs]
    exact AxDireccion.con_m _ _ ((mExiste_iff π hu hs x y).1 hex)
  sin_m x y hn := by
    unfold dComun
    rw [dirSet_eq π hδ hu hs, MValO_eq π hδ hu hs, ← hδ x, ← hδ y]
    exact AxDireccion.sin_m _ _ (fun h => hn ((mExiste_iff π hu hs x y).2 h))

end Transferencia

end Dimz
