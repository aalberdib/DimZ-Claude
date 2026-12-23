import Transitividad.PorDireccion

/-!
# La existencia de Playfair con un fondo común es imposible

Con la Definición 8.D del consolidado, `P` y `ℓ` están sobre un mismo fondo `o`. Entonces
ninguna recta `ℓ'` por `P` es paralela por dirección a `ℓ`: `o` está debajo de `ℓ'` y de `ℓ`,
así que tienen `m`, y dos paralelas con `m` son congruentes; luego `P` estaría debajo de `ℓ`.
Vale en todo modelo y en todo nivel. La existencia hay que pedirla para un `P` sin cota inferior
común con `ℓ`.
-/

namespace Dimz
open Conglomerado EstructuraConglomerado
namespace EstructuraConglomerado
variable {𝒞 : Type*} [EstructuraConglomerado 𝒞]

theorem playfair_fondo_imposible [AxDireccion 𝒞] {o P ℓ ℓ' : 𝒞} (hoP : o ≤ᵤ P) (hoℓ : o ≤ᵤ ℓ)
    (hPℓ' : P ≤ᵤ ℓ') (hpar : ParaleloDir ℓ' ℓ) (hPℓ : ¬ P ≤ᵤ ℓ) : False := by
  have hc : ℓ' ≅ₜ ℓ :=
    paraleloO_con_m (paraleloO_de_dir hpar) (prop22cO (prop15c hoP hPℓ') hoℓ)
  exact hPℓ (prop14b hPℓ' hc)

end EstructuraConglomerado
end Dimz
