import Dimz.Direccion
import Dimz.ModeloLibre
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Cortes en niveles negativos y su span

Pregunta: dos objetos que se cortan en `−1, −2, −3, …`
y generan (span) objetos de dimensiones superiores, en el espíritu de Ax3.

* **Ax3 obliga a los cortes profundos.** Con Ax2 y Ax3 (versión oficial), para `A u B` con
  `δA < δB` y cualquier `n < δA` hay `C` con `B ≅ A ↑ C` y `m(A,C) = n` (`corte_profundo`).
  En particular, dos objetos del mismo nivel `a` se cortan en `a − k` y generan `a + k`, para todo
  `k ≥ 1` (`pares_corte_profundo`). Lo mismo con la opción 1, usando el ínfimo ideal
  `μ = d − ε` (`corte_profundoO`).
* **ℝⁿ es una ventana.** Si todo está sobre un objeto fijo `W` (el `∅` de ℝⁿ, nivel `−1`), ningún
  corte baja de `δW` (`corte_en_ventana`), y Ax3 produce objetos fuera de la ventana
  (`ax3_sale_de_la_ventana`); no hay un objeto mínimo (`sin_fondo`).
* **Ventana proyectiva en Lean** (subespacios de un espacio de dimensión finita, nivel =
  dimensión − `c`): la fórmula `δ(A ⊔ B) = δA + δB − δ(A ⊓ B)` vale siempre (`Ventana.modular`),
  los cortes no bajan de `−c` (`Ventana.corte_ge`), Ax3.a falla en la ventana
  (`Ventana.no_ax3a`), y con `c = k` dos objetos de nivel `0` se cortan en `−k` y generan `k`
  (`Ventana.corte_menos_k`).
-/

set_option linter.style.show false
set_option linter.deprecated false

namespace Dimz

namespace EstructuraConglomerado

open Conglomerado
open scoped Classical

variable {𝒞 : Type*} [EstructuraConglomerado 𝒞]

/-! ## Versión oficial (Ax2 con igualdad + Ax3) -/

/-- En la versión oficial con Ax3, `δ(A ↑ B) = δA + δB − m(A,B)` para toda pareja. -/
theorem formula_siempre [Ax2 𝒞] [Ax3 𝒞] (A B : 𝒞) :
    δ (A ↟ B) = δ A + δ B - mVal A B := by
  rw [(arriba_spec A B).1, MVal, if_pos (mExiste_siempre A B)]

/-- **Cortes profundos.** Si `A u B` y `δA < δB`, para todo `n < δA` hay `C` con `B ≅ A ↑ C`
y `m(A,C) = n`; su nivel es `n + δB − δA`. -/
theorem corte_profundo [Ax2 𝒞] [Ax3 𝒞] {A B : 𝒞} (hAB : A ≤ᵤ B) (hlt : δ A < δ B)
    {n : ℤ} (hn : n < δ A) :
    ∃ C : 𝒞, δ C = n + δ B - δ A ∧ B ≅ₜ A ↟ C ∧ mVal A C = n := by
  obtain ⟨C, hC, hcong⟩ := Ax3.ax3a A B hlt hAB (n + δ B - δ A) (by omega)
  refine ⟨C, hC, hcong, ?_⟩
  have h1 := formula_siempre A C
  have h2 := hcong.1
  omega

/-- **Dos objetos del mismo nivel se cortan tan abajo como se quiera.** Para todo `A` y todo
`k ≥ 1` hay `C` del nivel de `A` con `m(A,C) = δA − k` y `δ(A ↑ C) = δA + k`.
Con `δA = 0`: dos «puntos» que se cortan en `−k` y generan un objeto de nivel `k`. -/
theorem pares_corte_profundo [Ax2 𝒞] [Ax3 𝒞] (A : 𝒞) {k : ℤ} (hk : 0 < k) :
    ∃ C : 𝒞, δ C = δ A ∧ mVal A C = δ A - k ∧ δ (A ↟ C) = δ A + k := by
  obtain ⟨B, hB, hAB⟩ := prop16a A (y := δ A + k) (by omega)
  obtain ⟨C, hC, hcong, hm⟩ := corte_profundo hAB (by omega) (n := δ A - k) (by omega)
  refine ⟨C, by omega, hm, ?_⟩
  rw [← hcong.1, hB]

/-- **ℝⁿ como ventana.** Si `W u A` y `W u B`, el corte no baja de `δW`. Con `W` = el `∅` de ℝⁿ
(nivel `−1`) se obtiene que en ℝⁿ ningún corte baja de `−1`. -/
theorem corte_en_ventana {W A B : 𝒞} (hA : W ≤ᵤ A) (hB : W ≤ᵤ B) :
    mExiste A B ∧ δ W ≤ mVal A B :=
  le_mVal hA hB

/-- Dentro de una ventana con fondo `W`, el span está acotado: `δ(A ↑ B) ≤ δA + δB − δW`. -/
theorem span_en_ventana [Ax2 𝒞] {W A B : 𝒞} (hA : W ≤ᵤ A) (hB : W ≤ᵤ B) :
    δ (A ↟ B) ≤ δ A + δ B - δ W := by
  obtain ⟨hm, hle⟩ := corte_en_ventana hA hB
  rw [(arriba_spec A B).1, MVal, if_pos hm]
  omega

/-- **Ax3 saca de cualquier ventana.** Si `W u A`, `A u B` y `δA < δB`, entonces para todo
`z < δB − δA + δW` hay `C` de nivel `z` con `B ≅ A ↑ C` que no está sobre `W`. -/
theorem ax3_sale_de_la_ventana [Ax2 𝒞] [Ax3 𝒞] {W A B : 𝒞} (hWA : W ≤ᵤ A) (hAB : A ≤ᵤ B)
    (hlt : δ A < δ B) {z : ℤ} (hz : z < δ B - δ A + δ W) :
    ∃ C : 𝒞, δ C = z ∧ B ≅ₜ A ↟ C ∧ ¬ W ≤ᵤ C := by
  have hW := hWA.1
  obtain ⟨C, hC, hcong, hm⟩ := corte_profundo hAB hlt (n := z - δ B + δ A) (by omega)
  refine ⟨C, by omega, hcong, fun hWC => ?_⟩
  have := (corte_en_ventana hWA hWC).2
  omega

/-- **No hay fondo**: ningún objeto está debajo de todos (a diferencia del `∅` de ℝⁿ). -/
theorem sin_fondo (W : 𝒞) : ∃ X : 𝒞, ¬ W ≤ᵤ X := by
  obtain ⟨X, hX, -⟩ := prop16b W (z := δ W - 1) (by omega)
  exact ⟨X, fun h => by have := h.1; omega⟩

/-! ## Opción 1 (M por el orden, axioma modular y axioma de dirección) -/

/-- **Ínfimo ideal** `μ(A,B) = d(A,B) − ε(A,B)`: el nivel del corte proyectivo. -/
noncomputable def infimoIdeal (A B : 𝒞) : ℤ := dComun A B - if mExiste A B then 0 else 1

theorem infimoIdeal_de_m [AxDireccion 𝒞] {A B : 𝒞} (h : mExiste A B) :
    infimoIdeal A B = mVal A B := by
  rw [infimoIdeal, if_pos h, AxDireccion.con_m A B h]; ring

/-- **Cortes profundos con la opción 1**: el corte es el ínfimo ideal, exista o no `m`. -/
theorem corte_profundoO [Ax2O 𝒞] [Ax3O 𝒞] [ModularO 𝒞] [AxDireccion 𝒞] {A B : 𝒞}
    (hAB : A ≤ᵤ B) (hlt : δ A < δ B) {n : ℤ} (hn : n < δ A) :
    ∃ C : 𝒞, δ C = n + δ B - δ A ∧ B ≅ₜ A ⇧ C ∧ infimoIdeal A C = n := by
  obtain ⟨C, hC, hcong⟩ := Ax3O.ax3a A B hlt hAB (n + δ B - δ A) (by omega)
  refine ⟨C, hC, hcong, ?_⟩
  have h1 := formula_infimo_ideal A C
  have h2 := hcong.1
  rw [infimoIdeal]
  omega

theorem pares_corte_profundoO [Ax2O 𝒞] [Ax3O 𝒞] [ModularO 𝒞] [AxDireccion 𝒞] (A : 𝒞)
    {k : ℤ} (hk : 0 < k) :
    ∃ C : 𝒞, δ C = δ A ∧ infimoIdeal A C = δ A - k ∧ δ (A ⇧ C) = δ A + k := by
  obtain ⟨B, hB, hAB⟩ := prop16a A (y := δ A + k) (by omega)
  obtain ⟨C, hC, hcong, hm⟩ := corte_profundoO hAB (by omega) (n := δ A - k) (by omega)
  refine ⟨C, by omega, hm, ?_⟩
  rw [← hcong.1, hB]

end EstructuraConglomerado

/-! ## El modelo libre (ℚ₊) tiene cortes de cualquier profundidad -/

open Conglomerado EstructuraConglomerado in
/-- En el modelo de exponentes (`ℚ₊`), dos objetos de nivel `0` se cortan en `−k` y generan
nivel `k`, para todo `k ≥ 1`. -/
theorem libre_corte_profundo (A : Libre ℕ Unit) (hA : δ A = 0) {k : ℤ} (hk : 0 < k) :
    ∃ C : Libre ℕ Unit, δ C = 0 ∧ mVal A C = -k ∧ δ (A ↟ C) = k := by
  obtain ⟨C, h1, h2, h3⟩ := pares_corte_profundo A hk
  exact ⟨C, by omega, by omega, by omega⟩

/-! ## Ventana proyectiva: subespacios de un espacio de dimensión finita -/

namespace Ventana

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- Nivel de un subespacio con desplazamiento `c`: `dim W − c`. Con `c = 1` es la dimensión
proyectiva (el subespacio nulo, `∅` proyectivo, queda en `−1`). -/
noncomputable def nivel (c : ℤ) (W : Submodule K V) : ℤ := (Module.finrank K W : ℤ) - c

/-- **Fórmula de dimensiones** en la ventana: vale para toda pareja (el corte siempre existe). -/
theorem modular (c : ℤ) (A B : Submodule K V) :
    nivel c (A ⊔ B) = nivel c A + nivel c B - nivel c (A ⊓ B) := by
  have := Submodule.finrank_sup_add_finrank_inf_eq A B
  simp only [nivel]
  omega

omit [FiniteDimensional K V] in
/-- En la ventana ningún corte baja de `−c` (con `c = 1`: de `−1`). -/
theorem corte_ge (c : ℤ) (A B : Submodule K V) : -c ≤ nivel c (A ⊓ B) := by
  simp only [nivel]; omega

/-- **Ax3.a falla en la ventana**: si `A ≤ B` y `A ⊔ C = B`, entonces
`nivel C ≥ nivel B − nivel A − c`. Un valor menor de `z`, que Ax3.a pide, es imposible. -/
theorem no_ax3a (c : ℤ) {A B C : Submodule K V} (h : A ⊔ C = B) :
    nivel c B - nivel c A - c ≤ nivel c C := by
  have h1 := modular c A C
  have h2 := corte_ge c A C
  rw [h] at h1
  omega

end Ventana

namespace Ventana

variable {K : Type*} [Field K]

/-- **Dos «puntos» que se cortan en `−k` y generan un objeto de nivel `k`**: en
`Kᵏ × Kᵏ` con desplazamiento `c = k`, las dos copias de `Kᵏ` tienen nivel `0`, se cortan en
el subespacio nulo (nivel `−k`) y generan todo (nivel `k`). -/
theorem corte_menos_k (k : ℕ) :
    let A := LinearMap.range (LinearMap.inl K (Fin k → K) (Fin k → K))
    let B := LinearMap.range (LinearMap.inr K (Fin k → K) (Fin k → K))
    nivel (k : ℤ) A = 0 ∧ nivel (k : ℤ) B = 0 ∧ nivel (k : ℤ) (A ⊓ B) = -k ∧
      nivel (k : ℤ) (A ⊔ B) = k := by
  intro A B
  have hc := LinearMap.isCompl_range_inl_inr (R := K) (M := Fin k → K) (M₂ := Fin k → K)
  have hA : Module.finrank K A = k := by
    rw [LinearMap.finrank_range_of_inj LinearMap.inl_injective, Module.finrank_fin_fun]
  have hB : Module.finrank K B = k := by
    rw [LinearMap.finrank_range_of_inj LinearMap.inr_injective, Module.finrank_fin_fun]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [nivel, hA]
  · simp [nivel, hB]
  · rw [show A ⊓ B = ⊥ from hc.inf_eq_bot]; simp [nivel]
  · rw [show A ⊔ B = ⊤ from hc.sup_eq_top]
    simp only [nivel, finrank_top, Module.finrank_prod, Module.finrank_fin_fun]
    push_cast; ring

end Ventana

end Dimz
