import Dimz.Lineal

/-!
# Representación por exponentes: el enunciado y la respuesta negativa

**Pregunta.** ¿Todo modelo del sistema completo de la opción 1 en el que toda pareja tiene `m`
es, salvo isomorfismo del cociente `𝒞/≅` con su `δ`, un modelo de exponentes `Libre ι U`?

En `Libre ι U` (dimz-inicio, `Dimz/ModeloLibre.lean`) un objeto es un vector `v : ι →₀ ℤ`
(más una etiqueta), `A ≤ᵤ B ↔ A.v ≤ B.v` (`Libre.u_iff`), `A ≅ B ↔ A.v = B.v` (`Libre.cong_iff`)
y `δ A = deg A.v` (la suma de las coordenadas). Así, «`𝒞/≅` es isomorfo a `Libre ι U`/≅ con su `δ`»
equivale a `Representable 𝒞 ι`: hay `φ : 𝒞 → (ι →₀ ℤ)` sobreyectiva con
`A ≤ᵤ B ↔ φ A ≤ φ B` y `deg (φ A) = δ A`.

**Respuesta: no.** En `ι →₀ ℤ` el orden es distributivo, y un retículo distributivo graduado no
contiene un rombo `M3` (`sin_rombo`). Por eso un conglomerado con un rombo no admite **ningún**
encaje de orden que respete `δ`, ni siquiera sin pedir sobreyectividad (`no_encaje_de_rombo`).
El retículo lineal `Lin K` cumple el sistema completo con `m` siempre y tiene un rombo
(`Dimz.Sato.rombo`), luego no es representable para ningún `ι` (`respuesta_negativa`).
-/

set_option linter.style.show false

namespace Dimz

namespace Exponentes

open Conglomerado EstructuraConglomerado

variable {ι : Type*}

/-! ## El grado de un vector de exponentes -/

/-- Grado de un vector de exponentes: la suma de sus coordenadas (como `deg` de `ModeloLibre`). -/
noncomputable def deg : (ι →₀ ℤ) →+ ℤ := Finsupp.liftAddHom fun _ => AddMonoidHom.id ℤ

theorem deg_apply (v : ι →₀ ℤ) : deg v = v.sum fun _ a => a := by
  show Finsupp.liftAddHom _ v = _
  rw [Finsupp.liftAddHom_apply]
  rfl

theorem deg_single (i : ι) (a : ℤ) : deg (Finsupp.single i a) = a := by
  simp [deg]

theorem deg_mono {v w : ι →₀ ℤ} (h : v ≤ w) : deg v ≤ deg w := by
  have h0 : 0 ≤ deg (w - v) := by
    rw [deg_apply]
    exact Finsupp.sum_nonneg fun i _ => by
      simp only [FunLike.coe_sub, Pi.sub_apply, sub_nonneg]
      exact Finsupp.le_def.1 h i
  rw [map_sub] at h0
  omega

theorem eq_of_le_of_deg {v w : ι →₀ ℤ} (h : v ≤ w) (hd : deg v = deg w) : v = w := by
  classical
  by_contra hne
  obtain ⟨i, hi⟩ : ∃ i, v i < w i := by
    by_contra hc
    push Not at hc
    exact hne (Finsupp.ext fun i => le_antisymm (Finsupp.le_def.1 h i) (hc i))
  have hle : v + Finsupp.single i 1 ≤ w := by
    rw [Finsupp.le_def]
    intro j
    simp only [FunLike.coe_add, Pi.add_apply, Finsupp.single_apply]
    split_ifs with hij
    · subst hij; omega
    · have := Finsupp.le_def.1 h j; omega
  have := deg_mono hle
  rw [map_add, deg_single] at this
  omega

theorem deg_sup_add_inf (v w : ι →₀ ℤ) : deg (v ⊔ w) + deg (v ⊓ w) = deg v + deg w := by
  rw [← map_add, ← map_add]
  congr 1
  ext i
  simp [Finsupp.inf_apply, Finsupp.sup_apply]

/-- El orden de `ι →₀ ℤ` es **distributivo** (coordenada a coordenada). -/
theorem inf_sup_distrib (z x y : ι →₀ ℤ) : z ⊓ (x ⊔ y) = (z ⊓ x) ⊔ (z ⊓ y) := by
  ext i
  simp only [Finsupp.inf_apply, Finsupp.sup_apply]
  exact inf_sup_left _ _ _

/-! ## En un retículo distributivo graduado no hay rombos -/

/-- Dos vectores distintos de grado `d + 1` bajo un `w` de grado `d + 2` tienen supremo `w`. -/
theorem sup_eq_tope {x y w : ι →₀ ℤ} {d : ℤ} (hxw : x ≤ w) (hyw : y ≤ w)
    (hx : deg x = d + 1) (hy : deg y = d + 1) (hw : deg w = d + 2) (hxy : x ≠ y) :
    x ⊔ y = w := by
  have h1 := deg_mono (le_sup_left : x ≤ x ⊔ y)
  have h2 := deg_mono (sup_le hxw hyw)
  refine eq_of_le_of_deg (sup_le hxw hyw) ?_
  by_contra hne
  have hd : deg (x ⊔ y) = d + 1 := by omega
  have ex : x = x ⊔ y := eq_of_le_of_deg le_sup_left (by omega)
  have ey : y = x ⊔ y := eq_of_le_of_deg le_sup_right (by omega)
  exact hxy (ex.trans ey.symm)

/-- … y su ínfimo es cualquier `v` de grado `d` que esté debajo de ambos. -/
theorem inf_eq_piso {v x y w : ι →₀ ℤ} {d : ℤ} (hvx : v ≤ x) (hvy : v ≤ y) (hxw : x ≤ w)
    (hyw : y ≤ w) (hv : deg v = d) (hx : deg x = d + 1) (hy : deg y = d + 1)
    (hw : deg w = d + 2) (hxy : x ≠ y) : x ⊓ y = v := by
  have hs := sup_eq_tope hxw hyw hx hy hw hxy
  have hm := deg_sup_add_inf x y
  rw [hs] at hm
  exact (eq_of_le_of_deg (le_inf hvx hvy) (by omega)).symm

/-- **No hay rombo `M3`** en `ι →₀ ℤ` con su grado: si `v ≤ x, y, z ≤ w` con grados
`d, d+1, d+1, d+1, d+2`, los tres intermedios no pueden ser distintos dos a dos. -/
theorem sin_rombo {v x y z w : ι →₀ ℤ} {d : ℤ} (hvx : v ≤ x) (hvy : v ≤ y) (hvz : v ≤ z)
    (hxw : x ≤ w) (hyw : y ≤ w) (hzw : z ≤ w) (hv : deg v = d) (hx : deg x = d + 1)
    (hy : deg y = d + 1) (hz : deg z = d + 1) (hw : deg w = d + 2) (hxy : x ≠ y) (hxz : x ≠ z)
    (hyz : y ≠ z) : False := by
  have e1 : x ⊔ y = w := sup_eq_tope hxw hyw hx hy hw hxy
  have e2 : z ⊓ x = v := inf_eq_piso hvz hvx hzw hxw hv hz hx hw (Ne.symm hxz)
  have e3 : z ⊓ y = v := inf_eq_piso hvz hvy hzw hyw hv hz hy hw (Ne.symm hyz)
  have : z = v := by
    calc z = z ⊓ w := (inf_eq_left.2 hzw).symm
      _ = z ⊓ (x ⊔ y) := by rw [e1]
      _ = (z ⊓ x) ⊔ (z ⊓ y) := inf_sup_distrib z x y
      _ = v := by rw [e2, e3, sup_idem]
  rw [this] at hz
  omega

/-! ## El enunciado de representación -/

/-- **Representable por exponentes** (en coordenadas `ι`): el cociente `𝒞/≅` con su `δ` es
isomorfo al de un modelo de exponentes, es decir, hay `φ : 𝒞 → (ι →₀ ℤ)` sobreyectiva que
lee el orden `≤ᵤ` y el nivel `δ`. -/
def Representable (𝒞 : Type*) [EstructuraConglomerado 𝒞] (ι : Type*) : Prop :=
  ∃ φ : 𝒞 → (ι →₀ ℤ), (∀ A B, A ≤ᵤ B ↔ φ A ≤ φ B) ∧ (∀ A, deg (φ A) = δ A) ∧
    Function.Surjective φ

/-- Un **rombo** en un conglomerado: `A ≤ᵤ X, Y, Z ≤ᵤ B` con niveles `n, n+1, n+1, n+1, n+2`
y `X, Y, Z` dos a dos incomparables. -/
def TieneRombo (𝒞 : Type*) [EstructuraConglomerado 𝒞] : Prop :=
  ∃ A X Y Z B : 𝒞, A ≤ᵤ X ∧ A ≤ᵤ Y ∧ A ≤ᵤ Z ∧ X ≤ᵤ B ∧ Y ≤ᵤ B ∧ Z ≤ᵤ B ∧
    δ X = δ A + 1 ∧ δ Y = δ A + 1 ∧ δ Z = δ A + 1 ∧ δ B = δ A + 2 ∧
    ¬ X ≤ᵤ Y ∧ ¬ X ≤ᵤ Z ∧ ¬ Y ≤ᵤ Z

/-- **Obstrucción.** Si `𝒞` tiene un rombo, no hay ningún encaje `φ : 𝒞 → (ι →₀ ℤ)` que lea
`≤ᵤ` y `δ` (aunque no sea sobreyectivo). -/
theorem no_encaje_de_rombo {𝒞 : Type*} [EstructuraConglomerado 𝒞] (hR : TieneRombo 𝒞)
    (φ : 𝒞 → (ι →₀ ℤ)) (hφ : ∀ A B, A ≤ᵤ B ↔ φ A ≤ φ B) (hδ : ∀ A, deg (φ A) = δ A) : False := by
  obtain ⟨A, X, Y, Z, B, hAX, hAY, hAZ, hXB, hYB, hZB, dX, dY, dZ, dB, nXY, nXZ, nYZ⟩ := hR
  refine sin_rombo (d := δ A) ((hφ _ _).1 hAX) ((hφ _ _).1 hAY) ((hφ _ _).1 hAZ)
    ((hφ _ _).1 hXB) ((hφ _ _).1 hYB) ((hφ _ _).1 hZB) (hδ A) (by rw [hδ, dX]) (by rw [hδ, dY])
    (by rw [hδ, dZ]) (by rw [hδ, dB]) ?_ ?_ ?_
  · exact fun h => nXY ((hφ _ _).2 h.le)
  · exact fun h => nXZ ((hφ _ _).2 h.le)
  · exact fun h => nYZ ((hφ _ _).2 h.le)

theorem no_representable_de_rombo {𝒞 : Type*} [EstructuraConglomerado 𝒞] (hR : TieneRombo 𝒞) :
    ¬ Representable 𝒞 ι := fun ⟨φ, hφ, hδ, _⟩ => no_encaje_de_rombo hR φ hφ hδ

/-! ## El contraejemplo: el retículo lineal -/

open Sato in
theorem lineal_tiene_rombo (K : Type*) [Field K] : TieneRombo (Lin K) := by
  obtain ⟨hAX, hAY, hAZ, hXB, hYB, hZB, dA, dX, dY, dZ, dB, nXY, -, nXZ, -, nYZ, -⟩ :=
    rombo (K := K)
  refine ⟨piso, rX, rY, rZ, techo, RedModular.u_iff.2 hAX, RedModular.u_iff.2 hAY,
    RedModular.u_iff.2 hAZ, RedModular.u_iff.2 hXB, RedModular.u_iff.2 hYB,
    RedModular.u_iff.2 hZB, by rw [dX, dA]; rfl, by rw [dY, dA]; rfl, by rw [dZ, dA]; rfl,
    by rw [dB, dA]; rfl, fun h => nXY (RedModular.u_iff.1 h), fun h => nXZ (RedModular.u_iff.1 h),
    fun h => nYZ (RedModular.u_iff.1 h)⟩

/-- **Respuesta negativa.** Para todo cuerpo `K`, el retículo lineal `Lin K` cumple el sistema
completo de la opción 1, toda pareja tiene `m`, y aun así no es representable por exponentes en
ningún conjunto de coordenadas `ι` (ni siquiera encaja en un `ι →₀ ℤ` respetando `≤ᵤ` y `δ`). -/
theorem respuesta_negativa (K : Type*) [Field K] :
    ((Ax1 (Sato.Lin K) ∧ Ax2O (Sato.Lin K) ∧ Ax3O (Sato.Lin K) ∧ ModularO (Sato.Lin K) ∧
        AxDireccion (Sato.Lin K)) ∧ ∀ A B : Sato.Lin K, mExiste A B) ∧
      ∀ (ι : Type*), ¬ Representable (Sato.Lin K) ι ∧
        ∀ φ : Sato.Lin K → (ι →₀ ℤ), (∀ A B, A ≤ᵤ B ↔ φ A ≤ φ B) → ¬ ∀ A, deg (φ A) = δ A :=
  ⟨Sato.sistema_lineal, fun _ => ⟨no_representable_de_rombo (lineal_tiene_rombo K),
    fun φ hφ hδ => no_encaje_de_rombo (lineal_tiene_rombo K) φ hφ hδ⟩⟩

/-- Caso concreto: `K = ℚ`. -/
theorem respuesta_negativa_Q :
    ((Ax1 (Sato.Lin ℚ) ∧ Ax2O (Sato.Lin ℚ) ∧ Ax3O (Sato.Lin ℚ) ∧ ModularO (Sato.Lin ℚ) ∧
        AxDireccion (Sato.Lin ℚ)) ∧ ∀ A B : Sato.Lin ℚ, mExiste A B) ∧
      ∀ (ι : Type), ¬ Representable (Sato.Lin ℚ) ι :=
  ⟨Sato.sistema_lineal, fun _ => no_representable_de_rombo (lineal_tiene_rombo ℚ)⟩

end Exponentes

end Dimz
