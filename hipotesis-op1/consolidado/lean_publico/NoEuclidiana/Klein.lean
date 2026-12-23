import NoEuclidiana.Omega
import NoEuclidiana.Generales

/-!
# El modelo de Klein: geometría hiperbólica en todo nivel negativo

`Klein = LinΩ ℚ Ω_H` con `Ω_H = {f : q f < 0}` y `q f = Σ_i f(i)² − 2 f(0)²`, es decir
`q = −f(0)² + Σ_{i ≠ 0} f(i)²` (forma de Lorentz). Objetos: los subespacios conmensurables que
contienen un vector «temporal» (`q < 0`). Por `sistema_omega`, cumple el sistema completo.

## El plano hiperbólico sobre un fondo ideal

Para `a ≤ 0`, la cola `S a` **no** es objeto (`fondo_ideal`): sus vectores tienen `f 0 = 0`, así
que `q ≥ 0`. Sobre ese fondo ideal (nivel `a`), los puntos son `S a + ⟨v⟩` con `q v < 0`
(nivel `a + 1`), las rectas tienen nivel `a + 2` y el plano `Π = S a + ⟨e₀, e₁, e₂⟩` nivel `a + 3`.
Visto en coordenadas `(x₀ : x₁ : x₂)` es el disco de Klein `x₁² + x₂² < x₀²`.

`klein_plano_hiperbolico a`: con `P` el centro `⟨e₀⟩` y `ℓ` la cuerda `x₁ = (3/5) x₀`,
* `ℓ₁ = ⟨e₀, e₂⟩` (corta a `ℓ` en el punto exterior `⟨e₂⟩`: **ultraparalela**) y
* `ℓ₂ = ⟨e₀, 3e₁ + 4e₂⟩` (corta a `ℓ` en `⟨5e₀ + 3e₁ + 4e₂⟩`, en el borde `q = 0`: **asintótica**)
pasan por `P`, son distintas y las dos son no secantes con `ℓ`; y **ningún** objeto por `P` es
paralelo por dirección a `ℓ`. Todo en los niveles `a + 1, a + 2, a + 3`, con `a ≤ 0` cualquiera:
por ejemplo `a = −4` da puntos en `−3`, rectas en `−2` y el plano en `−1`.
-/

set_option linter.style.show false
set_option linter.deprecated false
set_option linter.style.longLine false

namespace Dimz

namespace Sato

open Finsupp Module
open Conglomerado EstructuraConglomerado

/-! ## La forma de Lorentz y la región `Ω_H` -/

/-- `q f = Σ f(i)² − 2 f(0)² = −f(0)² + Σ_{i≠0} f(i)²`. -/
noncomputable def qL (f : ℤ →₀ ℚ) : ℚ := (f.sum fun _ x => x ^ 2) - 2 * f 0 ^ 2

/-- Vectores temporales. -/
def OmegaH : Set (ℤ →₀ ℚ) := {f | qL f < 0}

theorem sq3 (f : ℤ →₀ ℚ) : f 0 ^ 2 + f 1 ^ 2 + f 2 ^ 2 ≤ f.sum fun _ x => x ^ 2 := by
  classical
  rw [Finsupp.sum_of_support_subset f
    (Finset.subset_union_left (s₂ := ({0, 1, 2} : Finset ℤ))) (fun _ x => x ^ 2) (by intros; simp)]
  calc f 0 ^ 2 + f 1 ^ 2 + f 2 ^ 2 = ∑ i ∈ ({0, 1, 2} : Finset ℤ), f i ^ 2 := by
        rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; ring
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right
        (fun _ _ _ => sq_nonneg _)

/-- Si `f(0)² ≤ f(1)² + f(2)²`, el vector no es temporal. -/
theorem qL_nonneg {f : ℤ →₀ ℚ} (h : f 0 ^ 2 ≤ f 1 ^ 2 + f 2 ^ 2) : 0 ≤ qL f := by
  have := sq3 f; unfold qL; linarith

theorem supp3 {f : ℤ →₀ ℚ} (hf : f ∈ Wd ℚ 0 3) : f.support ⊆ {0, 1, 2} := by
  intro i hi
  have := (mem_supported ℚ f).1 hf hi
  simp only [Set.mem_Ico] at this
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

/-- En las coordenadas `0, 1, 2`, `q = x₁² + x₂² − x₀²`. -/
theorem qL_Wd {f : ℤ →₀ ℚ} (hf : f ∈ Wd ℚ 0 3) : qL f = f 1 ^ 2 + f 2 ^ 2 - f 0 ^ 2 := by
  classical
  unfold qL
  rw [Finsupp.sum_of_support_subset f (supp3 hf) (fun _ x => x ^ 2) (by intros; simp),
    Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
  ring

/-- `E i = e_i`. -/
noncomputable abbrev E (i : ℤ) : ℤ →₀ ℚ := Finsupp.single i 1

theorem E_Wd {i : ℤ} (h0 : 0 ≤ i) (h3 : i < 3) : E i ∈ Wd ℚ 0 3 :=
  single_mem_supported ℚ _ ⟨h0, h3⟩

theorem E0_omega : E 0 ∈ OmegaH := by
  show qL _ < 0
  rw [qL_Wd (E_Wd le_rfl (by norm_num))]; simp

instance factH : Fact OmegaH.Nonempty := ⟨⟨E 0, E0_omega⟩⟩

/-- **El modelo de Klein.** -/
abbrev Klein := LinOmega ℚ OmegaH

/-- **El modelo de Klein cumple el sistema completo de la opción 1.** -/
theorem sistema_klein :
    Ax1 Klein ∧ Ax2O Klein ∧ Ax3O Klein ∧ ModularO Klein ∧ AxDireccion Klein :=
  sistema_omega

/-- Para `a ≤ 0`, la cola `S a` no es objeto de `Klein`: es un **fondo ideal**. -/
theorem fondo_ideal {a : ℤ} (ha : a ≤ 0) : ¬ EsOmega OmegaH (S ℚ a) := by
  rintro ⟨-, g, hg, hgΩ⟩
  have h0 : g 0 = 0 := apply_eq_zero_of_mem_S hg ha
  have : 0 ≤ qL g := qL_nonneg (by rw [h0]; positivity)
  exact absurd hgΩ (not_lt.2 this)

/-! ## Funcionales en las coordenadas `0, 1, 2` -/

/-- `f ↦ c₀ f(0) + c₁ f(1) + c₂ f(2)`. -/
noncomputable def Lf3 (c0 c1 c2 : ℚ) : (ℤ →₀ ℚ) →ₗ[ℚ] ℚ :=
  c0 • Finsupp.lapply 0 + c1 • Finsupp.lapply 1 + c2 • Finsupp.lapply 2

/-- El «hiperplano» `c₀ x₀ + c₁ x₁ + c₂ x₂ = 0`. -/
noncomputable def Pl (c0 c1 c2 : ℚ) : Submodule ℚ (ℤ →₀ ℚ) := LinearMap.ker (Lf3 c0 c1 c2)

theorem mem_Pl {c0 c1 c2 : ℚ} {f : ℤ →₀ ℚ} :
    f ∈ Pl c0 c1 c2 ↔ c0 * f 0 + c1 * f 1 + c2 * f 2 = 0 := by
  simp [Pl, Lf3, Finsupp.lapply_apply]

theorem S_le_Pl {a : ℤ} (ha : a ≤ 0) (c0 c1 c2 : ℚ) : S ℚ a ≤ Pl c0 c1 c2 := fun f hf =>
  mem_Pl.2 (by
    rw [apply_eq_zero_of_mem_S hf ha, apply_eq_zero_of_mem_S hf (by omega : a ≤ 1),
      apply_eq_zero_of_mem_S hf (by omega : a ≤ 2)]
    ring)

theorem span_le_Pl {c0 c1 c2 : ℚ} {v : ℤ →₀ ℚ} (hv : c0 * v 0 + c1 * v 1 + c2 * v 2 = 0) :
    ℚ ∙ v ≤ Pl c0 c1 c2 := (Submodule.span_singleton_le_iff_mem _ _).2 (mem_Pl.2 hv)

theorem not_mem_of_le_Pl {c0 c1 c2 : ℚ} {W : Submodule ℚ (ℤ →₀ ℚ)} {x : ℤ →₀ ℚ}
    (hW : W ≤ Pl c0 c1 c2) (hx : c0 * x 0 + c1 * x 1 + c2 * x 2 ≠ 0) : x ∉ W :=
  fun h => hx (mem_Pl.1 (hW h))

/-! ## Los vectores del ejemplo -/

/-- `u = 5e₀ + 3e₁` (punto interior de `ℓ`). -/
noncomputable abbrev u : ℤ →₀ ℚ := (5 : ℚ) • E 0 + (3 : ℚ) • E 1
/-- `y = 3e₁ + 4e₂` (dirección de la asintótica). -/
noncomputable abbrev y : ℤ →₀ ℚ := (3 : ℚ) • E 1 + (4 : ℚ) • E 2

theorem u_Wd : u ∈ Wd ℚ 0 3 :=
  add_mem (Submodule.smul_mem _ _ (E_Wd le_rfl (by norm_num)))
    (Submodule.smul_mem _ _ (E_Wd (i := 1) (by norm_num) (by norm_num)))

theorem y_Wd : y ∈ Wd ℚ 0 3 :=
  add_mem (Submodule.smul_mem _ _ (E_Wd (i := 1) (by norm_num) (by norm_num)))
    (Submodule.smul_mem _ _ (E_Wd (i := 2) (by norm_num) (by norm_num)))

theorem u_omega : u ∈ OmegaH := by
  show qL _ < 0
  rw [qL_Wd u_Wd]; simp; norm_num

section Ejemplo

variable {a : ℤ} (ha : a ≤ 0)
include ha

theorem Wd_mono_a : Wd ℚ 0 3 ≤ Wd ℚ a 3 := Wd_mono_left ha

theorem vS : Ventana (S ℚ a) a 3 := ⟨by omega, le_rfl, S_mono (by omega)⟩

/-- El plano `Π = S a + ⟨e₀, e₁, e₂⟩`, de nivel `a + 3`. -/
theorem vPi : Ventana (S ℚ a ⊔ Wd ℚ 0 3) a 3 ∧ dimRel (S ℚ a ⊔ Wd ℚ 0 3) = a + 3 := by
  obtain ⟨hv, he⟩ := obj_window (show a ≤ 3 by omega) (Wd_mono_a ha)
  refine ⟨hv, ?_⟩
  rw [dimRel_eq hv, he, finrank_Wd (K := ℚ) (show (0 : ℤ) ≤ 3 by norm_num)]; ring

omit ha in
theorem le_Pi {v : ℤ →₀ ℚ} (hv : v ∈ Wd ℚ 0 3) : ℚ ∙ v ≤ S ℚ a ⊔ Wd ℚ 0 3 :=
  (Submodule.span_singleton_le_iff_mem _ _).2 (Submodule.mem_sup_right hv)

/-- `P = S a + ⟨e₀⟩`, nivel `a + 1`. -/
theorem vP : Ventana (S ℚ a ⊔ ℚ ∙ E 0) a 3 ∧ dimRel (S ℚ a ⊔ ℚ ∙ E 0) = a + 1 := by
  obtain ⟨hv, hd⟩ := paso (vS ha) (Wd_mono_a ha (E_Wd le_rfl (by norm_num)))
    (not_mem_of_le_Pl (S_le_Pl ha 1 0 0) (by simp))
  exact ⟨hv, by rw [hd, dimRel_S]⟩

/-- `ℓ = S a + ⟨u, e₂⟩`, nivel `a + 2`, contenida en `3x₀ = 5x₁`. -/
theorem vℓ : Ventana (S ℚ a ⊔ ℚ ∙ u ⊔ ℚ ∙ E 2) a 3 ∧
    dimRel (S ℚ a ⊔ ℚ ∙ u ⊔ ℚ ∙ E 2) = a + 2 ∧ S ℚ a ⊔ ℚ ∙ u ⊔ ℚ ∙ E 2 ≤ Pl 3 (-5) 0 := by
  obtain ⟨hv1, hd1⟩ := paso (vS ha) (Wd_mono_a ha u_Wd)
    (not_mem_of_le_Pl (S_le_Pl ha 1 0 0) (by simp))
  obtain ⟨hv2, hd2⟩ := paso hv1 (Wd_mono_a ha (E_Wd (i := 2) (by norm_num) (by norm_num)))
    (not_mem_of_le_Pl (sup_le (S_le_Pl ha 0 0 1) (span_le_Pl (by simp))) (by simp))
  refine ⟨hv2, by rw [hd2, hd1, dimRel_S]; ring, ?_⟩
  exact sup_le (sup_le (S_le_Pl ha 3 (-5) 0) (span_le_Pl (by simp; norm_num)))
    (span_le_Pl (by simp))

/-- `ℓ₁ = S a + ⟨e₀, e₂⟩`, nivel `a + 2`, contenida en `x₁ = 0`. -/
theorem vℓ1 : Ventana (S ℚ a ⊔ ℚ ∙ E 0 ⊔ ℚ ∙ E 2) a 3 ∧
    dimRel (S ℚ a ⊔ ℚ ∙ E 0 ⊔ ℚ ∙ E 2) = a + 2 ∧ S ℚ a ⊔ ℚ ∙ E 0 ⊔ ℚ ∙ E 2 ≤ Pl 0 1 0 := by
  obtain ⟨hv1, hd1⟩ := vP ha
  obtain ⟨hv2, hd2⟩ := paso hv1 (Wd_mono_a ha (E_Wd (i := 2) (by norm_num) (by norm_num)))
    (not_mem_of_le_Pl (sup_le (S_le_Pl ha 0 0 1) (span_le_Pl (by simp))) (by simp))
  refine ⟨hv2, by rw [hd2, hd1]; ring, ?_⟩
  exact sup_le (sup_le (S_le_Pl ha 0 1 0) (span_le_Pl (by simp))) (span_le_Pl (by simp))

/-- `ℓ₂ = S a + ⟨e₀, 3e₁ + 4e₂⟩`, nivel `a + 2`, contenida en `4x₁ = 3x₂`. -/
theorem vℓ2 : Ventana (S ℚ a ⊔ ℚ ∙ E 0 ⊔ ℚ ∙ y) a 3 ∧
    dimRel (S ℚ a ⊔ ℚ ∙ E 0 ⊔ ℚ ∙ y) = a + 2 ∧ S ℚ a ⊔ ℚ ∙ E 0 ⊔ ℚ ∙ y ≤ Pl 0 4 (-3) := by
  obtain ⟨hv1, hd1⟩ := vP ha
  obtain ⟨hv2, hd2⟩ := paso hv1 (Wd_mono_a ha y_Wd)
    (not_mem_of_le_Pl (sup_le (S_le_Pl ha 0 1 0) (span_le_Pl (by simp))) (by simp))
  refine ⟨hv2, by rw [hd2, hd1]; ring, ?_⟩
  exact sup_le (sup_le (S_le_Pl ha 0 4 (-3)) (span_le_Pl (by simp)))
    (span_le_Pl (by simp; norm_num))

end Ejemplo

theorem delta_klein (X : Klein) : δ X = dimRel X.1 := rfl

/-- Criterio de «no secantes» en un plano de `Klein`: mismo nivel, ningún vector temporal común,
y el supremo queda dentro de un plano un nivel más arriba. -/
theorem ns_klein {C D Pn : Klein} (hδ : dimRel C.1 = dimRel D.1)
    (hPn : dimRel Pn.1 = dimRel D.1 + 1) (hCP : C ≤ Pn) (hDP : D ≤ Pn) (hx : ∃ x ∈ D.1, x ∉ C.1)
    (hq : ∀ g ∈ C.1 ⊓ D.1, ¬ qL g < 0) : ParaleloO C D := by
  refine ⟨by rw [delta_klein, delta_klein, hδ], Or.inr ⟨fun hm => ?_, ?_⟩⟩
  · obtain ⟨X, hXC, hXD⟩ := RedGraduada.mExiste_iff.1 hm
    obtain ⟨g, hg, hgΩ⟩ := X.2.2
    exact hq g (Submodule.mem_inf.2 ⟨hXC hg, hXD hg⟩) hgΩ
  · rw [RedGraduada.MValO_eq, delta_klein]
    show dimRel (C.1 ⊔ D.1) = dimRel C.1 + 1
    obtain ⟨a', b', -, hC', hD', hP'⟩ := ventana3 C.2.1 D.2.1 Pn.2.1
    obtain ⟨x, hxD, hxC⟩ := hx
    have hne : C.1 ≠ C.1 ⊔ D.1 := fun h => hxC (by rw [h]; exact Submodule.mem_sup_right hxD)
    have hlt : dimRel C.1 < dimRel (C.1 ⊔ D.1) :=
      dimRel_lt hC' (hC'.sup hD') (lt_of_le_of_ne le_sup_left hne)
    have hle : dimRel (C.1 ⊔ D.1) ≤ dimRel Pn.1 :=
      dimRel_le (hC'.sup hD') hP' (sup_le hCP hDP)
    omega

/-- **Plano hiperbólico de Klein en los niveles `a + 1, a + 2, a + 3`, para todo `a ≤ 0`.**
Por el punto `P` pasan dos rectas distintas `ℓ₁` (ultraparalela) y `ℓ₂` (asintótica) del plano
`Pn`, no secantes con la recta `ℓ`, que no pasa por `P`; y ningún objeto por `P` es paralelo por
dirección a `ℓ` (falla la existencia de Playfair, vale la unicidad). Además el fondo `S a` no es
objeto del modelo. -/
theorem klein_plano_hiperbolico {a : ℤ} (ha : a ≤ 0) :
    ¬ EsOmega OmegaH (S ℚ a) ∧
    ∃ P ℓ ℓ₁ ℓ₂ Pn : Klein,
      δ P = a + 1 ∧ δ ℓ = a + 2 ∧ δ ℓ₁ = a + 2 ∧ δ ℓ₂ = a + 2 ∧ δ Pn = a + 3 ∧
      S ℚ a ≤ P.1 ∧ S ℚ a ≤ ℓ.1 ∧
      ℓ ≤ Pn ∧ ℓ₁ ≤ Pn ∧ ℓ₂ ≤ Pn ∧ P ≤ ℓ₁ ∧ P ≤ ℓ₂ ∧ ¬ P ≤ ℓ ∧ ℓ₁ ≠ ℓ₂ ∧
      ParaleloO ℓ₁ ℓ ∧ ParaleloO ℓ₂ ℓ ∧ ∀ X : Klein, P ≤ X → ¬ ParaleloDir X ℓ := by
  refine ⟨fondo_ideal ha, ?_⟩
  obtain ⟨vP', dP⟩ := vP ha
  obtain ⟨vL, dL, pL⟩ := vℓ ha
  obtain ⟨vL1, dL1, pL1⟩ := vℓ1 ha
  obtain ⟨vL2, dL2, pL2⟩ := vℓ2 ha
  obtain ⟨vPi', dPi⟩ := vPi ha
  have e0Ω := E0_omega
  have hE0 : E 0 ∈ Wd ℚ 0 3 := E_Wd le_rfl (by norm_num)
  have hE2 : E 2 ∈ Wd ℚ 0 3 := E_Wd (i := 2) (by norm_num) (by norm_num)
  have m0 : E 0 ∈ S ℚ a ⊔ ℚ ∙ E 0 :=
    Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  have mu : u ∈ S ℚ a ⊔ ℚ ∙ u ⊔ ℚ ∙ E 2 :=
    Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
  have m1 : E 0 ∈ S ℚ a ⊔ ℚ ∙ E 0 ⊔ ℚ ∙ E 2 := Submodule.mem_sup_left m0
  have m2 : E 0 ∈ S ℚ a ⊔ ℚ ∙ E 0 ⊔ ℚ ∙ y := Submodule.mem_sup_left m0
  have mP : E 0 ∈ S ℚ a ⊔ Wd ℚ 0 3 := Submodule.mem_sup_right hE0
  obtain ⟨P, hP⟩ : ∃ P : Klein, P.1 = S ℚ a ⊔ ℚ ∙ E 0 := ⟨⟨_, ⟨a, 3, vP'⟩, _, m0, e0Ω⟩, rfl⟩
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : Klein, ℓ.1 = S ℚ a ⊔ ℚ ∙ u ⊔ ℚ ∙ E 2 :=
    ⟨⟨_, ⟨a, 3, vL⟩, _, mu, u_omega⟩, rfl⟩
  obtain ⟨ℓ₁, hℓ₁⟩ : ∃ ℓ₁ : Klein, ℓ₁.1 = S ℚ a ⊔ ℚ ∙ E 0 ⊔ ℚ ∙ E 2 :=
    ⟨⟨_, ⟨a, 3, vL1⟩, _, m1, e0Ω⟩, rfl⟩
  obtain ⟨ℓ₂, hℓ₂⟩ : ∃ ℓ₂ : Klein, ℓ₂.1 = S ℚ a ⊔ ℚ ∙ E 0 ⊔ ℚ ∙ y :=
    ⟨⟨_, ⟨a, 3, vL2⟩, _, m2, e0Ω⟩, rfl⟩
  obtain ⟨Pn, hPn⟩ : ∃ Pn : Klein, Pn.1 = S ℚ a ⊔ Wd ℚ 0 3 :=
    ⟨⟨_, ⟨a, 3, vPi'⟩, _, mP, e0Ω⟩, rfl⟩
  have lP : ℓ ≤ Pn := LinOmega.le_def.2 (by
    rw [hℓ, hPn]; exact sup_le (sup_le le_sup_left (le_Pi u_Wd)) (le_Pi hE2))
  have l1P : ℓ₁ ≤ Pn := LinOmega.le_def.2 (by
    rw [hℓ₁, hPn]; exact sup_le (sup_le le_sup_left (le_Pi hE0)) (le_Pi hE2))
  have l2P : ℓ₂ ≤ Pn := LinOmega.le_def.2 (by
    rw [hℓ₂, hPn]; exact sup_le (sup_le le_sup_left (le_Pi hE0)) (le_Pi y_Wd))
  have P1 : P ≤ ℓ₁ := LinOmega.le_def.2 (by rw [hP, hℓ₁]; exact le_sup_left)
  have P2 : P ≤ ℓ₂ := LinOmega.le_def.2 (by rw [hP, hℓ₂]; exact le_sup_left)
  have Pl : ¬ P ≤ ℓ := fun h => by
    have := LinOmega.le_def.1 h (show E 0 ∈ P.1 by rw [hP]; exact m0)
    rw [hℓ] at this
    exact not_mem_of_le_Pl pL (x := E 0) (by simp) this
  have hne : ℓ₁ ≠ ℓ₂ := fun h => by
    have hm : E 2 ∈ ℓ₁.1 := by
      rw [hℓ₁]; exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
    rw [h, hℓ₂] at hm
    exact not_mem_of_le_Pl pL2 (x := E 2) (by simp) hm
  have uL : u ∈ ℓ.1 := by rw [hℓ]; exact mu
  have p1 : ParaleloO ℓ₁ ℓ := by
    refine ns_klein (Pn := Pn) (by rw [hℓ₁, hℓ, dL1, dL]) (by rw [hPn, hℓ, dPi, dL]; ring)
      l1P lP ⟨u, uL, by rw [hℓ₁]; exact not_mem_of_le_Pl pL1 (by simp)⟩ fun g hg hgq => ?_
    rw [hℓ₁, hℓ] at hg
    have h1 := mem_Pl.1 (pL1 (Submodule.mem_inf.1 hg).1)
    have h2 := mem_Pl.1 (pL (Submodule.mem_inf.1 hg).2)
    have g1 : g 1 = 0 := by linarith
    have g0 : g 0 = 0 := by linarith
    exact absurd hgq (not_lt.2 (qL_nonneg (by rw [g0]; positivity)))
  have p2 : ParaleloO ℓ₂ ℓ := by
    refine ns_klein (Pn := Pn) (by rw [hℓ₂, hℓ, dL2, dL]) (by rw [hPn, hℓ, dPi, dL]; ring)
      l2P lP ⟨u, uL, by rw [hℓ₂]; exact not_mem_of_le_Pl pL2 (by simp)⟩
      fun g hg hgq => ?_
    rw [hℓ₂, hℓ] at hg
    have h1 := mem_Pl.1 (pL2 (Submodule.mem_inf.1 hg).1)
    have h2 := mem_Pl.1 (pL (Submodule.mem_inf.1 hg).2)
    have g0 : g 0 = 5 / 3 * g 1 := by linarith
    have g2 : g 2 = 4 / 3 * g 1 := by linarith
    exact absurd hgq (not_lt.2 (qL_nonneg (by rw [g0, g2]; nlinarith [sq_nonneg (g 1)])))
  refine ⟨P, ℓ, ℓ₁, ℓ₂, Pn, by rw [delta_klein, hP, dP], by rw [delta_klein, hℓ, dL],
    by rw [delta_klein, hℓ₁, dL1], by rw [delta_klein, hℓ₂, dL2], by rw [delta_klein, hPn, dPi],
    by rw [hP]; exact le_sup_left, by rw [hℓ]; exact le_sup_left.trans le_sup_left,
    lP, l1P, l2P, P1, P2, Pl, hne, p1, p2, fun X hX => ?_⟩
  exact ninguna_paralela_por_P (RedGraduada.u_iff.2 P1) (RedGraduada.u_iff.2 P2) p1 p2
    (fun h => hne (RedGraduada.cong_iff.1 h)) (RedGraduada.u_iff.2 hX)

/-- Caso `a = −4`: puntos en el nivel `−3`, rectas en `−2`, plano en `−1`. -/
theorem klein_niveles_negativos :
    ∃ P ℓ ℓ₁ ℓ₂ Pn : Klein,
      δ P = -3 ∧ δ ℓ = -2 ∧ δ ℓ₁ = -2 ∧ δ ℓ₂ = -2 ∧ δ Pn = -1 ∧
      ℓ ≤ Pn ∧ ℓ₁ ≤ Pn ∧ ℓ₂ ≤ Pn ∧ P ≤ ℓ₁ ∧ P ≤ ℓ₂ ∧ ¬ P ≤ ℓ ∧ ℓ₁ ≠ ℓ₂ ∧
      ParaleloO ℓ₁ ℓ ∧ ParaleloO ℓ₂ ℓ ∧ ∀ X : Klein, P ≤ X → ¬ ParaleloDir X ℓ := by
  obtain ⟨-, P, ℓ, ℓ₁, ℓ₂, Pn, h1, h2, h3, h4, h5, -, -, rest⟩ :=
    klein_plano_hiperbolico (a := -4) (by norm_num)
  exact ⟨P, ℓ, ℓ₁, ℓ₂, Pn, by rw [h1]; norm_num, by rw [h2]; norm_num, by rw [h3]; norm_num,
    by rw [h4]; norm_num, by rw [h5]; norm_num, rest⟩

end Sato

end Dimz
