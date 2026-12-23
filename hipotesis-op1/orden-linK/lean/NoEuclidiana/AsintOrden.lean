import NoEuclidiana.Asintoticas
import Orden.ModeloLin

/-!
# Asintóticas y orden: las asintóticas son el borde de las no secantes

En el haz de rectas que pasan por un punto real `P` de un plano `π`, las rectas que no cortan a
una recta `ℓ` (con `P` fuera de `ℓ`) forman un conjunto `N`. Con la separación del grupo II
(`linSep`, la separación de `Lin ℚ` de la Sección de orden, que cumple AxO1 y AxO2), sin agregar
axiomas, se define:

* `m ∈ N` es **interior** a `N` si hay `u, v ∈ N`, distintas de `m`, que separan a `m` de toda
  secante (`InteriorNS`);
* `m` es **borde** de `N` si está en `N` y no es interior (`BordeNS`).

En Klein, sobre el fondo ideal `S a` (todo `a ≤ 0`), con `P` el centro del disco:
* la asintótica `ℓ₂` es borde: las secantes se acercan a ella tanto como se quiera
  (`klein_asintotica_borde`);
* la ultraparalela `ℓ₁` es interior: `u = ⟨e₀, e₁+2e₂⟩` y `v = ⟨e₀, e₁−2e₂⟩` la separan de toda
  secante (`klein_ultraparalela_interior`).

El haz por `P` es una recta sobre el fondo real `P`, y todo lo que contiene a `P` es objeto de
Klein; por eso la separación del haz es exactamente la de `Lin ℚ`.
-/

set_option linter.style.show false
set_option linter.deprecated false
set_option linter.style.longLine false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Dimz

open Conglomerado EstructuraConglomerado

namespace EstructuraConglomerado

namespace Fondo

variable {𝒞 : Type*} [EstructuraConglomerado 𝒞]

/-- `k` es una recta del haz de `P` en `π` que **no corta** a `ℓ` sobre `F`. -/
def HazNoSec (F : Fondo 𝒞) (P π ℓ k : 𝒞) : Prop :=
  F.Recta k ∧ P ≤ᵤ k ∧ k ≤ᵤ π ∧ ¬ F.Corta k ℓ

/-- `k` es una recta del haz de `P` en `π` que **corta** a `ℓ` sobre `F` (una secante). -/
def HazSec (F : Fondo 𝒞) (P π ℓ k : 𝒞) : Prop :=
  F.Recta k ∧ P ≤ᵤ k ∧ k ≤ᵤ π ∧ F.Corta k ℓ

/-- `m` es **interior** al conjunto de no secantes: dos no secantes `u, v`, distintas de `m`,
separan a `m` de toda secante. `Sp` es una separación dada (grupo II). -/
def InteriorNS (Sp : 𝒞 → 𝒞 → 𝒞 → 𝒞 → Prop) (F : Fondo 𝒞) (P π ℓ m : 𝒞) : Prop :=
  ∃ u v, F.HazNoSec P π ℓ u ∧ F.HazNoSec P π ℓ v ∧ ¬ u ≅ₜ m ∧ ¬ v ≅ₜ m ∧
    ∀ x, F.HazSec P π ℓ x → Sp u v m x

/-- `m` es **borde** del conjunto de no secantes: es no secante y no es interior. -/
def BordeNS (Sp : 𝒞 → 𝒞 → 𝒞 → 𝒞 → Prop) (F : Fondo 𝒞) (P π ℓ m : 𝒞) : Prop :=
  F.HazNoSec P π ℓ m ∧ ¬ F.InteriorNS Sp P π ℓ m

end Fondo

end EstructuraConglomerado

namespace Sato

open Finsupp Module Orden

/-! ## La separación de `Lin ℚ` en los objetos de Klein -/

/-- Un objeto de Klein, visto en `Lin ℚ`. -/
def toLin (X : Klein) : Lin ℚ := ⟨X.1, X.2.1⟩

/-- La separación de `Lin ℚ` (signo de la razón doble) en los objetos de Klein. -/
def kSep (A B C D : Klein) : Prop := linSep (toLin A) (toLin B) (toLin C) (toLin D)

/-! ## Vectores del plano de direcciones `⟨e₁, e₂⟩` -/

/-- `V x y = x e₁ + y e₂`. -/
noncomputable abbrev V (x y : ℚ) : ℤ →₀ ℚ := x • E 1 + y • E 2

@[simp] theorem V0 (x y : ℚ) : V x y 0 = 0 := by simp [V, E, Finsupp.single_apply]
@[simp] theorem V1 (x y : ℚ) : V x y 1 = x := by simp [V, E, Finsupp.single_apply]
@[simp] theorem V2 (x y : ℚ) : V x y 2 = y := by simp [V, E, Finsupp.single_apply]
@[simp] theorem E00 : E 0 0 = 1 := by simp [E]
@[simp] theorem E01 : E 0 1 = 0 := by simp [E, Finsupp.single_apply]
@[simp] theorem E02 : E 0 2 = 0 := by simp [E, Finsupp.single_apply]

theorem V_Wd (x y : ℚ) : V x y ∈ Wd ℚ 0 3 :=
  add_mem (Submodule.smul_mem _ _ (E_Wd' 1 (by norm_num) (by norm_num)))
    (Submodule.smul_mem _ _ (E_Wd' 2 (by norm_num) (by norm_num)))

/-- Coordenadas `0, 1, 2` de un vector de `S a + ⟨v⟩ + ⟨w⟩`. -/
theorem coord_sup2 {a : ℤ} (ha : a ≤ 0) {g v w : ℤ →₀ ℚ} (hg : g ∈ S ℚ a ⊔ ℚ ∙ v ⊔ ℚ ∙ w) :
    ∃ c d : ℚ, ∀ i : ℤ, 0 ≤ i → g i = c * v i + d * w i := by
  obtain ⟨s', hs', w', hw', rfl⟩ := Submodule.mem_sup.1 hg
  obtain ⟨s, hs, v', hv', rfl⟩ := Submodule.mem_sup.1 hs'
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hv'
  obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.1 hw'
  refine ⟨c, d, fun i hi => ?_⟩
  simp [apply_eq_zero_of_mem_S hs (show a ≤ i by omega)]

/-- Un vector de `S a + ⟨e₀⟩` tiene coordenadas `1` y `2` nulas. -/
theorem coordP {a : ℤ} (ha : a ≤ 0) {g : ℤ →₀ ℚ} (hg : g ∈ S ℚ a ⊔ ℚ ∙ E 0) :
    g 1 = 0 ∧ g 2 = 0 := by
  obtain ⟨μ, -, h1, h2⟩ := coord_sup ha hg
  exact ⟨by rw [h1]; simp, by rw [h2]; simp⟩

theorem V_notin {a : ℤ} (ha : a ≤ 0) {x y : ℚ} (h : x ≠ 0 ∨ y ≠ 0) :
    V x y ∉ S ℚ a ⊔ ℚ ∙ E 0 := fun hm => by
  obtain ⟨h1, h2⟩ := coordP ha hm
  simp at h1 h2
  rcases h with h | h <;> contradiction

/-- `PV r = S a + ⟨e₀⟩ + ⟨V r₁ r₂⟩`: la recta por el centro `P` con dirección `(r₁, r₂)`. -/
theorem vPV {a : ℤ} (ha : a ≤ 0) {x y : ℚ} (h : x ≠ 0 ∨ y ≠ 0) :
    Ventana (S ℚ a ⊔ ℚ ∙ E 0 ⊔ ℚ ∙ V x y) a 3 ∧ dimRel (S ℚ a ⊔ ℚ ∙ E 0 ⊔ ℚ ∙ V x y) = a + 2 := by
  obtain ⟨hv1, hd1⟩ := vP ha
  obtain ⟨hv2, hd2⟩ := paso hv1 (Wd_mono_a ha (V_Wd x y)) (V_notin ha h)
  exact ⟨hv2, by rw [hd2, hd1]; ring⟩

theorem e0_PV {a : ℤ} {v : ℤ →₀ ℚ} : E 0 ∈ S ℚ a ⊔ ℚ ∙ E 0 ⊔ ℚ ∙ v :=
  Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))

theorem v_PV {a : ℤ} {v : ℤ →₀ ℚ} : v ∈ S ℚ a ⊔ ℚ ∙ E 0 ⊔ ℚ ∙ v :=
  Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)

theorem P_le_PV {a : ℤ} {v : ℤ →₀ ℚ} : S ℚ a ⊔ ℚ ∙ E 0 ≤ S ℚ a ⊔ ℚ ∙ E 0 ⊔ ℚ ∙ v := le_sup_left

/-- La recta por `P` con dirección `(x, y)` es un objeto de Klein. -/
theorem recta_P {a : ℤ} (ha : a ≤ 0) {x y : ℚ} (h : x ≠ 0 ∨ y ≠ 0) :
    ∃ X : Klein, X.1 = S ℚ a ⊔ ℚ ∙ E 0 ⊔ ℚ ∙ V x y :=
  ⟨⟨_, ⟨a, 3, (vPV ha h).1⟩, _, e0_PV, E0_omega⟩, rfl⟩

/-- Toda recta por `P` contenida en el plano tiene una dirección. -/
theorem dir_de {a : ℤ} (ha : a ≤ 0) {X : Klein} (hPX : S ℚ a ⊔ ℚ ∙ E 0 ≤ X.1)
    (hX : X.1 ≤ S ℚ a ⊔ Wd ℚ 0 3) (dX : dimRel X.1 = a + 2) :
    ∃ x y : ℚ, (x ≠ 0 ∨ y ≠ 0) ∧ X.1 = S ℚ a ⊔ ℚ ∙ E 0 ⊔ ℚ ∙ V x y := by
  obtain ⟨vP', dP⟩ := vP ha
  have hlt : S ℚ a ⊔ ℚ ∙ E 0 < X.1 := lt_of_le_of_ne hPX fun h => by
    rw [← h, dP] at dX; omega
  obtain ⟨g, hgX, hgP⟩ := SetLike.exists_of_lt hlt
  obtain ⟨s, hs, w, hw, rfl, -, -, -⟩ := parte_ventana ha (hX hgX)
  have hSX : S ℚ a ≤ X.1 := le_sup_left.trans hPX
  have hE0 : E 0 ∈ X.1 := hPX (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
  have hwX : w ∈ X.1 := by simpa using sub_mem hgX (hSX hs)
  have hweq := Wd03_eq hw
  have hV : V (w 1) (w 2) = w - w 0 • E 0 := by rw [hweq]; simp [V, E, Finsupp.single_apply]; abel
  have hVX : V (w 1) (w 2) ∈ X.1 := by rw [hV]; exact sub_mem hwX (Submodule.smul_mem _ _ hE0)
  have hnz : w 1 ≠ 0 ∨ w 2 ≠ 0 := by
    by_contra hc
    push_neg at hc
    apply hgP
    have : s + w = s + w 0 • E 0 := by rw [hweq]; simp [hc.1, hc.2]
    rw [this]
    exact add_mem (Submodule.mem_sup_left hs)
      (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))
  refine ⟨w 1, w 2, hnz, ?_⟩
  obtain ⟨hv, hd⟩ := vPV ha hnz
  have hle : S ℚ a ⊔ ℚ ∙ E 0 ⊔ ℚ ∙ V (w 1) (w 2) ≤ X.1 :=
    sup_le hPX ((Submodule.span_singleton_le_iff_mem _ _).2 hVX)
  obtain ⟨a', b, -, h1, h2⟩ := ventana2 (⟨a, 3, hv⟩ : Conm _) X.2.1
  exact (eq_of_le_dimRel h1 h2 hle (by rw [hd, dX])).symm

/-- Si `V r'` es múltiplo de `V r`, las dos rectas por `P` son la misma. -/
theorem eq_of_det {a : ℤ} (ha : a ≤ 0) {X Y : Klein} {x y x' y' : ℚ} (h : x ≠ 0 ∨ y ≠ 0)
    (hX : X.1 = S ℚ a ⊔ ℚ ∙ E 0 ⊔ ℚ ∙ V x y) (hY : Y.1 = S ℚ a ⊔ ℚ ∙ E 0 ⊔ ℚ ∙ V x' y')
    (h' : x' ≠ 0 ∨ y' ≠ 0) (hd : x * y' - y * x' = 0) : X = Y := by
  have hm : V x' y' ∈ X.1 := by
    rw [hX]
    rcases h with hx | hy
    · have e1 : x' / x * x = x' := div_mul_cancel₀ x' hx
      have e2 : x' / x * y = y' := by
        rw [div_mul_eq_mul_div, div_eq_iff hx]; linear_combination (-1 : ℚ) * hd
      have : V x' y' = (x' / x) • V x y := by
        rw [show V x' y' = V (x' / x * x) (x' / x * y) by rw [e1, e2]]
        simp only [V, smul_add, smul_smul]
      rw [this]; exact Submodule.smul_mem _ _ v_PV
    · have e1 : y' / y * x = x' := by
        rw [div_mul_eq_mul_div, div_eq_iff hy]; linear_combination hd
      have e2 : y' / y * y = y' := div_mul_cancel₀ y' hy
      have : V x' y' = (y' / y) • V x y := by
        rw [show V x' y' = V (y' / y * x) (y' / y * y) by rw [e1, e2]]
        simp only [V, smul_add, smul_smul]
      rw [this]; exact Submodule.smul_mem _ _ v_PV
  have hle : Y.1 ≤ X.1 := by
    rw [hY]; exact sup_le (by rw [hX]; exact P_le_PV) ((Submodule.span_singleton_le_iff_mem _ _).2 hm)
  obtain ⟨a', b, -, h1, h2⟩ := ventana2 Y.2.1 X.2.1
  have e := eq_of_le_dimRel h1 h2 hle (by rw [hY, hX, (vPV ha h).2, (vPV ha h').2])
  exact (Subtype.ext e).symm

/-- Dos rectas por `P` con direcciones independientes se cortan solo en `P`. -/
theorem inter_P {a : ℤ} (ha : a ≤ 0) {X Y : Klein} {x y x' y' : ℚ} (h : x ≠ 0 ∨ y ≠ 0)
    (hX : X.1 = S ℚ a ⊔ ℚ ∙ E 0 ⊔ ℚ ∙ V x y) (hY : Y.1 = S ℚ a ⊔ ℚ ∙ E 0 ⊔ ℚ ∙ V x' y')
    (hd : x * y' - y * x' ≠ 0) : X.1 ⊓ Y.1 ≤ S ℚ a ⊔ ℚ ∙ E 0 := by
  obtain ⟨vP', dP⟩ := vP ha
  refine inter_eq ⟨a, 3, vP'⟩ dP (by rw [hX, (vPV ha h).2])
    (le_inf (by rw [hX]; exact P_le_PV) (by rw [hY]; exact P_le_PV))
    (show V x y ∈ X.1 by rw [hX]; exact v_PV) fun hm => hd ?_
  rw [hY] at hm
  obtain ⟨c, d, hc⟩ := coord_sup2 ha hm
  have h1 := hc 1 (by norm_num)
  have h2 := hc 2 (by norm_num)
  simp at h1 h2
  rw [h1, h2]; ring

/-- Independencia módulo `P`. -/
theorem indep_V {a : ℤ} (ha : a ≤ 0) {a1 a2 b1 b2 : ℚ} (hd : a1 * b2 - a2 * b1 ≠ 0)
    {o : Submodule ℚ (ℤ →₀ ℚ)} (ho : o ≤ S ℚ a ⊔ ℚ ∙ E 0) : Orden.Indep o (V a1 a2) (V b1 b2) := by
  intro α β hm
  obtain ⟨h1, h2⟩ := coordP ha (ho hm)
  simp at h1 h2
  have hα : α * (a1 * b2 - a2 * b1) = 0 := by linear_combination b2 * h1 - b1 * h2
  have hβ : β * (a1 * b2 - a2 * b1) = 0 := by linear_combination a1 * h2 - a2 * h1
  exact ⟨(mul_eq_zero.1 hα).resolve_right hd, (mul_eq_zero.1 hβ).resolve_right hd⟩

/-- Coordenadas exactas. -/
theorem coord_V {o : Submodule ℚ (ℤ →₀ ℚ)} {a1 a2 b1 b2 c1 c2 α β : ℚ}
    (h1 : c1 = α * a1 + β * b1) (h2 : c2 = α * a2 + β * b2) :
    Orden.Coord o (V a1 a2) (V b1 b2) (V c1 c2) α β := by
  unfold Orden.Coord
  have : V c1 c2 - (α • V a1 a2 + β • V b1 b2) = 0 := by
    simp only [V]; rw [h1, h2]; module
  rw [this]; exact o.zero_mem

/-- Cambiar la dirección por un múltiplo no nulo no cambia la recta. -/
theorem PV_smul {a : ℤ} {x y c : ℚ} (hc : c ≠ 0) :
    S ℚ a ⊔ ℚ ∙ E 0 ⊔ ℚ ∙ V x y = S ℚ a ⊔ ℚ ∙ E 0 ⊔ ℚ ∙ V (c * x) (c * y) := by
  have e : V (c * x) (c * y) = c • V x y := by simp only [V, smul_add, smul_smul]
  rw [e, Submodule.span_singleton_smul_eq (IsUnit.mk0 c hc)]

/-- **Criterio de separación en el haz de `P`.** -/
theorem kSep_de {a : ℤ} (ha : a ≤ 0) {A B C D : Klein} {a1 a2 b1 b2 c1 c2 d1 d2 α β γ δ : ℚ}
    (hA : A.1 = S ℚ a ⊔ ℚ ∙ E 0 ⊔ ℚ ∙ V a1 a2) (hB : B.1 = S ℚ a ⊔ ℚ ∙ E 0 ⊔ ℚ ∙ V b1 b2)
    (hC : C.1 = S ℚ a ⊔ ℚ ∙ E 0 ⊔ ℚ ∙ V c1 c2) (hD : D.1 = S ℚ a ⊔ ℚ ∙ E 0 ⊔ ℚ ∙ V d1 d2)
    (hna : a1 ≠ 0 ∨ a2 ≠ 0) (hdet : a1 * b2 - a2 * b1 ≠ 0)
    (hc1 : c1 = α * a1 + β * b1) (hc2 : c2 = α * a2 + β * b2)
    (hd1 : d1 = γ * a1 + δ * b1) (hd2 : d2 = γ * a2 + δ * b2) (hs : α * β * (γ * δ) < 0) :
    kSep A B C D := by
  have ho : (toLin A ⊓ toLin B).1 ≤ S ℚ a ⊔ ℚ ∙ E 0 := inter_P ha hna hA hB hdet
  refine ⟨V a1 a2, V b1 b2, V c1 c2, V d1 d2, α, β, γ, δ, ?_, ?_, ?_, ?_,
    indep_V ha hdet ho, coord_V hc1 hc2, coord_V hd1 hd2, hs⟩
  · show _ ∈ A.1; rw [hA]; exact v_PV
  · show _ ∈ B.1; rw [hB]; exact v_PV
  · show _ ∈ C.1; rw [hC]; exact v_PV
  · show _ ∈ D.1; rw [hD]; exact v_PV

/-- Dos rectas por `P` con direcciones independientes son distintas. -/
theorem ne_of_det {a : ℤ} (ha : a ≤ 0) {X Y : Klein} {x y x' y' : ℚ}
    (hX : X.1 = S ℚ a ⊔ ℚ ∙ E 0 ⊔ ℚ ∙ V x y) (hY : Y.1 = S ℚ a ⊔ ℚ ∙ E 0 ⊔ ℚ ∙ V x' y')
    (hd : x * y' - y * x' ≠ 0) : X ≠ Y := by
  intro h
  have hm : V x' y' ∈ X.1 := by rw [h, hY]; exact v_PV
  rw [hX] at hm
  obtain ⟨c, d, hc⟩ := coord_sup2 ha hm
  have h1 := hc 1 (by norm_num)
  have h2 := hc 2 (by norm_num)
  simp at h1 h2
  exact hd (by rw [h1, h2]; ring)

/-- **Una secante tiene pendiente menor que `4/3`.** Si la recta por `P` con dirección `(x, y)`
corta a `ℓ` (contenida en `3x₀ = 5x₁`) sobre `F_a`, entonces `9y² < 16x²`. -/
theorem secante_dir {a : ℤ} (ha : a ≤ 0) {X ℓ : Klein} {x y : ℚ}
    (hX : X.1 = S ℚ a ⊔ ℚ ∙ E 0 ⊔ ℚ ∙ V x y) (hℓ : ℓ.1 ≤ Pl 3 (-5) 0)
    (hc : (fondoKlein ha).Corta X ℓ) : 9 * y ^ 2 < 16 * x ^ 2 := by
  obtain ⟨p, -, hpX, hpℓ⟩ := hc
  obtain ⟨g, hg, hgΩ⟩ := p.2.2
  have hgX := LinOmega.le_def.1 (RedGraduada.u_iff.1 hpX) hg
  have hgℓ := mem_Pl.1 (hℓ (LinOmega.le_def.1 (RedGraduada.u_iff.1 hpℓ) hg))
  rw [hX] at hgX
  obtain ⟨c, d, hcd⟩ := coord_sup2 ha hgX
  have h0 := hcd 0 le_rfl
  have h1 := hcd 1 (by norm_num)
  have h2 := hcd 2 (by norm_num)
  simp at h0 h1 h2
  have hq : qL g < 0 := hgΩ
  have h3 := qL_ge3 g
  rw [h0, h1, h2] at h3 hgℓ
  have hc5 : c = 5 * (d * x) / 3 := by linarith
  rw [hc5] at h3
  by_contra hne
  push_neg at hne
  nlinarith [mul_nonneg (sq_nonneg d) (sub_nonneg.2 hne)]

section Haz

variable {a : ℤ} (ha : a ≤ 0) {P Pn ℓ : Klein}
  (hP : P.1 = S ℚ a ⊔ ℚ ∙ E 0) (hPn : Pn.1 = S ℚ a ⊔ Wd ℚ 0 3)
  (hℓ : ℓ.1 = S ℚ a ⊔ ℚ ∙ u ⊔ ℚ ∙ E 2)
include ha hP hPn hℓ

theorem ℓ_Pl : ℓ.1 ≤ Pl 3 (-5) 0 := by rw [hℓ]; exact (vℓ ha).2.2

/-- Una recta por `P` con dirección `(x, y)` está en el haz de `P` en `Pn`. -/
theorem haz_de {X : Klein} {x y : ℚ} (hn : x ≠ 0 ∨ y ≠ 0)
    (hX : X.1 = S ℚ a ⊔ ℚ ∙ E 0 ⊔ ℚ ∙ V x y) :
    (fondoKlein ha).Recta X ∧ P ≤ᵤ X ∧ X ≤ᵤ Pn := by
  refine ⟨⟨(mem_fondoKlein ha).2 (by rw [hX]; exact le_sup_left.trans le_sup_left),
    by show dimRel X.1 = a + 2; rw [hX, (vPV ha hn).2]⟩,
    RedGraduada.u_iff.2 (LinOmega.le_def.2 (by rw [hP, hX]; exact P_le_PV)),
    RedGraduada.u_iff.2 (LinOmega.le_def.2 ?_)⟩
  rw [hX, hPn]
  exact sup_le (sup_le le_sup_left (le_Pi (E_Wd' 0 le_rfl (by norm_num)))) (le_Pi (V_Wd x y))

/-- Toda recta del haz tiene una dirección. -/
theorem dir_haz {X : Klein} (hX : (fondoKlein ha).Recta X) (hPX : P ≤ᵤ X) (hXP : X ≤ᵤ Pn) :
    ∃ x y : ℚ, (x ≠ 0 ∨ y ≠ 0) ∧ X.1 = S ℚ a ⊔ ℚ ∙ E 0 ⊔ ℚ ∙ V x y :=
  dir_de ha (by rw [← hP]; exact LinOmega.le_def.1 (RedGraduada.u_iff.1 hPX))
    (by rw [← hPn]; exact LinOmega.le_def.1 (RedGraduada.u_iff.1 hXP)) hX.2

/-- **Secantes tan cerca como se quiera de la asintótica**: para `t > 0`, la recta por `P` con
dirección `(3 + t, 4)` corta a `ℓ`. -/
theorem secante_t {t : ℚ} (ht : 0 < t) :
    ∃ X : Klein, X.1 = S ℚ a ⊔ ℚ ∙ E 0 ⊔ ℚ ∙ V (3 + t) 4 ∧ (fondoKlein ha).HazSec P Pn ℓ X := by
  have hn : (3 + t : ℚ) ≠ 0 ∨ (4 : ℚ) ≠ 0 := Or.inr (by norm_num)
  obtain ⟨X, hX⟩ := recta_P ha hn
  obtain ⟨hr, hPX, hXP⟩ := haz_de ha hP hPn hℓ hn hX
  refine ⟨X, hX, hr, hPX, hXP, ?_⟩
  set g : ℤ →₀ ℚ := (5 * (3 + t) / 3) • E 0 + V (3 + t) 4 with hg
  have hgX : g ∈ X.1 := by rw [hX]; exact add_mem (Submodule.smul_mem _ _ e0_PV) v_PV
  have hgℓ : g ∈ ℓ.1 := by
    have e : g = ((3 + t) / 3) • u + (4 : ℚ) • E 2 := by simp only [hg, u, V]; module
    rw [hℓ, e]
    exact add_mem (Submodule.smul_mem _ _ (Submodule.mem_sup_left (Submodule.mem_sup_right
      (Submodule.mem_span_singleton_self _))))
      (Submodule.smul_mem _ _ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)))
  have hgW : g ∈ Wd ℚ 0 3 := add_mem (Submodule.smul_mem _ _ (E_Wd' 0 le_rfl (by norm_num)))
    (V_Wd _ _)
  have hgΩ : g ∈ OmegaH := by
    show qL g < 0
    rw [qL_Wd hgW]
    simp [hg]
    nlinarith
  have hSX : S ℚ a ≤ X.1 := by rw [hX]; exact le_sup_left.trans le_sup_left
  obtain ⟨p, hp, hd⟩ := punto_de ha ⟨E 0, by rw [hX]; exact e0_PV, E0_omega⟩ hSX hgX hgΩ
  have hSℓ : S ℚ a ≤ ℓ.1 := by rw [hℓ]; exact le_sup_left.trans le_sup_left
  refine ⟨p, ⟨(mem_fondoKlein ha).2 (by rw [hp]; exact le_sup_left), hd⟩,
    RedGraduada.u_iff.2 (LinOmega.le_def.2 ?_), RedGraduada.u_iff.2 (LinOmega.le_def.2 ?_)⟩
  · rw [hp]; exact sup_le hSX ((Submodule.span_singleton_le_iff_mem _ _).2 hgX)
  · rw [hp]; exact sup_le hSℓ ((Submodule.span_singleton_le_iff_mem _ _).2 hgℓ)

/-- El haz de `P` en `Pn` es una recta sobre el fondo real `P` en `Lin ℚ`. -/
theorem rec_haz : Rec (toLin P) (toLin Pn) := by
  refine ⟨show P.1 ≤ Pn.1 by rw [hP, hPn]; exact sup_le le_sup_left (le_Pi (E_Wd' 0 le_rfl (by norm_num))), ?_⟩
  show dimRel Pn.1 = dimRel P.1 + 2
  rw [hP, hPn, (vP ha).2, (vPi ha).2]; ring

theorem mem_haz {X : Klein} (hr : (fondoKlein ha).Recta X) (hPX : P ≤ᵤ X) (hXP : X ≤ᵤ Pn) :
    toLin X ∈ Ptos (toLin P) (toLin Pn) := by
  refine ⟨⟨LinOmega.le_def.1 (RedGraduada.u_iff.1 hPX), ?_⟩,
    LinOmega.le_def.1 (RedGraduada.u_iff.1 hXP)⟩
  show dimRel X.1 = dimRel P.1 + 1
  rw [show dimRel X.1 = a + 2 from hr.2, hP, (vP ha).2]; ring

/-- **La asintótica es borde.** Ningún par de no secantes distintas de `ℓ₂` la separa de todas
las secantes: hay secantes tan cerca de `ℓ₂` como se quiera. -/
theorem asintotica_borde {ℓ₂ : Klein} (hℓ₂ : ℓ₂.1 = S ℚ a ⊔ ℚ ∙ E 0 ⊔ ℚ ∙ V 3 4) :
    (fondoKlein ha).BordeNS kSep P Pn ℓ ℓ₂ := by
  have h34 : (3 : ℚ) ≠ 0 ∨ (4 : ℚ) ≠ 0 := Or.inl (by norm_num)
  obtain ⟨r2, hP2, h2P⟩ := haz_de ha hP hPn hℓ h34 hℓ₂
  refine ⟨⟨r2, hP2, h2P, fun hc => by
    have := secante_dir ha hℓ₂ (ℓ_Pl ha hP hPn hℓ) hc; norm_num at this⟩, ?_⟩
  rintro ⟨u', v', ⟨ru, hPu, huP, -⟩, ⟨rv, hPv, hvP, -⟩, hu2, hv2, hall⟩
  have hS := lin_AxO1 (toLin P) (toLin Pn) (rec_haz ha hP hPn hℓ)
  have mem := fun {X : Klein} (hr : (fondoKlein ha).Recta X) (h1 : P ≤ᵤ X) (h2 : X ≤ᵤ Pn) =>
    mem_haz ha hP hPn hℓ hr h1 h2
  obtain ⟨p1, p2, hpn, hu⟩ := dir_haz ha hP hPn hℓ ru hPu huP
  obtain ⟨q1, q2, hqn, hv⟩ := dir_haz ha hP hPn hℓ rv hPv hvP
  have hD : 3 * p2 - 4 * p1 ≠ 0 := fun h =>
    hu2 (RedGraduada.cong_iff.2 (eq_of_det ha h34 hℓ₂ hu hpn h).symm)
  have hE : 3 * q2 - 4 * q1 ≠ 0 := fun h =>
    hv2 (RedGraduada.cong_iff.2 (eq_of_det ha h34 hℓ₂ hv hqn h).symm)
  by_cases huv : u' = v'
  · obtain ⟨x, -, hx⟩ := secante_t ha hP hPn hℓ (t := 1) (by norm_num)
    have h := hall x hx
    rw [huv] at h
    exact (hS.dist ⟨h, mem rv hPv hvP, mem rv hPv hvP, mem r2 hP2 h2P,
      mem hx.1 hx.2.1 hx.2.2.1⟩).1 rfl
  have hΔ : q1 * p2 - q2 * p1 ≠ 0 := fun h =>
    huv (eq_of_det ha hpn hu hv hqn (by linear_combination -h))
  -- elección de `t`
  set m : ℚ := min |3 * p2 - 4 * p1| |3 * q2 - 4 * q1| with hm
  have hm0 : 0 < m := lt_min (abs_pos.2 hD) (abs_pos.2 hE)
  set K : ℚ := |p2| + |q2| + 1 with hK
  have hK0 : 0 < K := by positivity
  set t : ℚ := m / (2 * K) with ht
  have ht0 : 0 < t := by positivity
  have htK : t * K = m / 2 := by rw [ht]; field_simp
  have hp2 : |t * p2| ≤ |3 * p2 - 4 * p1| / 2 := by
    rw [abs_mul, abs_of_pos ht0]
    have : t * |p2| ≤ t * K := mul_le_mul_of_nonneg_left (by rw [hK]; linarith [abs_nonneg q2]) ht0.le
    have : m ≤ |3 * p2 - 4 * p1| := min_le_left _ _
    linarith
  have hq2 : |t * q2| ≤ |3 * q2 - 4 * q1| / 2 := by
    rw [abs_mul, abs_of_pos ht0]
    have : t * |q2| ≤ t * K := mul_le_mul_of_nonneg_left (by rw [hK]; linarith [abs_nonneg p2]) ht0.le
    have : m ≤ |3 * q2 - 4 * q1| := min_le_right _ _
    linarith
  have sgn : ∀ {D s : ℚ}, D ≠ 0 → |s| ≤ |D| / 2 → 0 < (D + s) * D := by
    intro D s hD hs
    have h1 : 0 < D ^ 2 := by positivity
    have h2 : |s * D| ≤ D ^ 2 / 2 := by
      rw [abs_mul]
      calc |s| * |D| ≤ |D| / 2 * |D| := mul_le_mul_of_nonneg_right hs (abs_nonneg D)
        _ = D ^ 2 / 2 := by rw [div_mul_eq_mul_div, ← sq, sq_abs]
    have h3 := neg_abs_le (s * D)
    nlinarith
  have sP := sgn hD hp2
  have sQ := sgn hE hq2
  obtain ⟨x, hx, hxs⟩ := secante_t ha hP hPn hℓ ht0
  have hyp := hall x hxs
  have m2 := mem r2 hP2 h2P
  have mu' := mem ru hPu huP
  have mv' := mem rv hPv hvP
  have mx := mem hxs.1 hxs.2.1 hxs.2.2.1
  have H : SepEn linSep (toLin P) (toLin Pn) (toLin ℓ₂) (toLin x) (toLin u') (toLin v') :=
    hS.simC ⟨hyp, mu', mv', m2, mx⟩
  rcases lt_or_gt_of_ne (mul_ne_zero (mul_ne_zero hΔ hE) hD) with hneg | hpos
  · -- caso 2: `ℓ₂, v'` separan a `u'` y `x`
    have hu' : u'.1 = S ℚ a ⊔ ℚ ∙ E 0 ⊔ ℚ ∙ V ((3 * q2 - 4 * q1) * p1) ((3 * q2 - 4 * q1) * p2) := by
      rw [hu]; exact PV_smul hE
    have hx' : x.1 = S ℚ a ⊔ ℚ ∙ E 0 ⊔ ℚ ∙ V ((3 * q2 - 4 * q1) * (3 + t)) ((3 * q2 - 4 * q1) * 4) := by
      rw [hx]; exact PV_smul hE
    have k : kSep ℓ₂ v' u' x := by
      refine kSep_de ha hℓ₂ hv hu' hx' h34 hE
        (α := -(q1 * p2 - q2 * p1)) (β := 3 * p2 - 4 * p1)
        (γ := (3 * q2 - 4 * q1) + t * q2) (δ := -4 * t)
        (by ring) (by ring) (by ring) (by ring) ?_
      have h4 : 0 < 4 * t := by positivity
      have key : ((q1 * p2 - q2 * p1) * (3 * p2 - 4 * p1) * ((3 * q2 - 4 * q1) + t * q2)) *
          (3 * q2 - 4 * q1) ^ 2 =
          ((q1 * p2 - q2 * p1) * (3 * q2 - 4 * q1) * (3 * p2 - 4 * p1)) *
            (((3 * q2 - 4 * q1) + t * q2) * (3 * q2 - 4 * q1)) := by ring
      have hlt : (q1 * p2 - q2 * p1) * (3 * p2 - 4 * p1) * ((3 * q2 - 4 * q1) + t * q2) < 0 := by
        by_contra hc
        push_neg at hc
        have := mul_nonneg hc (sq_nonneg (3 * q2 - 4 * q1))
        have := mul_neg_of_neg_of_pos hneg sQ
        linarith
      nlinarith [mul_neg_of_neg_of_pos hlt h4]
    have h1 := hS.simD ⟨k, m2, mv', mu', mx⟩
    exact hS.excl h1 (hS.simD H)
  · -- caso 1: `ℓ₂, u'` separan a `v'` y `x`
    have hv' : v'.1 = S ℚ a ⊔ ℚ ∙ E 0 ⊔ ℚ ∙ V ((3 * p2 - 4 * p1) * q1) ((3 * p2 - 4 * p1) * q2) := by
      rw [hv]; exact PV_smul hD
    have hx' : x.1 = S ℚ a ⊔ ℚ ∙ E 0 ⊔ ℚ ∙ V ((3 * p2 - 4 * p1) * (3 + t)) ((3 * p2 - 4 * p1) * 4) := by
      rw [hx]; exact PV_smul hD
    have k : kSep ℓ₂ u' v' x := by
      refine kSep_de ha hℓ₂ hu hv' hx' h34 hD
        (α := q1 * p2 - q2 * p1) (β := 3 * q2 - 4 * q1)
        (γ := (3 * p2 - 4 * p1) + t * p2) (δ := -4 * t)
        (by ring) (by ring) (by ring) (by ring) ?_
      have h4 : 0 < 4 * t := by positivity
      have hgt : 0 < (q1 * p2 - q2 * p1) * (3 * q2 - 4 * q1) * ((3 * p2 - 4 * p1) + t * p2) := by
        by_contra hc
        push_neg at hc
        have := mul_nonpos_of_nonpos_of_nonneg hc (sq_nonneg (3 * p2 - 4 * p1))
        have := mul_pos hpos sP
        nlinarith
      nlinarith [mul_pos hgt h4]
    have h1 := hS.simD ⟨k, m2, mu', mv', mx⟩
    exact hS.excl h1 H

/-- **La ultraparalela es interior.** `u = ⟨e₀, e₁+2e₂⟩` y `v = ⟨e₀, e₁−2e₂⟩` son no secantes
y separan a `ℓ₁` de toda secante. -/
theorem ultraparalela_interior {ℓ₁ : Klein} (hℓ₁ : ℓ₁.1 = S ℚ a ⊔ ℚ ∙ E 0 ⊔ ℚ ∙ V 0 1) :
    (fondoKlein ha).HazNoSec P Pn ℓ ℓ₁ ∧ (fondoKlein ha).InteriorNS kSep P Pn ℓ ℓ₁ := by
  have n1 : (0 : ℚ) ≠ 0 ∨ (1 : ℚ) ≠ 0 := Or.inr one_ne_zero
  have nu : (1 : ℚ) ≠ 0 ∨ (2 : ℚ) ≠ 0 := Or.inl one_ne_zero
  have nv : (1 : ℚ) ≠ 0 ∨ (-2 : ℚ) ≠ 0 := Or.inl one_ne_zero
  have pl := ℓ_Pl ha hP hPn hℓ
  obtain ⟨u', hu⟩ := recta_P ha nu
  obtain ⟨v', hv⟩ := recta_P ha nv
  obtain ⟨r1, a1, b1⟩ := haz_de ha hP hPn hℓ n1 hℓ₁
  obtain ⟨ru, au, bu⟩ := haz_de ha hP hPn hℓ nu hu
  obtain ⟨rv, av, bv⟩ := haz_de ha hP hPn hℓ nv hv
  refine ⟨⟨r1, a1, b1, fun hc => by have := secante_dir ha hℓ₁ pl hc; norm_num at this⟩,
    u', v', ⟨ru, au, bu, fun hc => by have := secante_dir ha hu pl hc; norm_num at this⟩,
    ⟨rv, av, bv, fun hc => by have := secante_dir ha hv pl hc; norm_num at this⟩,
    fun h => ne_of_det ha hu hℓ₁ (by norm_num) (RedGraduada.cong_iff.1 h),
    fun h => ne_of_det ha hv hℓ₁ (by norm_num) (RedGraduada.cong_iff.1 h), ?_⟩
  rintro x ⟨rx, hPx, hxP, hcx⟩
  obtain ⟨x1, x2, hxn, hx⟩ := dir_haz ha hP hPn hℓ rx hPx hxP
  have hs := secante_dir ha hx pl hcx
  have hx1 : x1 ≠ 0 := by rintro rfl; nlinarith [sq_nonneg x2]
  refine kSep_de ha hu hv hℓ₁ hx nu (by norm_num) (α := 1 / 4) (β := -1 / 4)
    (γ := (2 * x1 + x2) / 4) (δ := (2 * x1 - x2) / 4) (by norm_num) (by norm_num) (by ring)
    (by ring) ?_
  have : 0 < 4 * x1 ^ 2 - x2 ^ 2 := by nlinarith [sq_pos_of_ne_zero hx1]
  nlinarith

end Haz

/-! ## El teorema: asintótica = borde, ultraparalela = interior -/

/-- **Asintóticas, ultraparalelas y orden en Klein (todo `a ≤ 0`).** Con `P` el centro del disco
sobre el fondo ideal `S a`, la recta `ℓ`, la ultraparalela `ℓ₁` y la asintótica `ℓ₂` del Ejemplo:
`ℓ₂` es asintótica (incidencia) y es borde de las no secantes por `P` (orden); `ℓ₁` es
ultraparalela (incidencia) e interior a las no secantes por `P` (orden). -/
theorem klein_asintoticas_orden {a : ℤ} (ha : a ≤ 0) :
    ∃ P ℓ ℓ₁ ℓ₂ Pn : Klein, (fondoKlein ha).Punto P ∧ (fondoKlein ha).Plano Pn ∧
      P ≤ᵤ ℓ₁ ∧ P ≤ᵤ ℓ₂ ∧ ¬ P ≤ᵤ ℓ ∧
      (fondoKlein ha).Asintoticas Pn ℓ ℓ₂ ∧ (fondoKlein ha).BordeNS kSep P Pn ℓ ℓ₂ ∧
      (fondoKlein ha).Ultraparalelas Pn ℓ ℓ₁ ∧ (fondoKlein ha).InteriorNS kSep P Pn ℓ ℓ₁ := by
  obtain ⟨vL, -, pL⟩ := vℓ ha
  obtain ⟨vPi', -⟩ := vPi ha
  obtain ⟨vP', dP⟩ := vP ha
  have mu : u ∈ S ℚ a ⊔ ℚ ∙ u ⊔ ℚ ∙ E 2 :=
    Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : Klein, ℓ.1 = S ℚ a ⊔ ℚ ∙ u ⊔ ℚ ∙ E 2 :=
    ⟨⟨_, ⟨a, 3, vL⟩, _, mu, u_omega⟩, rfl⟩
  obtain ⟨Pn, hPn⟩ : ∃ Pn : Klein, Pn.1 = S ℚ a ⊔ Wd ℚ 0 3 :=
    ⟨⟨_, ⟨a, 3, vPi'⟩, _, Submodule.mem_sup_right (E_Wd' 0 le_rfl (by norm_num)), E0_omega⟩, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : Klein, P.1 = S ℚ a ⊔ ℚ ∙ E 0 :=
    ⟨⟨_, ⟨a, 3, vP'⟩, _, Submodule.mem_sup_right (Submodule.mem_span_singleton_self _),
      E0_omega⟩, rfl⟩
  have n1 : (0 : ℚ) ≠ 0 ∨ (1 : ℚ) ≠ 0 := Or.inr one_ne_zero
  have n34 : (3 : ℚ) ≠ 0 ∨ (4 : ℚ) ≠ 0 := Or.inl (by norm_num)
  obtain ⟨ℓ₁, hℓ₁⟩ := recta_P ha n1
  obtain ⟨ℓ₂, hℓ₂⟩ := recta_P ha n34
  have e1 : V 0 1 = E 2 := by simp [V]
  have hℓ₁' : ℓ₁.1 = S ℚ a ⊔ ℚ ∙ E 0 ⊔ ℚ ∙ E 2 := by rw [hℓ₁, e1]
  have hℓ₂' : ℓ₂.1 = S ℚ a ⊔ ℚ ∙ E 0 ⊔ ℚ ∙ y := hℓ₂
  obtain ⟨-, hU, hA⟩ := klein_asint_ultra_de ha hℓ hℓ₁' hℓ₂' hPn
  obtain ⟨-, hP1, -⟩ := haz_de ha hP hPn hℓ n1 hℓ₁
  obtain ⟨-, hP2, -⟩ := haz_de ha hP hPn hℓ n34 hℓ₂
  obtain ⟨-, hI⟩ := ultraparalela_interior ha hP hPn hℓ hℓ₁
  refine ⟨P, ℓ, ℓ₁, ℓ₂, Pn,
    ⟨(mem_fondoKlein ha).2 (by rw [hP]; exact le_sup_left), by show dimRel P.1 = a + 1; rw [hP, dP]⟩,
    ⟨(mem_fondoKlein ha).2 (by rw [hPn]; exact le_sup_left),
      by show dimRel Pn.1 = a + 3; rw [hPn, (vPi ha).2]⟩,
    hP1, hP2, fun h => ?_, hA, asintotica_borde ha hP hPn hℓ hℓ₂, hU, hI⟩
  have := LinOmega.le_def.1 (RedGraduada.u_iff.1 h)
    (show E 0 ∈ P.1 by rw [hP]; exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
  rw [hℓ] at this
  have := mem_Pl.1 (pL this)
  simp at this

/-- Con `a = −4`: el punto `P` en el nivel `−3`, las rectas en `−2` y el plano en `−1`. -/
theorem klein_asintoticas_orden_negativo :
    ∃ P ℓ ℓ₁ ℓ₂ Pn : Klein, δ P = -3 ∧ δ ℓ₂ = -2 ∧ δ Pn = -1 ∧
      (fondoKlein (show (-4 : ℤ) ≤ 0 by norm_num)).Asintoticas Pn ℓ ℓ₂ ∧
      (fondoKlein (show (-4 : ℤ) ≤ 0 by norm_num)).BordeNS kSep P Pn ℓ ℓ₂ ∧
      (fondoKlein (show (-4 : ℤ) ≤ 0 by norm_num)).Ultraparalelas Pn ℓ ℓ₁ ∧
      (fondoKlein (show (-4 : ℤ) ≤ 0 by norm_num)).InteriorNS kSep P Pn ℓ ℓ₁ := by
  obtain ⟨P, ℓ, ℓ₁, ℓ₂, Pn, hP, hPn, -, -, -, hA, hB, hU, hI⟩ :=
    klein_asintoticas_orden (show (-4 : ℤ) ≤ 0 by norm_num)
  exact ⟨P, ℓ, ℓ₁, ℓ₂, Pn, by rw [hP.2]; rfl, by rw [hA.1.2.1.2]; rfl, by rw [hPn.2]; rfl,
    hA, hB, hU, hI⟩

end Sato

end Dimz
