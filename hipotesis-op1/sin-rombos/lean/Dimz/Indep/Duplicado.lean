import Dimz.Indep.Transferencia
import Dimz.Indep.SepProducto

/-!
# Modelo que falla solo Ax1: duplicar un elemento

Dado un modelo `𝒟` donde `≅` es la igualdad, un elemento `a₀` y un `b₀` con `a₀ t b₀`, se agrega
una copia `none` de `a₀` con los mismos elementos debajo, pero que solo está totalmente en `b₀`.
Entonces `none ≅ a₀` (por tanto `none ≺ a₀`), y si `a₀` está totalmente en otro `c ≠ b₀`, Ax1 falla.

La proyección `π` (que manda `none` a `a₀`) conserva `δ` y `≤ᵤ`, así que Ax2, Ax3, Ax4 y Ax5 pasan
de `𝒟` al duplicado (`Transferencia`). Con `𝒟 = Punto × ℤ^(ℕ)` se obtiene el separador de Ax1.
-/

set_option linter.style.show false
set_option linter.style.numericProjections false

namespace Dimz

open Conglomerado EstructuraConglomerado

/-- El duplicado: `some x` son los elementos de `𝒟` y `none` es la copia de `a₀`. -/
def Dup (𝒟 : Type*) (_a0 _b0 : 𝒟) : Type _ := Option 𝒟

namespace Dup

variable {𝒟 : Type*} [EstructuraConglomerado 𝒟] {a0 b0 : 𝒟}

/-- La relación `t` del duplicado. -/
def tD (a0 b0 : 𝒟) : Option 𝒟 → Option 𝒟 → Prop
  | some x, some y => t x y
  | some x, none => t x a0
  | none, some y => y = b0
  | none, none => False

/-- La clasificación del duplicado. -/
def dD (a0 : 𝒟) : Option 𝒟 → ℤ
  | some x => δ x
  | none => δ a0

instance [Fact (t a0 b0)] : EstructuraConglomerado (Dup 𝒟 a0 b0) where
  δ := dD a0
  no_vacio := ⟨(none : Option 𝒟)⟩
  t := tD a0 b0
  D0 := by
    rintro (_ | x) (_ | y) h
    · exact h.elim
    · show δ y = δ a0 + 1
      rw [show y = b0 from h]; exact D0 _ _ Fact.out
    · exact D0 x a0 h
    · exact D0 x y h
  D1 := by
    rintro (_ | x)
    · obtain ⟨-, C, hC, hCt⟩ := D1 a0
      exact ⟨⟨(some b0 : Option 𝒟), D0 _ _ Fact.out, rfl⟩, (some C : Option 𝒟), hC, hCt⟩
    · obtain ⟨⟨B, hB, hBt⟩, C, hC, hCt⟩ := D1 x
      exact ⟨⟨(some B : Option 𝒟), hB, hBt⟩, (some C : Option 𝒟), hC, hCt⟩
  D2 := by
    rintro (_ | x)
    · obtain ⟨⟨B', hB', hBt⟩, C', hC', hCt⟩ := D2 a0
      refine ⟨⟨(some B' : Option 𝒟), hB', fun h => hBt ?_⟩, (some C' : Option 𝒟), hC', hCt⟩
      have h' : B' = b0 := h
      rw [h']; exact Fact.out
    · obtain ⟨⟨B', hB', hBt⟩, C', hC', hCt⟩ := D2 x
      exact ⟨⟨(some B' : Option 𝒟), hB', hBt⟩, (some C' : Option 𝒟), hC', hCt⟩

variable [Fact (t a0 b0)]

/-- Un elemento de `𝒟` visto en el duplicado. -/
def sm (x : 𝒟) : Dup 𝒟 a0 b0 := (some x : Option 𝒟)

/-- La copia. -/
def nn : Dup 𝒟 a0 b0 := (none : Option 𝒟)

/-- La proyección que identifica la copia con `a₀`. -/
def π : Dup 𝒟 a0 b0 → 𝒟 := fun x => Option.getD x a0

theorem hδ (x : Dup 𝒟 a0 b0) : δ (π x) = δ x := by
  rcases (x : Option 𝒟) with _ | x <;> rfl

theorem t_sm_iff (c : 𝒟) (x : Dup 𝒟 a0 b0) : t (sm c : Dup 𝒟 a0 b0) x ↔ t c (π x) := by
  rcases (x : Option 𝒟) with _ | x <;> exact Iff.rfl

theorem piT {x y : Dup 𝒟 a0 b0} (h : t x y) : t (π x) (π y) := by
  revert h
  rcases (x : Option 𝒟) with _ | x <;> rcases (y : Option 𝒟) with _ | y
  · exact False.elim
  · intro h
    have h' : y = b0 := h
    rw [h']; exact (Fact.out : t a0 b0)
  · exact id
  · exact id

theorem a0_ne_b0 : a0 ≠ b0 := by
  intro h
  have := D0 a0 b0 Fact.out
  rw [h] at this; omega

theorem cong_nn : (nn : Dup 𝒟 a0 b0) ≅ₜ sm a0 := by
  rw [cong_iff_sin_nivel]
  refine ⟨rfl, ?_⟩
  rintro (_ | c)
  · exact ⟨False.elim, fun h => a0_ne_b0 h⟩
  · exact Iff.rfl

variable (hcong : ∀ x y : 𝒟, x ≅ₜ y ↔ x = y)
include hcong

theorem cong_iff (x y : Dup 𝒟 a0 b0) : x ≅ₜ y ↔ π x = π y := by
  constructor
  · intro h
    rw [← hcong]
    rw [cong_iff_sin_nivel] at h ⊢
    refine ⟨by rw [hδ, hδ]; exact h.1, fun c => ?_⟩
    rw [← t_sm_iff, ← t_sm_iff]
    exact h.2 (sm c)
  · revert x y
    rintro (_ | x) (_ | y) h
    · exact cong_refl _
    · have h' : a0 = y := h
      subst h'; exact cong_nn
    · have h' : x = a0 := h
      subst h'; exact cong_nn.symm
    · have h' : x = y := h
      subst h'; exact cong_refl _

theorem u_iff (x y : Dup 𝒟 a0 b0) : x ≤ᵤ y ↔ π x ≤ᵤ π y := by
  constructor
  · rintro ⟨hle, D, hlev, hx, hy, hch⟩
    refine ⟨by rwa [hδ, hδ], fun i => π (D i), ?_, ?_, ?_, ?_⟩
    · intro i h1 h2
      rw [hδ] at h1 h2 ⊢
      exact hlev i h1 h2
    · rw [hδ, hcong]; exact (cong_iff hcong _ _).1 hx
    · rw [hδ, hcong]; exact (cong_iff hcong _ _).1 hy
    · intro i h1 h2
      rw [hδ] at h1 h2
      exact piT (hch i h1 h2)
  · rintro ⟨hle, D, hlev, hx, hy, hch⟩
    rw [hδ, hδ] at hle
    rw [hδ] at hx hy
    refine ⟨hle, fun i => sm (D i), ?_, ?_, ?_, ?_⟩
    · intro i h1 h2
      exact hlev i (by rwa [hδ]) (by rwa [hδ])
    · exact (cong_iff hcong _ _).2 ((hcong _ _).1 hx)
    · exact (cong_iff hcong _ _).2 ((hcong _ _).1 hy)
    · intro i h1 h2
      exact hch i (by rwa [hδ]) (by rwa [hδ])

omit [EstructuraConglomerado 𝒟] [Fact (t a0 b0)] hcong in
theorem sobre : Function.Surjective (π : Dup 𝒟 a0 b0 → 𝒟) := fun y => ⟨sm y, rfl⟩

omit hcong in
/-- Ax1 falla si `a₀` está totalmente en algún `c ≠ b₀`. -/
theorem no_ax1 (c : 𝒟) (hc : t a0 c) (hne : c ≠ b0) : ¬ Ax1 (Dup 𝒟 a0 b0) := by
  intro h
  exact hne (h.ax1 nn (sm a0) (sm c) rfl (D0 a0 c hc) hc ((obs2_1 _ _).1 cong_nn).1)

/-- Todo lo demás pasa de `𝒟` al duplicado. -/
theorem resto [Ax2O 𝒟] [Ax3Orden 𝒟] [ModularO 𝒟] [AxDireccion 𝒟] :
    Ax2O (Dup 𝒟 a0 b0) ∧ Ax3Orden (Dup 𝒟 a0 b0) ∧ ModularO (Dup 𝒟 a0 b0) ∧
      AxDireccion (Dup 𝒟 a0 b0) :=
  ⟨Transferencia.ax2O π (u_iff hcong) sobre,
    Transferencia.ax3Orden π hδ (u_iff hcong) sobre,
    Transferencia.modularO π hδ (u_iff hcong) sobre,
    Transferencia.axDireccion π hδ (u_iff hcong) sobre⟩

end Dup

/-! ## El separador concreto: `Punto × ℤ^(ℕ)` con `(p, 0)` duplicado -/

namespace Separador1

open OrdenGrad Producto LibreN

/-- El único punto de `Punto`. -/
def p0 : Punto := (0 : Fin 1)

/-- `a₀ = (p, 0)`. -/
def a0 : MPunto := (p0, 0)
/-- `b₀ = (p, e₀)`. -/
noncomputable def b0 : MPunto := (p0, Finsupp.single 0 1)
/-- `c = (p, e₁)`. -/
noncomputable def c0 : MPunto := (p0, Finsupp.single 1 1)

theorem t_a0 (i : ℕ) : t a0 ((p0, Finsupp.single i 1) : MPunto) := by
  rw [OrdenGrad.t_iff]
  refine ⟨Prod.mk_le_mk.2 ⟨le_rfl, Finsupp.single_nonneg.2 zero_le_one⟩, ?_⟩
  rw [r_eq, r_eq]
  simp [a0, deg_single]

instance : Fact (t a0 b0) := ⟨t_a0 0⟩

/-- El duplicado de `(p, 0)` dentro de `Punto × ℤ^(ℕ)`. -/
abbrev MDup := Dup MPunto a0 b0

theorem c0_ne_b0 : c0 ≠ b0 := by
  intro h
  have := congrArg (fun x : MPunto => x.2 0) h
  simp [c0, b0] at this

theorem dup_falla_ax1 : ¬ Ax1 MDup := Dup.no_ax1 c0 (t_a0 1) c0_ne_b0

instance : AxDireccion MPunto := punto_completo.2.2.2.2

instance : Ax2O MDup := (Dup.resto (a0 := a0) (b0 := b0) OrdenGrad.cong_iff).1

theorem dup_resto : Ax2O MDup ∧ Ax3O MDup ∧ ModularO MDup ∧ AxDireccion MDup := by
  obtain ⟨h2, h3, h4, h5⟩ := Dup.resto (a0 := a0) (b0 := b0) OrdenGrad.cong_iff
  exact ⟨h2, ax3O_iff_ax3Orden.2 h3, h4, h5⟩

end Separador1

end Dimz
