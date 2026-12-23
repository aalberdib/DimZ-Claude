import Resto.Valuacion
import Hilbert.Puente

/-!
# Absorción de las condiciones de distributividad (Def. 47) en la opción 1

En el cociente de la opción 1 (`EstructuraO` + `ModularO`, que todo sistema de la opción 1
cumple por `Hilbert.Puente`), los objetos que están por encima de una cota `L` forman un
**retículo con valuación** (`Arriba L`): el supremo es `⊔` y el ínfimo es el `m` (GLB) que
Ax2/`inf_ex` garantiza porque `L` es cota común. Por eso:

* toda la teoría de `Resto/Valuacion.lean` (Prop. 99, defecto `D`, Props. 100–104, cadena,
  inclusión-exclusión) vale para **cualquier familia con cota inferior común**;
* los ínfimos que se calculan en `Arriba L` son los `m` del cociente (`isGLB_inf`);
* la **Def. 47** (condición de distributividad general) se cumple sola en cuanto la familia
  tiene cota inferior común (`def47_de_cota`). Sin paralelas toda familia la tiene.
-/

set_option linter.unusedSectionVars false

namespace Resto

open Hilbert Hilbert.EstructuraO

variable {P : Type*} [EstructuraO P]

/-- Los objetos por encima de `L`. -/
def Arriba (L : P) : Type _ := {x : P // L ≤ x}

namespace Arriba

variable {L : P}

/-- El `m` de dos objetos sobre `L` (existe por `inf_ex`). -/
noncomputable def glb (x y : Arriba L) : P := Classical.choose (inf_ex x.1 y.1 L x.2 y.2)

theorem glb_spec (x y : Arriba L) : IsGLB {x.1, y.1} (glb x y) :=
  Classical.choose_spec (inf_ex x.1 y.1 L x.2 y.2)

noncomputable instance : Lattice (Arriba L) :=
  { (Subtype.semilatticeSup (P := fun x : P => L ≤ x) fun _ _ hx _ => hx.trans le_sup_left) with
    inf := fun x y => ⟨glb x y, le_glb (glb_spec x y) x.2 y.2⟩
    inf_le_left := fun x y => glb_le_left (glb_spec x y)
    inf_le_right := fun x y => glb_le_right (glb_spec x y)
    le_inf := fun _ x y hx hy => le_glb (glb_spec x y) hx hy }

theorem le_iff {x y : Arriba L} : x ≤ y ↔ x.1 ≤ y.1 := Iff.rfl

theorem coe_sup (x y : Arriba L) : (x ⊔ y).1 = x.1 ⊔ y.1 := rfl

/-- Los ínfimos de `Arriba L` son los `m` del cociente. -/
theorem isGLB_inf (x y : Arriba L) : IsGLB {x.1, y.1} (x ⊓ y).1 := glb_spec x y

theorem coe_inf_eq {x y : Arriba L} {d : P} (hd : IsGLB {x.1, y.1} d) : (x ⊓ y).1 = d :=
  (isGLB_inf x y).unique hd

/-- **Absorción**: con Ax4 (`ModularO`), `Arriba L` es un retículo con valuación `δ`. -/
noncomputable instance valuado [ModularO P] : Valuado (Arriba L) where
  v x := δ x.1
  v_lt h := δ_lt (lt_of_le_of_ne h.le fun e => h.ne (Subtype.ext e))
  v_mod x y := ModularO.modular x.1 y.1 _ (glb_spec x y)

end Arriba

/-- **Def. 47 se absorbe.** Si la familia `f` tiene una cota inferior común `L`, para cada
pivote `k` y cada subfamilia no vacía `s` de los demás: (a) los `f k ⊔ f i` tienen cota común
(`L`), y (b) existe `m(f k, ⋁_{i ∈ s} f i)`. -/
theorem def47_de_cota {ι : Type*} (f : ι → P) {L : P} (hL : ∀ i, L ≤ f i) (k : ι)
    (s : Finset ι) (hs : s.Nonempty) :
    (∀ i, L ≤ f k ⊔ f i) ∧ ∃ d, IsGLB {f k, s.sup' hs f} d := by
  refine ⟨fun i => (hL k).trans le_sup_left, ?_⟩
  obtain ⟨i, hi⟩ := hs
  exact inf_ex _ _ L (hL k) ((hL i).trans (Finset.le_sup' f hi))

/-- Sin cota inferior común no hay `m` posible: la condición «cota común» es exactamente lo
que pide la existencia de los `m` de la familia. -/
theorem cota_de_glb {a b d : P} (h : IsGLB {a, b} d) : d ≤ a ∧ d ≤ b :=
  ⟨glb_le_left h, glb_le_right h⟩

/-- Toda familia con cota común `L` se lee dentro del retículo con valuación `Arriba L`. -/
def enArriba {ι : Type*} (f : ι → P) {L : P} (hL : ∀ i, L ≤ f i) : ι → Arriba L :=
  fun i => ⟨f i, hL i⟩

/-! ## En todo sistema de la opción 1 -/

section Sistema

open Dimz Dimz.Conglomerado Dimz.EstructuraConglomerado Hilbert.Puente

variable {𝒞 : Type*} [EstructuraConglomerado 𝒞] [Ax2O 𝒞] [Ax3O 𝒞]
  [EstructuraConglomerado.ModularO 𝒞]

/-- **Todo sistema de la opción 1** (con o sin paralelas): sobre cualquier cota `L` del
cociente hay un retículo con valuación, así que el defecto `D`, las Props. 99–104, la fórmula
de cadena y la inclusión-exclusión valen para toda familia con cota común. -/
noncomputable example (L : ClaseO 𝒞) : Valuado (Arriba L) := inferInstance

theorem D_nonneg_opcion1 (L : ClaseO 𝒞) (a b c : Arriba L) : 0 ≤ Valuado.D a b c :=
  Valuado.D_nonneg a b c

end Sistema

end Resto
