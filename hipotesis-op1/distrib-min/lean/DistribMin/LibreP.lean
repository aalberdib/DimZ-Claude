import DistribMin.Dedekind
import Resto.Absorcion
import Dimz.ModeloLibreP

/-!
# Distributividad en `LibreP` (modelo con paralelas), en todo nivel

`LibreP`: objetos `v : ℕ →₀ ℤ` con las coordenadas `0, 1` en `{0, 1}` y no las dos nulas
(en `ℚ₊`: los `2s`, `3s`, `6s`), `δ = Σ v(i)`, orden coordenada a coordenada. Hay objetos de
todo nivel entero (`niveles`), negativos incluidos.

* La coordenada `coord : 𝒞/≅ → ℕ →₀ ℤ` es una inmersión de orden que respeta `⊔` y lleva todo
  `m` existente al mínimo coordenada a coordenada (`coord_glb`): un `m(a,b)` existe si y solo si
  `a, b` tienen cota inferior común, y entonces es el mínimo.
* **Sobre toda cota `L` (cualquier nivel)** el retículo `Arriba L` es distributivo:
  `D ≡ 0` (`D_libreP`), no hay rombos (`sin_rombo_libreP`) y valen el teorema dimensional
  `n`-ario y las Props. 107–108 para toda familia con cota inferior común
  (`ie_libreP`, `prop107_libreP`, `prop108_libreP`).
* **Fuera de las cotas comunes**: cada ley distributiva vale en cuanto existen los `m` que
  menciona (`dist_parcial_inf`, `dist_parcial_sup`), incluso para familias sin cota inferior
  común, donde `D` no está definido (ejemplo `6, 2, 3`: `ejemplo_623`).
-/

set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false

namespace Resto.LibrePDist

open Dimz Dimz.LibreP Dimz.Conglomerado Dimz.EstructuraConglomerado Hilbert Hilbert.Puente Valuado

attribute [local instance] EstructuraConglomerado.congSetoid

/-- Coordenadas de una clase. -/
noncomputable def coord : ClaseO LibreP → (ℕ →₀ ℤ) :=
  Quotient.lift (fun A : LibreP => A.v) (fun A B h => congrArg LibreP.v ((cong_iff A B).1 h))

@[simp] theorem coord_mk (A : LibreP) : coord ⟦A⟧ = A.v := rfl

theorem coord_ok (a : ClaseO LibreP) : okP (coord a) := by
  induction a using Quotient.inductionOn with
  | h A => exact A.ok

theorem coord_le {a b : ClaseO LibreP} : a ≤ b ↔ coord a ≤ coord b := by
  induction a using Quotient.inductionOn with
  | h A =>
    induction b using Quotient.inductionOn with
    | h B => exact u_iff A B

theorem coord_inj {a b : ClaseO LibreP} (h : coord a = coord b) : a = b :=
  le_antisymm (coord_le.2 h.le) (coord_le.2 h.ge)

theorem coord_sup (a b : ClaseO LibreP) : coord (a ⊔ b) = coord a ⊔ coord b := by
  induction a using Quotient.inductionOn with
  | h A =>
    induction b using Quotient.inductionOn with
    | h B => exact arriba_eq A B

/-- La clase de coordenadas `w`. -/
noncomputable def obj (w : ℕ →₀ ℤ) (h : okP w) : ClaseO LibreP := ⟦⟨w, h⟩⟧

@[simp] theorem coord_obj (w : ℕ →₀ ℤ) (h : okP w) : coord (obj w h) = w := rfl

/-- **Todo `m` existente es el mínimo coordenada a coordenada.** -/
theorem coord_glb {a b g : ClaseO LibreP} (h : IsGLB {a, b} g) :
    coord g = coord a ⊓ coord b := by
  have hga : g ≤ a := h.1 (Set.mem_insert _ _)
  have hgb : g ≤ b := h.1 (Set.mem_insert_of_mem _ rfl)
  have h1 : coord g ≤ coord a ⊓ coord b := le_inf (coord_le.1 hga) (coord_le.1 hgb)
  have hok : okP (coord a ⊓ coord b) := okP_between (coord_ok g) (coord_ok a) h1 inf_le_left
  have h2 : obj _ hok ≤ g := h.2 (by
    rintro x (rfl | rfl)
    · exact coord_le.2 inf_le_left
    · exact coord_le.2 inf_le_right)
  exact le_antisymm h1 (coord_le.1 h2)

/-- `m(a, b)` existe si y solo si hay cota inferior común; entonces es el mínimo. -/
theorem glb_iff_cota (a b : ClaseO LibreP) :
    (∃ g, IsGLB {a, b} g) ↔ ∃ l, l ≤ a ∧ l ≤ b := by
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨g, hg.1 (Set.mem_insert _ _), hg.1 (Set.mem_insert_of_mem _ rfl)⟩
  · rintro ⟨l, hla, hlb⟩
    have h1 : coord l ≤ coord a ⊓ coord b := le_inf (coord_le.1 hla) (coord_le.1 hlb)
    have hok : okP (coord a ⊓ coord b) := okP_between (coord_ok l) (coord_ok a) h1 inf_le_left
    refine ⟨obj _ hok, ?_, ?_⟩
    · rintro x (rfl | rfl)
      · exact coord_le.2 inf_le_left
      · exact coord_le.2 inf_le_right
    · intro c hc
      exact coord_le.2 (le_inf (coord_le.1 (hc (Set.mem_insert _ _)))
        (coord_le.1 (hc (Set.mem_insert_of_mem _ rfl))))

/-! ## Objetos de todo nivel -/

/-- **`LibreP` tiene objetos de todo nivel entero.** -/
theorem niveles (n : ℤ) : ∃ A : LibreP, δ A = n :=
  ⟨mov P2 2 le_rfl (n - 1), by
    rw [delta_eq, degP_mov]
    simp [P2, degP_single]⟩

/-! ## Sobre una cota común: distributividad total -/

section Arriba

variable {L : ClaseO LibreP}

theorem coord_inf_arriba (x y : Arriba L) : coord (x ⊓ y).val = coord x.val ⊓ coord y.val :=
  coord_glb (Arriba.isGLB_inf x y)

theorem coord_sup_arriba (x y : Arriba L) : coord (x ⊔ y).val = coord x.val ⊔ coord y.val := by
  rw [Arriba.coe_sup]; exact coord_sup _ _

theorem coord_inj_arriba {x y : Arriba L} (h : coord x.val = coord y.val) : x = y :=
  Subtype.ext (coord_inj h)

theorem dist_coord (u w z : ℕ →₀ ℤ) : u ⊓ (w ⊔ z) = u ⊓ w ⊔ u ⊓ z := by
  ext i
  simp only [infAp, supAp]
  exact min_max_distrib_left _ _ _

/-- **Ley distributiva sobre toda cota** (cualquier nivel de `L`). -/
theorem distrib_arriba (x y z : Arriba L) : x ⊓ (y ⊔ z) = x ⊓ y ⊔ x ⊓ z := by
  apply coord_inj_arriba
  simp only [coord_inf_arriba, coord_sup_arriba]
  exact dist_coord _ _ _

/-- **`D ≡ 0` en `LibreP`**, sobre toda cota `L` de cualquier nivel. -/
theorem D_libreP (a b c : Arriba L) : D a b c = 0 :=
  (dist_inf_iff a b c).1 (distrib_arriba a b c)

theorem distribEn_top : DistribEn (⊤ : Sublattice (Arriba L)) :=
  fun a _ b _ c _ => D_libreP a b c

/-- **No hay rombos en `LibreP`.** -/
theorem sin_rombo_libreP (d x y z e : Arriba L) : ¬ Diamante d x y z e := fun h => by
  have := h.D_pos
  rw [D_libreP] at this
  exact lt_irrefl _ this

/-- Teorema dimensional `n`-ario para toda familia finita con cota común. -/
theorem ie_libreP {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (f : ι → Arriba L) : v (s.sup' hs f) = IE f s := by
  classical
  exact ie_en distribEn_top s hs f (fun _ => Sublattice.mem_top _)

theorem prop107_libreP {ι : Type*} [DecidableEq ι] (f : ι → Arriba L) (p : ι) (s : Finset ι)
    (hs : s.Nonempty) :
    DistSup f p s hs ∧ IEVale f (insert p s) (Finset.insert_nonempty _ _) :=
  prop107_en distribEn_top f (fun _ => Sublattice.mem_top _) p s hs

theorem prop108_libreP {ι : Type*} (f : ι → Arriba L) (p : ι) (s : Finset ι)
    (hs : s.Nonempty) : DistInf f p s hs :=
  prop108_en distribEn_top f (fun _ => Sublattice.mem_top _) p s hs

end Arriba

/-! ## Sin cota común: las leyes valen donde existen los `m` -/

/-- **Primera ley, parcial**: si existen `m(a, b ⊔ c)`, `m(a, b)` y `m(a, c)`, entonces
`m(a, b ⊔ c) = m(a, b) ⊔ m(a, c)`. No hace falta cota común de `a, b, c`. -/
theorem dist_parcial_inf {a b c x y z : ClaseO LibreP} (hx : IsGLB {a, b ⊔ c} x)
    (hy : IsGLB {a, b} y) (hz : IsGLB {a, c} z) : x = y ⊔ z := by
  apply coord_inj
  rw [coord_glb hx, coord_sup, coord_sup, coord_glb hy, coord_glb hz]
  exact dist_coord _ _ _

/-- **Segunda ley, parcial**: si existen `m(b, c)` y `m(a ⊔ b, a ⊔ c)`, entonces
`a ⊔ m(b, c) = m(a ⊔ b, a ⊔ c)`. -/
theorem dist_parcial_sup {a b c x y : ClaseO LibreP} (hy : IsGLB {b, c} y)
    (hx : IsGLB {a ⊔ b, a ⊔ c} x) : a ⊔ y = x := by
  apply coord_inj
  rw [coord_glb hx, coord_sup, coord_glb hy, coord_sup, coord_sup]
  ext i
  simp only [infAp, supAp]
  exact max_min_distrib_left _ _ _

/-- `6` en `ℚ₊`. -/
theorem ok6 : okP (Finsupp.single 0 1 + Finsupp.single 1 1) := by
  unfold okP; simp

/-- **Ejemplo sin cota común**: `2` y `3` no tienen cota inferior común (así que `D(6,2,3)` no
está definido), pero la ley distributiva `m(6, 2 ⊔ 3) = m(6, 2) ⊔ m(6, 3)` vale. -/
theorem ejemplo_623 :
    (¬ ∃ l, l ≤ (⟦P2⟧ : ClaseO LibreP) ∧ l ≤ ⟦P3⟧) ∧
    ∃ x y z : ClaseO LibreP,
      IsGLB {obj _ ok6, ⟦P2⟧ ⊔ ⟦P3⟧} x ∧ IsGLB {obj _ ok6, ⟦P2⟧} y ∧
      IsGLB {obj _ ok6, ⟦P3⟧} z ∧ x = y ⊔ z := by
  have h6 : (⟦P2⟧ : ClaseO LibreP) ⊔ ⟦P3⟧ = obj _ ok6 := by
    apply coord_inj
    rw [coord_sup]
    ext i
    simp only [supAp, coord_mk, coord_obj, P2, P3, add_apply,
      Finsupp.single_apply]
    split_ifs <;> omega
  have h2 : (⟦P2⟧ : ClaseO LibreP) ≤ obj _ ok6 := h6 ▸ le_sup_left
  have h3 : (⟦P3⟧ : ClaseO LibreP) ≤ obj _ ok6 := h6 ▸ le_sup_right
  have glb_le : ∀ {p q : ClaseO LibreP}, q ≤ p → IsGLB {p, q} q := fun {p q} hqp =>
    ⟨by rintro x (rfl | rfl); exacts [hqp, le_rfl],
      fun c hc => hc (Set.mem_insert_of_mem _ rfl)⟩
  refine ⟨?_, obj _ ok6, _, _, ?_, glb_le h2, glb_le h3, ?_⟩
  · rintro ⟨l, h2', h3'⟩
    have a2 := Finsupp.le_def.1 (coord_le.1 h2') 1
    have a3 := Finsupp.le_def.1 (coord_le.1 h3') 0
    have ok := coord_ok l
    unfold okP at ok
    simp [P2, P3] at a2 a3
    omega
  · rw [h6]; exact glb_le le_rfl
  · exact h6.symm

end Resto.LibrePDist
