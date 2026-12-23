import Dimz.Opcion1

/-!
# «Dirección común» y una fórmula unificada de dimensiones (opción 1)

Pregunta: ¿hay un patrón en los ejemplos?, ¿se puede
proponer una fórmula sencilla de dimensiones?, ¿cómo definimos «dirección común»?

Definición candidata, solo con `u`, `δ`, `m`, `M` y `≅` (con `M` por el orden):
* `C ∥ D` (`ParaleloO`): mismo nivel y, o bien `C ≅ D`, o bien no hay `m(C,D)` y
  `M(C,D) = δC + 1` (son disjuntos y su unión sube un solo nivel).
* `d(A,B)` (`dComun`): el mayor nivel de un par `C ∥ D` con `C u A` y `D u B`.

En el espacio afín, `d(A,B)` es la dimensión de la dirección común (prueba de álgebra lineal en
notas/17). La fórmula unificada es

  `δ(A ↑ B) = δA + δB − d(A,B) + ε(A,B)`, con `ε = 0` si existe `m(A,B)` y `ε = 1` si no.

* `formula_unificada`: es un teorema a partir del axioma modular y de un **axioma de dirección**
  (`AxDireccion`).
* `Bloques.no_axDireccion`: el modelo `Bloques` cumple Ax1, Ax2O, Ax3O y el axioma modular pero no
  `AxDireccion`; así que el axioma de dirección es independiente: hay que agregarlo.
* `Bloques.formula_Q`: aun así, en la pareja `Q` (sin `m`) la fórmula vale con `d = −1`.
-/

set_option linter.style.show false
set_option linter.deprecated false

namespace Dimz

namespace EstructuraConglomerado

open Conglomerado

open scoped Classical

variable {𝒞 : Type*} [EstructuraConglomerado 𝒞]

/-- `C ∥ D`: mismo nivel, y congruentes o bien disjuntos (sin `m`) con unión un nivel arriba. -/
def ParaleloO (C D : 𝒞) : Prop :=
  δ C = δ D ∧ (C ≅ₜ D ∨ (¬ mExiste C D ∧ MValO C D = δ C + 1))

theorem paraleloO_refl (C : 𝒞) : ParaleloO C C := ⟨rfl, Or.inl (cong_refl C)⟩

theorem paraleloO_symm {C D : 𝒞} (h : ParaleloO C D) : ParaleloO D C := by
  obtain ⟨hδ, h | ⟨hm, hM⟩⟩ := h
  · exact ⟨hδ.symm, Or.inl h.symm⟩
  · refine ⟨hδ.symm, Or.inr ⟨fun h' => hm ((obs4_10O D C).1.1 h'), ?_⟩⟩
    rw [(obs4_10O D C).2.2, hM, hδ]

/-- Niveles de las «direcciones comunes»: niveles de pares paralelos `C u A`, `D u B`. -/
def dirSet (A B : 𝒞) : Set ℤ :=
  {z | ∃ C D : 𝒞, C ≤ᵤ A ∧ D ≤ᵤ B ∧ ParaleloO C D ∧ δ C = z}

/-- **Nivel de la dirección común** `d(A,B)`. -/
noncomputable def dComun (A B : 𝒞) : ℤ := sSup (dirSet A B)

theorem dirSet_le (A B : 𝒞) {z : ℤ} (hz : z ∈ dirSet A B) : z ≤ min (δ A) (δ B) := by
  obtain ⟨C, D, hCA, hDB, hP, rfl⟩ := hz
  refine le_min hCA.1 ?_
  rw [hP.1]; exact hDB.1

theorem bddAbove_dirSet (A B : 𝒞) : BddAbove (dirSet A B) :=
  ⟨_, fun _ hz => dirSet_le A B hz⟩

theorem dComun_mem {A B : 𝒞} (hne : (dirSet A B).Nonempty) : dComun A B ∈ dirSet A B :=
  Int.csSup_mem hne (bddAbove_dirSet A B)

theorem dComun_le {A B : 𝒞} (hne : (dirSet A B).Nonempty) :
    dComun A B ≤ min (δ A) (δ B) :=
  dirSet_le A B (dComun_mem hne)

/-- Si existe `m(A,B)`, el nivel de `A ↓ B` es nivel de dirección común: `m ≤ d`. -/
theorem mVal_mem_dirSet {A B : 𝒞} (h : mExiste A B) : mVal A B ∈ dirSet A B := by
  obtain ⟨D, hD, hDA, hDB⟩ := prop22a h
  exact ⟨D, D, hDA, hDB, paraleloO_refl D, hD⟩

theorem mVal_le_dComun {A B : 𝒞} (h : mExiste A B) : mVal A B ≤ dComun A B :=
  le_csSup (bddAbove_dirSet A B) (mVal_mem_dirSet h)

/-- **Axioma de dirección** (candidato): toda pareja tiene dirección común; con `m`, la
dirección común está en el nivel de `m`; sin `m`, `M = δA + δB − d + 1`. -/
class AxDireccion (𝒞 : Type*) [EstructuraConglomerado 𝒞] : Prop where
  existe : ∀ A B : 𝒞, (dirSet A B).Nonempty
  con_m : ∀ A B : 𝒞, mExiste A B → dComun A B = mVal A B
  sin_m : ∀ A B : 𝒞, ¬ mExiste A B → MValO A B = δ A + δ B - dComun A B + 1

/-- **Fórmula unificada de dimensiones**: `δ(A ↑ B) = δA + δB − d(A,B) + ε`, con `ε = 0` si
existe `m(A,B)` y `ε = 1` si no. -/
theorem formula_unificada [Ax2O 𝒞] [ModularO 𝒞] [AxDireccion 𝒞] (A B : 𝒞) :
    δ (A ⇧ B) = δ A + δ B - dComun A B + (if mExiste A B then 0 else 1) := by
  rw [(arriba_specO A B).1]
  by_cases h : mExiste A B
  · rw [if_pos h, ModularO.modular A B h, AxDireccion.con_m A B h]; ring
  · rw [if_neg h, AxDireccion.sin_m A B h]

/-- Con el axioma de dirección, la Obs 8.7 vale para las **paralelas fuertes** (dirección común
de nivel `min`): `δ(A ↑ B) = max + 1`. -/
theorem obs8_7_paralelas_fuertes [Ax2O 𝒞] [AxDireccion 𝒞] {A B : 𝒞} (h : ¬ mExiste A B)
    (hd : dComun A B = min (δ A) (δ B)) : δ (A ⇧ B) = max (δ A) (δ B) + 1 := by
  rw [(arriba_specO A B).1, AxDireccion.sin_m A B h, hd]
  omega

/-- El valor de `m` que la Def. 14 necesitaría en cada caso: el **ínfimo ideal**
`μ = d − ε` (en ℝⁿ, la dimensión del corte proyectivo). Con él, la fórmula de la Def. 14 a)
vale para toda pareja. -/
theorem formula_infimo_ideal [Ax2O 𝒞] [ModularO 𝒞] [AxDireccion 𝒞] (A B : 𝒞) :
    δ (A ⇧ B) = δ A + δ B - (dComun A B - if mExiste A B then 0 else 1) := by
  rw [formula_unificada]; ring

end EstructuraConglomerado

open Conglomerado EstructuraConglomerado
open scoped Classical

namespace Bloques

open Libre

/-- `−2·e₍b,0₎`, de nivel `−2`. -/
noncomputable def R (b : Bool) : Bloques :=
  ⟨-Finsupp.single (b, 0) 2, b, fun k hk => by
    by_contra hne
    have : ((b, 0) : Coord) ≠ k := fun h => hne (by rw [← h])
    simp [this] at hk⟩

/-- Un objeto con un negativo en el bloque `true` no tiene negativos en el bloque `false`. -/
theorem no_neg_false {D : Bloques} (h : D.v (true, 0) < 0) : 0 ≤ D.v (false, 0) := by
  by_contra hlt
  push Not at hlt
  obtain ⟨b, hb⟩ := D.ok
  have e0 := hb (false, 0) hlt
  have e1 := hb (true, 0) h
  simp at e0 e1
  exact Bool.false_ne_true (e0.symm.trans e1)

/-- Si `C(false,0) ≤ −2 + 0` y `D(false,0) ≥ 0`, la unión sube al menos dos niveles sobre `C`. -/
theorem deg_sup_ge {C D : Bloques} {c : ℤ} (hC : C.v (false, 0) + c ≤ 0) (hD : 0 ≤ D.v (false, 0)) :
    deg C.v + c ≤ deg (C.v ⊔ D.v) := by
  have hle : C.v + Finsupp.single (false, 0) c ≤ C.v ⊔ D.v := by
    rw [Finsupp.le_def]; intro i
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, Finsupp.sup_apply]
    split_ifs with h
    · subst h; exact le_sup_of_le_right (by omega)
    · rw [add_zero]; exact le_sup_left
  have := deg_mono hle
  rwa [map_add, deg_single] at this

/-- **En `Bloques`, `R false` y `R true` no tienen ninguna dirección común.** -/
theorem dirSet_R : dirSet (R false) (R true) = ∅ := by
  ext z
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨C, D, hCA, hDB, ⟨hδ, hP⟩, -⟩
  rw [u_iff] at hCA hDB
  have hC0 : C.v (false, 0) ≤ -2 := by
    have := Finsupp.le_def.1 hCA (false, 0); simpa [R] using this
  have hD0 : D.v (true, 0) ≤ -2 := by
    have := Finsupp.le_def.1 hDB (true, 0); simpa [R] using this
  have hDf := no_neg_false (D := D) (by omega)
  rcases hP with hc | ⟨-, hM⟩
  · rw [cong_iff] at hc; rw [hc] at hC0; omega
  · rw [MValO_eq_MSup', MSup_eq, delta_eq] at hM
    have := deg_sup_ge (C := C) (D := D) (c := 2) (by omega) hDf
    omega

/-- **El axioma de dirección es independiente** de Ax1, Ax2O, Ax3O y el axioma modular. -/
theorem no_axDireccion : ¬ AxDireccion Bloques := fun h => by
  have := h.existe (R false) (R true)
  rw [dirSet_R] at this
  exact Set.not_nonempty_empty this

theorem delta_P₀ : δ P₀ = -1 := by simp [P₀, delta_eq]
theorem delta_P₁ : δ P₁ = -1 := by simp [P₁, delta_eq]

theorem sup_Q : (Q false).v ⊔ (Q true).v =
    Finsupp.single (false, 1) 1 + Finsupp.single (true, 1) 1 := by
  ext ⟨c, n⟩
  cases c <;> rcases n with _ | _ | n <;> simp [Q, Finsupp.single_apply, Finsupp.sup_apply]

/-- En la pareja `Q` (sin `m`, niveles `0` y `0`, unión de nivel `2`) la dirección común es de
nivel `−1`. -/
theorem dComun_Q : dComun (Q false) (Q true) = -1 := by
  have hmem : (-1 : ℤ) ∈ dirSet (Q false) (Q true) := by
    refine ⟨P₀, P₁, ?_, ?_, ⟨by rw [delta_P₀, delta_P₁], Or.inr ⟨paralelas, ?_⟩⟩, delta_P₀⟩
    · rw [u_iff, Finsupp.le_def]; intro i
      simp only [P₀, Q, Finsupp.coe_neg, Finsupp.coe_sub, Pi.neg_apply, Pi.sub_apply,
        Finsupp.single_apply]
      split_ifs <;> omega
    · rw [u_iff, Finsupp.le_def]; intro i
      simp only [P₁, Q, Finsupp.coe_neg, Finsupp.coe_sub, Pi.neg_apply, Pi.sub_apply,
        Finsupp.single_apply]
      split_ifs <;> omega
    · rw [MValO_paralelas, delta_P₀]; norm_num
  refine le_antisymm (csSup_le ⟨_, hmem⟩ fun z hz => ?_) (le_csSup (bddAbove_dirSet _ _) hmem)
  obtain ⟨C, D, hCA, hDB, ⟨hδ, hP⟩, rfl⟩ := hz
  by_contra hlt
  push Not at hlt
  have hCQ := hCA; have hDQ := hDB
  rw [u_iff] at hCQ hDQ
  have hC0 : δ C = 0 := le_antisymm (by have := hCA.1; rwa [delta_Q] at this) (by omega)
  have hD0 : δ D = 0 := hδ ▸ hC0
  have eC : C.v = (Q false).v :=
    eq_of_le_of_deg hCQ (by rw [← delta_eq, ← delta_eq, hC0, delta_Q])
  have eD : D.v = (Q true).v :=
    eq_of_le_of_deg hDQ (by rw [← delta_eq, ← delta_eq, hD0, delta_Q])
  rcases hP with hc | ⟨-, hM⟩
  · rw [cong_iff, eC, eD] at hc
    have := congrArg (fun v => v (false, 1)) hc
    simp [Q, Finsupp.single_apply] at this
  · rw [MValO_eq_MSup', MSup_eq, eC, eD, sup_Q, map_add, deg_single, deg_single, hC0] at hM
    norm_num at hM

/-- En la pareja `Q` la fórmula unificada vale: `2 = 0 + 0 − (−1) + 1`. -/
theorem formula_Q :
    δ (Q false ⇧ Q true) = δ (Q false) + δ (Q true) - dComun (Q false) (Q true) + 1 := by
  rw [(obs8_7_falla).2.2.2, delta_Q, delta_Q, dComun_Q]; norm_num

end Bloques

end Dimz
