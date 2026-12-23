import Dimz.OrdenAlt
import Dimz.Paralelismo

/-!
# Opción 1: `M` por el orden — dualidad, fórmula de dimensiones y consistencia

Pregunta: si `M(A,B)` se define como el menor nivel de las
cotas superiores comunes (versión alternativa `OrdenAlt`), ¿quedan duales `m` y `M`? ¿Se puede
demostrar `δ(A ↑ B) = δA + δB − δ(A ↓ B)`?

Resultados:
* `ax2O_iff_sinFormula`: el Ax2 de la opción 1 (`Ax2O`) es exactamente `Ax2SinFormula`.
* `dualidad_mM`, `flechas_duales`: `m` es el máximo de los niveles de las cotas inferiores
  comunes y `M` el mínimo de los de las superiores; `↓` es la mayor cota inferior común y `↑` la
  menor cota superior común.
* `formula_modularO`, `modular_of_formula`: la fórmula de dimensiones, para parejas con `m`, es
  **equivalente** al axioma modular `ModularO`. Sin `m` la fórmula no tiene sentido.
* `consistencia_opcion1`: hay un modelo (`Bloques`) de Ax1, Ax2O, Ax3O y `ModularO` con una
  pareja sin `m`.
-/

set_option linter.style.show false
set_option linter.deprecated false

namespace Dimz

namespace EstructuraConglomerado

open Conglomerado

variable {𝒞 : Type*} [EstructuraConglomerado 𝒞]

/-! ## El Ax2 de la opción 1 es `Ax2SinFormula` -/

theorem MValO_eq_MSup' (A B : 𝒞) : MValO A B = MSup A B := rfl

theorem ax2O_iff_sinFormula : Ax2O 𝒞 ↔ Ax2SinFormula 𝒞 :=
  ⟨fun h => ⟨h.ax2a, h.cota, h.ax2b⟩, fun h => ⟨h.cota, h.ax2a, h.ax2b⟩⟩

/-! ## Dualidad -/

/-- `M(A,B)` es el **mínimo** de los niveles de las cotas superiores comunes y `m(A,B)`, cuando
existe, el **máximo** de los de las inferiores. -/
theorem dualidad_mM [Ax2O 𝒞] (A B : 𝒞) :
    IsLeast (deltaIm (orbSup2 A B)) (MValO A B) ∧
      (mExiste A B → IsGreatest (deltaIm (orbInf2 A B)) (mVal A B)) :=
  ⟨MValO_isLeast (Ax2O.cota A B), mVal_isGreatest⟩

/-- `A ↑ B` es la menor cota superior común y `A ↓ B` la mayor cota inferior común
(salvo `≅`). -/
theorem flechas_duales [Ax2O 𝒞] (A B : 𝒞) :
    (A ≤ᵤ A ⇧ B ∧ B ≤ᵤ A ⇧ B ∧ ∀ C, A ≤ᵤ C → B ≤ᵤ C → A ⇧ B ≤ᵤ C) ∧
      (mExiste A B → A ⇩ B ≤ᵤ A ∧ A ⇩ B ≤ᵤ B ∧ ∀ C, C ≤ᵤ A → C ≤ᵤ B → C ≤ᵤ A ⇩ B) :=
  ⟨⟨(prop29bO A B).1, (prop29bO A B).2, fun _ hA hB => prop34aO hA hB⟩,
    fun h => ⟨(prop30bO h).1, (prop30bO h).2, fun _ hA hB => prop34bO h hA hB⟩⟩

/-- Con la opción 1, `Ax3O` y `Ax3Orden` (exactamente dual) son lo mismo. -/
theorem ax3O_iff_orden [Ax2O 𝒞] : Ax3O 𝒞 ↔ Ax3Orden 𝒞 := by
  constructor
  · intro h
    refine ⟨fun A B hlt hAB z hz => ?_, fun A B hlt hAB w hw => ?_⟩
    · obtain ⟨C, hC, hcong⟩ := h.ax3a A B hlt hAB z hz
      exact ⟨C, hC, obs6_1O hcong, fun X hA hC => prop14a (prop34aO hA hC) hcong.symm⟩
    · obtain ⟨D, hD, hm, hcong⟩ := h.ax3b A B hlt hAB w hw
      exact ⟨D, hD, obs6_2O hm hcong, fun X hB hD => prop14b (prop34bO hm hB hD) hcong.symm⟩
  · intro h
    refine ⟨fun A B hlt hAB z hz => ?_, fun A B hlt hAB w hw => ?_⟩
    · obtain ⟨C, hC, hCB, hlub⟩ := h.ax3a A B hlt hAB z hz
      obtain ⟨hAE, hCE⟩ := prop29bO A C
      exact ⟨C, hC, prop15b (hlub _ hAE hCE) (prop34aO hAB hCB)⟩
    · obtain ⟨D, hD, hAD, hglb⟩ := h.ax3b A B hlt hAB w hw
      have hm := (le_mVal hAB hAD).1
      obtain ⟨-, hGB, hGD⟩ := abajo_specO hm
      exact ⟨D, hD, hm, prop15b (prop34bO hm hAB hAD) (hglb _ hGB hGD)⟩

/-! ## Fórmula de dimensiones -/

/-- **Axioma modular**: para toda pareja con `m`, `M(A,B) + m(A,B) = δA + δB`. -/
class ModularO (𝒞 : Type*) [EstructuraConglomerado 𝒞] : Prop where
  modular : ∀ A B : 𝒞, mExiste A B → MValO A B = δ A + δ B - mVal A B

/-- **Fórmula básica de dimensiones** con `M` por el orden: si existe `m(A,B)`,
`δ(A ↑ B) = δA + δB − δ(A ↓ B)`. -/
theorem formula_modularO [Ax2O 𝒞] [ModularO 𝒞] {A B : 𝒞} (h : mExiste A B) :
    δ (A ⇧ B) = δ A + δ B - δ (A ⇩ B) := by
  rw [(arriba_specO A B).1, (abajo_specO h).1]
  exact ModularO.modular A B h

/-- Recíproco: si la fórmula vale para toda pareja con `m`, vale el axioma modular. Así, la
fórmula es un axioma nuevo y no un teorema de Ax2O. -/
theorem modular_of_formula [Ax2O 𝒞]
    (hf : ∀ A B : 𝒞, mExiste A B → δ (A ⇧ B) = δ A + δ B - δ (A ⇩ B)) : ModularO 𝒞 :=
  ⟨fun A B h => by
    have := hf A B h
    rwa [(arriba_specO A B).1, (abajo_specO h).1] at this⟩

theorem modular_iff_formula [Ax2O 𝒞] :
    ModularO 𝒞 ↔ ∀ A B : 𝒞, mExiste A B → δ (A ⇧ B) = δ A + δ B - δ (A ⇩ B) :=
  ⟨fun _ _ _ h => formula_modularO h, modular_of_formula⟩

/-- La fórmula modular coincide con la Def. 14 en las parejas con `m`: lo único que la
opción 1 quita es el caso `max + 1` sin `m`. -/
theorem modular_iff_def14_con_m [Ax2O 𝒞] :
    ModularO 𝒞 ↔ ∀ A B : 𝒞, mExiste A B → MValO A B = MVal A B := by
  constructor
  · intro h A B hm
    rw [ModularO.modular A B hm, MVal, if_pos hm]
  · intro h
    exact ⟨fun A B hm => by rw [h A B hm, MVal, if_pos hm]⟩

/-! ## Paralelismo y puntos (Prop 8.1, l. 1765)

No depende de la Def. 14 ni de la opción 1: solo de la transitividad de `u` (Prop 15.c) y de
que debajo de cada objeto hay objetos de todos los niveles menores (Prop 16.b). -/

/-- **Prop 8.1** (l. 1765). Si `A, B` no tienen `m`, tampoco lo tienen `D u A` y `C u B`. -/
theorem prop8_1 {A B C D : 𝒞} (h : ¬ mExiste A B) (hC : C ≤ᵤ B) (hD : D ≤ᵤ A) :
    ¬ mExiste D C := by
  rintro ⟨X, hX⟩
  rw [mem_orbInf2] at hX
  exact h (le_mVal (prop15c hX.1 hD) (prop15c hX.2 hC)).1

/-- **Puntos y paralelas.** Si cualquier par de objetos de nivel `z` tiene `m` (por ejemplo, dos
puntos distintos con `m = −1`), entonces **todo** par de objetos de nivel `≥ z` tiene `m`: no
hay paralelas por encima de ese nivel. -/
theorem sin_paralelas_de_niveles (z : ℤ)
    (hz : ∀ P Q : 𝒞, δ P = z → δ Q = z → mExiste P Q) {A B : 𝒞}
    (hA : z ≤ δ A) (hB : z ≤ δ B) : mExiste A B := by
  obtain ⟨P, hP, hPA⟩ := prop16b A hA
  obtain ⟨Q, hQ, hQB⟩ := prop16b B hB
  obtain ⟨X, hX⟩ := hz P Q hP hQ
  rw [mem_orbInf2] at hX
  exact (le_mVal (prop15c hX.1 hPA) (prop15c hX.2 hQB)).1

end EstructuraConglomerado

open Conglomerado EstructuraConglomerado
open scoped Classical

namespace Bloques

open Libre

instance : Ax2O Bloques := ax2O_iff_sinFormula.2 inferInstance

instance : Ax3O Bloques := ax3O_iff_orden.2 inferInstance

theorem mVal_eq {A B : Bloques} (hex : mExiste A B) : mVal A B = deg (A.v ⊓ B.v) := by
  obtain ⟨X, hX⟩ := hex
  rw [mem_orbInf2, u_iff, u_iff] at hX
  set D : Bloques := ⟨A.v ⊓ B.v, X.blk, negEn_mono X.blk_spec (le_inf hX.1 hX.2)⟩
  have hDA : D ≤ᵤ A := (u_iff _ _).2 inf_le_left
  have hDB : D ≤ᵤ B := (u_iff _ _).2 inf_le_right
  obtain ⟨hex', hle⟩ := le_mVal hDA hDB
  refine le_antisymm ?_ hle
  obtain ⟨D', hD', hA, hB⟩ := prop22a hex'
  rw [u_iff] at hA hB
  rw [← hD', delta_eq]
  exact deg_mono (le_inf hA hB)

theorem deg_sup_add_inf (v w : Coord →₀ ℤ) : deg (v ⊔ w) + deg (v ⊓ w) = deg v + deg w := by
  rw [← map_add, ← map_add]
  congr 1
  ext i
  simp [Finsupp.inf_apply, Finsupp.sup_apply]

instance : ModularO Bloques where
  modular A B hm := by
    rw [MValO_eq_MSup', MSup_eq, mVal_eq hm, delta_eq, delta_eq]
    have := deg_sup_add_inf A.v B.v
    omega

/-- En `P₀, P₁` (sin `m`) el `M` por el orden vale `0`; la Def. 14 daba `max + 1 = 0`. -/
theorem MValO_paralelas : MValO P₀ P₁ = 0 := by
  rw [MValO_eq_MSup', MSup_eq]
  have : P₀.v ⊔ P₁.v = 0 := by
    ext i
    simp only [P₀, P₁, Finsupp.sup_apply, Pi.neg_apply, Finsupp.single_apply, Finsupp.coe_neg,
      Finsupp.coe_zero, Pi.zero_apply]
    split_ifs with h1 h2 <;> first | omega | (subst h1; simp at h2)
  rw [this, map_zero]

/-! ### Obs 8.7 deja de valer con la opción 1 -/

/-- `e₍b,1₎ − e₍b,0₎`, de nivel `0`, con su negativo en el bloque `b`. -/
noncomputable def Q (b : Bool) : Bloques :=
  ⟨Finsupp.single (b, 1) 1 - Finsupp.single (b, 0) 1, b, fun k hk => by
    by_contra hne
    have h1 : ((b, 1) : Coord) ≠ k := fun h => hne (by rw [← h])
    have h0 : ((b, 0) : Coord) ≠ k := fun h => hne (by rw [← h])
    simp [Finsupp.single_apply, h1, h0] at hk⟩

theorem delta_Q (b : Bool) : δ (Q b) = 0 := by
  simp [Q, delta_eq, map_sub, deg_single]

theorem Q_sin_m : ¬ mExiste (Q false) (Q true) := by
  rintro ⟨X, hX⟩
  rw [mem_orbInf2, u_iff, u_iff] at hX
  have h0 := Finsupp.le_def.1 hX.1 (false, 0)
  have h1 := Finsupp.le_def.1 hX.2 (true, 0)
  simp [Q, Finsupp.single_apply] at h0 h1
  obtain ⟨b, hb⟩ := X.ok
  have e0 := hb (false, 0) (by omega)
  have e1 := hb (true, 0) (by omega)
  simp at e0 e1
  exact Bool.false_ne_true (e0.symm.trans e1)

theorem MValO_Q : MValO (Q false) (Q true) = 2 := by
  rw [MValO_eq_MSup', MSup_eq]
  have : (Q false).v ⊔ (Q true).v =
      Finsupp.single (false, 1) 1 + Finsupp.single (true, 1) 1 := by
    ext ⟨c, n⟩
    cases c <;> rcases n with _ | _ | n <;> simp [Q, Finsupp.single_apply, Finsupp.sup_apply]
  rw [this, map_add, deg_single, deg_single]; norm_num

/-- **Obs 8.7 falla con la opción 1.** `Q false` y `Q true` no tienen `m` (son paralelas en el
sentido de la §8), los dos son de nivel `0`, y su menor cota superior común es de nivel `2`, no
`max + 1 = 1`. Es el análogo abstracto de dos planos de ℝ⁴ disjuntos con una sola dirección
común («semiparalelos»). -/
theorem obs8_7_falla :
    ¬ mExiste (Q false) (Q true) ∧ δ (Q false) = 0 ∧ δ (Q true) = 0 ∧
      δ (Q false ⇧ Q true) = 2 :=
  ⟨Q_sin_m, delta_Q _, delta_Q _, by rw [(arriba_specO _ _).1, MValO_Q]⟩

end Bloques

/-- **Consistencia de la opción 1 con la fórmula modular y con paralelas.** -/
theorem consistencia_opcion1 :
    Ax1 Bloques ∧ Ax2O Bloques ∧ Ax3O Bloques ∧ ModularO Bloques ∧
      ∃ A B : Bloques, ¬ mExiste A B :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance, _, _, Bloques.paralelas⟩

end Dimz
