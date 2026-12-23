import Dimz.Negativos

/-!
# Consecuencias básicas de Ax4 (modular) y Ax5 (dirección) en la opción 1

Resultados básicos e inmediatos de los axiomas Ax4 y Ax5.

Contexto: opción 1, `M(A,B) = mín δ(u^*(A,B))` (`MValO`), `m(A,B) = máx δ(u_*(A,B))` (`mVal`).
* Ax4 = `ModularO`: si existe `m(A,B)`, `M(A,B) = δA + δB − m(A,B)`.
* Ax5 = `AxDireccion`: (i) toda pareja tiene dirección común, (ii) con `m`, `d = m`,
  (iii) sin `m`, `M = δA + δB − d + 1`.
* `μ(A,B)` = `infimoIdeal` = `d − ε` (ε = 0 con `m`, ε = 1 sin `m`).

Cada teorema declara en sus hipótesis de clase los axiomas que usa; los que no tienen ninguna
valen en cualquier estructura de conglomerado. Los contraejemplos van en `Bloques`
(Ax1, Ax2O, Ax3O y Ax4 valen; Ax5 falla).
-/

set_option linter.style.show false
set_option linter.deprecated false

namespace Dimz

namespace EstructuraConglomerado

open Conglomerado

open scoped Classical

variable {𝒞 : Type*} [EstructuraConglomerado 𝒞]

/-! ## Herramientas sin axiomas -/

/-- `u` hace crecer el nivel. -/
theorem delta_le_of_u {A B : 𝒞} (h : A ≤ᵤ B) : δ A ≤ δ B := h.1

/-- Si `A u B` y están en el mismo nivel, son congruentes (Prop 13.c). -/
theorem cong_of_u_of_delta {A B : 𝒞} (h : A ≤ᵤ B) (hδ : δ A = δ B) : A ≅ₜ B :=
  prop13c.1 ⟨hδ, h⟩

/-! ## 1. Axioma modular (Ax4) -/

/-- **4.1 Ley del rombo.** Con `m`, lo que sube `M` sobre `A` es lo que baja `m` bajo `B`:
`M(A,B) − δA = δB − m(A,B)`. Usa Ax4. -/
theorem rombo [ModularO 𝒞] {A B : 𝒞} (h : mExiste A B) :
    MValO A B - δ A = δ B - mVal A B := by
  rw [ModularO.modular A B h]; ring

/-- **4.2 Mismo nivel.** Si `δA = δB = x` y existe `m`, `M − x = x − m`; en particular
`M = x + 1 ⟺ m = x − 1` (se cubren hacia arriba exactamente cuando se cubren hacia abajo).
Usa Ax4. -/
theorem mismo_nivel [ModularO 𝒞] {A B : 𝒞} (h : mExiste A B) (hδ : δ A = δ B) :
    MValO A B - δ A = δ A - mVal A B ∧ (MValO A B = δ A + 1 ↔ mVal A B = δ A - 1) := by
  have := ModularO.modular A B h
  constructor <;> [omega; constructor <;> intro <;> omega]

/-- **4.3 Ley de cadenas.** Si `A u A'` y existe `m(A,B)`: existe `m(A',B)`, `m` y `M` no
bajan, y sus subidas suman la subida de nivel:
`(m(A',B) − m(A,B)) + (M(A',B) − M(A,B)) = δA' − δA`. Usa Ax2O y Ax4. -/
theorem ley_cadenas [Ax2O 𝒞] [ModularO 𝒞] {A A' B : 𝒞} (hA : A ≤ᵤ A') (h : mExiste A B) :
    mExiste A' B ∧ 0 ≤ mVal A' B - mVal A B ∧ 0 ≤ MValO A' B - MValO A B ∧
      (mVal A' B - mVal A B) + (MValO A' B - MValO A B) = δ A' - δ A := by
  obtain ⟨h', hm⟩ := prop24aO hA h
  have hM := prop24bO (C := B) hA
  have e1 := ModularO.modular A B h
  have e2 := ModularO.modular A' B h'
  refine ⟨h', by omega, by omega, by omega⟩

/-- **4.4 Alternativa en un cubrimiento.** Si `A u A'` con `δA' = δA + 1` y existe `m(A,B)`,
exactamente una de `m(·,B)`, `M(·,B)` sube un nivel y la otra se queda. Usa Ax2O y Ax4. -/
theorem alternativa_cubrimiento [Ax2O 𝒞] [ModularO 𝒞] {A A' B : 𝒞} (hA : A ≤ᵤ A')
    (h1 : δ A' = δ A + 1) (h : mExiste A B) :
    (mVal A' B = mVal A B + 1 ∧ MValO A' B = MValO A B) ∨
      (mVal A' B = mVal A B ∧ MValO A' B = MValO A B + 1) := by
  obtain ⟨-, hm, hM, hs⟩ := ley_cadenas hA h
  omega

/-- **4.5 Acotación por la subida.** En las hipótesis de 4.3, `m` y `M` suben a lo sumo lo que
sube el nivel. Usa Ax2O y Ax4. -/
theorem subida_acotada [Ax2O 𝒞] [ModularO 𝒞] {A A' B : 𝒞} (hA : A ≤ᵤ A') (h : mExiste A B) :
    mVal A' B - mVal A B ≤ δ A' - δ A ∧ MValO A' B - MValO A B ≤ δ A' - δ A := by
  obtain ⟨-, hm, hM, hs⟩ := ley_cadenas hA h
  omega

/-- Con `A u C`, la unión de `A ↑ B` con `C` está al nivel de `M(B,C)`. Usa Ax2O. -/
theorem MValO_arriba_de_u [Ax2O 𝒞] {A B C : 𝒞} (hAC : A ≤ᵤ C) :
    MValO (A ⇧ B) C = MValO B C := by
  obtain ⟨hδ, hA, hB⟩ := arriba_specO B C
  obtain ⟨-, hAB, hBB⟩ := arriba_specO A B
  apply le_antisymm
  · rw [← hδ]
    exact MValO_le (prop34aO (prop15c hAC hB) hA) hB
  · exact prop24bO hBB

/-- **4.6 Ley modular de Dedekind.** Si `A u C`, y existen `m(A,B)` y `m(B,C)`, entonces
`A ↑ (B ↓ C) ≅ (A ↑ B) ↓ C`. Usa Ax2O y Ax4. -/
theorem ley_modular_dedekind [Ax2O 𝒞] [ModularO 𝒞] {A B C : 𝒞} (hAC : A ≤ᵤ C)
    (hAB : mExiste A B) (hBC : mExiste B C) :
    mExiste (A ⇧ B) C ∧ A ⇧ (B ⇩ C) ≅ₜ (A ⇧ B) ⇩ C := by
  obtain ⟨hδAB, hA_AB, hB_AB⟩ := arriba_specO A B
  have hex : mExiste (A ⇧ B) C := (le_mValO hA_AB hAC).1
  obtain ⟨hδBC, hBC_B, hBC_C⟩ := abajo_specO hBC
  obtain ⟨hδY, hY1, hY2⟩ := abajo_specO hex
  -- `X := A ↑ (B ↓ C)` es cota inferior común de `A ↑ B` y de `C`.
  obtain ⟨hδX, hA_X, hBC_X⟩ := arriba_specO A (B ⇩ C)
  have hX1 : A ⇧ (B ⇩ C) ≤ᵤ A ⇧ B := prop34aO hA_AB (prop15c hBC_B hB_AB)
  have hX2 : A ⇧ (B ⇩ C) ≤ᵤ C := prop34aO hAC hBC_C
  have hXY : A ⇧ (B ⇩ C) ≤ᵤ (A ⇧ B) ⇩ C := prop34bO hex hX1 hX2
  -- `m(A, B ↓ C) = m(A,B)`.
  obtain ⟨hδD, hDA, hDB⟩ := abajo_specO hAB
  have hDBC : A ⇩ B ≤ᵤ B ⇩ C := prop34bO hBC hDB (prop15c hDA hAC)
  obtain ⟨hex2, hle2⟩ := le_mValO hDA hDBC
  have hle3 : mVal A (B ⇩ C) ≤ mVal A B := by
    have := (prop24aO hBC_B ((obs4_10O A (B ⇩ C)).1.1 hex2)).2
    rwa [(obs4_10O (B ⇩ C) A).2.1, (obs4_10O B A).2.1] at this
  have hmeq : mVal A (B ⇩ C) = mVal A B := le_antisymm hle3 (hδD ▸ hle2)
  -- niveles
  have e1 := ModularO.modular A (B ⇩ C) hex2
  have e2 := ModularO.modular (A ⇧ B) C hex
  have e3 := ModularO.modular A B hAB
  have e4 := ModularO.modular B C hBC
  have e5 := MValO_arriba_de_u (B := B) hAC
  refine ⟨hex, cong_of_u_of_delta hXY ?_⟩
  rw [hδX, hδY]
  omega

/-! ## 2. Dirección común `d` y paralelas: hechos sin axiomas -/

/-- **5.0a** `C ∥ D` no depende del representante: si `C ≅ C'` y `D ≅ D'`, `C' ∥ D'`. -/
theorem paraleloO_cong {C C' D D' : 𝒞} (hC : C ≅ₜ C') (hD : D ≅ₜ D') (h : ParaleloO C D) :
    ParaleloO C' D' := by
  obtain ⟨hδ, hc | ⟨hm, hM⟩⟩ := h
  · exact ⟨hC.1.symm.trans (hδ.trans hD.1), Or.inl ((hC.symm.trans hc).trans hD)⟩
  · have k1 : mExiste C' D' → mExiste C D := fun h' =>
      (prop25O (C := D) hC).1.2 ((obs4_10O D C').1.1
        ((prop25O (C := C') hD).1.2 ((obs4_10O C' D').1.1 h')))
    have k2 : MValO C' D' = MValO C D := by
      rw [(prop25O (C := D) hC).2.2, (obs4_10O C' D).2.2, (prop25O (C := C') hD).2.2,
        (obs4_10O D' C').2.2]
    exact ⟨hC.1.symm.trans (hδ.trans hD.1), Or.inr ⟨fun h' => hm (k1 h'), by
      rw [k2, hM, hC.1]⟩⟩

/-- **5.0b** Paralelas con una cota inferior común (con `m`) son congruentes: dos paralelas
distintas no tienen ningún objeto debajo en común. -/
theorem paraleloO_con_m {C D : 𝒞} (h : ParaleloO C D) (hm : mExiste C D) : C ≅ₜ D := by
  rcases h.2 with hc | ⟨hn, -⟩
  · exact hc
  · exact absurd hm hn

/-- **5.1 Simetría de `d`.** `dirSet A B = dirSet B A`, luego `d(A,B) = d(B,A)`. -/
theorem dirSet_comm (A B : 𝒞) : dirSet A B = dirSet B A := by
  ext z; constructor <;>
  · rintro ⟨C, D, hC, hD, hP, rfl⟩
    exact ⟨D, C, hD, hC, paraleloO_symm hP, hP.1.symm⟩

theorem dComun_comm (A B : 𝒞) : dComun A B = dComun B A := by
  rw [dComun, dComun, dirSet_comm]

/-- **5.2 Invariancia de `d`.** Si `A ≅ A'`, `dirSet A B = dirSet A' B` y `d(A,B) = d(A',B)`. -/
theorem dirSet_cong {A A' : 𝒞} (B : 𝒞) (h : A ≅ₜ A') : dirSet A B = dirSet A' B := by
  ext z; constructor
  · rintro ⟨C, D, hC, hD, hP, rfl⟩; exact ⟨C, D, prop14b hC h, hD, hP, rfl⟩
  · rintro ⟨C, D, hC, hD, hP, rfl⟩; exact ⟨C, D, prop14b hC h.symm, hD, hP, rfl⟩

theorem dComun_cong {A A' : 𝒞} (B : 𝒞) (h : A ≅ₜ A') : dComun A B = dComun A' B := by
  rw [dComun, dComun, dirSet_cong B h]

/-- **5.3 Monotonía del conjunto de direcciones.** Si `A u A'`, `dirSet A B ⊆ dirSet A' B`. -/
theorem dirSet_mono {A A' : 𝒞} (B : 𝒞) (h : A ≤ᵤ A') : dirSet A B ⊆ dirSet A' B := by
  rintro z ⟨C, D, hC, hD, hP, rfl⟩
  exact ⟨C, D, prop15c hC h, hD, hP, rfl⟩

/-- **5.3'** Si además `A` y `B` tienen dirección común, `d(A,B) ≤ d(A',B)`. -/
theorem dComun_mono {A A' B : 𝒞} (h : A ≤ᵤ A') (hne : (dirSet A B).Nonempty) :
    dComun A B ≤ dComun A' B :=
  csSup_le_csSup (bddAbove_dirSet A' B) hne (dirSet_mono B h)

/-- **5.4 Parejas comparables.** Si `A u B`, `d(A,B) = δA` (el mínimo de los niveles). -/
theorem dComun_de_u {A B : 𝒞} (h : A ≤ᵤ B) : dComun A B = δ A := by
  have hmem : δ A ∈ dirSet A B := ⟨A, A, prop15a A, h, paraleloO_refl A, rfl⟩
  refine le_antisymm ?_ (le_csSup (bddAbove_dirSet A B) hmem)
  exact (dComun_le ⟨_, hmem⟩).trans (min_le_left _ _)

/-- **5.5 Caracterización de las paralelas por `d`.** `A ∥ B` si y solo si `δA = δB`, la
pareja tiene dirección común y `d(A,B) = δA`. Sin axiomas. -/
theorem paraleloO_iff_dComun {A B : 𝒞} :
    ParaleloO A B ↔ δ A = δ B ∧ (dirSet A B).Nonempty ∧ dComun A B = δ A := by
  constructor
  · intro h
    have hmem : δ A ∈ dirSet A B := ⟨A, B, prop15a A, prop15a B, h, rfl⟩
    refine ⟨h.1, ⟨_, hmem⟩, le_antisymm ?_ (le_csSup (bddAbove_dirSet A B) hmem)⟩
    exact (dComun_le ⟨_, hmem⟩).trans (min_le_left _ _)
  · rintro ⟨hδ, hne, hd⟩
    obtain ⟨C, D, hC, hD, hP, hz⟩ := dComun_mem hne
    have hCA : C ≅ₜ A := cong_of_u_of_delta hC (hz.trans hd)
    have hDB : D ≅ₜ B := cong_of_u_of_delta hD (hP.1.symm.trans (hz.trans (hd.trans hδ)))
    exact paraleloO_cong hCA hDB hP

/-! ## 3. Axioma de dirección (Ax5) -/

/-- **5.6** Con Ax5: `A ∥ B ⟺ δA = δB = d(A,B)`. Usa Ax5 (i). -/
theorem paraleloO_iff_ax5 [AxDireccion 𝒞] {A B : 𝒞} :
    ParaleloO A B ↔ δ A = δ B ∧ dComun A B = δ A := by
  rw [paraleloO_iff_dComun]
  constructor
  · rintro ⟨h1, -, h3⟩; exact ⟨h1, h3⟩
  · rintro ⟨h1, h3⟩; exact ⟨h1, AxDireccion.existe A B, h3⟩

/-- **5.7** Con Ax5, `d` es monótona: `A u A' ⇒ d(A,B) ≤ d(A',B)`. Usa Ax5 (i). -/
theorem dComun_mono_ax5 [AxDireccion 𝒞] {A A' B : 𝒞} (h : A ≤ᵤ A') :
    dComun A B ≤ dComun A' B :=
  dComun_mono h (AxDireccion.existe A B)

/-- **5.8** Cotas de `d` con Ax5: `d(A,B) ≤ mín{δA, δB}`, y `m(A,B) = d(A,B)` cuando hay `m`.
Toda pareja de paralelas `C u A`, `D u B` está a nivel `≤ d(A,B)`; con `m`, a nivel `≤ m`.
Usa Ax5 (i), (ii). -/
theorem paralelas_bajo_m [AxDireccion 𝒞] {A B C D : 𝒞} (hm : mExiste A B) (hC : C ≤ᵤ A)
    (hD : D ≤ᵤ B) (hP : ParaleloO C D) : δ C ≤ mVal A B := by
  rw [← AxDireccion.con_m A B hm]
  exact le_csSup (bddAbove_dirSet A B) ⟨C, D, hC, hD, hP, rfl⟩

/-- **5.9** Sin `m`, la unión sube al menos un nivel sobre el mayor: `M ≥ máx{δA, δB} + 1`.
Usa solo Ax2O. -/
theorem MValO_sin_m [Ax2O 𝒞] {A B : 𝒞} (h : ¬ mExiste A B) :
    max (δ A) (δ B) + 1 ≤ MValO A B := by
  obtain ⟨hδ, hA, hB⟩ := arriba_specO A B
  have hle1 := hA.1
  have hle2 := hB.1
  have hne1 : δ (A ⇧ B) ≠ δ B := fun he => by
    have hc := cong_of_u_of_delta hB he.symm
    exact h (obs4_8O (prop14b hA hc.symm)).1
  have hne2 : δ (A ⇧ B) ≠ δ A := fun he => by
    have hc := cong_of_u_of_delta hA he.symm
    exact h ((obs4_10O A B).1.2 (obs4_8O (prop14b hB hc.symm)).1)
  rw [← hδ]
  omega

/-- **5.10** El ínfimo ideal `μ` es monótono: `A u A' ⇒ μ(A,B) ≤ μ(A',B)`. Usa Ax5 (i), (ii)
(no usa Ax2O ni Ax4). -/
theorem infimoIdeal_mono [AxDireccion 𝒞] {A A' B : 𝒞} (h : A ≤ᵤ A') :
    infimoIdeal A B ≤ infimoIdeal A' B := by
  have hd := dComun_mono_ax5 (B := B) h
  unfold infimoIdeal
  by_cases hm : mExiste A B
  · have hm' := (prop24aO h hm).1
    rw [if_pos hm, if_pos hm']; omega
  · by_cases hm' : mExiste A' B
    · rw [if_neg hm, if_pos hm']; omega
    · rw [if_neg hm, if_neg hm']; omega

/-- Forma de nivel de la fórmula del ínfimo ideal: `M(A,B) = δA + δB − μ(A,B)`. -/
theorem MValO_formula_mu [Ax2O 𝒞] [ModularO 𝒞] [AxDireccion 𝒞] (A B : 𝒞) :
    MValO A B = δ A + δ B - infimoIdeal A B := by
  rw [← (arriba_specO A B).1, formula_infimo_ideal, infimoIdeal]

/-- **5.11 Ley de cadenas general.** Para toda pareja (con o sin `m`), si `A u A'`:
`μ` y `M` no bajan y `(μ(A',B) − μ(A,B)) + (M(A',B) − M(A,B)) = δA' − δA`.
Generaliza 4.3 a parejas sin `m`. Usa Ax2O, Ax4 y Ax5. -/
theorem ley_cadenas_general [Ax2O 𝒞] [ModularO 𝒞] [AxDireccion 𝒞] {A A' B : 𝒞}
    (h : A ≤ᵤ A') :
    0 ≤ infimoIdeal A' B - infimoIdeal A B ∧ 0 ≤ MValO A' B - MValO A B ∧
      (infimoIdeal A' B - infimoIdeal A B) + (MValO A' B - MValO A B) = δ A' - δ A := by
  have hμ := infimoIdeal_mono (B := B) h
  have hM := prop24bO (C := B) h
  have f1 := MValO_formula_mu A B
  have f2 := MValO_formula_mu A' B
  refine ⟨by omega, by omega, by omega⟩

/-- **5.12 `M` crece a lo sumo como el nivel.** Si `A u A'`, `M(A',B) − M(A,B) ≤ δA' − δA`.
Usa Ax2O, Ax4 y Ax5. -/
theorem MValO_lipschitz [Ax2O 𝒞] [ModularO 𝒞] [AxDireccion 𝒞] {A A' B : 𝒞} (h : A ≤ᵤ A') :
    MValO A' B - MValO A B ≤ δ A' - δ A := by
  obtain ⟨h1, -, h3⟩ := ley_cadenas_general (B := B) h
  omega

/-- **5.13 Caso mixto.** Si `A u A'` con `δA' = δA + 1`, `A, B` sin `m` y `A', B` con `m`:
el `m` nuevo es la dirección común vieja y la unión no sube:
`m(A',B) = d(A,B)` y `M(A',B) = M(A,B)`. Usa Ax2O, Ax4 y Ax5. -/
theorem caso_mixto [Ax2O 𝒞] [ModularO 𝒞] [AxDireccion 𝒞] {A A' B : 𝒞} (h : A ≤ᵤ A')
    (h1 : δ A' = δ A + 1) (hm : ¬ mExiste A B) (hm' : mExiste A' B) :
    mVal A' B = dComun A B ∧ MValO A' B = MValO A B := by
  obtain ⟨-, hM, hs⟩ := ley_cadenas_general (B := B) h
  have hd := dComun_mono_ax5 (B := B) h
  have e := AxDireccion.con_m A' B hm'
  unfold infimoIdeal at hs
  rw [if_neg hm, if_pos hm'] at hs
  constructor <;> omega

/-- **5.14 Alternativa general en un cubrimiento.** Si `A u A'` con `δA' = δA + 1`, para todo
`B` exactamente uno de `μ(·,B)`, `M(·,B)` sube un nivel. Usa Ax2O, Ax4 y Ax5. -/
theorem alternativa_general [Ax2O 𝒞] [ModularO 𝒞] [AxDireccion 𝒞] {A A' B : 𝒞}
    (h : A ≤ᵤ A') (h1 : δ A' = δ A + 1) :
    (infimoIdeal A' B = infimoIdeal A B + 1 ∧ MValO A' B = MValO A B) ∨
      (infimoIdeal A' B = infimoIdeal A B ∧ MValO A' B = MValO A B + 1) := by
  obtain ⟨h2, h3, h4⟩ := ley_cadenas_general (B := B) h
  omega

/-- **5.15** Con Ax5, sin `m`: `d(A,B) ≤ mín − 1` si y solo si la unión sube al menos dos niveles
sobre el mayor; `d = mín` (paralelas fuertes) si y solo si `M = máx + 1`. Usa Ax5 (iii). -/
theorem sin_m_fuerte_iff [AxDireccion 𝒞] {A B : 𝒞} (h : ¬ mExiste A B) :
    dComun A B = min (δ A) (δ B) ↔ MValO A B = max (δ A) (δ B) + 1 := by
  have e := AxDireccion.sin_m A B h
  constructor <;> intro hh <;> omega

/-- **5.16** Con Ax5 la dirección común se alcanza: hay `C u A`, `D u B` con `C ∥ D` de nivel
`d(A,B)`. Usa Ax5 (i). -/
theorem dComun_mem_ax5 [AxDireccion 𝒞] (A B : 𝒞) : dComun A B ∈ dirSet A B :=
  dComun_mem (AxDireccion.existe A B)

/-- **5.17 Transitividad ⇒ unicidad (Playfair, parte de unicidad).** Si `∥` es transitivo, por
un objeto `P` pasa a lo sumo una paralela a `D` (módulo `≅`). Sin axiomas. -/
theorem unicidad_de_transitividad
    (htr : ∀ C D E : 𝒞, ParaleloO C D → ParaleloO D E → ParaleloO C E)
    {P C C' D : 𝒞} (hC : P ≤ᵤ C) (hC' : P ≤ᵤ C') (h1 : ParaleloO C D) (h2 : ParaleloO C' D) :
    C ≅ₜ C' :=
  paraleloO_con_m (htr C D C' h1 (paraleloO_symm h2)) (prop22cO hC hC')

end EstructuraConglomerado

open Conglomerado EstructuraConglomerado
open scoped Classical

namespace Bloques

open Libre

/-! ## 4. Contraejemplos en `Bloques` (Ax1, Ax2O, Ax3O, Ax4 valen; Ax5 falla) -/

/-- Negativos en bloques distintos: no hay `m`. -/
theorem sin_m_bloques {A B : Bloques} {i j : ℕ} (ha : A.v (false, i) < 0)
    (hb : B.v (true, j) < 0) : ¬ mExiste A B := by
  rintro ⟨X, hX⟩
  rw [mem_orbInf2, u_iff, u_iff] at hX
  have h0 := Finsupp.le_def.1 hX.1 (false, i)
  have h1 := Finsupp.le_def.1 hX.2 (true, j)
  obtain ⟨b, hb'⟩ := X.ok
  have e0 := hb' (false, i) (by omega)
  have e1 := hb' (true, j) (by omega)
  simp at e0 e1
  exact Bool.false_ne_true (e0.symm.trans e1)

/-- `−e₍false,1₎`, de nivel `−1`. -/
noncomputable def P₂ : Bloques :=
  ⟨-Finsupp.single (false, 1) 1, false, fun k hk => by
    by_contra hne
    have : ((false, 1) : Coord) ≠ k := fun h => hne (by rw [← h])
    simp [this] at hk⟩

/-- El «punto» `−e₍false,0₎ − e₍false,1₎`, de nivel `−2`, común a `P₀` y `P₂`. -/
noncomputable def Pt : Bloques :=
  ⟨-Finsupp.single (false, 0) 1 - Finsupp.single (false, 1) 1, false, fun k hk => by
    by_contra hne
    have h0 : ((false, 0) : Coord) ≠ k := fun h => hne (by rw [← h])
    have h1 : ((false, 1) : Coord) ≠ k := fun h => hne (by rw [← h])
    simp [h0, h1] at hk⟩

theorem delta_P₂ : δ P₂ = -1 := by simp [P₂, delta_eq]

theorem Pt_u_P₀ : Pt ≤ᵤ P₀ := by
  rw [u_iff, Finsupp.le_def]; intro i
  simp only [Pt, P₀, Finsupp.coe_neg, Finsupp.coe_sub, Pi.neg_apply, Pi.sub_apply,
    Finsupp.single_apply]
  split_ifs <;> omega

theorem Pt_u_P₂ : Pt ≤ᵤ P₂ := by
  rw [u_iff, Finsupp.le_def]; intro i
  simp only [Pt, P₂, Finsupp.coe_neg, Finsupp.coe_sub, Pi.neg_apply, Pi.sub_apply,
    Finsupp.single_apply]
  split_ifs <;> omega

theorem P₀_ne_P₂ : ¬ (P₀ ≅ₜ P₂) := by
  rw [cong_iff]; intro h
  have := congrArg (fun v => v (false, 0)) h
  simp [P₀, P₂] at this

theorem paralelo_P₀_P₁ : ParaleloO P₀ P₁ :=
  ⟨by rw [delta_P₀, delta_P₁], Or.inr ⟨paralelas, by rw [MValO_paralelas, delta_P₀]; norm_num⟩⟩

theorem paralelo_P₂_P₁ : ParaleloO P₂ P₁ := by
  refine ⟨by rw [delta_P₂, delta_P₁], Or.inr ⟨sin_m_bloques (i := 1) (j := 0)
    (by simp [P₂]) (by simp [P₁]), ?_⟩⟩
  have hs : P₂.v ⊔ P₁.v = 0 := by
    ext ⟨c, n⟩
    cases c <;> rcases n with _ | _ | n <;> simp [P₂, P₁, Finsupp.sup_apply]
  rw [MValO_eq_MSup', MSup_eq, hs, delta_P₂]; simp

/-- **El paralelismo no es transitivo** con Ax1–Ax4: `P₀ ∥ P₁`, `P₁ ∥ P₂` y no `P₀ ∥ P₂`
(`P₀` y `P₂` se cortan en `Pt`). -/
theorem paralelo_no_transitivo :
    ParaleloO P₀ P₁ ∧ ParaleloO P₁ P₂ ∧ ¬ ParaleloO P₀ P₂ :=
  ⟨paralelo_P₀_P₁, paraleloO_symm paralelo_P₂_P₁, fun h =>
    P₀_ne_P₂ (paraleloO_con_m h (prop22cO Pt_u_P₀ Pt_u_P₂))⟩

/-- **Dos paralelas distintas por un mismo punto** con Ax1–Ax4 (falla Playfair): `Pt u P₀`,
`Pt u P₂`, ambas paralelas a `P₁` y no congruentes. -/
theorem dos_paralelas_por_un_punto :
    Pt ≤ᵤ P₀ ∧ Pt ≤ᵤ P₂ ∧ ParaleloO P₀ P₁ ∧ ParaleloO P₂ P₁ ∧ ¬ (P₀ ≅ₜ P₂) :=
  ⟨Pt_u_P₀, Pt_u_P₂, paralelo_P₀_P₁, paralelo_P₂_P₁, P₀_ne_P₂⟩

/-- El objeto `0` de `Bloques` (nivel `0`). -/
noncomputable def cero : Bloques := ⟨0, false, fun k hk => by simp at hk⟩

theorem R_u_cero (b : Bool) : R b ≤ᵤ cero := by
  rw [u_iff, Finsupp.le_def]; intro i
  simp only [R, cero, Finsupp.coe_neg, Pi.neg_apply, Finsupp.coe_zero, Pi.zero_apply,
    Finsupp.single_apply]
  split_ifs <;> omega

/-- **Sin Ax5 (i), `d` no es monótona**: `R false u 0`, pero `d(R false, R true) = 0`
(dirección vacía) y `d(0, R true) = −2`. -/
theorem dComun_no_monotona :
    R false ≤ᵤ cero ∧ dComun (R false) (R true) = 0 ∧ dComun cero (R true) = -2 := by
  refine ⟨R_u_cero false, ?_, ?_⟩
  · rw [dComun, dirSet_R, Int.csSup_empty]
  · rw [dComun_comm, dComun_de_u (R_u_cero true)]
    simp [R, delta_eq]

/-- **Sin Ax5 (i), `δA = δB = d(A,B)` no da `A ∥ B`**: `R false + 2·e₍false,1₎` y su gemelo
están en el nivel `0`, sin dirección común (`d = sSup ∅ = 0`), y no son paralelas. -/
noncomputable def S (b : Bool) : Bloques :=
  ⟨Finsupp.single (b, 1) 2 - Finsupp.single (b, 0) 2, b, fun k hk => by
    by_contra hne
    have h0 : ((b, 0) : Coord) ≠ k := fun h => hne (by rw [← h])
    have h1 : ((b, 1) : Coord) ≠ k := fun h => hne (by rw [← h])
    simp [h0, h1] at hk⟩

theorem delta_S (b : Bool) : δ (S b) = 0 := by simp [S, delta_eq]

theorem dirSet_S : dirSet (S false) (S true) = ∅ := by
  ext z
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨C, D, hCA, hDB, ⟨hδ, hP⟩, -⟩
  rw [u_iff] at hCA hDB
  have hC0 : C.v (false, 0) ≤ -2 := by
    have := Finsupp.le_def.1 hCA (false, 0); simpa [S] using this
  have hD0 : D.v (true, 0) ≤ -2 := by
    have := Finsupp.le_def.1 hDB (true, 0); simpa [S] using this
  have hDf := no_neg_false (D := D) (by omega)
  rcases hP with hc | ⟨-, hM⟩
  · rw [cong_iff] at hc; rw [hc] at hC0; omega
  · rw [MValO_eq_MSup', MSup_eq, delta_eq] at hM
    have := deg_sup_ge (C := C) (D := D) (c := 2) (by omega) hDf
    omega

theorem S_no_paralelas :
    δ (S false) = δ (S true) ∧ dComun (S false) (S true) = δ (S false) ∧
      ¬ ParaleloO (S false) (S true) := by
  refine ⟨by rw [delta_S, delta_S], by rw [dComun, dirSet_S, Int.csSup_empty, delta_S], ?_⟩
  intro h
  have := (paraleloO_iff_dComun.1 h).2.1
  rw [dirSet_S] at this
  exact Set.not_nonempty_empty this

end Bloques

end Dimz
