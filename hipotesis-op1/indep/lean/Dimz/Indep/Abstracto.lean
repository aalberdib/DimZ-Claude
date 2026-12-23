import Dimz.OpcionBase

/-!
# Independencia de los axiomas de la opción 1: parte abstracta

Objetivo: para cada axioma del sistema de la
opción 1, dar un modelo que cumpla los demás y falle ese, o probar que se deduce de los otros.

Este archivo contiene las **dependencias** (lo que se deduce) y las herramientas abstractas que
usan los modelos:

* `Ax3Orden`: copia literal de `Paralelismo.Ax3Orden` (dimz-inicio). Es Ax3 sin `↑` ni `↓`, y con
  Ax2O equivale a `Ax3O` (`ax3O_iff_ax3Orden`). Se usa para hablar de Ax3 sin presuponer Ax2.
* `ax2b_cota`: **Ax2.b ⟹ Ax2.0**.
* `ax2b_ax2a`: **Ax2.b (para todas las parejas) ⟹ Ax2.a**.
* `Ax5i`, `Ax5ii`, `Ax5iii`: las tres partes del axioma de dirección, con la presuposición
  explícita (iii solo donde `d(A,B)` está definido), y `axDireccion_iff`.
* `ax5ii_de` y `ax5iii_de`: **Ax2O + Ax4 ⟹ Ax5.ii y Ax5.iii**. Con eso, en presencia de Ax2 y Ax4,
  el axioma de dirección se reduce a su parte (i) (`axDireccion_iff_ax5i`).

Todo vale sobre cualquier `EstructuraConglomerado` (sin Ax1).
-/

set_option linter.style.show false
set_option linter.style.numericProjections false

namespace Dimz

namespace EstructuraConglomerado

open Conglomerado

variable {𝒞 : Type*} [EstructuraConglomerado 𝒞]

/-! ## Ax3 sin `↑` ni `↓` (copia literal de `Paralelismo.Ax3Orden`) -/

/-- **Ax3 en forma de orden**: en a), `B` es la menor cota superior común de `A` y `C`; en b),
`A` es la mayor cota inferior común de `B` y `D`. No necesita `↑` ni `↓`. -/
class Ax3Orden (𝒞 : Type*) [EstructuraConglomerado 𝒞] : Prop where
  ax3a : ∀ A B : 𝒞, δ A < δ B → A ≤ᵤ B → ∀ z, z < δ B →
    ∃ C : 𝒞, δ C = z ∧ C ≤ᵤ B ∧ ∀ X, A ≤ᵤ X → C ≤ᵤ X → B ≤ᵤ X
  ax3b : ∀ A B : 𝒞, δ A < δ B → A ≤ᵤ B → ∀ w, δ A < w →
    ∃ D : 𝒞, δ D = w ∧ A ≤ᵤ D ∧ ∀ X, X ≤ᵤ B → X ≤ᵤ D → X ≤ᵤ A

/-! ## Supremos e ínfimos para `u` -/

/-- `E` es una menor cota superior común de `A` y `B` (para `u`). -/
def EsSupU (E A B : 𝒞) : Prop := A ≤ᵤ E ∧ B ≤ᵤ E ∧ ∀ X, A ≤ᵤ X → B ≤ᵤ X → E ≤ᵤ X

/-- `I` es una mayor cota inferior común de `A` y `B` (para `u`). -/
def EsInfU (I A B : 𝒞) : Prop := I ≤ᵤ A ∧ I ≤ᵤ B ∧ ∀ X, X ≤ᵤ A → X ≤ᵤ B → X ≤ᵤ I

theorem EsSupU.symm {E A B : 𝒞} (h : EsSupU E A B) : EsSupU E B A :=
  ⟨h.2.1, h.1, fun X hB hA => h.2.2 X hA hB⟩

theorem EsInfU.symm {I A B : 𝒞} (h : EsInfU I A B) : EsInfU I B A :=
  ⟨h.2.1, h.1, fun X hB hA => h.2.2 X hA hB⟩

theorem MValO_of_sup {E A B : 𝒞} (h : EsSupU E A B) : MValO A B = δ E := by
  refine le_antisymm (MValO_le h.1 h.2.1) ?_
  obtain ⟨C, hC, hCe⟩ := (MValO_isLeast ⟨E, mem_orbSup2.2 ⟨h.1, h.2.1⟩⟩).1
  obtain ⟨hA, hB⟩ := mem_orbSup2.1 hC
  rw [← hCe]; exact (h.2.2 C hA hB).1

theorem mVal_of_inf {I A B : 𝒞} (h : EsInfU I A B) : mVal A B = δ I := by
  obtain ⟨hex, hle⟩ := le_mVal h.1 h.2.1
  refine le_antisymm ?_ hle
  obtain ⟨D, hD, hA, hB⟩ := prop22a hex
  rw [← hD]; exact (h.2.2 D hA hB).1

/-- Con supremos e ínfimos (cuando hay cota inferior) para `u` vale Ax2O. -/
theorem ax2O_of (hs : ∀ A B : 𝒞, ∃ E, EsSupU E A B)
    (hi : ∀ A B : 𝒞, mExiste A B → ∃ I, EsInfU I A B) : Ax2O 𝒞 where
  cota A B := by
    obtain ⟨E, h⟩ := hs A B
    exact ⟨E, mem_orbSup2.2 ⟨h.1, h.2.1⟩⟩
  ax2a A B hex := by
    obtain ⟨I, h⟩ := hi A B hex
    refine ⟨I, (mVal_of_inf h).symm, fun z _ => ?_⟩
    ext C
    rw [mem_uInf2]
    constructor
    · rintro ⟨hz, hA, hB⟩; exact ⟨hz, h.2.2 C hA hB⟩
    · rintro ⟨hz, hC⟩; exact ⟨hz, prop15c hC h.1, prop15c hC h.2.1⟩
  ax2b A B := by
    obtain ⟨E, h⟩ := hs A B
    refine ⟨E, (MValO_of_sup h).symm, fun z _ => ?_⟩
    ext C
    rw [mem_uSup2]
    constructor
    · rintro ⟨hz, hA, hB⟩; exact ⟨hz, h.2.2 C hA hB⟩
    · rintro ⟨hz, hC⟩; exact ⟨hz, prop15c h.1 hC, prop15c h.2.1 hC⟩

/-- El enunciado de Ax2.b para una pareja (tal como aparece en `Ax2O.ax2b`). -/
def Ax2bPar (A B : 𝒞) : Prop :=
  ∃ E : 𝒞, δ E = MValO A B ∧ ∀ z, max (δ A) (δ B) ≤ z → uSup2 A B z = uSup E z

/-- El enunciado de Ax2.a para una pareja (tal como aparece en `Ax2O.ax2a`). -/
def Ax2aPar (A B : 𝒞) : Prop :=
  mExiste A B → ∃ D : 𝒞, δ D = mVal A B ∧ ∀ z, z ≤ min (δ A) (δ B) → uInf2 A B z = uInf D z

/-- **Ax2.b para una pareja da un supremo** (y en particular una cota superior común). -/
theorem sup_of_ax2b {A B : 𝒞} (h : Ax2bPar A B) : ∃ E, EsSupU E A B := by
  obtain ⟨E, hE, heq⟩ := h
  obtain ⟨F, hF, hEF⟩ := prop16a E (y := max (max (δ A) (δ B)) (δ E)) (le_max_right _ _)
  have hF2 : F ∈ uSup2 A B (max (max (δ A) (δ B)) (δ E)) := by
    rw [heq _ (le_max_left _ _)]; exact ⟨hF, hEF⟩
  obtain ⟨-, hAF, hBF⟩ := mem_uSup2.1 hF2
  have hc : (orbSup2 A B).Nonempty := ⟨F, mem_orbSup2.2 ⟨hAF, hBF⟩⟩
  have hmax : max (δ A) (δ B) ≤ δ E := by
    rw [hE]; exact max_le (le_MValO hc).1 (le_MValO hc).2
  have hE2 : E ∈ uSup2 A B (δ E) := by rw [heq _ hmax]; exact ⟨rfl, prop15a E⟩
  obtain ⟨-, hAE, hBE⟩ := mem_uSup2.1 hE2
  refine ⟨E, hAE, hBE, fun X hAX hBX => ?_⟩
  have hX : X ∈ uSup2 A B (δ X) := mem_uSup2.2 ⟨rfl, hAX, hBX⟩
  rw [heq _ (max_le hAX.1 hBX.1)] at hX
  exact hX.2

/-- **Ax2.b ⟹ Ax2.0**: si una pareja cumple Ax2.b, tiene cota superior común. -/
theorem ax2b_cota {A B : 𝒞} (h : Ax2bPar A B) : (orbSup2 A B).Nonempty := by
  obtain ⟨E, hE⟩ := sup_of_ax2b h
  exact ⟨E, mem_orbSup2.2 ⟨hE.1, hE.2.1⟩⟩

/-- Con supremos, una mayor cota inferior de nivel máximo es ínfimo. -/
theorem inf_of_sups (hs : ∀ A B : 𝒞, ∃ E, EsSupU E A B) {A B : 𝒞} (hex : mExiste A B) :
    ∃ I, EsInfU I A B ∧ δ I = mVal A B := by
  obtain ⟨D, hD, hDA, hDB⟩ := prop22a hex
  refine ⟨D, ⟨hDA, hDB, fun X hXA hXB => ?_⟩, hD⟩
  obtain ⟨E, hXE, hDE, hE⟩ := hs X D
  have hEA := hE A hXA hDA
  have hEB := hE B hXB hDB
  have h1 : δ E ≤ mVal A B := (le_mVal hEA hEB).2
  have h2 : δ D ≤ δ E := hDE.1
  have hcong : D ≅ₜ E := prop13c.1 ⟨by omega, hDE⟩
  exact prop14b hXE hcong.symm

/-- **Ax2.b (para todas las parejas) ⟹ Ax2.a.** -/
theorem ax2b_ax2a (h : ∀ A B : 𝒞, Ax2bPar A B) (A B : 𝒞) : Ax2aPar A B := by
  intro hex
  obtain ⟨I, hI, hδ⟩ := inf_of_sups (fun A B => sup_of_ax2b (h A B)) hex
  refine ⟨I, hδ, fun z _ => ?_⟩
  ext C
  rw [mem_uInf2]
  constructor
  · rintro ⟨hz, hA, hB⟩; exact ⟨hz, hI.2.2 C hA hB⟩
  · rintro ⟨hz, hC⟩; exact ⟨hz, prop15c hC hI.1, prop15c hC hI.2.1⟩

/-- **Ax2O se reduce a Ax2.b**: Ax2O equivale a pedir Ax2.b para todas las parejas. -/
theorem ax2O_iff_ax2b : Ax2O 𝒞 ↔ ∀ A B : 𝒞, Ax2bPar A B := by
  constructor
  · intro h A B; exact h.ax2b A B
  · intro h
    exact ⟨fun A B => ax2b_cota (h A B), fun A B => ax2b_ax2a h A B, h⟩

theorem sup_of_ax2O [Ax2O 𝒞] (A B : 𝒞) : ∃ E, EsSupU E A B :=
  sup_of_ax2b (Ax2O.ax2b A B)

theorem inf_of_ax2O [Ax2O 𝒞] {A B : 𝒞} (hex : mExiste A B) : ∃ I, EsInfU I A B := by
  obtain ⟨I, h, -⟩ := inf_of_sups sup_of_ax2O hex
  exact ⟨I, h⟩

/-- Con Ax2O, `Ax3O` y `Ax3Orden` son lo mismo. -/
theorem ax3O_iff_ax3Orden [Ax2O 𝒞] : Ax3O 𝒞 ↔ Ax3Orden 𝒞 := by
  constructor
  · intro h
    refine ⟨fun A B hlt hAB z hz => ?_, fun A B hlt hAB w hw => ?_⟩
    · obtain ⟨C, hC, hcong⟩ := h.ax3a A B hlt hAB z hz
      obtain ⟨hδ, hAE, hCE⟩ := arriba_specO A C
      refine ⟨C, hC, prop14b hCE hcong.symm, fun X hAX hCX => ?_⟩
      obtain ⟨E, hE⟩ := sup_of_ax2O A C
      have h1 : E ≤ᵤ A ⇧ C := hE.2.2 _ hAE hCE
      have h2 : E ≅ₜ A ⇧ C := prop13c.1 ⟨by rw [← MValO_of_sup hE, hδ], h1⟩
      exact prop14a (hE.2.2 X hAX hCX) (h2.trans hcong.symm)
    · obtain ⟨D, hD, hm, hcong⟩ := h.ax3b A B hlt hAB w hw
      obtain ⟨hδ, hGB, hGD⟩ := abajo_specO hm
      refine ⟨D, hD, prop14a hGD hcong.symm, fun X hXB hXD => ?_⟩
      obtain ⟨I, hI⟩ := inf_of_ax2O hm
      have h1 : B ⇩ D ≤ᵤ I := hI.2.2 _ hGB hGD
      have h2 : B ⇩ D ≅ₜ I := prop13c.1 ⟨by rw [← mVal_of_inf hI, hδ], h1⟩
      exact prop14b (hI.2.2 X hXB hXD) (h2.symm.trans hcong.symm)
  · intro h
    refine ⟨fun A B hlt hAB z hz => ?_, fun A B hlt hAB w hw => ?_⟩
    · obtain ⟨C, hC, hCB, hlub⟩ := h.ax3a A B hlt hAB z hz
      obtain ⟨hδ, hAE, hCE⟩ := arriba_specO A C
      have h1 : B ≤ᵤ A ⇧ C := hlub _ hAE hCE
      have h2 : δ (A ⇧ C) ≤ δ B := hδ ▸ MValO_le hAB hCB
      exact ⟨C, hC, prop13c.1 ⟨le_antisymm h1.1 h2, h1⟩⟩
    · obtain ⟨D, hD, hAD, hglb⟩ := h.ax3b A B hlt hAB w hw
      have hm : mExiste B D := prop22c hAB hAD
      obtain ⟨hδ, hGB, hGD⟩ := abajo_specO hm
      have h1 : B ⇩ D ≤ᵤ A := hglb _ hGB hGD
      have h2 : δ A ≤ δ (B ⇩ D) := hδ ▸ (le_mVal hAB hAD).2
      exact ⟨D, hD, hm, (prop13c.1 ⟨le_antisymm h1.1 h2, h1⟩).symm⟩

/-! ## Ax4 con supremos e ínfimos -/

theorem modularO_of_sup_inf [Ax2O 𝒞] [ModularO 𝒞] {A B E I : 𝒞} (hE : EsSupU E A B)
    (hI : EsInfU I A B) : δ E + δ I = δ A + δ B := by
  have := ModularO.modular A B (prop22c hI.1 hI.2.1)
  rw [MValO_of_sup hE, mVal_of_inf hI] at this
  omega

/-- Ax4 a partir de supremos e ínfimos con la ley de niveles. -/
theorem modularO_of (h : ∀ A B E I : 𝒞, EsSupU E A B → EsInfU I A B → δ E + δ I = δ A + δ B)
    (hs : ∀ A B : 𝒞, ∃ E, EsSupU E A B)
    (hi : ∀ A B : 𝒞, mExiste A B → ∃ I, EsInfU I A B) : ModularO 𝒞 where
  modular A B hex := by
    obtain ⟨E, hE⟩ := hs A B
    obtain ⟨I, hI⟩ := hi A B hex
    have := h A B E I hE hI
    rw [MValO_of_sup hE, mVal_of_inf hI]; omega

/-! ## El axioma de dirección en tres partes -/

/-- **Ax5.i**: toda pareja sin `m` tiene un par paralelo debajo (`d(A,B)` está definido). -/
def Ax5i (𝒞 : Type*) [EstructuraConglomerado 𝒞] : Prop :=
  ∀ A B : 𝒞, ¬ mExiste A B → (dirSet A B).Nonempty

/-- **Ax5.ii**: con `m`, la dirección común es `m`. -/
def Ax5ii (𝒞 : Type*) [EstructuraConglomerado 𝒞] : Prop :=
  ∀ A B : 𝒞, mExiste A B → dComun A B = mVal A B

/-- **Ax5.iii**, solo donde `d(A,B)` está definido: sin `m`, `M = δA + δB − d + 1`. -/
def Ax5iii (𝒞 : Type*) [EstructuraConglomerado 𝒞] : Prop :=
  ∀ A B : 𝒞, ¬ mExiste A B → (dirSet A B).Nonempty →
    MValO A B = δ A + δ B - dComun A B + 1

theorem mVal_mem_dirSet' {A B : 𝒞} (hex : mExiste A B) : mVal A B ∈ dirSet A B := by
  obtain ⟨D, hD, hDA, hDB⟩ := prop22a hex
  exact ⟨D, D, hDA, hDB, paraleloO_refl D, hD⟩

/-- **El axioma de dirección es exactamente (i) + (ii) + (iii).** (Para parejas con `m` la parte
«existe» es automática.) -/
theorem axDireccion_iff : AxDireccion 𝒞 ↔ Ax5i 𝒞 ∧ Ax5ii 𝒞 ∧ Ax5iii 𝒞 := by
  constructor
  · intro h
    exact ⟨fun A B _ => h.existe A B, h.con_m, fun A B hn _ => h.sin_m A B hn⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun A B => ?_, h2, fun A B hn => h3 A B hn (h1 A B hn)⟩
    by_cases hex : mExiste A B
    · exact ⟨_, mVal_mem_dirSet' hex⟩
    · exact h1 A B hex

theorem mExiste_comm {A B : 𝒞} : mExiste A B ↔ mExiste B A := (obs4_10O A B).1

theorem MValO_comm (A B : 𝒞) : MValO A B = MValO B A := (obs4_10O A B).2.2

/-- Paso clave: un par paralelo disjunto `C u A`, `D u B` con `D` fuera de `A` da un `J` debajo
de `B`, encima de `D` y de todas las cotas inferiores comunes, con `δJ + M(A,B) = δA + δB + 1`;
y si `A` y `B` no tienen `m`, `δJ` es nivel de un par paralelo. -/
theorem paso [Ax2O 𝒞] [ModularO 𝒞] {A B C D : 𝒞} (hCA : C ≤ᵤ A) (hDB : D ≤ᵤ B)
    (hδ : δ C = δ D) (hn : ¬ mExiste C D) (hM : MValO C D = δ C + 1) (hDA : ¬ D ≤ᵤ A) :
    ∃ J, D ≤ᵤ J ∧ J ≤ᵤ B ∧ (∀ X, X ≤ᵤ A → X ≤ᵤ B → X ≤ᵤ J) ∧
      δ J + MValO A B = δ A + δ B + 1 ∧ (¬ mExiste A B → δ J ∈ dirSet A B) := by
  obtain ⟨E, hE⟩ := sup_of_ax2O C D
  have hEδ : δ E = δ C + 1 := by rw [← MValO_of_sup hE, hM]
  -- `G = E ∧ A` está en el nivel de `C`.
  obtain ⟨G, hG⟩ := inf_of_ax2O (prop22c hE.1 hCA)
  have hCG : C ≤ᵤ G := hG.2.2 C hE.1 hCA
  have hGδ : δ G = δ C := by
    have h1 := hCG.1
    have h2 := hG.1.1
    by_contra hne
    have hGE : G ≅ₜ E := prop13c.1 ⟨by omega, hG.1⟩
    exact hDA (prop15c hE.2.1 (prop14a hG.2.1 hGE))
  -- `A' = A ∨ E` está un nivel arriba de `A`.
  obtain ⟨A', hA'⟩ := sup_of_ax2O A E
  have hA'δ : δ A' = δ A + 1 := by
    have := modularO_of_sup_inf hA' hG.symm; omega
  have hDA' : D ≤ᵤ A' := prop15c hE.2.1 hA'.2.1
  have hCA' : C ≤ᵤ A' := prop15c hCA hA'.1
  obtain ⟨J, hJ⟩ := inf_of_ax2O (prop22c hDA' hDB)
  obtain ⟨S, hS⟩ := sup_of_ax2O A B
  obtain ⟨S', hS'⟩ := sup_of_ax2O A' B
  have hSS' : δ S = δ S' := by
    have h1 : S ≤ᵤ S' := hS.2.2 _ (prop15c hA'.1 hS'.1) hS'.2.1
    have hES : E ≤ᵤ S := hE.2.2 _ (prop15c hCA hS.1) (prop15c hDB hS.2.1)
    have h2 : S' ≤ᵤ S := hS'.2.2 _ (hA'.2.2 _ hS.1 hES) hS.2.1
    exact le_antisymm h1.1 h2.1
  have hJδ : δ J + MValO A B = δ A + δ B + 1 := by
    have := modularO_of_sup_inf hS' hJ
    rw [MValO_of_sup hS]; omega
  have hDJ : D ≤ᵤ J := hJ.2.2 D hDA' hDB
  refine ⟨J, hDJ, hJ.2.1, fun X hXA hXB => hJ.2.2 X (prop15c hXA hA'.1) hXB, hJδ, fun hnAB => ?_⟩
  -- Parte (b): un par paralelo en el nivel de `J`.
  have hJA' : J ≤ᵤ A' := hJ.1
  obtain ⟨H, hH⟩ := inf_of_ax2O (prop22c hDJ hE.2.1)
  have hDH : D ≤ᵤ H := hH.2.2 D hDJ hE.2.1
  have hHδ : δ H = δ C := by
    have h1 := hDH.1
    have h2 := hH.2.1.1
    by_contra hne
    have hHE : H ≅ₜ E := prop13c.1 ⟨by omega, hH.2.1⟩
    have hEJ : E ≤ᵤ J := prop14a hH.1 hHE
    exact hnAB (prop22c hCA (prop15c (prop15c hE.1 hEJ) hJ.2.1))
  obtain ⟨K, hK⟩ := sup_of_ax2O J E
  have hKδ : δ K = δ J + 1 := by
    have := modularO_of_sup_inf hK hH; omega
  have hKA' : K ≤ᵤ A' := hK.2.2 _ hJA' hA'.2.1
  have hCK : C ≤ᵤ K := prop15c hE.1 hK.2.1
  obtain ⟨C', hC'⟩ := inf_of_ax2O (prop22c hCK hCA)
  obtain ⟨T, hT⟩ := sup_of_ax2O K A
  have hTA' : T ≤ᵤ A' := hT.2.2 _ hKA' hA'.1
  have hTδ : δ T = δ A + 1 := by
    have h1 := hT.2.1.1
    have h2 := hTA'.1
    by_contra hne
    have hTA : T ≅ₜ A := prop13c.1 ⟨by omega, hT.2.1⟩ |>.symm
    have hKA : K ≤ᵤ A := prop14b hT.1 hTA
    exact hnAB (prop22c (prop15c hK.1 hKA) hJ.2.1)
  have hC'δ : δ C' = δ J := by
    have := modularO_of_sup_inf hT hC'; omega
  have hnC'J : ¬ mExiste C' J := by
    rintro ⟨X, hX⟩
    obtain ⟨h1, h2⟩ := mem_orbInf2.1 hX
    exact hnAB (prop22c (prop15c h1 hC'.2.1) (prop15c h2 hJ.2.1))
  obtain ⟨U, hU⟩ := sup_of_ax2O C' J
  have hUδ : δ U = δ J + 1 := by
    have hUK : U ≤ᵤ K := hU.2.2 _ hC'.1 hK.1
    have h1 := hU.2.1.1
    have h2 := hUK.1
    by_contra hne
    have hUJ : U ≅ₜ J := prop13c.1 ⟨by omega, hU.2.1⟩ |>.symm
    exact hnC'J (prop22c (prop15a C') (prop14b hU.1 hUJ))
  refine ⟨C', J, hC'.2.1, hJ.2.1, ⟨hC'δ, Or.inr ⟨hnC'J, ?_⟩⟩, hC'δ⟩
  rw [MValO_of_sup hU, hUδ, hC'δ]

/-- Lado del argumento de Ax5.ii: las cotas inferiores comunes de `A` y `B` quedan debajo de `D`. -/
theorem lado_ii [Ax2O 𝒞] [ModularO 𝒞] {A B C D : 𝒞} (hCA : C ≤ᵤ A) (hDB : D ≤ᵤ B)
    (hδ : δ C = δ D) (hn : ¬ mExiste C D) (hM : MValO C D = δ C + 1) (hex : mExiste A B)
    (hlt : mVal A B < δ C) : ∀ X, X ≤ᵤ A → X ≤ᵤ B → X ≤ᵤ D := by
  have hDA : ¬ D ≤ᵤ A := fun h => by
    have := (le_mVal h hDB).2; omega
  obtain ⟨J, hDJ, -, hX, hJδ, -⟩ := paso hCA hDB hδ hn hM hDA
  have hmod := ModularO.modular A B hex
  have h1 := hDJ.1
  have hDJc : D ≅ₜ J := prop13c.1 ⟨by omega, hDJ⟩
  exact fun X hXA hXB => prop14b (hX X hXA hXB) hDJc.symm

/-- **Ax2O + Ax4 ⟹ Ax5.ii.** -/
theorem ax5ii_de [Ax2O 𝒞] [ModularO 𝒞] : Ax5ii 𝒞 := by
  intro A B hex
  refine IsGreatest.csSup_eq ⟨mVal_mem_dirSet' hex, fun z hz => ?_⟩
  obtain ⟨C, D, hCA, hDB, ⟨hδ, hc | ⟨hn, hM⟩⟩, rfl⟩ := hz
  · exact (le_mVal hCA (prop14a hDB hc.symm)).2
  · by_contra hlt
    push Not at hlt
    obtain ⟨I, hI, hIA, hIB⟩ := prop22a hex
    have hID := lado_ii hCA hDB hδ hn hM hex hlt I hIA hIB
    have hM' : MValO D C = δ D + 1 := by rw [MValO_comm, hM, hδ]
    have hn' : ¬ mExiste D C := fun h => hn (mExiste_comm.1 h)
    have hlt' : mVal B A < δ D := by rw [← (obs4_10O A B).2.1, ← hδ]; exact hlt
    have hIC := lado_ii hDB hCA hδ.symm hn' hM' (mExiste_comm.1 hex) hlt' I hIB hIA
    exact hn (prop22c hIC hID)

/-- **Ax2O + Ax4 ⟹ Ax5.iii** (donde `d(A,B)` está definido). -/
theorem ax5iii_de [Ax2O 𝒞] [ModularO 𝒞] : Ax5iii 𝒞 := by
  intro A B hnAB hne
  -- Cada par paralelo da el mismo valor `v` como cota y como elemento de `dirSet`.
  have key : ∀ z ∈ dirSet A B, z ≤ δ A + δ B + 1 - MValO A B ∧
      δ A + δ B + 1 - MValO A B ∈ dirSet A B := by
    rintro z ⟨C, D, hCA, hDB, ⟨hδ, hc | ⟨hn, hM⟩⟩, rfl⟩
    · exact absurd (prop22c hCA (prop14a hDB hc.symm)) hnAB
    · have hDA : ¬ D ≤ᵤ A := fun h => hnAB (prop22c h hDB)
      obtain ⟨J, hDJ, -, -, hJδ, hmem⟩ := paso hCA hDB hδ hn hM hDA
      have h1 := hDJ.1
      refine ⟨by omega, ?_⟩
      have := hmem hnAB
      rwa [show δ J = δ A + δ B + 1 - MValO A B by omega] at this
  obtain ⟨z, hz⟩ := hne
  have hd : dComun A B = δ A + δ B + 1 - MValO A B :=
    IsGreatest.csSup_eq ⟨(key z hz).2, fun w hw => (key w hw).1⟩
  rw [hd]; ring

/-- **Con Ax2 y Ax4, el axioma de dirección se reduce a su parte (i).** -/
theorem axDireccion_iff_ax5i [Ax2O 𝒞] [ModularO 𝒞] : AxDireccion 𝒞 ↔ Ax5i 𝒞 :=
  ⟨fun h => (axDireccion_iff.1 h).1, fun h => axDireccion_iff.2 ⟨h, ax5ii_de, ax5iii_de⟩⟩

end EstructuraConglomerado

end Dimz
