import Dimz.Seccion3

/-!
# Dimensiones en ℤ, Sección 4: Axiomas de incidencia (`m`, `M` y Ax2)

Formalización de la Sección 4 de *Dimensiones en ℤ* v6.1 (líneas 800 a 1150 del .tex).

## Decisiones de representación

* `δ(X)` (Definición 13) es la imagen `δ '' X` de Mathlib.
* "`∃ m(A,B)`" es el predicado `mExiste A B` (la órbita inferior común no es vacía).
  El entero `m(A,B)` es `mVal A B := sSup (δ '' u_*(A,B))`; solo tiene sentido cuando
  `mExiste A B`, y todos los enunciados lo usan bajo esa hipótesis.
* `M(A,B)` es `MVal A B`, definido por casos como en la Definición 14.
* **Ax2** se formaliza en tres versiones:
  - `Ax2Original`: tal como está en el texto (l. 926), con `⊂`.
  - `Ax2Reforzado`: Ax2.b pide además `A u E` y `B u E` (elección del 15 de diciembre de 2026).
  - `Ax2`: el texto con `=` en lugar de `⊂` en a) y b). Es la versión adoptada el
    16 de diciembre de 2026; equivale a `Ax2Reforzado` (`ax2_iff_reforzado`) e implica
    `Ax2Original`.

## Hallazgos

* Con `Ax2Original` no se puede probar la Proposición 21.b (ver el contraejemplo en
  `Dimz/Modelos34.lean`). Con `Ax2` sí (`prop21b`).
* Varias proposiciones no necesitan Ax2: 23, 24.a, 25 y las observaciones 4.6 a 4.10.
  Las cotas inferiores de `M` (parte de 21.b, 24.b, 26, 27, 28) solo usan la inclusión
  de Ax2.b, es decir `Ax2Original`.
* El `D` de Ax2.a cumple automáticamente `DuA` y `DuB` (`ax2a_cota`), así que la versión
  original de Ax2.a no necesita refuerzo.
* La hipótesis `z ≥ {x,y}` de la Proposición 24 y `M(A,B) ≤ z` de la 26.b no se usan.
-/

set_option linter.style.show false
set_option linter.style.numericProjections false

namespace Dimz

namespace EstructuraConglomerado

open Conglomerado

variable {𝒞 : Type*} [EstructuraConglomerado 𝒞]

/-! ## Definición 13 y Proposiciones 17 y 18 -/

/-- **Definición 13** (l. 808). `δ(X) = {w ∈ ℤ : ∃ A ∈ X, δ(A) = w}`. -/
abbrev deltaIm (X : Set 𝒞) : Set ℤ := δ '' X

/-- **Observación** tras la Definición 13 (l. 814). `X = ∅ ⟺ δ(X) = ∅`. -/
theorem obs4_vacio (X : Set 𝒞) : X = ∅ ↔ deltaIm X = ∅ := Set.image_eq_empty.symm

/-- **Proposición 17.a** (l. 830). Todo nivel de `u_*(A_0,…,A_n)` está por debajo de
cada `δ(A_i)`, es decir, de su mínimo. -/
theorem prop17a {n : ℕ} (A : Fin (n + 1) → 𝒞) :
    ∀ z ∈ deltaIm (orbInfF A), ∀ i, z ≤ δ (A i) := by
  rintro _ ⟨C, hC, rfl⟩ i
  obtain ⟨w, hw⟩ := Set.mem_iUnion.1 hC
  exact (Set.mem_iInter.1 hw i).2.1

/-- **Proposición 17.b** (l. 831). Todo nivel de `u^*(A_0,…,A_n)` está por encima de
cada `δ(A_i)`, es decir, de su máximo. -/
theorem prop17b {n : ℕ} (A : Fin (n + 1) → 𝒞) :
    ∀ z ∈ deltaIm (orbSupF A), ∀ i, δ (A i) ≤ z := by
  rintro _ ⟨C, hC, rfl⟩ i
  obtain ⟨w, hw⟩ := Set.mem_iUnion.1 hC
  exact (Set.mem_iInter.1 hw i).2.1

/-- **Proposición 18** (l. 852). Si `δ(u_*(A_0,…,A_n)) ≠ ∅`, tiene máximo. -/
theorem prop18 {n : ℕ} (A : Fin (n + 1) → 𝒞) (h : (deltaIm (orbInfF A)).Nonempty) :
    ∃ m, IsGreatest (deltaIm (orbInfF A)) m := by
  have hb : BddAbove (deltaIm (orbInfF A)) := ⟨δ (A 0), fun z hz => prop17a A z hz 0⟩
  exact ⟨sSup _, Int.csSup_mem h hb, fun _ hz => le_csSup hb hz⟩

/-- Versión dual de la Proposición 18 (no está en el texto): si `δ(u^*(A_0,…,A_n)) ≠ ∅`,
tiene mínimo. -/
theorem prop18_dual {n : ℕ} (A : Fin (n + 1) → 𝒞) (h : (deltaIm (orbSupF A)).Nonempty) :
    ∃ M, IsLeast (deltaIm (orbSupF A)) M := by
  have hb : BddBelow (deltaIm (orbSupF A)) := ⟨δ (A 0), fun z hz => prop17b A z hz 0⟩
  exact ⟨sInf _, Int.csInf_mem h hb, fun _ hz => csInf_le hb hz⟩

/-! ## Definición 14: `m` y `M` -/

/-- "`∃ m(A,B)`": `δ(u_*(A,B)) ≠ ∅`, equivalentemente `u_*(A,B) ≠ ∅`. -/
def mExiste (A B : 𝒞) : Prop := (orbInf2 A B).Nonempty

/-- **Definición 14.a** (l. 873). `m(A,B) = max δ(u_*(A,B))`. Solo tiene sentido cuando
`mExiste A B`; fuera de ese caso es `sSup ∅ = 0`, valor que ningún enunciado usa. -/
noncomputable def mVal (A B : 𝒞) : ℤ := sSup (deltaIm (orbInf2 A B))

open Classical in
/-- **Definición 14** (l. 873). `M(A,B) = δA + δB − m(A,B)` si existe `m(A,B)`;
`M(A,B) = max{δA, δB} + 1` si no. -/
noncomputable def MVal (A B : 𝒞) : ℤ :=
  if mExiste A B then δ A + δ B - mVal A B else max (δ A) (δ B) + 1

theorem bddAbove_orbInf2 (A B : 𝒞) : BddAbove (deltaIm (orbInf2 A B)) := by
  refine ⟨min (δ A) (δ B), ?_⟩
  rintro _ ⟨C, hC, rfl⟩
  rw [mem_orbInf2] at hC
  exact le_min hC.1.1 hC.2.1

/-- `m(A,B)` es el máximo de `δ(u_*(A,B))`. -/
theorem mVal_isGreatest {A B : 𝒞} (h : mExiste A B) :
    IsGreatest (deltaIm (orbInf2 A B)) (mVal A B) :=
  ⟨Int.csSup_mem (h.image δ) (bddAbove_orbInf2 A B),
    fun _ hz => le_csSup (bddAbove_orbInf2 A B) hz⟩

/-- Toda cota inferior común `C` de `A` y `B` está en un nivel `≤ m(A,B)`. -/
theorem le_mVal {A B C : 𝒞} (hA : C ≤ᵤ A) (hB : C ≤ᵤ B) :
    mExiste A B ∧ δ C ≤ mVal A B := by
  have hC : C ∈ orbInf2 A B := mem_orbInf2.2 ⟨hA, hB⟩
  exact ⟨⟨C, hC⟩, (mVal_isGreatest ⟨C, hC⟩).2 ⟨C, hC, rfl⟩⟩

/-- **Proposición 22.a** (l. 1006). Si existe `m(A,B)`, hay `D ∈ [m(A,B)]` con
`DuA ∧ DuB`. No usa Ax2. -/
theorem prop22a {A B : 𝒞} (h : mExiste A B) :
    ∃ D : 𝒞, δ D = mVal A B ∧ D ≤ᵤ A ∧ D ≤ᵤ B := by
  obtain ⟨D, hD, hδ⟩ := (mVal_isGreatest h).1
  exact ⟨D, hδ, mem_orbInf2.1 hD⟩

/-- **Proposición 22.c** (l. 1008). Si hay una cota inferior común, existe `m(A,B)`. -/
theorem prop22c {A B C : 𝒞} (hA : C ≤ᵤ A) (hB : C ≤ᵤ B) : mExiste A B := (le_mVal hA hB).1

/-- **Proposición 19** (l. 890). `∃ m(A,B) ⟺ u_*(A,B) ≠ ∅ ⟺ δ(u_*(A,B)) ≠ ∅`. -/
theorem prop19 (A B : 𝒞) :
    (mExiste A B ↔ (orbInf2 A B).Nonempty) ∧
      ((orbInf2 A B).Nonempty ↔ (deltaIm (orbInf2 A B)).Nonempty) :=
  ⟨Iff.rfl, Set.image_nonempty.symm⟩

/-- **Proposición 20.a** (l. 915). Si no existe `m(A,B)`, `M(A,B) = max{x,y} + 1`. -/
theorem prop20a {A B : 𝒞} (h : ¬ mExiste A B) : MVal A B = max (δ A) (δ B) + 1 := by
  simp [MVal, h]

/-- **Proposición 20.b** (l. 916). Si existe `m(A,B)`, `M(A,B) = x + y − m(A,B)`. -/
theorem prop20b {A B : 𝒞} (h : mExiste A B) : MVal A B = δ A + δ B - mVal A B := by
  simp [MVal, h]

/-- `m(A,B) ≤ min{δA, δB}` (parte de la Obs 4.4). -/
theorem mVal_le {A B : 𝒞} (h : mExiste A B) : mVal A B ≤ δ A ∧ mVal A B ≤ δ B := by
  obtain ⟨D, hD, hA, hB⟩ := prop22a h
  rw [← hD]
  exact ⟨hA.1, hB.1⟩

/-- `max{δA, δB} ≤ M(A,B)` (parte de la Obs 4.4). No usa Ax2. -/
theorem le_MVal (A B : 𝒞) : δ A ≤ MVal A B ∧ δ B ≤ MVal A B := by
  by_cases h : mExiste A B
  · rw [prop20b h]
    have := mVal_le h
    omega
  · rw [prop20a h]
    exact ⟨by have := le_max_left (δ A) (δ B); omega,
      by have := le_max_right (δ A) (δ B); omega⟩

/-! ## Simetría (Obs 4.10) -/

theorem orbInf2_comm (A B : 𝒞) : orbInf2 A B = orbInf2 B A := by
  ext C; simp only [mem_orbInf2]; exact And.comm

theorem orbSup2_comm (A B : 𝒞) : orbSup2 A B = orbSup2 B A := by
  ext C; simp only [mem_orbSup2]; exact And.comm

/-- **Obs 4.10** (l. 994). `m(A,B) = m(B,A)` y `M(A,B) = M(B,A)`. -/
theorem obs4_10 (A B : 𝒞) :
    (mExiste A B ↔ mExiste B A) ∧ mVal A B = mVal B A ∧ MVal A B = MVal B A := by
  have h := orbInf2_comm A B
  refine ⟨by rw [mExiste, mExiste, h], by rw [mVal, mVal, h], ?_⟩
  unfold MVal
  rw [show mExiste A B = mExiste B A by rw [mExiste, mExiste, h],
    show mVal A B = mVal B A by rw [mVal, mVal, h], max_comm, add_comm (δ A)]

/-! ## Axioma 2 -/

/-- **Ax2 tal como está en el texto** (l. 926). -/
class Ax2Original (𝒞 : Type*) [EstructuraConglomerado 𝒞] : Prop where
  /-- Ax2.a. -/
  ax2a : ∀ A B : 𝒞, mExiste A B → ∃ D : 𝒞, δ D = mVal A B ∧
    ∀ z, z ≤ min (δ A) (δ B) → uInf2 A B z ⊆ uInf D z
  /-- Ax2.b. -/
  ax2b : ∀ A B : 𝒞, ∃ E : 𝒞, δ E = MVal A B ∧
    ∀ z, max (δ A) (δ B) ≤ z → uSup2 A B z ⊆ uSup E z

/-! ### Igualdad frente a inclusión

Para cualquier `E`, pedir `AuE`, `BuE` y la inclusión de Ax2.b equivale a pedir la igualdad
`u^*(A,B) = u^*(E)` (nivel por nivel o como órbitas). No usa Ax1 ni Ax2. -/

/-- Inclusión con `AuE ∧ BuE` ⟺ igualdad de niveles en todo `z`. -/
theorem reforzado_iff_niveles (A B E : 𝒞) :
    (A ≤ᵤ E ∧ B ≤ᵤ E ∧ ∀ z, max (δ A) (δ B) ≤ z → uSup2 A B z ⊆ uSup E z) ↔
      ∀ z, uSup2 A B z = uSup E z := by
  constructor
  · rintro ⟨hA, hB, hinc⟩ z
    ext C
    rw [mem_uSup2]
    constructor
    · rintro ⟨hz, hAC, hBC⟩
      exact ⟨hz, ((hinc z (by rw [← hz]; exact max_le hAC.1 hBC.1))
        (mem_uSup2.2 ⟨hz, hAC, hBC⟩)).2⟩
    · rintro ⟨hz, hEC⟩
      exact ⟨hz, prop15c hA hEC, prop15c hB hEC⟩
  · intro h
    have hE : E ∈ uSup2 A B (δ E) := by
      rw [h]
      exact ⟨rfl, prop15a E⟩
    obtain ⟨-, hA, hB⟩ := mem_uSup2.1 hE
    exact ⟨hA, hB, fun z _ => (h z).le⟩

/-- Inclusión con `AuE ∧ BuE` ⟺ igualdad de órbitas superiores `u^*(A,B) = u^*(E)`. -/
theorem reforzado_iff_orbitas (A B E : 𝒞) :
    (A ≤ᵤ E ∧ B ≤ᵤ E ∧ ∀ z, max (δ A) (δ B) ≤ z → uSup2 A B z ⊆ uSup E z) ↔
      orbSup2 A B = orbSup E := by
  rw [reforzado_iff_niveles]
  constructor
  · intro h
    ext C
    simp only [orbSup2, orbSup, Set.mem_iUnion, h]
  · intro h z
    ext C
    rw [mem_uSup2]
    have hC := Set.ext_iff.1 h C
    rw [mem_orbSup2, mem_orbSup] at hC
    constructor
    · rintro ⟨hz, hAC, hBC⟩
      exact ⟨hz, hC.1 ⟨hAC, hBC⟩⟩
    · rintro ⟨hz, hEC⟩
      exact ⟨hz, hC.2 hEC⟩

/-- Con `δE ≥ max{δA,δB}`, basta la igualdad en los niveles `z ≥ max{δA,δB}`: es el
enunciado de Ax2.b con `=`. -/
theorem reforzado_iff_niveles_sup (A B E : 𝒞) (hE : max (δ A) (δ B) ≤ δ E) :
    (A ≤ᵤ E ∧ B ≤ᵤ E ∧ ∀ z, max (δ A) (δ B) ≤ z → uSup2 A B z ⊆ uSup E z) ↔
      ∀ z, max (δ A) (δ B) ≤ z → uSup2 A B z = uSup E z := by
  constructor
  · intro h z _
    exact (reforzado_iff_niveles A B E).1 h z
  · intro h
    have hmem : E ∈ uSup2 A B (δ E) := by
      rw [h _ hE]
      exact ⟨rfl, prop15a E⟩
    obtain ⟨-, hA, hB⟩ := mem_uSup2.1 hmem
    exact ⟨hA, hB, fun z hz => (h z hz).le⟩

/-- **Ax2 con Ax2.b reforzado** (versión elegida el 15 de diciembre de 2026): el objeto
`E ∈ [M(A,B)]` cumple además `AuE` y `BuE`. Se conserva como registro; es equivalente a `Ax2`
(`ax2_iff_reforzado`). -/
class Ax2Reforzado (𝒞 : Type*) [EstructuraConglomerado 𝒞] : Prop where
  /-- Ax2.a (igual que en el texto). -/
  ax2a : ∀ A B : 𝒞, mExiste A B → ∃ D : 𝒞, δ D = mVal A B ∧
    ∀ z, z ≤ min (δ A) (δ B) → uInf2 A B z ⊆ uInf D z
  /-- Ax2.b reforzado. -/
  ax2b : ∀ A B : 𝒞, ∃ E : 𝒞, δ E = MVal A B ∧ A ≤ᵤ E ∧ B ≤ᵤ E ∧
    ∀ z, max (δ A) (δ B) ≤ z → uSup2 A B z ⊆ uSup E z

/-- **Axioma 2 (con igualdades)**, versión adoptada el 16 de diciembre de 2026:
el texto de la l. 926 con `=` en lugar de `⊂` en a) y b).

* a) Si `∃ m(A,B)`, existe `D ∈ [m(A,B)]` con `u_*(A,B)_z = u_*(D)_z` para `z ≤ min{δA,δB}`.
* b) Existe `E ∈ [M(A,B)]` con `u^*(A,B)_z = u^*(E)_z` para `z ≥ max{δA,δB}`. -/
class Ax2 (𝒞 : Type*) [EstructuraConglomerado 𝒞] : Prop where
  /-- Ax2.a con igualdad. -/
  ax2a : ∀ A B : 𝒞, mExiste A B → ∃ D : 𝒞, δ D = mVal A B ∧
    ∀ z, z ≤ min (δ A) (δ B) → uInf2 A B z = uInf D z
  /-- Ax2.b con igualdad. -/
  ax2b : ∀ A B : 𝒞, ∃ E : 𝒞, δ E = MVal A B ∧
    ∀ z, max (δ A) (δ B) ≤ z → uSup2 A B z = uSup E z

/-- Ax2 (con igualdades) implica el Ax2 del texto. -/
instance (priority := 100) Ax2.toAx2Original [Ax2 𝒞] : Ax2Original 𝒞 where
  ax2a A B h := by
    obtain ⟨D, hD, heq⟩ := Ax2.ax2a A B h
    exact ⟨D, hD, fun z hz => (heq z hz).le⟩
  ax2b A B := by
    obtain ⟨E, hE, heq⟩ := Ax2.ax2b A B
    exact ⟨E, hE, fun z hz => (heq z hz).le⟩

/-- El reforzado implica el Ax2 del texto. -/
instance (priority := 100) Ax2Reforzado.toAx2Original [Ax2Reforzado 𝒞] : Ax2Original 𝒞 where
  ax2a := Ax2Reforzado.ax2a
  ax2b A B := by
    obtain ⟨E, h₁, -, -, h₄⟩ := Ax2Reforzado.ax2b A B
    exact ⟨E, h₁, h₄⟩

/-- El `D` de Ax2.a cumple automáticamente `DuA` y `DuB`, sin reforzar Ax2.a. -/
theorem ax2a_cota [Ax2Original 𝒞] {A B : 𝒞} (h : mExiste A B) :
    ∃ D : 𝒞, δ D = mVal A B ∧ D ≤ᵤ A ∧ D ≤ᵤ B ∧
      ∀ z, z ≤ min (δ A) (δ B) → uInf2 A B z ⊆ uInf D z := by
  obtain ⟨D, hD, hinc⟩ := Ax2Original.ax2a A B h
  obtain ⟨D', hD', hA, hB⟩ := prop22a h
  have hle := mVal_le h
  have hmem : D' ∈ uInf2 A B (mVal A B) := mem_uInf2.2 ⟨hD', hA, hB⟩
  have hD'D : D' ≤ᵤ D := (hinc _ (le_min hle.1 hle.2) hmem).2
  have hcong : D' ≅ₜ D := prop13c.1 ⟨hD'.trans hD.symm, hD'D⟩
  exact ⟨D, hD, prop14a hA hcong, prop14a hB hcong, hinc⟩

/-- En Ax2.a, la inclusión del texto ya implica la igualdad: `m(A,B)` se define por el orden. -/
theorem ax2a_igualdad [Ax2Original 𝒞] {A B : 𝒞} (h : mExiste A B) :
    ∃ D : 𝒞, δ D = mVal A B ∧ ∀ z, z ≤ min (δ A) (δ B) → uInf2 A B z = uInf D z := by
  obtain ⟨D, hD, hDA, hDB, hinc⟩ := ax2a_cota h
  refine ⟨D, hD, fun z hz => Set.Subset.antisymm (hinc z hz) ?_⟩
  rintro C ⟨hCz, hCD⟩
  exact mem_uInf2.2 ⟨hCz, prop15c hCD hDA, prop15c hCD hDB⟩

/-- Con Ax2, el `E` de Ax2.b cumple `AuE`, `BuE` y la inclusión (forma reforzada). -/
theorem Ax2.ax2b_reforzado [Ax2 𝒞] (A B : 𝒞) : ∃ E : 𝒞, δ E = MVal A B ∧ A ≤ᵤ E ∧ B ≤ᵤ E ∧
    ∀ z, max (δ A) (δ B) ≤ z → uSup2 A B z ⊆ uSup E z := by
  obtain ⟨E, hE, heq⟩ := Ax2.ax2b A B
  have hmax : max (δ A) (δ B) ≤ δ E := by
    rw [hE]; exact max_le (le_MVal A B).1 (le_MVal A B).2
  exact ⟨E, hE, (reforzado_iff_niveles_sup A B E hmax).2 heq⟩

/-- **Ax2 con igualdades ⟺ Ax2 reforzado.** Ninguna es más general que la otra. -/
theorem ax2_iff_reforzado : Ax2 𝒞 ↔ Ax2Reforzado 𝒞 := by
  constructor
  · intro h
    exact ⟨Ax2Original.ax2a, Ax2.ax2b_reforzado⟩
  · intro h
    refine ⟨fun A B hm => ax2a_igualdad hm, fun A B => ?_⟩
    obtain ⟨E, hE, hA, hB, hinc⟩ := h.ax2b A B
    have hmax : max (δ A) (δ B) ≤ δ E := by
      rw [hE]; exact max_le (le_MVal A B).1 (le_MVal A B).2
    exact ⟨E, hE, (reforzado_iff_niveles_sup A B E hmax).1 ⟨hA, hB, hinc⟩⟩

/-- Con Ax2, el `E` de Ax2.b representa toda la órbita superior común: `u^*(A,B) = u^*(E)`. -/
theorem ax2_orbitas [Ax2 𝒞] (A B : 𝒞) :
    ∃ E : 𝒞, δ E = MVal A B ∧ orbSup2 A B = orbSup E := by
  obtain ⟨E, hE, hA, hB, hinc⟩ := Ax2.ax2b_reforzado A B
  exact ⟨E, hE, (reforzado_iff_orbitas A B E).1 ⟨hA, hB, hinc⟩⟩

/-- Cota de `M`: si `C` es cota superior común de `A` y `B`, `M(A,B) ≤ δ(C)`.
Solo usa la inclusión de Ax2.b (versión original). -/
theorem MVal_le_of_cota [Ax2Original 𝒞] {A B C : 𝒞} (hA : A ≤ᵤ C) (hB : B ≤ᵤ C) :
    MVal A B ≤ δ C := by
  obtain ⟨E, hE, hinc⟩ := Ax2Original.ax2b A B
  have hmem : C ∈ uSup2 A B (δ C) := mem_uSup2.2 ⟨rfl, hA, hB⟩
  have := (hinc _ (max_le hA.1 hB.1) hmem).2
  rw [← hE]
  exact this.1

/-- **Proposición 22.b** (l. 1007). Existe `C ∈ [M(A,B)]` con `AuC ∧ BuC`. Usa el Ax2.b
reforzado. -/
theorem prop22b [Ax2 𝒞] (A B : 𝒞) : ∃ C : 𝒞, δ C = MVal A B ∧ A ≤ᵤ C ∧ B ≤ᵤ C := by
  obtain ⟨E, hE, hA, hB, -⟩ := Ax2.ax2b_reforzado A B
  exact ⟨E, hE, hA, hB⟩

/-! ## Proposición 21 y Obs 4.1 -/

/-- **Proposición 21.a** (l. 934). Si existe `m(A,B)`,
`m(A,B) = max{w ≤ min{δA,δB} : u_*(A,B)_w ≠ ∅}`. No usa Ax2. -/
theorem prop21a {A B : 𝒞} (h : mExiste A B) :
    IsGreatest {w | w ≤ min (δ A) (δ B) ∧ (uInf2 A B w).Nonempty} (mVal A B) := by
  obtain ⟨D, hD, hA, hB⟩ := prop22a h
  have hle := mVal_le h
  refine ⟨⟨le_min hle.1 hle.2, D, mem_uInf2.2 ⟨hD, hA, hB⟩⟩, ?_⟩
  rintro w ⟨-, C, hC⟩
  obtain ⟨hw, hCA, hCB⟩ := mem_uInf2.1 hC
  rw [← hw]
  exact (le_mVal hCA hCB).2

/-- **Proposición 21.b** (l. 935). `M(A,B) = min{w ≥ max{δA,δB} : u^*(A,B)_w ≠ ∅}`.
**Usa el Ax2.b reforzado** para que el nivel `M(A,B)` no sea vacío; con el Ax2 original
el enunciado es falso (ver `Dimz/Modelos34.lean`). -/
theorem prop21b [Ax2 𝒞] (A B : 𝒞) :
    IsLeast {w | max (δ A) (δ B) ≤ w ∧ (uSup2 A B w).Nonempty} (MVal A B) := by
  obtain ⟨C, hC, hA, hB⟩ := prop22b A B
  refine ⟨⟨max_le (le_MVal A B).1 (le_MVal A B).2, C, mem_uSup2.2 ⟨hC, hA, hB⟩⟩, ?_⟩
  rintro w ⟨-, C', hC'⟩
  obtain ⟨hw, hA', hB'⟩ := mem_uSup2.1 hC'
  rw [← hw]
  exact MVal_le_of_cota hA' hB'

/-- **Obs 4.1** (l. 975), parte de `m`: `m(A,B) = max{k : u_*(A,B)_k ≠ ∅}`. -/
theorem obs4_1_m {A B : 𝒞} (h : mExiste A B) :
    IsGreatest {k | (uInf2 A B k).Nonempty} (mVal A B) := by
  obtain ⟨⟨-, hne⟩, hmax⟩ := prop21a h
  refine ⟨hne, fun k hk => hmax ⟨(obs3_10 A B k).2 hk, hk⟩⟩

/-- **Obs 4.1** (l. 975), parte de `M`: `M(A,B) = min{k : u^*(A,B)_k ≠ ∅}`. Usa Ax2
reforzado. -/
theorem obs4_1_M [Ax2 𝒞] (A B : 𝒞) : IsLeast {k | (uSup2 A B k).Nonempty} (MVal A B) := by
  obtain ⟨⟨-, hne⟩, hmin⟩ := prop21b A B
  refine ⟨hne, fun k hk => hmin ⟨(obs3_10 A B k).1 hk, hk⟩⟩

/-! ## Observaciones 4.4 a 4.9 -/

/-- **Obs 4.4** (l. 981). Si existe `m(A,B)`, `m(A,B) ≤ {x,y} ≤ M(A,B)`. -/
theorem obs4_4 {A B : 𝒞} (h : mExiste A B) :
    mVal A B ≤ δ A ∧ mVal A B ≤ δ B ∧ δ A ≤ MVal A B ∧ δ B ≤ MVal A B :=
  ⟨(mVal_le h).1, (mVal_le h).2, (le_MVal A B).1, (le_MVal A B).2⟩

/-- **Obs 4.8** (l. 985). Si `AuB`, `m(A,B) = x` y `M(A,B) = y`. -/
theorem obs4_8 {A B : 𝒞} (h : A ≤ᵤ B) :
    mExiste A B ∧ mVal A B = δ A ∧ MVal A B = δ B := by
  obtain ⟨hex, hle⟩ := le_mVal (prop15a A) h
  have hm : mVal A B = δ A := le_antisymm (mVal_le hex).1 hle
  refine ⟨hex, hm, ?_⟩
  rw [prop20b hex, hm]
  ring

/-- **Obs 4.6** (l. 983). Si `A ≅ B`, `m(A,B) = x = M(A,B)`. -/
theorem obs4_6 {A B : 𝒞} (h : A ≅ₜ B) :
    mExiste A B ∧ mVal A B = δ A ∧ MVal A B = δ A := by
  obtain ⟨h₁, h₂, h₃⟩ := obs4_8 (prop13b h)
  exact ⟨h₁, h₂, h₃.trans h.1.symm⟩

/-- **Obs 4.7** (l. 984). Si `AtB`, `y = x + 1` y `m(A,B) = x < y = M(A,B)`. -/
theorem obs4_7 {A B : 𝒞} (h : t A B) :
    δ B = δ A + 1 ∧ mVal A B = δ A ∧ MVal A B = δ B := by
  obtain ⟨-, h₂, h₃⟩ := obs4_8 (prop13a h)
  exact ⟨D0 A B h, h₂, h₃⟩

/-- **Proposición 23** (l. 1027). Si `A,B ∈ [x]`, existe `m(A,B)` y `m(A,B) = x`, entonces
`A ≅ B`. No usa Ax2. -/
theorem prop23 {A B : 𝒞} (hAB : δ A = δ B) (h : mExiste A B) (hm : mVal A B = δ A) :
    A ≅ₜ B := by
  obtain ⟨D, hD, hDA, hDB⟩ := prop22a h
  have h₁ : D ≅ₜ A := prop13c.1 ⟨by rw [hD, hm], hDA⟩
  have h₂ : D ≅ₜ B := prop13c.1 ⟨by rw [hD, hm, hAB], hDB⟩
  exact h₁.symm.trans h₂

/-- **Obs 4.9** (l. 986). Si `A,B ∈ [x]` y `A ≇ B`, entonces `M(A,B) > x`, y si además existe
`m(A,B)`, `m(A,B) < x`. El texto la deriva de Ax2; aquí no hace falta. -/
theorem obs4_9 {A B : 𝒞} (hAB : δ A = δ B) (hn : ¬ A ≅ₜ B) :
    δ A < MVal A B ∧ (mExiste A B → mVal A B < δ A) := by
  have hm : mExiste A B → mVal A B < δ A := by
    intro h
    rcases (mVal_le h).1.lt_or_eq with hlt | heq
    · exact hlt
    · exact absurd (prop23 hAB h heq) hn
  refine ⟨?_, hm⟩
  by_cases h : mExiste A B
  · rw [prop20b h]; have := hm h; omega
  · rw [prop20a h]; have := le_max_left (δ A) (δ B); omega

/-! ## Proposiciones 24 a 28 -/

/-- **Proposición 24.a** (l. 1038). Si `AuB` y existe `m(A,C)`, existe `m(B,C)` y
`m(A,C) ≤ m(B,C)`. (La hipótesis `z ≥ {x,y}` del texto no se usa.) -/
theorem prop24a {A B C : 𝒞} (hAB : A ≤ᵤ B) (h : mExiste A C) :
    mExiste B C ∧ mVal A C ≤ mVal B C := by
  obtain ⟨D, hD, hDA, hDC⟩ := prop22a h
  rw [← hD]
  exact le_mVal (prop15c hDA hAB) hDC

/-- **Proposición 24.b** (l. 1039). Si `AuB`, `M(A,C) ≤ M(B,C)`. Usa Ax2 reforzado (para
22.b) y la inclusión de Ax2.b. -/
theorem prop24b [Ax2 𝒞] {A B C : 𝒞} (hAB : A ≤ᵤ B) : MVal A C ≤ MVal B C := by
  obtain ⟨E, hE, hBE, hCE⟩ := prop22b B C
  rw [← hE]
  exact MVal_le_of_cota (prop15c hAB hBE) hCE

/-- **Proposición 25** (l. 1056). Si `A ≅ B`, `m(A,C) = m(B,C)` (y existen a la vez) y
`M(A,C) = M(B,C)`. No usa Ax2: las órbitas inferiores coinciden. -/
theorem prop25 {A B C : 𝒞} (h : A ≅ₜ B) :
    (mExiste A C ↔ mExiste B C) ∧ mVal A C = mVal B C ∧ MVal A C = MVal B C := by
  have horb : orbInf2 A C = orbInf2 B C := by
    ext D
    simp only [mem_orbInf2]
    exact ⟨fun ⟨h₁, h₂⟩ => ⟨prop14b h₁ h, h₂⟩, fun ⟨h₁, h₂⟩ => ⟨prop14b h₁ h.symm, h₂⟩⟩
  have hex : mExiste A C = mExiste B C := by rw [mExiste, mExiste, horb]
  have hm : mVal A C = mVal B C := by rw [mVal, mVal, horb]
  refine ⟨by rw [hex], hm, ?_⟩
  unfold MVal
  rw [hex, hm, h.1]

/-- **Proposición 26.a** (l. 1080). Si existe `m(A,B)`, hay `D ∈ [m(A,B)]` tal que toda cota
inferior común `C` con `δ(C) ≤ m(A,B)` cumple `CuD`. -/
theorem prop26a [Ax2Original 𝒞] {A B : 𝒞} (h : mExiste A B) :
    ∃ D : 𝒞, δ D = mVal A B ∧ ∀ C : 𝒞, δ C ≤ mVal A B → C ≤ᵤ A → C ≤ᵤ B → C ≤ᵤ D := by
  obtain ⟨D, hD, -, -, hinc⟩ := ax2a_cota h
  refine ⟨D, hD, fun C hC hCA hCB => ?_⟩
  have hle := mVal_le h
  exact (hinc (δ C) (le_min (hC.trans hle.1) (hC.trans hle.2))
    (mem_uInf2.2 ⟨rfl, hCA, hCB⟩)).2

/-- **Proposición 26.b** (l. 1082). Hay `E ∈ [M(A,B)]` tal que toda cota superior común
`C` cumple `EuC`. (La hipótesis `M(A,B) ≤ δ(C)` del texto es consecuencia, no hace falta.) -/
theorem prop26b [Ax2Original 𝒞] (A B : 𝒞) :
    ∃ E : 𝒞, δ E = MVal A B ∧ ∀ C : 𝒞, A ≤ᵤ C → B ≤ᵤ C → E ≤ᵤ C := by
  obtain ⟨E, hE, hinc⟩ := Ax2Original.ax2b A B
  exact ⟨E, hE, fun C hA hB =>
    (hinc (δ C) (max_le hA.1 hB.1) (mem_uSup2.2 ⟨rfl, hA, hB⟩)).2⟩

/-- **Proposición 27.a** (l. 1113). Unicidad módulo `≅` de la cota inferior en `[m(A,B)]`:
si `D` es como en la 26.a y `D' ∈ [m(A,B)]` cumple `D'uA ∧ D'uB`, entonces `D ≅ D'`. -/
theorem prop27a {A B D D' : 𝒞} (hD : δ D = mVal A B)
    (hprop : ∀ C : 𝒞, δ C ≤ mVal A B → C ≤ᵤ A → C ≤ᵤ B → C ≤ᵤ D)
    (hD' : δ D' = mVal A B) (hA : D' ≤ᵤ A) (hB : D' ≤ᵤ B) : D ≅ₜ D' :=
  (prop13c.1 ⟨hD'.trans hD.symm, hprop D' hD'.le hA hB⟩).symm

/-- **Proposición 27.b** (l. 1114). Unicidad módulo `≅` de la cota superior en `[M(A,B)]`. -/
theorem prop27b {A B E E' : 𝒞} (hE : δ E = MVal A B)
    (hprop : ∀ C : 𝒞, A ≤ᵤ C → B ≤ᵤ C → E ≤ᵤ C)
    (hE' : δ E' = MVal A B) (hA : A ≤ᵤ E') (hB : B ≤ᵤ E') : E ≅ₜ E' :=
  prop13c.1 ⟨hE.trans hE'.symm, hprop E' hA hB⟩

/-- **Proposición 28.a** (l. 1131). `u_*(A,B) ⊂ ⋃_{D ∈ [m(A,B)]} u_*(D)`. -/
theorem prop28a [Ax2Original 𝒞] (A B : 𝒞) :
    orbInf2 A B ⊆ ⋃ D ∈ (Zesp (mVal A B) : Set 𝒞), orbInf D := by
  intro C hC
  obtain ⟨D, hD, hprop⟩ := prop26a (A := A) (B := B) ⟨C, hC⟩
  obtain ⟨hCA, hCB⟩ := mem_orbInf2.1 hC
  exact Set.mem_biUnion (x := D) hD
    (mem_orbInf.2 (hprop C (le_mVal hCA hCB).2 hCA hCB))

/-- **Proposición 28.b** (l. 1132). `u^*(A,B) ⊂ ⋃_{E ∈ [M(A,B)]} u^*(E)`. -/
theorem prop28b [Ax2Original 𝒞] (A B : 𝒞) :
    orbSup2 A B ⊆ ⋃ E ∈ (Zesp (MVal A B) : Set 𝒞), orbSup E := by
  intro C hC
  obtain ⟨E, hE, hprop⟩ := prop26b A B
  obtain ⟨hA, hB⟩ := mem_orbSup2.1 hC
  exact Set.mem_biUnion (x := E) hE (mem_orbSup.2 (hprop C hA hB))

end EstructuraConglomerado

end Dimz
