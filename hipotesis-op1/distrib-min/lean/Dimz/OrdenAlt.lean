import Dimz.Ax2Debil

/-!
# Versión alternativa (opción 1): `M` por el orden

Copia mecánica de las Secciones 4 (desde la Def. 14), 5 y 6 con un solo cambio de fondo:
`M(A,B)` se define como el **menor nivel de las cotas superiores comunes**
(`MValO A B := sInf δ(u^*(A,B))`), sin la fórmula de la Def. 14, y `Ax2O` pide además que
toda pareja tenga una cota superior común (`cota`). Todos los nombres llevan el sufijo `O` y
las flechas se escriben `⇧`/`⇩`. No cambia nada de la versión oficial.

Generado por `gen.py` a partir de los archivos oficiales; las pruebas que no compilan tal
cual se corrigieron a mano y quedan marcadas con `-- OPCIÓN 1:`.
-/

set_option linter.style.show false
set_option linter.style.numericProjections false

namespace Dimz

namespace EstructuraConglomerado

open Conglomerado

variable {𝒞 : Type*} [EstructuraConglomerado 𝒞]

/-- **Definición 14** (l. 873). `M(A,B) = δA + δB − m(A,B)` si existe `m(A,B)`;
`M(A,B) = max{δA, δB} + 1` si no. -/
noncomputable def MValO (A B : 𝒞) : ℤ := sInf (deltaIm (orbSup2 A B))

theorem bddAbove_orbInf2O (A B : 𝒞) : BddAbove (deltaIm (orbInf2 A B)) := by
  refine ⟨min (δ A) (δ B), ?_⟩
  rintro _ ⟨C, hC, rfl⟩
  rw [mem_orbInf2] at hC
  exact le_min hC.1.1 hC.2.1

/-- `m(A,B)` es el máximo de `δ(u_*(A,B))`. -/
theorem mVal_isGreatestO {A B : 𝒞} (h : mExiste A B) :
    IsGreatest (deltaIm (orbInf2 A B)) (mVal A B) :=
  ⟨Int.csSup_mem (h.image δ) (bddAbove_orbInf2O A B),
    fun _ hz => le_csSup (bddAbove_orbInf2O A B) hz⟩

/-- Toda cota inferior común `C` de `A` y `B` está en un nivel `≤ m(A,B)`. -/
theorem le_mValO {A B C : 𝒞} (hA : C ≤ᵤ A) (hB : C ≤ᵤ B) :
    mExiste A B ∧ δ C ≤ mVal A B := by
  have hC : C ∈ orbInf2 A B := mem_orbInf2.2 ⟨hA, hB⟩
  exact ⟨⟨C, hC⟩, (mVal_isGreatestO ⟨C, hC⟩).2 ⟨C, hC, rfl⟩⟩

/-- **Proposición 22.a** (l. 1006). Si existe `m(A,B)`, hay `D ∈ [m(A,B)]` con
`DuA ∧ DuB`. No usa Ax2O. -/
theorem prop22aO {A B : 𝒞} (h : mExiste A B) :
    ∃ D : 𝒞, δ D = mVal A B ∧ D ≤ᵤ A ∧ D ≤ᵤ B := by
  obtain ⟨D, hD, hδ⟩ := (mVal_isGreatestO h).1
  exact ⟨D, hδ, mem_orbInf2.1 hD⟩

/-- **Proposición 22.c** (l. 1008). Si hay una cota inferior común, existe `m(A,B)`. -/
theorem prop22cO {A B C : 𝒞} (hA : C ≤ᵤ A) (hB : C ≤ᵤ B) : mExiste A B := (le_mValO hA hB).1

/-- **Proposición 19** (l. 890). `∃ m(A,B) ⟺ u_*(A,B) ≠ ∅ ⟺ δ(u_*(A,B)) ≠ ∅`. -/
theorem prop19O (A B : 𝒞) :
    (mExiste A B ↔ (orbInf2 A B).Nonempty) ∧
      ((orbInf2 A B).Nonempty ↔ (deltaIm (orbInf2 A B)).Nonempty) :=
  ⟨Iff.rfl, Set.image_nonempty.symm⟩

-- OPCIÓN 1: la **Proposición 20** (a y b) deja de valer: es la fórmula de la Def. 14.
-- Ver `formula_modularO` al final para la parte b) como teorema condicionado.

/-- `M(A,B)` (por el orden) es el nivel `MSup` de `Ax2Debil`. -/
theorem MValO_eq_MSup (A B : 𝒞) : MValO A B = MSup A B := rfl

/-- `M(A,B)` es el menor nivel de las cotas superiores comunes, si hay alguna. -/
theorem MValO_isLeast {A B : 𝒞} (h : (orbSup2 A B).Nonempty) :
    IsLeast (deltaIm (orbSup2 A B)) (MValO A B) := MSup_isLeast h

/-- Toda cota superior común `C` está en un nivel `≥ M(A,B)` (dual de `le_mVal`). -/
theorem MValO_le {A B C : 𝒞} (hA : A ≤ᵤ C) (hB : B ≤ᵤ C) : MValO A B ≤ δ C :=
  (MValO_isLeast ⟨C, mem_orbSup2.2 ⟨hA, hB⟩⟩).2 ⟨C, mem_orbSup2.2 ⟨hA, hB⟩, rfl⟩

/-- `m(A,B) ≤ min{δA, δB}` (parte de la Obs 4.4). -/
theorem mVal_leO {A B : 𝒞} (h : mExiste A B) : mVal A B ≤ δ A ∧ mVal A B ≤ δ B := by
  obtain ⟨D, hD, hA, hB⟩ := prop22aO h
  rw [← hD]
  exact ⟨hA.1, hB.1⟩

/-- `max{δA, δB} ≤ M(A,B)` (parte de la Obs 4.4). No usa Ax2O. -/
theorem le_MValO {A B : 𝒞} (h : (orbSup2 A B).Nonempty) :
    δ A ≤ MValO A B ∧ δ B ≤ MValO A B := by
  -- OPCIÓN 1: necesita que haya una cota superior común (antes salía de la fórmula).
  obtain ⟨C, hC, hCe⟩ := (MValO_isLeast h).1
  obtain ⟨hA, hB⟩ := mem_orbSup2.1 hC
  rw [← hCe]
  exact ⟨hA.1, hB.1⟩

/-! ## Simetría (Obs 4.10) -/

theorem orbInf2_commO (A B : 𝒞) : orbInf2 A B = orbInf2 B A := by
  ext C; simp only [mem_orbInf2]; exact And.comm

theorem orbSup2_commO (A B : 𝒞) : orbSup2 A B = orbSup2 B A := by
  ext C; simp only [mem_orbSup2]; exact And.comm

/-- **Obs 4.10** (l. 994). `m(A,B) = m(B,A)` y `M(A,B) = M(B,A)`. -/
theorem obs4_10O (A B : 𝒞) :
    (mExiste A B ↔ mExiste B A) ∧ mVal A B = mVal B A ∧ MValO A B = MValO B A := by
  have h := orbInf2_commO A B
  refine ⟨by rw [mExiste, mExiste, h], by rw [mVal, mVal, h], ?_⟩
  -- OPCIÓN 1: prueba nueva, por la simetría de `u^*(A,B)`.
  unfold MValO
  rw [orbSup2_commO]

/-! ## Axioma 2 -/

/-- **Ax2O tal como está en el texto** (l. 926). -/
class Ax2OriginalO (𝒞 : Type*) [EstructuraConglomerado 𝒞] : Prop where
  /-- Ax2O.a. -/
  ax2a : ∀ A B : 𝒞, mExiste A B → ∃ D : 𝒞, δ D = mVal A B ∧
    ∀ z, z ≤ min (δ A) (δ B) → uInf2 A B z ⊆ uInf D z
  /-- Ax2O.b. -/
  ax2b : ∀ A B : 𝒞, ∃ E : 𝒞, δ E = MValO A B ∧
    ∀ z, max (δ A) (δ B) ≤ z → uSup2 A B z ⊆ uSup E z

/-! ### Igualdad frente a inclusión

Para cualquier `E`, pedir `AuE`, `BuE` y la inclusión de Ax2O.b equivale a pedir la igualdad
`u^*(A,B) = u^*(E)` (nivel por nivel o como órbitas). No usa Ax1 ni Ax2O. -/

/-- Inclusión con `AuE ∧ BuE` ⟺ igualdad de niveles en todo `z`. -/
theorem reforzado_iff_nivelesO (A B E : 𝒞) :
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
theorem reforzado_iff_orbitasO (A B E : 𝒞) :
    (A ≤ᵤ E ∧ B ≤ᵤ E ∧ ∀ z, max (δ A) (δ B) ≤ z → uSup2 A B z ⊆ uSup E z) ↔
      orbSup2 A B = orbSup E := by
  rw [reforzado_iff_nivelesO]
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
enunciado de Ax2O.b con `=`. -/
theorem reforzado_iff_niveles_supO (A B E : 𝒞) (hE : max (δ A) (δ B) ≤ δ E) :
    (A ≤ᵤ E ∧ B ≤ᵤ E ∧ ∀ z, max (δ A) (δ B) ≤ z → uSup2 A B z ⊆ uSup E z) ↔
      ∀ z, max (δ A) (δ B) ≤ z → uSup2 A B z = uSup E z := by
  constructor
  · intro h z _
    exact (reforzado_iff_nivelesO A B E).1 h z
  · intro h
    have hmem : E ∈ uSup2 A B (δ E) := by
      rw [h _ hE]
      exact ⟨rfl, prop15a E⟩
    obtain ⟨-, hA, hB⟩ := mem_uSup2.1 hmem
    exact ⟨hA, hB, fun z hz => (h z hz).le⟩

/-- **Ax2O con Ax2O.b reforzado** (versión elegida el 15 de diciembre de 2026): el objeto
`E ∈ [M(A,B)]` cumple además `AuE` y `BuE`. Se conserva como registro; es equivalente a `Ax2O`
(`ax2_iff_reforzadoO`). -/
class Ax2ReforzadoO (𝒞 : Type*) [EstructuraConglomerado 𝒞] : Prop where
  /-- Ax2O.a (igual que en el texto). -/
  ax2a : ∀ A B : 𝒞, mExiste A B → ∃ D : 𝒞, δ D = mVal A B ∧
    ∀ z, z ≤ min (δ A) (δ B) → uInf2 A B z ⊆ uInf D z
  /-- Ax2O.b reforzado. -/
  ax2b : ∀ A B : 𝒞, ∃ E : 𝒞, δ E = MValO A B ∧ A ≤ᵤ E ∧ B ≤ᵤ E ∧
    ∀ z, max (δ A) (δ B) ≤ z → uSup2 A B z ⊆ uSup E z

/-- **Axioma 2 (con igualdades)**, versión adoptada el 16 de diciembre de 2026:
el texto de la l. 926 con `=` en lugar de `⊂` en a) y b).

* a) Si `∃ m(A,B)`, existe `D ∈ [m(A,B)]` con `u_*(A,B)_z = u_*(D)_z` para `z ≤ min{δA,δB}`.
* b) Existe `E ∈ [M(A,B)]` con `u^*(A,B)_z = u^*(E)_z` para `z ≥ max{δA,δB}`. -/
class Ax2O (𝒞 : Type*) [EstructuraConglomerado 𝒞] : Prop where
  /-- Toda pareja tiene cota superior común (C1). -/
  cota : ∀ A B : 𝒞, (orbSup2 A B).Nonempty
  /-- Ax2O.a con igualdad. -/
  ax2a : ∀ A B : 𝒞, mExiste A B → ∃ D : 𝒞, δ D = mVal A B ∧
    ∀ z, z ≤ min (δ A) (δ B) → uInf2 A B z = uInf D z
  /-- Ax2O.b con igualdad. -/
  ax2b : ∀ A B : 𝒞, ∃ E : 𝒞, δ E = MValO A B ∧
    ∀ z, max (δ A) (δ B) ≤ z → uSup2 A B z = uSup E z

/-- Ax2O (con igualdades) implica el Ax2O del texto. -/
instance (priority := 100) Ax2O.toAx2Original [Ax2O 𝒞] : Ax2OriginalO 𝒞 where
  ax2a A B h := by
    obtain ⟨D, hD, heq⟩ := Ax2O.ax2a A B h
    exact ⟨D, hD, fun z hz => (heq z hz).le⟩
  ax2b A B := by
    obtain ⟨E, hE, heq⟩ := Ax2O.ax2b A B
    exact ⟨E, hE, fun z hz => (heq z hz).le⟩

/-- El reforzado implica el Ax2O del texto. -/
instance (priority := 100) Ax2ReforzadoO.toAx2Original [Ax2ReforzadoO 𝒞] : Ax2OriginalO 𝒞 where
  ax2a := Ax2ReforzadoO.ax2a
  ax2b A B := by
    obtain ⟨E, h₁, -, -, h₄⟩ := Ax2ReforzadoO.ax2b A B
    exact ⟨E, h₁, h₄⟩

/-- El `D` de Ax2O.a cumple automáticamente `DuA` y `DuB`, sin reforzar Ax2O.a. -/
theorem ax2a_cotaO [Ax2OriginalO 𝒞] {A B : 𝒞} (h : mExiste A B) :
    ∃ D : 𝒞, δ D = mVal A B ∧ D ≤ᵤ A ∧ D ≤ᵤ B ∧
      ∀ z, z ≤ min (δ A) (δ B) → uInf2 A B z ⊆ uInf D z := by
  obtain ⟨D, hD, hinc⟩ := Ax2OriginalO.ax2a A B h
  obtain ⟨D', hD', hA, hB⟩ := prop22aO h
  have hle := mVal_leO h
  have hmem : D' ∈ uInf2 A B (mVal A B) := mem_uInf2.2 ⟨hD', hA, hB⟩
  have hD'D : D' ≤ᵤ D := (hinc _ (le_min hle.1 hle.2) hmem).2
  have hcong : D' ≅ₜ D := prop13c.1 ⟨hD'.trans hD.symm, hD'D⟩
  exact ⟨D, hD, prop14a hA hcong, prop14a hB hcong, hinc⟩

/-- En Ax2O.a, la inclusión del texto ya implica la igualdad: `m(A,B)` se define por el orden. -/
theorem ax2a_igualdadO [Ax2OriginalO 𝒞] {A B : 𝒞} (h : mExiste A B) :
    ∃ D : 𝒞, δ D = mVal A B ∧ ∀ z, z ≤ min (δ A) (δ B) → uInf2 A B z = uInf D z := by
  obtain ⟨D, hD, hDA, hDB, hinc⟩ := ax2a_cotaO h
  refine ⟨D, hD, fun z hz => Set.Subset.antisymm (hinc z hz) ?_⟩
  rintro C ⟨hCz, hCD⟩
  exact mem_uInf2.2 ⟨hCz, prop15c hCD hDA, prop15c hCD hDB⟩

/-- Con Ax2O, el `E` de Ax2O.b cumple `AuE`, `BuE` y la inclusión (forma reforzada). -/
theorem Ax2O.ax2b_reforzado [Ax2O 𝒞] (A B : 𝒞) : ∃ E : 𝒞, δ E = MValO A B ∧ A ≤ᵤ E ∧ B ≤ᵤ E ∧
    ∀ z, max (δ A) (δ B) ≤ z → uSup2 A B z ⊆ uSup E z := by
  obtain ⟨E, hE, heq⟩ := Ax2O.ax2b A B
  have hmax : max (δ A) (δ B) ≤ δ E := by
    rw [hE]; exact max_le (le_MValO (Ax2O.cota A B)).1 (le_MValO (Ax2O.cota A B)).2
  exact ⟨E, hE, (reforzado_iff_niveles_supO A B E hmax).2 heq⟩

/-- **Ax2O con igualdades ⟺ Ax2O reforzado.** Ninguna es más general que la otra. -/
theorem ax2_iff_reforzadoO : Ax2O 𝒞 ↔ Ax2ReforzadoO 𝒞 := by
  constructor
  · intro h
    exact ⟨Ax2OriginalO.ax2a, Ax2O.ax2b_reforzado⟩
  · intro h
    refine ⟨fun A B => ?_, fun A B hm => ax2a_igualdadO hm, fun A B => ?_⟩
    · obtain ⟨E, _, hA, hB, _⟩ := h.ax2b A B
      exact ⟨E, mem_orbSup2.2 ⟨hA, hB⟩⟩
    obtain ⟨E, hE, hA, hB, hinc⟩ := h.ax2b A B
    have hne : (orbSup2 A B).Nonempty := ⟨E, mem_orbSup2.2 ⟨hA, hB⟩⟩
    have hmax : max (δ A) (δ B) ≤ δ E := by
      rw [hE]; exact max_le (le_MValO hne).1 (le_MValO hne).2
    exact ⟨E, hE, (reforzado_iff_niveles_supO A B E hmax).1 ⟨hA, hB, hinc⟩⟩

/-- Con Ax2O, el `E` de Ax2O.b representa toda la órbita superior común: `u^*(A,B) = u^*(E)`. -/
theorem ax2_orbitasO [Ax2O 𝒞] (A B : 𝒞) :
    ∃ E : 𝒞, δ E = MValO A B ∧ orbSup2 A B = orbSup E := by
  obtain ⟨E, hE, hA, hB, hinc⟩ := Ax2O.ax2b_reforzado A B
  exact ⟨E, hE, (reforzado_iff_orbitasO A B E).1 ⟨hA, hB, hinc⟩⟩

/-- Cota de `M`: si `C` es cota superior común de `A` y `B`, `M(A,B) ≤ δ(C)`.
Solo usa la inclusión de Ax2O.b (versión original). -/
theorem MVal_le_of_cotaO [Ax2OriginalO 𝒞] {A B C : 𝒞} (hA : A ≤ᵤ C) (hB : B ≤ᵤ C) :
    MValO A B ≤ δ C := by
  obtain ⟨E, hE, hinc⟩ := Ax2OriginalO.ax2b A B
  have hmem : C ∈ uSup2 A B (δ C) := mem_uSup2.2 ⟨rfl, hA, hB⟩
  have := (hinc _ (max_le hA.1 hB.1) hmem).2
  rw [← hE]
  exact this.1

/-- **Proposición 22.b** (l. 1007). Existe `C ∈ [M(A,B)]` con `AuC ∧ BuC`. Usa el Ax2O.b
reforzado. -/
theorem prop22bO [Ax2O 𝒞] (A B : 𝒞) : ∃ C : 𝒞, δ C = MValO A B ∧ A ≤ᵤ C ∧ B ≤ᵤ C := by
  obtain ⟨E, hE, hA, hB, -⟩ := Ax2O.ax2b_reforzado A B
  exact ⟨E, hE, hA, hB⟩

/-! ## Proposición 21 y Obs 4.1 -/

/-- **Proposición 21.a** (l. 934). Si existe `m(A,B)`,
`m(A,B) = max{w ≤ min{δA,δB} : u_*(A,B)_w ≠ ∅}`. No usa Ax2O. -/
theorem prop21aO {A B : 𝒞} (h : mExiste A B) :
    IsGreatest {w | w ≤ min (δ A) (δ B) ∧ (uInf2 A B w).Nonempty} (mVal A B) := by
  obtain ⟨D, hD, hA, hB⟩ := prop22aO h
  have hle := mVal_leO h
  refine ⟨⟨le_min hle.1 hle.2, D, mem_uInf2.2 ⟨hD, hA, hB⟩⟩, ?_⟩
  rintro w ⟨-, C, hC⟩
  obtain ⟨hw, hCA, hCB⟩ := mem_uInf2.1 hC
  rw [← hw]
  exact (le_mValO hCA hCB).2

/-- **Proposición 21.b** (l. 935). `M(A,B) = min{w ≥ max{δA,δB} : u^*(A,B)_w ≠ ∅}`.
**Usa el Ax2O.b reforzado** para que el nivel `M(A,B)` no sea vacío; con el Ax2O original
el enunciado es falso (ver `Dimz/Modelos34.lean`). -/
theorem prop21bO [Ax2O 𝒞] (A B : 𝒞) :
    IsLeast {w | max (δ A) (δ B) ≤ w ∧ (uSup2 A B w).Nonempty} (MValO A B) := by
  obtain ⟨C, hC, hA, hB⟩ := prop22bO A B
  refine ⟨⟨max_le (le_MValO (Ax2O.cota A B)).1 (le_MValO (Ax2O.cota A B)).2, C, mem_uSup2.2 ⟨hC, hA, hB⟩⟩, ?_⟩
  rintro w ⟨-, C', hC'⟩
  obtain ⟨hw, hA', hB'⟩ := mem_uSup2.1 hC'
  rw [← hw]
  exact MVal_le_of_cotaO hA' hB'

/-- **Obs 4.1** (l. 975), parte de `m`: `m(A,B) = max{k : u_*(A,B)_k ≠ ∅}`. -/
theorem obs4_1_mO {A B : 𝒞} (h : mExiste A B) :
    IsGreatest {k | (uInf2 A B k).Nonempty} (mVal A B) := by
  obtain ⟨⟨-, hne⟩, hmax⟩ := prop21aO h
  refine ⟨hne, fun k hk => hmax ⟨(obs3_10 A B k).2 hk, hk⟩⟩

/-- **Obs 4.1** (l. 975), parte de `M`: `M(A,B) = min{k : u^*(A,B)_k ≠ ∅}`. Usa Ax2O
reforzado. -/
theorem obs4_1_MO [Ax2O 𝒞] (A B : 𝒞) : IsLeast {k | (uSup2 A B k).Nonempty} (MValO A B) := by
  obtain ⟨⟨-, hne⟩, hmin⟩ := prop21bO A B
  refine ⟨hne, fun k hk => hmin ⟨(obs3_10 A B k).1 hk, hk⟩⟩

/-! ## Observaciones 4.4 a 4.9 -/

/-- **Obs 4.4** (l. 981). Si existe `m(A,B)`, `m(A,B) ≤ {x,y} ≤ M(A,B)`. -/
theorem obs4_4O [Ax2O 𝒞] {A B : 𝒞} (h : mExiste A B) :
    mVal A B ≤ δ A ∧ mVal A B ≤ δ B ∧ δ A ≤ MValO A B ∧ δ B ≤ MValO A B :=
  ⟨(mVal_leO h).1, (mVal_leO h).2, (le_MValO (Ax2O.cota A B)).1, (le_MValO (Ax2O.cota A B)).2⟩

/-- **Obs 4.8** (l. 985). Si `AuB`, `m(A,B) = x` y `M(A,B) = y`. -/
theorem obs4_8O {A B : 𝒞} (h : A ≤ᵤ B) :
    mExiste A B ∧ mVal A B = δ A ∧ MValO A B = δ B := by
  obtain ⟨hex, hle⟩ := le_mValO (prop15a A) h
  have hm : mVal A B = δ A := le_antisymm (mVal_leO hex).1 hle
  refine ⟨hex, hm, ?_⟩
  -- OPCIÓN 1: prueba nueva: `B` es cota superior común y está en el nivel más bajo posible.
  have hcota : (orbSup2 A B).Nonempty := ⟨B, mem_orbSup2.2 ⟨h, prop15a B⟩⟩
  exact le_antisymm (MValO_le h (prop15a B)) (le_MValO hcota).2

/-- **Obs 4.6** (l. 983). Si `A ≅ B`, `m(A,B) = x = M(A,B)`. -/
theorem obs4_6O {A B : 𝒞} (h : A ≅ₜ B) :
    mExiste A B ∧ mVal A B = δ A ∧ MValO A B = δ A := by
  obtain ⟨h₁, h₂, h₃⟩ := obs4_8O (prop13b h)
  exact ⟨h₁, h₂, h₃.trans h.1.symm⟩

/-- **Obs 4.7** (l. 984). Si `AtB`, `y = x + 1` y `m(A,B) = x < y = M(A,B)`. -/
theorem obs4_7O {A B : 𝒞} (h : t A B) :
    δ B = δ A + 1 ∧ mVal A B = δ A ∧ MValO A B = δ B := by
  obtain ⟨-, h₂, h₃⟩ := obs4_8O (prop13a h)
  exact ⟨D0 A B h, h₂, h₃⟩

/-- **Proposición 23** (l. 1027). Si `A,B ∈ [x]`, existe `m(A,B)` y `m(A,B) = x`, entonces
`A ≅ B`. No usa Ax2O. -/
theorem prop23O {A B : 𝒞} (hAB : δ A = δ B) (h : mExiste A B) (hm : mVal A B = δ A) :
    A ≅ₜ B := by
  obtain ⟨D, hD, hDA, hDB⟩ := prop22aO h
  have h₁ : D ≅ₜ A := prop13c.1 ⟨by rw [hD, hm], hDA⟩
  have h₂ : D ≅ₜ B := prop13c.1 ⟨by rw [hD, hm, hAB], hDB⟩
  exact h₁.symm.trans h₂

/-- **Obs 4.9** (l. 986). Si `A,B ∈ [x]` y `A ≇ B`, entonces `M(A,B) > x`, y si además existe
`m(A,B)`, `m(A,B) < x`. El texto la deriva de Ax2O; aquí no hace falta. -/
theorem obs4_9O [Ax2O 𝒞] {A B : 𝒞} (hAB : δ A = δ B) (hn : ¬ A ≅ₜ B) :
    δ A < MValO A B ∧ (mExiste A B → mVal A B < δ A) := by
  have hm : mExiste A B → mVal A B < δ A := by
    intro h
    rcases (mVal_leO h).1.lt_or_eq with hlt | heq
    · exact hlt
    · exact absurd (prop23O hAB h heq) hn
  refine ⟨?_, hm⟩
  -- OPCIÓN 1: prueba nueva (necesita la cota superior común de Ax2O): si `M(A,B) = x`,
  -- la cota `E` de nivel `x` es congruente con `A` y con `B`.
  obtain ⟨E, hE, hEe⟩ := (MValO_isLeast (Ax2O.cota A B)).1
  obtain ⟨hA, hB⟩ := mem_orbSup2.1 hE
  rcases (le_MValO (Ax2O.cota A B)).1.lt_or_eq with hlt | heq
  · exact hlt
  · exfalso
    have h₁ : A ≅ₜ E := prop13c.1 ⟨by rw [hEe, ← heq], hA⟩
    have h₂ : B ≅ₜ E := prop13c.1 ⟨by rw [hEe, ← heq, hAB], hB⟩
    exact hn (h₁.trans h₂.symm)

/-! ## Proposiciones 24 a 28 -/

/-- **Proposición 24.a** (l. 1038). Si `AuB` y existe `m(A,C)`, existe `m(B,C)` y
`m(A,C) ≤ m(B,C)`. (La hipótesis `z ≥ {x,y}` del texto no se usa.) -/
theorem prop24aO {A B C : 𝒞} (hAB : A ≤ᵤ B) (h : mExiste A C) :
    mExiste B C ∧ mVal A C ≤ mVal B C := by
  obtain ⟨D, hD, hDA, hDC⟩ := prop22aO h
  rw [← hD]
  exact le_mValO (prop15c hDA hAB) hDC

/-- **Proposición 24.b** (l. 1039). Si `AuB`, `M(A,C) ≤ M(B,C)`. Usa Ax2O reforzado (para
22.b) y la inclusión de Ax2O.b. -/
theorem prop24bO [Ax2O 𝒞] {A B C : 𝒞} (hAB : A ≤ᵤ B) : MValO A C ≤ MValO B C := by
  obtain ⟨E, hE, hBE, hCE⟩ := prop22bO B C
  rw [← hE]
  exact MVal_le_of_cotaO (prop15c hAB hBE) hCE

/-- **Proposición 25** (l. 1056). Si `A ≅ B`, `m(A,C) = m(B,C)` (y existen a la vez) y
`M(A,C) = M(B,C)`. No usa Ax2O: las órbitas inferiores coinciden. -/
theorem prop25O {A B C : 𝒞} (h : A ≅ₜ B) :
    (mExiste A C ↔ mExiste B C) ∧ mVal A C = mVal B C ∧ MValO A C = MValO B C := by
  have horb : orbInf2 A C = orbInf2 B C := by
    ext D
    simp only [mem_orbInf2]
    exact ⟨fun ⟨h₁, h₂⟩ => ⟨prop14b h₁ h, h₂⟩, fun ⟨h₁, h₂⟩ => ⟨prop14b h₁ h.symm, h₂⟩⟩
  have hex : mExiste A C = mExiste B C := by rw [mExiste, mExiste, horb]
  have hm : mVal A C = mVal B C := by rw [mVal, mVal, horb]
  refine ⟨by rw [hex], hm, ?_⟩
  -- OPCIÓN 1: prueba nueva, por la igualdad de las órbitas superiores.
  have hsup : orbSup2 A C = orbSup2 B C := by
    ext D
    simp only [mem_orbSup2]
    exact ⟨fun ⟨h₁, h₂⟩ => ⟨prop14a h₁ h, h₂⟩, fun ⟨h₁, h₂⟩ => ⟨prop14a h₁ h.symm, h₂⟩⟩
  unfold MValO
  rw [hsup]

/-- **Proposición 26.a** (l. 1080). Si existe `m(A,B)`, hay `D ∈ [m(A,B)]` tal que toda cota
inferior común `C` con `δ(C) ≤ m(A,B)` cumple `CuD`. -/
theorem prop26aO [Ax2OriginalO 𝒞] {A B : 𝒞} (h : mExiste A B) :
    ∃ D : 𝒞, δ D = mVal A B ∧ ∀ C : 𝒞, δ C ≤ mVal A B → C ≤ᵤ A → C ≤ᵤ B → C ≤ᵤ D := by
  obtain ⟨D, hD, -, -, hinc⟩ := ax2a_cotaO h
  refine ⟨D, hD, fun C hC hCA hCB => ?_⟩
  have hle := mVal_leO h
  exact (hinc (δ C) (le_min (hC.trans hle.1) (hC.trans hle.2))
    (mem_uInf2.2 ⟨rfl, hCA, hCB⟩)).2

/-- **Proposición 26.b** (l. 1082). Hay `E ∈ [M(A,B)]` tal que toda cota superior común
`C` cumple `EuC`. (La hipótesis `M(A,B) ≤ δ(C)` del texto es consecuencia, no hace falta.) -/
theorem prop26bO [Ax2OriginalO 𝒞] (A B : 𝒞) :
    ∃ E : 𝒞, δ E = MValO A B ∧ ∀ C : 𝒞, A ≤ᵤ C → B ≤ᵤ C → E ≤ᵤ C := by
  obtain ⟨E, hE, hinc⟩ := Ax2OriginalO.ax2b A B
  exact ⟨E, hE, fun C hA hB =>
    (hinc (δ C) (max_le hA.1 hB.1) (mem_uSup2.2 ⟨rfl, hA, hB⟩)).2⟩

/-- **Proposición 27.a** (l. 1113). Unicidad módulo `≅` de la cota inferior en `[m(A,B)]`:
si `D` es como en la 26.a y `D' ∈ [m(A,B)]` cumple `D'uA ∧ D'uB`, entonces `D ≅ D'`. -/
theorem prop27aO {A B D D' : 𝒞} (hD : δ D = mVal A B)
    (hprop : ∀ C : 𝒞, δ C ≤ mVal A B → C ≤ᵤ A → C ≤ᵤ B → C ≤ᵤ D)
    (hD' : δ D' = mVal A B) (hA : D' ≤ᵤ A) (hB : D' ≤ᵤ B) : D ≅ₜ D' :=
  (prop13c.1 ⟨hD'.trans hD.symm, hprop D' hD'.le hA hB⟩).symm

/-- **Proposición 27.b** (l. 1114). Unicidad módulo `≅` de la cota superior en `[M(A,B)]`. -/
theorem prop27bO {A B E E' : 𝒞} (hE : δ E = MValO A B)
    (hprop : ∀ C : 𝒞, A ≤ᵤ C → B ≤ᵤ C → E ≤ᵤ C)
    (hE' : δ E' = MValO A B) (hA : A ≤ᵤ E') (hB : B ≤ᵤ E') : E ≅ₜ E' :=
  prop13c.1 ⟨hE.trans hE'.symm, hprop E' hA hB⟩

/-- **Proposición 28.a** (l. 1131). `u_*(A,B) ⊂ ⋃_{D ∈ [m(A,B)]} u_*(D)`. -/
theorem prop28aO [Ax2OriginalO 𝒞] (A B : 𝒞) :
    orbInf2 A B ⊆ ⋃ D ∈ (Zesp (mVal A B) : Set 𝒞), orbInf D := by
  intro C hC
  obtain ⟨D, hD, hprop⟩ := prop26aO (A := A) (B := B) ⟨C, hC⟩
  obtain ⟨hCA, hCB⟩ := mem_orbInf2.1 hC
  exact Set.mem_biUnion (x := D) hD
    (mem_orbInf.2 (hprop C (le_mValO hCA hCB).2 hCA hCB))

/-- **Proposición 28.b** (l. 1132). `u^*(A,B) ⊂ ⋃_{E ∈ [M(A,B)]} u^*(E)`. -/
theorem prop28bO [Ax2OriginalO 𝒞] (A B : 𝒞) :
    orbSup2 A B ⊆ ⋃ E ∈ (Zesp (MValO A B) : Set 𝒞), orbSup E := by
  intro C hC
  obtain ⟨E, hE, hprop⟩ := prop26bO A B
  obtain ⟨hA, hB⟩ := mem_orbSup2.1 hC
  exact Set.mem_biUnion (x := E) hE (mem_orbSup.2 (hprop C hA hB))


/-! ## Definición 15 -/

/-- **Definición 15.b** (l. 1167). `A ↑ B`: un representante del único (módulo `≅`)
`E ∈ [M(A,B)]` con `AuE ∧ BuE`. -/
noncomputable def flechaArribaO [Ax2O 𝒞] (A B : 𝒞) : 𝒞 := Classical.choose (prop22bO A B)

open Classical in
/-- **Definición 15.a** (l. 1165). `A ↓ B`: si existe `m(A,B)`, un representante del único
(módulo `≅`) `D ∈ [m(A,B)]` con `DuA ∧ DuB`. -/
noncomputable def flechaAbajoO (A B : 𝒞) : 𝒞 :=
  if h : mExiste A B then Classical.choose (prop22aO h) else A

@[inherit_doc] scoped infixl:65 " ⇧ " => EstructuraConglomerado.flechaArribaO
@[inherit_doc] scoped infixl:70 " ⇩ " => EstructuraConglomerado.flechaAbajoO

/-- **Obs 5.6** y **Proposición 29.b**. `δ(A ↑ B) = M(A,B)`, `Au(A ↑ B)` y `Bu(A ↑ B)`. -/
theorem arriba_specO [Ax2O 𝒞] (A B : 𝒞) :
    δ (A ⇧ B) = MValO A B ∧ A ≤ᵤ A ⇧ B ∧ B ≤ᵤ A ⇧ B :=
  Classical.choose_spec (prop22bO A B)

/-- **Obs 5.6** y **Proposición 30.b**. Si existe `m(A,B)`: `δ(A ↓ B) = m(A,B)`,
`(A ↓ B)uA` y `(A ↓ B)uB`. -/
theorem abajo_specO {A B : 𝒞} (h : mExiste A B) :
    δ (A ⇩ B) = mVal A B ∧ A ⇩ B ≤ᵤ A ∧ A ⇩ B ≤ᵤ B := by
  unfold flechaAbajoO
  simp only [h, ↓reduceDIte]
  exact Classical.choose_spec (prop22aO h)

/-- **Obs 5.8** (l. 1184). Si `E ∈ [M(A,B)]` cumple `AuE ∧ BuE`, entonces `E ≅ A ↑ B`. -/
theorem obs5_8O [Ax2O 𝒞] {A B E : 𝒞} (hE : δ E = MValO A B) (hA : A ≤ᵤ E) (hB : B ≤ᵤ E) :
    E ≅ₜ A ⇧ B := by
  obtain ⟨E₀, hE₀, hprop⟩ := prop26bO (𝒞 := 𝒞) A B
  obtain ⟨h₁, h₂, h₃⟩ := arriba_specO A B
  exact (prop27bO hE₀ hprop hE hA hB).symm.trans (prop27bO hE₀ hprop h₁ h₂ h₃)

/-- **Obs 5.7** (l. 1182). Si existe `m(A,B)` y `D ∈ [m(A,B)]` cumple `DuA ∧ DuB`, entonces
`D ≅ A ↓ B`. -/
theorem obs5_7O [Ax2OriginalO 𝒞] {A B D : 𝒞} (h : mExiste A B) (hD : δ D = mVal A B)
    (hA : D ≤ᵤ A) (hB : D ≤ᵤ B) : D ≅ₜ A ⇩ B := by
  obtain ⟨D₀, hD₀, hprop⟩ := prop26aO h
  obtain ⟨h₁, h₂, h₃⟩ := abajo_specO h
  exact (prop27aO hD₀ hprop hD hA hB).symm.trans (prop27aO hD₀ hprop h₁ h₂ h₃)

/-- **Obs 5.1** (l. 1176), parte de `M`: `u^*(A,B)_{M(A,B)}` no es vacío y todos sus
elementos son `≅`-equivalentes (el cociente tiene un solo elemento). -/
theorem obs5_1_MO [Ax2O 𝒞] (A B : 𝒞) :
    (uSup2 A B (MValO A B)).Nonempty ∧
      ∀ E ∈ uSup2 A B (MValO A B), ∀ E' ∈ uSup2 A B (MValO A B), E ≅ₜ E' := by
  refine ⟨(prop21bO A B).1.2, fun E hE E' hE' => ?_⟩
  obtain ⟨h₁, h₂, h₃⟩ := mem_uSup2.1 hE
  obtain ⟨h₁', h₂', h₃'⟩ := mem_uSup2.1 hE'
  exact (obs5_8O h₁ h₂ h₃).trans (obs5_8O h₁' h₂' h₃').symm

/-- **Obs 5.1** (l. 1176), parte de `m`. -/
theorem obs5_1_mO [Ax2OriginalO 𝒞] {A B : 𝒞} (h : mExiste A B) :
    (uInf2 A B (mVal A B)).Nonempty ∧
      ∀ D ∈ uInf2 A B (mVal A B), ∀ D' ∈ uInf2 A B (mVal A B), D ≅ₜ D' := by
  refine ⟨(prop21aO h).1.2, fun D hD D' hD' => ?_⟩
  obtain ⟨h₁, h₂, h₃⟩ := mem_uInf2.1 hD
  obtain ⟨h₁', h₂', h₃'⟩ := mem_uInf2.1 hD'
  exact (obs5_7O h h₁ h₂ h₃).trans (obs5_7O h h₁' h₂' h₃').symm

/-! ## Proposición 34: propiedad universal (se usa en casi todo lo demás) -/

/-- **Proposición 34.a** (l. 1336). Si `AuC` y `BuC`, entonces `(A ↑ B)uC`. -/
theorem prop34aO [Ax2O 𝒞] {A B C : 𝒞} (hA : A ≤ᵤ C) (hB : B ≤ᵤ C) : A ⇧ B ≤ᵤ C := by
  obtain ⟨E₀, hE₀, hprop⟩ := prop26bO (𝒞 := 𝒞) A B
  obtain ⟨h₁, h₂, h₃⟩ := arriba_specO A B
  exact prop14a (hprop C hA hB) (prop27bO hE₀ hprop h₁ h₂ h₃)

/-- **Proposición 34.b** (l. 1337). Si existe `m(A,B)`, `CuA` y `CuB`, entonces
`Cu(A ↓ B)`. -/
theorem prop34bO [Ax2OriginalO 𝒞] {A B C : 𝒞} (h : mExiste A B) (hA : C ≤ᵤ A) (hB : C ≤ᵤ B) :
    C ≤ᵤ A ⇩ B := by
  obtain ⟨D₀, hD₀, hprop⟩ := prop26aO h
  obtain ⟨h₁, h₂, h₃⟩ := abajo_specO h
  exact prop14b (hprop C (le_mValO hA hB).2 hA hB) (prop27aO hD₀ hprop h₁ h₂ h₃)

/-! ## Proposiciones 29 y 30 -/

/-- **Proposición 29.a** (l. 1194). `A ↑ A ≅ A`. -/
theorem prop29aO [Ax2O 𝒞] (A : 𝒞) : A ⇧ A ≅ₜ A := by
  obtain ⟨h₁, h₂, -⟩ := arriba_specO A A
  have hM : MValO A A = δ A := (obs4_6O (cong_refl A)).2.2
  exact (prop13c.1 ⟨by rw [h₁, hM], h₂⟩).symm

/-- **Proposición 29.b** (l. 1195). `Au(A ↑ B)` y `Bu(A ↑ B)`. -/
theorem prop29bO [Ax2O 𝒞] (A B : 𝒞) : A ≤ᵤ A ⇧ B ∧ B ≤ᵤ A ⇧ B :=
  ⟨(arriba_specO A B).2.1, (arriba_specO A B).2.2⟩

/-- **Proposición 29.c** (l. 1196). `AuB ⟺ (A ↑ B) ≅ B`. -/
theorem prop29cO [Ax2O 𝒞] {A B : 𝒞} : A ≤ᵤ B ↔ A ⇧ B ≅ₜ B := by
  obtain ⟨h₁, h₂, h₃⟩ := arriba_specO A B
  constructor
  · intro h
    have hM := (obs4_8O h).2.2
    exact (prop13c.1 ⟨by rw [h₁, hM], h₃⟩).symm
  · intro h
    exact prop14b h₂ h

/-- **Proposición 29.d** (l. 1197). `A ↑ B ≅ B ↑ A`. -/
theorem prop29dO [Ax2O 𝒞] (A B : 𝒞) : A ⇧ B ≅ₜ B ⇧ A := by
  obtain ⟨h₁, h₂, h₃⟩ := arriba_specO A B
  exact obs5_8O (by rw [h₁, (obs4_10O A B).2.2]) h₃ h₂

/-- **Proposición 29.e** (l. 1198). Para `A, B ∈ [x]`: `A ≅ B ⟺ (A ↑ B) ≅ A`.
(La hipótesis `δ A = δ B` está en la prueba del texto y es necesaria.) -/
theorem prop29eO [Ax2O 𝒞] {A B : 𝒞} (hAB : δ A = δ B) : A ≅ₜ B ↔ A ⇧ B ≅ₜ A := by
  constructor
  · intro h
    exact (prop29cO.1 (prop13b h)).trans h.symm
  · intro h
    have hBA : B ≤ᵤ A := prop14b (prop29bO A B).2 h
    exact (prop13c.1 ⟨hAB.symm, hBA⟩).symm

/-- **Proposición 30.a** (l. 1226). `A ↓ A ≅ A` (siempre existe `m(A,A)`). -/
theorem prop30aO (A : 𝒞) : A ⇩ A ≅ₜ A := by
  have hex := (obs4_6O (cong_refl A)).1
  obtain ⟨h₁, h₂, -⟩ := abajo_specO hex
  exact prop13c.1 ⟨by rw [h₁, (obs4_6O (cong_refl A)).2.1], h₂⟩

/-- **Proposición 30.b** (l. 1227). Si existe `m(A,B)`: `(A ↓ B)uA` y `(A ↓ B)uB`. -/
theorem prop30bO {A B : 𝒞} (h : mExiste A B) : A ⇩ B ≤ᵤ A ∧ A ⇩ B ≤ᵤ B :=
  ⟨(abajo_specO h).2.1, (abajo_specO h).2.2⟩

/-- **Proposición 30.c** (l. 1228). Si existe `m(A,B)`: `AuB ⟺ (A ↓ B) ≅ A`.
(El recíproco del texto dice `≅ B`; es errata.) -/
theorem prop30cO {A B : 𝒞} (h : mExiste A B) : A ≤ᵤ B ↔ A ⇩ B ≅ₜ A := by
  obtain ⟨h₁, h₂, h₃⟩ := abajo_specO h
  constructor
  · intro hAB
    exact prop13c.1 ⟨by rw [h₁, (obs4_8O hAB).2.1], h₂⟩
  · intro hc
    exact prop14a h₃ hc

/-- **Proposición 30.d** (l. 1229). Si existe `m(A,B)`: `A ↓ B ≅ B ↓ A`. -/
theorem prop30dO [Ax2OriginalO 𝒞] {A B : 𝒞} (h : mExiste A B) : A ⇩ B ≅ₜ B ⇩ A := by
  obtain ⟨h₁, h₂, h₃⟩ := abajo_specO h
  have h' : mExiste B A := (obs4_10O A B).1.1 h
  exact obs5_7O h' (by rw [h₁, (obs4_10O A B).2.1]) h₃ h₂

/-- **Proposición 30.e** (l. 1230). Para `A, B ∈ [x]` con `∃ m(A,B)`:
`A ≅ B ⟺ (A ↓ B) ≅ B`. -/
theorem prop30eO {A B : 𝒞} (hAB : δ A = δ B) (h : mExiste A B) :
    A ≅ₜ B ↔ A ⇩ B ≅ₜ B := by
  constructor
  · intro hc
    exact ((prop30cO h).1 (prop13b hc)).trans hc
  · intro hc
    have hBA : B ≤ᵤ A := prop14a (prop30bO h).1 hc
    exact (prop13c.1 ⟨hAB.symm, hBA⟩).symm

/-! ## Proposiciones 31 a 33 -/

/-- **Proposición 31.a** (l. 1259). Si `A ≅ B` y existe `m(A,C)`, entonces existe `m(B,C)` y
`A ↓ C ≅ B ↓ C`. -/
theorem prop31aO [Ax2OriginalO 𝒞] {A B C : 𝒞} (hAB : A ≅ₜ B) (h : mExiste A C) :
    A ⇩ C ≅ₜ B ⇩ C := by
  obtain ⟨hiff, hm, -⟩ := prop25O (C := C) hAB
  have h' := hiff.1 h
  obtain ⟨h₁, h₂, h₃⟩ := abajo_specO h
  exact obs5_7O h' (by rw [h₁, hm]) (prop14b h₂ hAB) h₃

/-- **Proposición 31.b** (l. 1260). Si `A ≅ B`, `A ↑ C ≅ B ↑ C`. -/
theorem prop31bO [Ax2O 𝒞] {A B C : 𝒞} (hAB : A ≅ₜ B) : A ⇧ C ≅ₜ B ⇧ C := by
  obtain ⟨-, -, hM⟩ := prop25O (C := C) hAB
  obtain ⟨h₁, h₂, h₃⟩ := arriba_specO A C
  exact obs5_8O (by rw [h₁, hM]) (prop14a h₂ hAB) h₃

/-- **Proposición 32.a** (l. 1281). `(A ↑ B) ≅ (C ↑ D) ⟹ M(A,B) = M(C,D)`.
Es inmediato porque `≅` conserva `δ`. -/
theorem prop32aO [Ax2O 𝒞] {A B C D : 𝒞} (h : A ⇧ B ≅ₜ C ⇧ D) : MValO A B = MValO C D := by
  rw [← (arriba_specO A B).1, ← (arriba_specO C D).1]
  exact h.1

/-- **Proposición 32.b** (l. 1282). Si existen `m(A,B)` y `m(C,D)`,
`(A ↓ B) ≅ (C ↓ D) ⟹ m(A,B) = m(C,D)`. -/
theorem prop32bO {A B C D : 𝒞} (hAB : mExiste A B) (hCD : mExiste C D)
    (h : A ⇩ B ≅ₜ C ⇩ D) : mVal A B = mVal C D := by
  rw [← (abajo_specO hAB).1, ← (abajo_specO hCD).1]
  exact h.1

/-- **Proposición 33.a** (l. 1309). `u^*(A ↑ B)_z = u^*(A)_z ∩ u^*(B)_z`. (Vale para todo
`z`, no solo `z ≥ {x,y}`.) -/
theorem prop33aO [Ax2O 𝒞] (A B : 𝒞) (z : ℤ) : uSup (A ⇧ B) z = uSup2 A B z := by
  ext D
  rw [mem_uSup2]
  constructor
  · rintro ⟨hz, hD⟩
    exact ⟨hz, prop15c (prop29bO A B).1 hD, prop15c (prop29bO A B).2 hD⟩
  · rintro ⟨hz, hA, hB⟩
    exact ⟨hz, prop34aO hA hB⟩

/-- **Proposición 33.b** (l. 1310). Si existe `m(A,B)`,
`u_*(A ↓ B)_w = u_*(A)_w ∩ u_*(B)_w`. -/
theorem prop33bO [Ax2OriginalO 𝒞] {A B : 𝒞} (h : mExiste A B) (w : ℤ) :
    uInf (A ⇩ B) w = uInf2 A B w := by
  ext D
  rw [mem_uInf2]
  constructor
  · rintro ⟨hw, hD⟩
    exact ⟨hw, prop15c hD (prop30bO h).1, prop15c hD (prop30bO h).2⟩
  · rintro ⟨hw, hA, hB⟩
    exact ⟨hw, prop34bO h hA hB⟩

/-! ## Proposiciones 35, 36 y 38 -/

/-- **Proposición 35.a** (l. 1354). Si `AuB` y existe `m(A,C)`, entonces existe `m(B,C)` y
`(A ↓ C)u(B ↓ C)`. -/
theorem prop35aO [Ax2OriginalO 𝒞] {A B C : 𝒞} (hAB : A ≤ᵤ B) (h : mExiste A C) :
    mExiste B C ∧ A ⇩ C ≤ᵤ B ⇩ C := by
  have h' := (prop24aO hAB h).1
  obtain ⟨h₂, h₃⟩ := prop30bO h
  exact ⟨h', prop34bO h' (prop15c h₂ hAB) h₃⟩

/-- **Proposición 35.b** (l. 1355). Si `AuB`, `(A ↑ C)u(B ↑ C)`. -/
theorem prop35bO [Ax2O 𝒞] {A B C : 𝒞} (hAB : A ≤ᵤ B) : A ⇧ C ≤ᵤ B ⇧ C :=
  prop34aO (prop15c hAB (prop29bO B C).1) (prop29bO B C).2

/-- **Proposición 36.a** (l. 1373). Si `AuB` y `CuD`, `(A ↑ C)u(B ↑ D)`. -/
theorem prop36aO [Ax2O 𝒞] {A B C D : 𝒞} (hAB : A ≤ᵤ B) (hCD : C ≤ᵤ D) : A ⇧ C ≤ᵤ B ⇧ D :=
  prop34aO (prop15c hAB (prop29bO B D).1) (prop15c hCD (prop29bO B D).2)

/-- **Proposición 36.b** (l. 1374). Si `AuB`, `CuD` y existe `m(A,C)`, entonces existe
`m(B,D)` y `(A ↓ C)u(B ↓ D)`. -/
theorem prop36bO [Ax2OriginalO 𝒞] {A B C D : 𝒞} (hAB : A ≤ᵤ B) (hCD : C ≤ᵤ D)
    (h : mExiste A C) : mExiste B D ∧ A ⇩ C ≤ᵤ B ⇩ D := by
  obtain ⟨h₂, h₃⟩ := prop30bO h
  have hB : A ⇩ C ≤ᵤ B := prop15c h₂ hAB
  have hD : A ⇩ C ≤ᵤ D := prop15c h₃ hCD
  have h' : mExiste B D := prop22cO hB hD
  exact ⟨h', prop34bO h' hB hD⟩

/-- **Proposición 38.a** (l. 1410). Si `DuB`, `EuC` y `(B ↑ C)uA`, entonces `(D ↑ E)uA`. -/
theorem prop38aO [Ax2O 𝒞] {A B C D E : 𝒞} (hDB : D ≤ᵤ B) (hEC : E ≤ᵤ C)
    (h : B ⇧ C ≤ᵤ A) : D ⇧ E ≤ᵤ A :=
  prop15c (prop36aO hDB hEC) h

/-- **Proposición 38.b** (l. 1411). Si `DuB`, `EuC`, existe `m(D,E)` y `Au(D ↓ E)`, entonces
`Au(B ↓ C)`. -/
theorem prop38bO [Ax2OriginalO 𝒞] {A B C D E : 𝒞} (hDB : D ≤ᵤ B) (hEC : E ≤ᵤ C)
    (h : mExiste D E) (hA : A ≤ᵤ D ⇩ E) : A ≤ᵤ B ⇩ C :=
  prop15c hA (prop36bO hDB hEC h).2

/-! ## Proposición 37 (parcial) -/

/-- **Proposición 37**, caso de niveles adyacentes (l. 1388). El enunciado completo
(`∀ y > x, ∃ B ∈ [y], ¬ AuB`) se prueba en el texto con Ax3O (Sección 6) y queda para cuando
se formalice esa sección. El caso `y = x + 1` (y `y = x − 1`) sale de D2 y Ax1. -/
theorem prop37_adyacenteO [Ax1 𝒞] (A : 𝒞) :
    (∃ B : 𝒞, δ B = δ A + 1 ∧ ¬ A ≤ᵤ B) ∧ (∃ C : 𝒞, δ C = δ A - 1 ∧ ¬ C ≤ᵤ A) := by
  obtain ⟨⟨B, hB, hnB⟩, ⟨C, hC, hnC⟩⟩ := D2 A
  refine ⟨⟨B, hB, fun h => hnB ((prop13_nota hB).1 h)⟩, ⟨C, hC, fun h => hnC ?_⟩⟩
  exact (prop13_nota (by omega)).1 h

/-! ## Proposiciones 39 y 40 -/

/-- **Proposición 39.a** (l. 1425). `C ≅ A ↑ B` si y solo si `AuC`, `BuC` y `C` está por
debajo (por `u`) de toda cota superior común de `A` y `B`. -/
theorem prop39aO [Ax2O 𝒞] {A B C : 𝒞} :
    (A ≤ᵤ C ∧ B ≤ᵤ C ∧ ∀ D : 𝒞, A ≤ᵤ D → B ≤ᵤ D → C ≤ᵤ D) ↔ C ≅ₜ A ⇧ B := by
  constructor
  · rintro ⟨hA, hB, hmin⟩
    obtain ⟨h₂, h₃⟩ := prop29bO A B
    exact prop15b (hmin _ h₂ h₃) (prop34aO hA hB)
  · intro h
    obtain ⟨h₂, h₃⟩ := prop29bO A B
    exact ⟨prop14b h₂ h.symm, prop14b h₃ h.symm,
      fun D hA hB => prop14a (prop34aO hA hB) h.symm⟩

/-- **Proposición 39.b** (l. 1427). Si existe `m(A,B)`: `C ≅ A ↓ B` si y solo si `CuA`, `CuB`
y toda cota inferior común está por debajo de `C`. (El texto escribe `DuA ∧ DuA`; es errata
por `DuA ∧ DuB`.) -/
theorem prop39bO [Ax2OriginalO 𝒞] {A B C : 𝒞} (h : mExiste A B) :
    (C ≤ᵤ A ∧ C ≤ᵤ B ∧ ∀ D : 𝒞, D ≤ᵤ A → D ≤ᵤ B → D ≤ᵤ C) ↔ C ≅ₜ A ⇩ B := by
  constructor
  · rintro ⟨hA, hB, hmax⟩
    obtain ⟨h₂, h₃⟩ := prop30bO h
    exact prop15b (prop34bO h hA hB) (hmax _ h₂ h₃)
  · intro hc
    obtain ⟨h₂, h₃⟩ := prop30bO h
    exact ⟨prop14a h₂ hc.symm, prop14a h₃ hc.symm,
      fun D hA hB => prop14b (prop34bO h hA hB) hc.symm⟩

-- OPCIÓN 1: la **Proposición 40** deja de valer tal cual (40.b es falsa en el modelo
-- `Bloques`). 40.a pasa a ser equivalente al axioma de modularidad: ver `formula_modularO`.

/-! ## Axioma 3 -/

/-- **Axioma 3 (de Construcción)** (l. 1466). Sean `x < y`, `A ∈ [x]`, `B ∈ [y]` con `AuB`:
* a) `(∀ z < y)(∃ C ∈ [z])(B ≅ A ↑ C)`;
* b) `(∀ w > x)(∃ D ∈ [w])(A ≅ B ↓ D)`, con `m(B,D)` existente (Obs 6.6). -/
class Ax3O (𝒞 : Type*) [EstructuraConglomerado 𝒞] [Ax2O 𝒞] : Prop where
  ax3a : ∀ A B : 𝒞, δ A < δ B → A ≤ᵤ B → ∀ z, z < δ B → ∃ C : 𝒞, δ C = z ∧ B ≅ₜ A ⇧ C
  ax3b : ∀ A B : 𝒞, δ A < δ B → A ≤ᵤ B → ∀ w, δ A < w →
    ∃ D : 𝒞, δ D = w ∧ mExiste B D ∧ A ≅ₜ B ⇩ D

/-! ## Observaciones 6.1 a 6.6 -/

/-- **Obs 6.1** (l. 1476). En Ax3O.a, `CuB`. -/
theorem obs6_1O [Ax2O 𝒞] {A B C : 𝒞} (h : B ≅ₜ A ⇧ C) : C ≤ᵤ B :=
  prop14b (prop29bO A C).2 h.symm

/-- **Obs 6.2** (l. 1477). En Ax3O.b, `AuD`. -/
theorem obs6_2O {A B D : 𝒞} (hm : mExiste B D) (h : A ≅ₜ B ⇩ D) : A ≤ᵤ D :=
  prop14a (prop30bO hm).2 h.symm

/-- **Obs 6.3** (l. 1478). En Ax3O, ni `{C, B}` ni `{D, A}` están en un mismo `ℤ`-espacio
(`{A, B}` tampoco, por hipótesis). -/
theorem obs6_3O {A B C D : 𝒞} {z w : ℤ} (hz : z < δ B) (hw : δ A < w) (hC : δ C = z)
    (hD : δ D = w) : δ C ≠ δ B ∧ δ D ≠ δ A := by
  omega

/-- **Obs 6.6** (l. 1481), en la forma del texto: si `δ(A) ≠ δ(B)` y `A ≅ B ↓ D`, entonces
existe `m(B,D)`. -/
theorem obs6_6_textoO {A B D : 𝒞} (hδ : δ A ≠ δ B) (h : A ≅ₜ B ⇩ D) : mExiste B D := by
  by_contra hm
  rw [show B ⇩ D = B by unfold flechaAbajoO; simp [hm]] at h
  exact hδ h.1

/-! ## Proposiciones 41 a 43 -/

/-- **Proposición 41.a** (l. 1487). Si `x < y` y `AuB`, existe `C ∈ [x]` con `B ≅ A ↑ C` y
`A ≇ C`. -/
theorem prop41aO [Ax2O 𝒞] [Ax3O 𝒞] {A B : 𝒞} (hxy : δ A < δ B) (hAB : A ≤ᵤ B) :
    ∃ C : 𝒞, δ C = δ A ∧ B ≅ₜ A ⇧ C ∧ ¬ A ≅ₜ C := by
  obtain ⟨C, hC, hB⟩ := Ax3O.ax3a A B hxy hAB (δ A) hxy
  refine ⟨C, hC, hB, fun hAC => ?_⟩
  have h1 : A ⇧ C ≅ₜ A := ((prop29dO A C).trans ((prop31bO hAC.symm).trans (prop29dO A A))).trans (prop29aO A)
  have := (hB.trans h1).1
  omega

/-- **Proposición 41.b** (l. 1488). Si `x < y` y `AuB`, existe `D ∈ [y]` con `A ≅ B ↓ D` y
`B ≇ D`. -/
theorem prop41bO [Ax2O 𝒞] [Ax3O 𝒞] {A B : 𝒞} (hxy : δ A < δ B) (hAB : A ≤ᵤ B) :
    ∃ D : 𝒞, δ D = δ B ∧ mExiste B D ∧ A ≅ₜ B ⇩ D ∧ ¬ B ≅ₜ D := by
  obtain ⟨D, hD, hm, hA⟩ := Ax3O.ax3b A B hxy hAB (δ B) hxy
  refine ⟨D, hD, hm, hA, fun hBD => ?_⟩
  have h1 : B ⇩ D ≅ₜ B := ((prop30dO hm).trans (prop31aO hBD.symm ((obs4_10O B D).1.1 hm))).trans (prop30aO B)
  have := (hA.trans h1).1
  omega

/-- **Proposición 42** (l. 1505). Para todo `A` y todo `y`, existe `B ∈ [y]` con `∃ m(A,B)`. -/
theorem prop42O [Ax2O 𝒞] [Ax3O 𝒞] (A : 𝒞) (y : ℤ) : ∃ B : 𝒞, δ B = y ∧ mExiste A B := by
  obtain ⟨C, hC, hCA⟩ := prop16b A (z := min (δ A) y - 1) (by omega)
  obtain ⟨B, hB, hm, -⟩ := Ax3O.ax3b C A (by omega) hCA y (by omega)
  exact ⟨B, hB, hm⟩

/-- **Proposición 43** (l. 1516). Si `x < y`, `x < z` y `δ(A) = x`, existen `B ∈ [y]` y
`C ∈ [z]` con `A ≅ B ↓ C`. -/
theorem prop43O [Ax2O 𝒞] [Ax3O 𝒞] (A : 𝒞) {y z : ℤ} (hy : δ A < y) (hz : δ A < z) :
    ∃ B C : 𝒞, δ B = y ∧ δ C = z ∧ mExiste B C ∧ A ≅ₜ B ⇩ C := by
  obtain ⟨B, hB, hAB⟩ := prop16a A (y := y) hy.le
  obtain ⟨C, hC, hm, hA⟩ := Ax3O.ax3b A B (by omega) hAB z hz
  exact ⟨B, C, hB, hC, hm, hA⟩

/-! ## Proposición 37 completa -/

/-- **Proposición 37.a** (l. 1388). Para todo `y > δ(A)` existe `B ∈ [y]` con `¬ AuB`. -/
theorem prop37aO [Ax2O 𝒞] [Ax3O 𝒞] (A : 𝒞) {y : ℤ} (hy : δ A < y) :
    ∃ B : 𝒞, δ B = y ∧ ¬ A ≤ᵤ B := by
  obtain ⟨C, hC, hAC⟩ := prop16a A (y := y + 1) (by omega)
  obtain ⟨B, hB, hcong⟩ := Ax3O.ax3a A C (by omega) hAC y (by omega)
  refine ⟨B, hB, fun hAB => ?_⟩
  have := (hcong.trans (prop29cO.1 hAB)).1
  omega

/-- **Proposición 37.b** (l. 1390). Para todo `y < δ(A)` existe `B ∈ [y]` con `¬ BuA`. -/
theorem prop37bO [Ax2O 𝒞] [Ax3O 𝒞] (A : 𝒞) {y : ℤ} (hy : y < δ A) :
    ∃ B : 𝒞, δ B = y ∧ ¬ B ≤ᵤ A := by
  obtain ⟨C, hC, hCA⟩ := prop16b A (z := y - 1) (by omega)
  obtain ⟨B, hB, hm, hcong⟩ := Ax3O.ax3b C A (by omega) hCA y (by omega)
  refine ⟨B, hB, fun hBA => ?_⟩
  have hm' : mExiste B A := (obs4_10O A B).1.1 hm
  have h1 : A ⇩ B ≅ₜ B := (prop30dO hm).trans ((prop30cO hm').1 hBA)
  have := (hcong.trans h1).1
  omega

/-- **Proposición 37** completa: `u` cumple D2 en todos los niveles. -/
theorem prop37O [Ax2O 𝒞] [Ax3O 𝒞] (A : 𝒞) :
    (∀ y, δ A < y → ∃ B : 𝒞, δ B = y ∧ ¬ A ≤ᵤ B) ∧
      (∀ y, y < δ A → ∃ B : 𝒞, δ B = y ∧ ¬ B ≤ᵤ A) :=
  ⟨fun _ hy => prop37aO A hy, fun _ hy => prop37bO A hy⟩

end EstructuraConglomerado


end Dimz
