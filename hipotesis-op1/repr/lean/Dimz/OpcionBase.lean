import Dimz.Seccion4

/-!
# Base de la opción 1 (copia mínima para la opción 1)

Definiciones copiadas **sin cambios de enunciado** de los archivos de dimz-inicio
`dimz/lean/OrdenAlt.lean` (`MValO`, `Ax2O`, `⇧`, `⇩`, `Ax3O`), `dimz/lean/Opcion1.lean`
(`ModularO`) y `dimz/lean/Direccion.lean` (`ParaleloO`, `dirSet`, `dComun`, `AxDireccion`),
con solo los lemas que necesita el modelo `LibreP`. Así el modelo nuevo se puede llevar al
proyecto completo sin tocar ningún enunciado.

Única diferencia de prueba: `MValO_isLeast` se prueba directamente (en OrdenAlt sale de
`MSup_isLeast` de `Ax2Debil`, que define `MSup` con la misma fórmula, por `rfl`).
-/

set_option linter.style.show false
set_option linter.style.numericProjections false

namespace Dimz

namespace EstructuraConglomerado

open Conglomerado

variable {𝒞 : Type*} [EstructuraConglomerado 𝒞]

/-! ## De `OrdenAlt.lean` -/

/-- `M(A,B)` por el orden: el menor nivel de las cotas superiores comunes. -/
noncomputable def MValO (A B : 𝒞) : ℤ := sInf (deltaIm (orbSup2 A B))

/-- `M(A,B)` es el menor nivel de las cotas superiores comunes, si hay alguna. -/
theorem MValO_isLeast {A B : 𝒞} (h : (orbSup2 A B).Nonempty) :
    IsLeast (deltaIm (orbSup2 A B)) (MValO A B) := by
  have hb : BddBelow (deltaIm (orbSup2 A B)) := by
    refine ⟨max (δ A) (δ B), ?_⟩
    rintro _ ⟨C, hC, rfl⟩
    rw [mem_orbSup2] at hC
    exact max_le hC.1.1 hC.2.1
  exact ⟨Int.csInf_mem (h.image δ) hb, fun _ hz => csInf_le hb hz⟩

/-- Toda cota superior común `C` está en un nivel `≥ M(A,B)` (dual de `le_mVal`). -/
theorem MValO_le {A B C : 𝒞} (hA : A ≤ᵤ C) (hB : B ≤ᵤ C) : MValO A B ≤ δ C :=
  (MValO_isLeast ⟨C, mem_orbSup2.2 ⟨hA, hB⟩⟩).2 ⟨C, mem_orbSup2.2 ⟨hA, hB⟩, rfl⟩

/-- `max{δA, δB} ≤ M(A,B)` (parte de la Obs 4.4). -/
theorem le_MValO {A B : 𝒞} (h : (orbSup2 A B).Nonempty) :
    δ A ≤ MValO A B ∧ δ B ≤ MValO A B := by
  obtain ⟨C, hC, hCe⟩ := (MValO_isLeast h).1
  obtain ⟨hA, hB⟩ := mem_orbSup2.1 hC
  rw [← hCe]
  exact ⟨hA.1, hB.1⟩

/-- **Obs 4.10** (l. 994). `m(A,B) = m(B,A)` y `M(A,B) = M(B,A)`. -/
theorem obs4_10O (A B : 𝒞) :
    (mExiste A B ↔ mExiste B A) ∧ mVal A B = mVal B A ∧ MValO A B = MValO B A := by
  have h := orbInf2_comm A B
  refine ⟨by rw [mExiste, mExiste, h], by rw [mVal, mVal, h], ?_⟩
  unfold MValO
  rw [orbSup2_comm]

/-- Con `δE ≥ max{δA,δB}`, basta la igualdad en los niveles `z ≥ max{δA,δB}`. -/
theorem reforzado_iff_niveles_supO (A B E : 𝒞) (hE : max (δ A) (δ B) ≤ δ E) :
    (A ≤ᵤ E ∧ B ≤ᵤ E ∧ ∀ z, max (δ A) (δ B) ≤ z → uSup2 A B z ⊆ uSup E z) ↔
      ∀ z, max (δ A) (δ B) ≤ z → uSup2 A B z = uSup E z := by
  constructor
  · rintro ⟨hA, hB, hinc⟩ z hz
    ext C
    rw [mem_uSup2]
    constructor
    · rintro ⟨hz', hAC, hBC⟩
      exact ⟨hz', ((hinc z hz) (mem_uSup2.2 ⟨hz', hAC, hBC⟩)).2⟩
    · rintro ⟨hz', hEC⟩
      exact ⟨hz', prop15c hA hEC, prop15c hB hEC⟩
  · intro h
    have hmem : E ∈ uSup2 A B (δ E) := by
      rw [h _ hE]
      exact ⟨rfl, prop15a E⟩
    obtain ⟨-, hA, hB⟩ := mem_uSup2.1 hmem
    exact ⟨hA, hB, fun z hz => (h z hz).le⟩

/-- **Axioma 2 de la opción 1** (copia literal de `OrdenAlt.Ax2O`). -/
class Ax2O (𝒞 : Type*) [EstructuraConglomerado 𝒞] : Prop where
  /-- Toda pareja tiene cota superior común (C1). -/
  cota : ∀ A B : 𝒞, (orbSup2 A B).Nonempty
  /-- Ax2O.a con igualdad. -/
  ax2a : ∀ A B : 𝒞, mExiste A B → ∃ D : 𝒞, δ D = mVal A B ∧
    ∀ z, z ≤ min (δ A) (δ B) → uInf2 A B z = uInf D z
  /-- Ax2O.b con igualdad. -/
  ax2b : ∀ A B : 𝒞, ∃ E : 𝒞, δ E = MValO A B ∧
    ∀ z, max (δ A) (δ B) ≤ z → uSup2 A B z = uSup E z

/-- Con Ax2O, el `E` de Ax2O.b cumple `AuE`, `BuE` y la inclusión (forma reforzada). -/
theorem Ax2O.ax2b_reforzado [Ax2O 𝒞] (A B : 𝒞) : ∃ E : 𝒞, δ E = MValO A B ∧ A ≤ᵤ E ∧ B ≤ᵤ E ∧
    ∀ z, max (δ A) (δ B) ≤ z → uSup2 A B z ⊆ uSup E z := by
  obtain ⟨E, hE, heq⟩ := Ax2O.ax2b A B
  have hmax : max (δ A) (δ B) ≤ δ E := by
    rw [hE]; exact max_le (le_MValO (Ax2O.cota A B)).1 (le_MValO (Ax2O.cota A B)).2
  exact ⟨E, hE, (reforzado_iff_niveles_supO A B E hmax).2 heq⟩

/-- **Proposición 22.b**. Existe `C ∈ [M(A,B)]` con `AuC ∧ BuC`. -/
theorem prop22bO [Ax2O 𝒞] (A B : 𝒞) : ∃ C : 𝒞, δ C = MValO A B ∧ A ≤ᵤ C ∧ B ≤ᵤ C := by
  obtain ⟨E, hE, hA, hB, -⟩ := Ax2O.ax2b_reforzado A B
  exact ⟨E, hE, hA, hB⟩

/-- `A ↑ B` (opción 1). -/
noncomputable def flechaArribaO [Ax2O 𝒞] (A B : 𝒞) : 𝒞 := Classical.choose (prop22bO A B)

open Classical in
/-- `A ↓ B` (opción 1). -/
noncomputable def flechaAbajoO (A B : 𝒞) : 𝒞 :=
  if h : mExiste A B then Classical.choose (prop22a h) else A

@[inherit_doc] scoped infixl:65 " ⇧ " => EstructuraConglomerado.flechaArribaO
@[inherit_doc] scoped infixl:70 " ⇩ " => EstructuraConglomerado.flechaAbajoO

theorem arriba_specO [Ax2O 𝒞] (A B : 𝒞) :
    δ (A ⇧ B) = MValO A B ∧ A ≤ᵤ A ⇧ B ∧ B ≤ᵤ A ⇧ B :=
  Classical.choose_spec (prop22bO A B)

theorem abajo_specO {A B : 𝒞} (h : mExiste A B) :
    δ (A ⇩ B) = mVal A B ∧ A ⇩ B ≤ᵤ A ∧ A ⇩ B ≤ᵤ B := by
  unfold flechaAbajoO
  simp only [h, ↓reduceDIte]
  exact Classical.choose_spec (prop22a h)

/-- **Axioma 3 (de Construcción)**, opción 1 (copia literal de `OrdenAlt.Ax3O`). -/
class Ax3O (𝒞 : Type*) [EstructuraConglomerado 𝒞] [Ax2O 𝒞] : Prop where
  ax3a : ∀ A B : 𝒞, δ A < δ B → A ≤ᵤ B → ∀ z, z < δ B → ∃ C : 𝒞, δ C = z ∧ B ≅ₜ A ⇧ C
  ax3b : ∀ A B : 𝒞, δ A < δ B → A ≤ᵤ B → ∀ w, δ A < w →
    ∃ D : 𝒞, δ D = w ∧ mExiste B D ∧ A ≅ₜ B ⇩ D

/-! ## De `Opcion1.lean` -/

/-- **Axioma modular**: para toda pareja con `m`, `M(A,B) + m(A,B) = δA + δB`. -/
class ModularO (𝒞 : Type*) [EstructuraConglomerado 𝒞] : Prop where
  modular : ∀ A B : 𝒞, mExiste A B → MValO A B = δ A + δ B - mVal A B

/-! ## De `Direccion.lean` -/

/-- `C ∥ D`: mismo nivel, y congruentes o bien disjuntos (sin `m`) con unión un nivel arriba. -/
def ParaleloO (C D : 𝒞) : Prop :=
  δ C = δ D ∧ (C ≅ₜ D ∨ (¬ mExiste C D ∧ MValO C D = δ C + 1))

theorem paraleloO_refl (C : 𝒞) : ParaleloO C C := ⟨rfl, Or.inl (cong_refl C)⟩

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

/-- **Axioma de dirección** (copia literal de `Direccion.AxDireccion`). -/
class AxDireccion (𝒞 : Type*) [EstructuraConglomerado 𝒞] : Prop where
  existe : ∀ A B : 𝒞, (dirSet A B).Nonempty
  con_m : ∀ A B : 𝒞, mExiste A B → dComun A B = mVal A B
  sin_m : ∀ A B : 𝒞, ¬ mExiste A B → MValO A B = δ A + δ B - dComun A B + 1

end EstructuraConglomerado

end Dimz
