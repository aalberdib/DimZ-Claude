import Dimz.Seccion3

/-!
# Dimensiones en ℤ, Sección 4: Axiomas de incidencia (`m`, `M` y Ax2)

Copia **parcial** (para la opción 1) de `dimz/lean/Dimz/Seccion4.lean` de
dimz-inicio: las definiciones y lemas se copian sin cambios; se omiten las proposiciones que
no usa el modelo `LibreP`.
-/

set_option linter.style.show false
set_option linter.style.numericProjections false

namespace Dimz

namespace EstructuraConglomerado

open Conglomerado

variable {𝒞 : Type*} [EstructuraConglomerado 𝒞]

/-- **Definición 13** (l. 808). `δ(X) = {w ∈ ℤ : ∃ A ∈ X, δ(A) = w}`. -/
abbrev deltaIm (X : Set 𝒞) : Set ℤ := δ '' X

/-- "`∃ m(A,B)`": `δ(u_*(A,B)) ≠ ∅`, equivalentemente `u_*(A,B) ≠ ∅`. -/
def mExiste (A B : 𝒞) : Prop := (orbInf2 A B).Nonempty

/-- **Definición 14.a** (l. 873). `m(A,B) = max δ(u_*(A,B))`. -/
noncomputable def mVal (A B : 𝒞) : ℤ := sSup (deltaIm (orbInf2 A B))

open Classical in
/-- **Definición 14** (l. 873). -/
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

/-- **Proposición 22.a** (l. 1006). -/
theorem prop22a {A B : 𝒞} (h : mExiste A B) :
    ∃ D : 𝒞, δ D = mVal A B ∧ D ≤ᵤ A ∧ D ≤ᵤ B := by
  obtain ⟨D, hD, hδ⟩ := (mVal_isGreatest h).1
  exact ⟨D, hδ, mem_orbInf2.1 hD⟩

/-- **Proposición 22.c** (l. 1008). -/
theorem prop22c {A B C : 𝒞} (hA : C ≤ᵤ A) (hB : C ≤ᵤ B) : mExiste A B := (le_mVal hA hB).1

/-- `m(A,B) ≤ min{δA, δB}` (parte de la Obs 4.4). -/
theorem mVal_le {A B : 𝒞} (h : mExiste A B) : mVal A B ≤ δ A ∧ mVal A B ≤ δ B := by
  obtain ⟨D, hD, hA, hB⟩ := prop22a h
  rw [← hD]
  exact ⟨hA.1, hB.1⟩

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

/-- **Obs 4.8** (l. 985). Si `AuB`, `m(A,B) = x` y `M(A,B) = y`. -/
theorem obs4_8 {A B : 𝒞} (h : A ≤ᵤ B) :
    mExiste A B ∧ mVal A B = δ A ∧ MVal A B = δ B := by
  obtain ⟨hex, hle⟩ := le_mVal (prop15a A) h
  have hm : mVal A B = δ A := le_antisymm (mVal_le hex).1 hle
  refine ⟨hex, hm, ?_⟩
  simp only [MVal, hex, ite_true, hm]
  ring

/-- **Proposición 23** (l. 1027). -/
theorem prop23 {A B : 𝒞} (hAB : δ A = δ B) (h : mExiste A B) (hm : mVal A B = δ A) :
    A ≅ₜ B := by
  obtain ⟨D, hD, hDA, hDB⟩ := prop22a h
  have h₁ : D ≅ₜ A := prop13c.1 ⟨by rw [hD, hm], hDA⟩
  have h₂ : D ≅ₜ B := prop13c.1 ⟨by rw [hD, hm, hAB], hDB⟩
  exact h₁.symm.trans h₂

end EstructuraConglomerado

end Dimz
