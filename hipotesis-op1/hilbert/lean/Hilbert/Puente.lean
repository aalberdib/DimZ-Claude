import Hilbert.Estructura
import Dimz.OpcionBase

/-!
# Puente: el cociente de un conglomerado de dimz con la opción 1 es una `EstructuraO`

Aquí se conecta la estructura abstracta de `Hilbert/Estructura.lean` con el código de dimz
(`Dimz/Seccion1–4.lean` y `Dimz/OpcionBase.lean`, copiados sin cambios de la carpeta
`hipotesis-op1/lean/Dimz/` del canal).

Dado un conglomerado `𝒞` con `Ax2O` y `Ax3O` (opción 1), el cociente `𝒞/≅` con el orden `u`,
la flecha `⇧` y `δ` cumple **todos** los campos de `EstructuraO`; y si además vale el
`ModularO` de dimz (Ax4), cumple el `ModularO` abstracto. Por eso **todo teorema** de los
archivos `Hilbert/*.lean` probado para una `EstructuraO` vale, tal cual, para cualquier
conglomerado de dimz que cumpla el sistema de la opción 1 (por ejemplo, el modelo LibreP).

Ax1 no se usa en el puente: los campos salen de D0–D2 (Props. 13–16), Ax2O y Ax3O.
-/

namespace Hilbert.Puente

open Dimz Dimz.Conglomerado Dimz.EstructuraConglomerado

set_option warn.classDefReducibility false in
attribute [local instance] EstructuraConglomerado.congSetoid

variable {𝒞 : Type*} [EstructuraConglomerado 𝒞]

/-! ## Lemas en `𝒞` -/

/-- Con Ax2O, `A ⇧ B` está por debajo de toda cota superior común (supremo módulo `≅`). -/
theorem arribaO_le [Ax2O 𝒞] {A B C : 𝒞} (hA : A ≤ᵤ C) (hB : B ≤ᵤ C) : A ⇧ B ≤ᵤ C := by
  obtain ⟨E, hE, -, -, hsub⟩ := Ax2O.ax2b_reforzado A B
  obtain ⟨hδ, hAS, hBS⟩ := arriba_specO A B
  have hmax : max (δ A) (δ B) ≤ MValO A B :=
    max_le (le_MValO (Ax2O.cota A B)).1 (le_MValO (Ax2O.cota A B)).2
  -- `E ≤ᵤ C`
  have hEC : E ≤ᵤ C := by
    have hz : max (δ A) (δ B) ≤ δ C := max_le (obs3_1 hA) (obs3_1 hB)
    exact (hsub (δ C) hz ⟨⟨rfl, hA⟩, ⟨rfl, hB⟩⟩).2
  -- `E ≅ A ⇧ B`
  have hEB : E ≤ᵤ A ⇧ B := by
    have hz : max (δ A) (δ B) ≤ δ (A ⇧ B) := hδ ▸ hmax
    exact (hsub _ hz ⟨⟨rfl, hAS⟩, ⟨rfl, hBS⟩⟩).2
  have hcong : E ≅ₜ A ⇧ B := prop13c.1 ⟨by rw [hE, hδ], hEB⟩
  exact prop14a hEC hcong

/-- Con Ax2O, si `m(A,B)` existe, toda cota inferior común está por debajo de `A ⇩ B`. -/
theorem le_abajoO [Ax2O 𝒞] {A B C : 𝒞} (h : mExiste A B) (hA : C ≤ᵤ A) (hB : C ≤ᵤ B) :
    C ≤ᵤ A ⇩ B := by
  obtain ⟨D, hD, heq⟩ := Ax2O.ax2a A B h
  obtain ⟨hδ, hIA, hIB⟩ := abajo_specO h
  have hmin : mVal A B ≤ min (δ A) (δ B) := le_min (mVal_le h).1 (mVal_le h).2
  have hCD : C ≤ᵤ D := by
    have hz : δ C ≤ min (δ A) (δ B) := le_min (obs3_1 hA) (obs3_1 hB)
    have : C ∈ uInf2 A B (δ C) := ⟨⟨rfl, hA⟩, ⟨rfl, hB⟩⟩
    rw [heq _ hz] at this
    exact this.2
  have hID : A ⇩ B ≤ᵤ D := by
    have hz : δ (A ⇩ B) ≤ min (δ A) (δ B) := hδ ▸ hmin
    have : A ⇩ B ∈ uInf2 A B (δ (A ⇩ B)) := ⟨⟨rfl, hIA⟩, ⟨rfl, hIB⟩⟩
    rw [heq _ hz] at this
    exact this.2
  have hcong : A ⇩ B ≅ₜ D := prop13c.1 ⟨by rw [hD, hδ], hID⟩
  exact prop14b hCD hcong.symm

/-- `⇧` respeta `≅`. -/
theorem arribaO_congr [Ax2O 𝒞] {A A' B B' : 𝒞} (hA : A ≅ₜ A') (hB : B ≅ₜ B') :
    A ⇧ B ≅ₜ A' ⇧ B' := by
  have h1 : A ⇧ B ≤ᵤ A' ⇧ B' :=
    arribaO_le (prop14a (arriba_specO A' B').2.1 hA.symm)
      (prop14a (arriba_specO A' B').2.2 hB.symm)
  have h2 : A' ⇧ B' ≤ᵤ A ⇧ B :=
    arribaO_le (prop14a (arriba_specO A B).2.1 hA) (prop14a (arriba_specO A B).2.2 hB)
  exact prop15b h1 h2

/-! ## El cociente -/

/-- El cociente `𝒞/≅`. -/
abbrev ClaseO (𝒞 : Type*) [EstructuraConglomerado 𝒞] := Quotient (congSetoid (𝒞 := 𝒞))

theorem mk_eq {A B : 𝒞} : (⟦A⟧ : ClaseO 𝒞) = ⟦B⟧ ↔ A ≅ₜ B := Quotient.eq

/-- `δ` en el cociente. -/
def δC (a : ClaseO 𝒞) : ℤ := Quotient.liftOn a δ (fun _ _ h => h.1)

@[simp] theorem δC_mk (A : 𝒞) : δC (⟦A⟧ : ClaseO 𝒞) = δ A := rfl

theorem U_congr {A A' B B' : 𝒞} (hA : A ≅ₜ A') (hB : B ≅ₜ B') : A ≤ᵤ B ↔ A' ≤ᵤ B' :=
  ⟨fun h => prop14b (prop14a h hA) hB, fun h => prop14b (prop14a h hA.symm) hB.symm⟩

/-- `u` en el cociente. -/
def leC (a b : ClaseO 𝒞) : Prop :=
  Quotient.liftOn₂ a b U (fun _ _ _ _ hA hB => propext (U_congr hA hB))

/-- `u` es un orden parcial en `𝒞/≅` (Prop. 15). -/
instance partialOrder : PartialOrder (ClaseO 𝒞) where
  le := leC
  le_refl a := Quotient.inductionOn a prop15a
  le_trans a b c := Quotient.inductionOn₃ a b c fun _ _ _ h₁ h₂ => prop15c h₁ h₂
  le_antisymm a b := Quotient.inductionOn₂ a b fun _ _ h₁ h₂ => Quotient.sound (prop15b h₁ h₂)

@[simp] theorem mk_le {A B : 𝒞} : (⟦A⟧ : ClaseO 𝒞) ≤ ⟦B⟧ ↔ A ≤ᵤ B := Iff.rfl

/-- `⇧` en el cociente (opción 1). -/
noncomputable def arribaC [Ax2O 𝒞] : ClaseO 𝒞 → ClaseO 𝒞 → ClaseO 𝒞 :=
  Quotient.map₂ flechaArribaO (fun _ _ hA _ _ hB => arribaO_congr hA hB)

/-- Con Ax2O, `(𝒞/≅, u, ⇧)` es un semirretículo superior. -/
noncomputable instance semilatticeSup [Ax2O 𝒞] : SemilatticeSup (ClaseO 𝒞) where
  __ := partialOrder
  sup := arribaC
  le_sup_left a b := Quotient.inductionOn₂ a b fun A B => (arriba_specO A B).2.1
  le_sup_right a b := Quotient.inductionOn₂ a b fun A B => (arriba_specO A B).2.2
  sup_le a b c := Quotient.inductionOn₃ a b c fun _ _ _ h₁ h₂ => arribaO_le h₁ h₂

@[simp] theorem mk_sup [Ax2O 𝒞] (A B : 𝒞) : (⟦A⟧ ⊔ ⟦B⟧ : ClaseO 𝒞) = ⟦A ⇧ B⟧ := rfl

/-- `A ⇩ B` es el ínfimo en el cociente cuando `m(A,B)` existe. -/
theorem isGLB_abajo [Ax2O 𝒞] {A B : 𝒞} (h : mExiste A B) :
    IsGLB {(⟦A⟧ : ClaseO 𝒞), ⟦B⟧} ⟦A ⇩ B⟧ := by
  refine ⟨?_, ?_⟩
  · rintro x (rfl | rfl)
    · exact (abajo_specO h).2.1
    · exact (abajo_specO h).2.2
  · intro c hc
    induction c using Quotient.inductionOn with
    | h C =>
      exact le_abajoO h (hc (Set.mem_insert _ _)) (hc (Set.mem_insert_of_mem _ rfl))

theorem δ_lt_cociente {a b : ClaseO 𝒞} (h : a < b) : δC a < δC b := by
  induction a using Quotient.inductionOn with
  | h A =>
  induction b using Quotient.inductionOn with
  | h B =>
    have hle : A ≤ᵤ B := h.le
    rcases (obs3_1 hle).lt_or_eq with hlt | heq
    · exact hlt
    · exact absurd (Quotient.sound (prop13c.1 ⟨heq, hle⟩)) h.ne

/-- **Puente.** Con `Ax2O` y `Ax3O`, el cociente `𝒞/≅` es una `EstructuraO`. -/
noncomputable instance estructuraO [Ax2O 𝒞] [Ax3O 𝒞] : EstructuraO (ClaseO 𝒞) where
  __ := semilatticeSup
  δ := δC
  δ_lt := δ_lt_cociente
  arriba a k hk := by
    induction a using Quotient.inductionOn with
    | h A =>
      obtain ⟨B, hB, hAB⟩ := prop16a A hk
      exact ⟨⟦B⟧, hAB, hB⟩
  abajo a k hk := by
    induction a using Quotient.inductionOn with
    | h A =>
      obtain ⟨C, hC, hCA⟩ := prop16b A hk
      exact ⟨⟦C⟧, hCA, hC⟩
  inf_ex a b c hca hcb := by
    induction a using Quotient.inductionOn with
    | h A =>
    induction b using Quotient.inductionOn with
    | h B =>
    induction c using Quotient.inductionOn with
    | h C =>
      exact ⟨_, isGLB_abajo (prop22c hca hcb)⟩
  ax3a a b hab z hz := by
    induction a using Quotient.inductionOn with
    | h A =>
    induction b using Quotient.inductionOn with
    | h B =>
      obtain ⟨C, hC, hBC⟩ := Ax3O.ax3a A B (δ_lt_cociente hab) hab.le z hz
      exact ⟨⟦C⟧, hC, (Quotient.sound hBC).symm⟩
  ax3b a b hab w hw := by
    induction a using Quotient.inductionOn with
    | h A =>
    induction b using Quotient.inductionOn with
    | h B =>
      obtain ⟨D, hD, hm, hAD⟩ := Ax3O.ax3b A B (δ_lt_cociente hab) hab.le w hw
      refine ⟨⟦D⟧, hD, ?_⟩
      have := isGLB_abajo (𝒞 := 𝒞) hm
      have e : (⟦A⟧ : ClaseO 𝒞) = ⟦B ⇩ D⟧ := Quotient.sound hAD
      rw [← e] at this
      exact this

@[simp] theorem δ_mk [Ax2O 𝒞] [Ax3O 𝒞] (A : 𝒞) :
    EstructuraO.δ (⟦A⟧ : ClaseO 𝒞) = δ A := rfl

/-- **Puente para Ax4.** El `ModularO` de dimz da el `ModularO` abstracto en el cociente. -/
instance modularO [Ax2O 𝒞] [Ax3O 𝒞] [EstructuraConglomerado.ModularO 𝒞] :
    Hilbert.ModularO (ClaseO 𝒞) where
  modular a b d hd := by
    induction a using Quotient.inductionOn with
    | h A =>
    induction b using Quotient.inductionOn with
    | h B =>
      have hm : mExiste A B := by
        induction d using Quotient.inductionOn with
        | h D => exact prop22c (hd.1 (Set.mem_insert _ _)) (hd.1 (Set.mem_insert_of_mem _ rfl))
      have hdeq : d = ⟦A ⇩ B⟧ := hd.unique (isGLB_abajo hm)
      subst hdeq
      show δ (A ⇧ B) + δ (A ⇩ B) = δ A + δ B
      rw [(arriba_specO A B).1, (abajo_specO hm).1, EstructuraConglomerado.ModularO.modular A B hm]
      ring

end Hilbert.Puente
