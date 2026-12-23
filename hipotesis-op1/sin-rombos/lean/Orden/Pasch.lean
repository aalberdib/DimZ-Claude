import Orden.Separacion
import Resto.Valuacion

/-!
# Axiomas de orden reforzados AxO1 y AxO2, y el grupo II de Hilbert en toda carta afín

Marco: retículo valuado de la opción 1 (`Resto.Valuado`: retículo, `v` estrictamente monótona y
modular). **Todo vale sobre un fondo `o` de cualquier nivel `v o ∈ ℤ`, también negativo**, y no se
usa ningún axioma distributivo.

Sobre el fondo `o`: punto = objeto `X ≥ o` con `v X = v o + 1`, recta = `v o + 2`, plano = `v o + 3`.

* **AxO1 (separación)**: en cada recta sobre cada fondo, la relación `S` cumple los axiomas de
  separación de Coxeter (`Orden.Sep`).
* **AxO2 (perspectividad)**: en cada plano, la proyección central `X ↦ (Z ⊔ X) ⊓ m` desde un punto
  `Z` fuera de dos rectas `ℓ, m` lleva separaciones de `ℓ` a separaciones de `m`.

**Carta afín**: se fija una recta `h` del plano (la recta impropia). Puntos afines: los que no
están en `h`. `B` está entre `A` y `C` si `AC // B X∞`, con `X∞ = (A ⊔ C) ⊓ h`.

Teoremas (sobre todo fondo, todo plano y toda recta impropia):
`hilbert_II1`, `hilbert_II2`, `hilbert_II3`, `hilbert_densidad` y `hilbert_II4` (Pasch).
-/

set_option linter.unusedSectionVars false

namespace Orden

open Resto Resto.Valuado

variable {α : Type*} [Lattice α] [Valuado α]

/-! ## Puntos, rectas y planos sobre un fondo -/

/-- Punto sobre el fondo `o`. -/
def Pto (o X : α) : Prop := o ≤ X ∧ v X = v o + 1
/-- Recta sobre el fondo `o`. -/
def Rec (o X : α) : Prop := o ≤ X ∧ v X = v o + 2
/-- Plano sobre el fondo `o`. -/
def Pla (o X : α) : Prop := o ≤ X ∧ v X = v o + 3

/-- Los puntos de la recta `ℓ` sobre el fondo `o`. -/
def Ptos (o ℓ : α) : Set α := {X | Pto o X ∧ X ≤ ℓ}

theorem pto_eq {o X Y : α} (hX : Pto o X) (hY : Pto o Y) (h : X ≤ Y) : X = Y :=
  eq_of_le_v h (by rw [hX.2, hY.2])

theorem rec_eq {o X Y : α} (hX : Rec o X) (hY : Rec o Y) (h : X ≤ Y) : X = Y :=
  eq_of_le_v h (by rw [hX.2, hY.2])

/-- Dos puntos distintos sobre `o` se cortan en `o` y generan una recta sobre `o`. -/
theorem pto_inf {o X Y : α} (hX : Pto o X) (hY : Pto o Y) (hne : X ≠ Y) :
    X ⊓ Y = o ∧ Rec o (X ⊔ Y) := by
  have hle : o ≤ X ⊓ Y := le_inf hX.1 hY.1
  have hne' : X ⊓ Y ≠ X := fun e => hne (pto_eq hX hY (e ▸ inf_le_right))
  have h1 := v_lt_of_lt_of_le inf_le_left hne'
  have h2 := v_mono hle
  have hv : v (X ⊓ Y) = v o := by rw [hX.2] at h1; omega
  have heq : X ⊓ Y = o := (eq_of_le_v hle hv.symm).symm
  refine ⟨heq, hX.1.trans le_sup_left, ?_⟩
  have := Valuado.v_mod X Y
  rw [heq, hX.2, hY.2] at this; omega

/-- Dos puntos distintos de una recta la generan. -/
theorem sup_eq_rec {o ℓ X Y : α} (hℓ : Rec o ℓ) (hX : Pto o X) (hY : Pto o Y) (hXℓ : X ≤ ℓ)
    (hYℓ : Y ≤ ℓ) (hne : X ≠ Y) : X ⊔ Y = ℓ :=
  rec_eq (pto_inf hX hY hne).2 hℓ (sup_le hXℓ hYℓ)

/-- **Dos rectas distintas de un plano se cortan en un punto** (sobre todo fondo). -/
theorem corte {o P ℓ m : α} (hP : Pla o P) (hℓ : Rec o ℓ) (hm : Rec o m) (hℓP : ℓ ≤ P)
    (hmP : m ≤ P) (hne : ℓ ≠ m) : Pto o (ℓ ⊓ m) := by
  have hne' : ℓ ⊔ m ≠ ℓ := fun e => hne (rec_eq hm hℓ (e ▸ le_sup_right)).symm
  have h1 := v_lt_of_lt_of_le le_sup_left hne'.symm
  have h2 := v_mono (sup_le hℓP hmP)
  have := Valuado.v_mod ℓ m
  rw [hℓ.2, hm.2] at this
  rw [hℓ.2] at h1; rw [hP.2] at h2
  exact ⟨le_inf hℓ.1 hm.1, by omega⟩

theorem corte_eq {o P ℓ m X : α} (hP : Pla o P) (hℓ : Rec o ℓ) (hm : Rec o m) (hℓP : ℓ ≤ P)
    (hmP : m ≤ P) (hne : ℓ ≠ m) (hX : Pto o X) (hXℓ : X ≤ ℓ) (hXm : X ≤ m) : ℓ ⊓ m = X :=
  (pto_eq hX (corte hP hℓ hm hℓP hmP hne) (le_inf hXℓ hXm)).symm

/-- La proyección desde `Z` deja fijo un punto de la recta de llegada. -/
theorem proy_fija {o P m Z X : α} (hP : Pla o P) (hm : Rec o m) (hmP : m ≤ P) (hZ : Pto o Z)
    (hZP : Z ≤ P) (hZm : ¬ Z ≤ m) (hX : Pto o X) (hXm : X ≤ m) : (Z ⊔ X) ⊓ m = X := by
  have hne : Z ≠ X := fun e => hZm (e ▸ hXm)
  have hr := (pto_inf hZ hX hne).2
  exact corte_eq hP hr hm (sup_le hZP (hXm.trans hmP)) hmP
    (fun e => hZm (e ▸ le_sup_left)) hX le_sup_right hXm

/-- Si `Z` y `X` están en la recta `k`, la proyección de `X` desde `Z` es `k ⊓ m`. -/
theorem proy_recta {o k m Z X : α} (hk : Rec o k) (hZ : Pto o Z) (hX : Pto o X) (hZk : Z ≤ k)
    (hXk : X ≤ k) (hne : Z ≠ X) : (Z ⊔ X) ⊓ m = k ⊓ m := by
  rw [sup_eq_rec hk hZ hX hZk hXk hne]

/-! ## Los axiomas AxO1 y AxO2 -/

/-- La separación restringida a los puntos de la recta `ℓ` sobre `o`. -/
def SepEn (S : α → α → α → α → Prop) (o ℓ : α) (a b c d : α) : Prop :=
  S a b c d ∧ a ∈ Ptos o ℓ ∧ b ∈ Ptos o ℓ ∧ c ∈ Ptos o ℓ ∧ d ∈ Ptos o ℓ

/-- **AxO1 (separación)**: sobre cada fondo `o`, de cualquier nivel, cada recta cumple los
axiomas de separación. -/
def AxO1 (S : α → α → α → α → Prop) : Prop :=
  ∀ o ℓ : α, Rec o ℓ → Sep (Ptos o ℓ) (SepEn S o ℓ)

/-- **AxO2 (perspectividad)**: la proyección central conserva la separación. -/
def AxO2 (S : α → α → α → α → Prop) : Prop :=
  ∀ o P ℓ m Z : α, Pla o P → Rec o ℓ → Rec o m → ℓ ≤ P → m ≤ P → Pto o Z → Z ≤ P → ¬ Z ≤ ℓ →
    ¬ Z ≤ m → ∀ a b c d, SepEn S o ℓ a b c d →
      SepEn S o m ((Z ⊔ a) ⊓ m) ((Z ⊔ b) ⊓ m) ((Z ⊔ c) ⊓ m) ((Z ⊔ d) ⊓ m)

/-! ## La carta afín: se quita la recta impropia `h` del plano `P` -/

/-- Punto afín del plano `P` (sobre `o`) respecto de la recta impropia `h`. -/
def Afin (o P h X : α) : Prop := Pto o X ∧ X ≤ P ∧ ¬ X ≤ h

/-- `B` está entre `A` y `C` en la carta: `AC // B X∞`, `X∞ = (A ⊔ C) ⊓ h`. -/
def EntreAf (S : α → α → α → α → Prop) (o h A B C : α) : Prop :=
  SepEn S o (A ⊔ C) A C B ((A ⊔ C) ⊓ h)

section Carta

variable {S : α → α → α → α → Prop} {o P h : α}

/-- Datos de una recta afín `A ⊔ C`. -/
theorem recta_afin (hP : Pla o P) (hh : Rec o h) (hhP : h ≤ P) {A C : α} (hA : Afin o P h A)
    (hC : Afin o P h C) (hAC : A ≠ C) :
    Rec o (A ⊔ C) ∧ A ⊔ C ≤ P ∧ A ⊔ C ≠ h ∧ Pto o ((A ⊔ C) ⊓ h) ∧
      (A ⊔ C) ⊓ h ≠ A ∧ (A ⊔ C) ⊓ h ≠ C := by
  have hr := (pto_inf hA.1 hC.1 hAC).2
  have hne : A ⊔ C ≠ h := fun e => hA.2.2 (e ▸ le_sup_left)
  refine ⟨hr, sup_le hA.2.1 hC.2.1, hne, corte hP hr hh (sup_le hA.2.1 hC.2.1) hhP hne, ?_, ?_⟩
  · intro e; exact hA.2.2 (e ▸ inf_le_right)
  · intro e; exact hC.2.2 (e ▸ inf_le_right)

/-- Un punto de una recta afín que no es su punto impropio es afín. -/
theorem afin_de_recta (hP : Pla o P) (hh : Rec o h) (hhP : h ≤ P) {A C B : α}
    (hA : Afin o P h A) (hC : Afin o P h C) (hAC : A ≠ C) (hB : Pto o B) (hBl : B ≤ A ⊔ C)
    (hBx : B ≠ (A ⊔ C) ⊓ h) : Afin o P h B := by
  obtain ⟨-, hlP, -, hx, -, -⟩ := recta_afin hP hh hhP hA hC hAC
  refine ⟨hB, hBl.trans hlP, fun hBh => hBx (pto_eq hB hx (le_inf hBl hBh))⟩

theorem ne_de_entre {A B C : α} (hA : Afin o P h A) (he : EntreAf S o h A B C) : A ≠ C := by
  rintro rfl
  have hx := he.2.2.2.2
  rw [sup_idem] at hx
  exact hA.2.2 (inf_eq_left.1 (pto_eq hx.1 hA.1 hx.2))

/-- **II.1 de Hilbert en la carta** (todo fondo, todo nivel): si `B` está entre `A` y `C`, los tres
son puntos afines distintos de una misma recta y `B` está entre `C` y `A`. -/
theorem hilbert_II1 (h1 : AxO1 S) (hP : Pla o P) (hh : Rec o h) (hhP : h ≤ P) {A B C : α}
    (hA : Afin o P h A) (hC : Afin o P h C) (he : EntreAf S o h A B C) :
    A ≠ B ∧ A ≠ C ∧ B ≠ C ∧ Afin o P h B ∧ B ≤ A ⊔ C ∧ EntreAf S o h C B A := by
  have hAC := ne_de_entre hA he
  obtain ⟨hr, -, -, -, -, -⟩ := recta_afin hP hh hhP hA hC hAC
  have hs := h1 o _ hr
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := hs.dist he
  obtain ⟨-, -, hBm, -⟩ := hs.mem he
  refine ⟨d2, d1, d4.symm, afin_de_recta hP hh hhP hA hC hAC hBm.1 hBm.2 d6, hBm.2, ?_⟩
  have := hs.simA he
  unfold EntreAf; rw [sup_comm]; exact this

/-- La relación `EntreAf` sobre una recta afín fija `ℓ = A ⊔ C`, vista como `EntreX` de la
separación de `ℓ` con punto impropio `ℓ ⊓ h`. -/
theorem entreAf_iff {ℓ A B C : α} (hAC : A ⊔ C = ℓ) :
    EntreAf S o h A B C ↔ Sep.EntreX (SepEn S o ℓ) (ℓ ⊓ h) A B C := by
  unfold EntreAf Sep.EntreX; rw [hAC]

/-- **II.2 de Hilbert en la carta**: dados dos puntos afines distintos `A, C` hay un punto afín
`B` de la recta `A ⊔ C` con `C` entre `A` y `B`. -/
theorem hilbert_II2 (h1 : AxO1 S) (hP : Pla o P) (hh : Rec o h) (hhP : h ≤ P) {A C : α}
    (hA : Afin o P h A) (hC : Afin o P h C) (hAC : A ≠ C) :
    ∃ B, Afin o P h B ∧ B ≤ A ⊔ C ∧ EntreAf S o h A C B := by
  obtain ⟨hr, -, -, hx, hxA, hxC⟩ := recta_afin hP hh hhP hA hC hAC
  have hs := h1 o _ hr
  obtain ⟨B, hBm, hBx, hB⟩ := hs.existe_mas_alla (x := (A ⊔ C) ⊓ h) ⟨hA.1, le_sup_left⟩
    ⟨hC.1, le_sup_right⟩ ⟨hx, inf_le_left⟩ hAC hxA.symm hxC.symm
  have hAB : A ≠ B := (hs.dist hB).1
  have hl : A ⊔ B = A ⊔ C := sup_eq_rec hr hA.1 hBm.1 le_sup_left hBm.2 hAB
  exact ⟨B, afin_de_recta hP hh hhP hA hC hAC hBm.1 hBm.2 hBx, hBm.2,
    (entreAf_iff hl).2 hB⟩

/-- **Densidad en la carta**: entre dos puntos afines distintos hay otro. -/
theorem hilbert_densidad (h1 : AxO1 S) (hP : Pla o P) (hh : Rec o h) (hhP : h ≤ P) {A C : α}
    (hA : Afin o P h A) (hC : Afin o P h C) (hAC : A ≠ C) :
    ∃ B, Afin o P h B ∧ EntreAf S o h A B C := by
  obtain ⟨hr, -, -, hx, hxA, hxC⟩ := recta_afin hP hh hhP hA hC hAC
  have hs := h1 o _ hr
  obtain ⟨B, hBm, hBx, hB⟩ := hs.existe_entre (x := (A ⊔ C) ⊓ h) ⟨hA.1, le_sup_left⟩
    ⟨hC.1, le_sup_right⟩ ⟨hx, inf_le_left⟩ hAC hxA.symm hxC.symm
  exact ⟨B, afin_de_recta hP hh hhP hA hC hAC hBm.1 hBm.2 hBx, hB⟩

/-- **II.3 de Hilbert en la carta**: de tres puntos afines distintos de una recta, exactamente uno
está entre los otros dos. -/
theorem hilbert_II3 (h1 : AxO1 S) (hP : Pla o P) (hh : Rec o h) (hhP : h ≤ P) {A B C : α}
    (hA : Afin o P h A) (hB : Afin o P h B) (hC : Afin o P h C) (hAB : A ≠ B) (hAC : A ≠ C)
    (hBC : B ≠ C) (hcol : B ≤ A ⊔ C) :
    (EntreAf S o h A B C ∨ EntreAf S o h B A C ∨ EntreAf S o h A C B) ∧
      ¬ (EntreAf S o h A B C ∧ EntreAf S o h B A C) ∧
      ¬ (EntreAf S o h A B C ∧ EntreAf S o h A C B) ∧
      ¬ (EntreAf S o h B A C ∧ EntreAf S o h A C B) := by
  obtain ⟨hr, -, -, hx, hxA, hxC⟩ := recta_afin hP hh hhP hA hC hAC
  have hs := h1 o _ hr
  have hAB' : A ⊔ B = A ⊔ C := sup_eq_rec hr hA.1 hB.1 le_sup_left hcol hAB
  have hBC' : B ⊔ C = A ⊔ C := sup_eq_rec hr hB.1 hC.1 hcol le_sup_right hBC
  have hxB : (A ⊔ C) ⊓ h ≠ B := fun e => hB.2.2 (e ▸ inf_le_right)
  rw [entreAf_iff rfl, entreAf_iff hBC', entreAf_iff hAB']
  exact hs.exactamente_uno ⟨hA.1, le_sup_left⟩ ⟨hB.1, hcol⟩ ⟨hC.1, le_sup_right⟩
    ⟨hx, inf_le_left⟩ hAB hAC hBC hxA.symm hxB.symm hxC.symm

/-- **II.4 de Hilbert (Pasch) en la carta**, sobre todo fondo y todo nivel: si una recta afín `ℓ`
del plano no pasa por los vértices del triángulo `ABC` y corta el lado `AB` en un punto entre `A`
y `B`, entonces corta el lado `AC` o el lado `BC` en un punto interior. -/
theorem hilbert_II4 (h1 : AxO1 S) (h2 : AxO2 S) (hP : Pla o P) (hh : Rec o h) (hhP : h ≤ P)
    {A B C ℓ D : α} (hA : Afin o P h A) (hB : Afin o P h B) (hC : Afin o P h C)
    (hnc : ¬ C ≤ A ⊔ B) (hℓ : Rec o ℓ) (hℓP : ℓ ≤ P) (hℓh : ℓ ≠ h) (hAℓ : ¬ A ≤ ℓ)
    (hBℓ : ¬ B ≤ ℓ) (hCℓ : ¬ C ≤ ℓ) (hDℓ : D ≤ ℓ) (hD : EntreAf S o h A D B) :
    (∃ F, F ≤ ℓ ∧ EntreAf S o h A F C) ∨ (∃ E, E ≤ ℓ ∧ EntreAf S o h B E C) := by
  have hAB : A ≠ B := ne_de_entre hA hD
  have hAC : A ≠ C := fun e => hnc (e ▸ le_sup_left)
  have hBC : B ≠ C := fun e => hnc (e ▸ le_sup_right)
  obtain ⟨rAB, pAB, -, xAB, -, -⟩ := recta_afin hP hh hhP hA hB hAB
  obtain ⟨rAC, pAC, nAC, xAC, -, -⟩ := recta_afin hP hh hhP hA hC hAC
  obtain ⟨rBC, pBC, nBC, xBC, -, -⟩ := recta_afin hP hh hhP hB hC hBC
  -- rectas distintas
  have dAC_BC : A ⊔ C ≠ B ⊔ C := by
    intro e
    have : A ⊔ B ≤ B ⊔ C := sup_le (e ▸ le_sup_left) le_sup_left
    exact hnc ((rec_eq rAB rBC this) ▸ le_sup_right)
  have dℓAC : ℓ ≠ A ⊔ C := fun e => hAℓ (e ▸ le_sup_left)
  have dℓBC : ℓ ≠ B ⊔ C := fun e => hBℓ (e ▸ le_sup_left)
  have dℓAB : ℓ ≠ A ⊔ B := fun e => hAℓ (e ▸ le_sup_left)
  -- el punto impropio `Z` de `ℓ`
  obtain ⟨Z, hZ, hZℓ, hZh⟩ : ∃ Z, Pto o Z ∧ Z ≤ ℓ ∧ Z ≤ h :=
    ⟨ℓ ⊓ h, corte hP hℓ hh hℓP hhP hℓh, inf_le_left, inf_le_right⟩
  have hZP : Z ≤ P := hZℓ.trans hℓP
  have hsAB := h1 o _ rAB
  obtain ⟨-, -, hDm, hXm⟩ := hsAB.mem hD
  have hDX : D ≠ (A ⊔ B) ⊓ h := (hsAB.dist hD).2.2.2.2.2
  have hZD : Z ≠ D := by
    intro e; subst e
    exact hDX (pto_eq hDm.1 xAB (le_inf hDm.2 hZh))
  have hZAB : ¬ Z ≤ A ⊔ B := by
    intro hz
    have e1 := corte_eq hP hℓ rAB hℓP pAB dℓAB hZ hZℓ hz
    have e2 := corte_eq hP hℓ rAB hℓP pAB dℓAB hDm.1 hDℓ hDm.2
    exact hZD (e1.symm.trans e2)
  have hZX : Z ≠ (A ⊔ B) ⊓ h := fun e => hZAB (e ▸ inf_le_left)
  have hZA : Z ≠ A := fun e => hA.2.2 (e ▸ hZh)
  have hZB : Z ≠ B := fun e => hB.2.2 (e ▸ hZh)
  -- imágenes comunes de `D` y de `D∞`
  have πD : ∀ m, (Z ⊔ D) ⊓ m = ℓ ⊓ m := fun m => proy_recta hℓ hZ hDm.1 hZℓ hDℓ hZD
  have πX : ∀ m, (Z ⊔ (A ⊔ B) ⊓ h) ⊓ m = h ⊓ m :=
    fun m => proy_recta hh hZ xAB hZh inf_le_right hZX
  by_cases hZAC : Z ≤ A ⊔ C
  · -- `ℓ` es «paralela» a `AC`: se proyecta `AB` sobre `BC` desde `Z`
    have hZBC : ¬ Z ≤ B ⊔ C := by
      intro hz
      have e := corte_eq hP rAC rBC pAC pBC dAC_BC hZ hZAC hz
      have e' := corte_eq hP rAC rBC pAC pBC dAC_BC hC.1 le_sup_right le_sup_right
      exact hC.2.2 ((e'.symm.trans e) ▸ hZh)
    have res := h2 o P _ _ Z hP rAB rBC pAB pBC hZ hZP hZAB hZBC _ _ _ _ hD
    have πA : (Z ⊔ A) ⊓ (B ⊔ C) = C := by
      rw [proy_recta rAC hZ hA.1 hZAC le_sup_left hZA]
      exact corte_eq hP rAC rBC pAC pBC dAC_BC hC.1 le_sup_right le_sup_right
    have πB : (Z ⊔ B) ⊓ (B ⊔ C) = B := proy_fija hP rBC pBC hZ hZP hZBC hB.1 le_sup_left
    rw [πA, πB, πD, πX] at res
    right
    refine ⟨ℓ ⊓ (B ⊔ C), inf_le_left, ?_⟩
    have := (h1 o _ rBC).simA res
    unfold EntreAf; rw [inf_comm (B ⊔ C) h]; exact this
  · have res := h2 o P _ _ Z hP rAB rAC pAB pAC hZ hZP hZAB hZAC _ _ _ _ hD
    have πA : (Z ⊔ A) ⊓ (A ⊔ C) = A := proy_fija hP rAC pAC hZ hZP hZAC hA.1 le_sup_left
    rw [πA, πD, πX] at res
    have hsAC := h1 o _ rAC
    by_cases hZBC : Z ≤ B ⊔ C
    · -- `ℓ` es «paralela» a `BC`
      have πB : (Z ⊔ B) ⊓ (A ⊔ C) = C := by
        rw [proy_recta rBC hZ hB.1 hZBC le_sup_left hZB, inf_comm]
        exact corte_eq hP rAC rBC pAC pBC dAC_BC hC.1 le_sup_right le_sup_right
      rw [πB] at res
      left
      refine ⟨ℓ ⊓ (A ⊔ C), inf_le_left, ?_⟩
      unfold EntreAf; rw [inf_comm (A ⊔ C) h]; exact res
    · -- caso general: `B' = (Z ⊔ B) ⊓ AC`
      have rZB := (pto_inf hZ hB.1 hZB).2
      have pZB : Z ⊔ B ≤ P := sup_le hZP hB.2.1
      have dZB : Z ⊔ B ≠ A ⊔ C := fun e => hZAC (e ▸ le_sup_left)
      have hB'p : Pto o ((Z ⊔ B) ⊓ (A ⊔ C)) := corte hP rZB rAC pZB pAC dZB
      have hFp : Pto o (ℓ ⊓ (A ⊔ C)) := corte hP hℓ rAC hℓP pAC dℓAC
      have hFip : Pto o (h ⊓ (A ⊔ C)) := corte hP hh rAC hhP pAC (Ne.symm nAC)
      have hCF : C ≠ ℓ ⊓ (A ⊔ C) := fun e => hCℓ (e ▸ inf_le_left)
      have hCFi : C ≠ h ⊓ (A ⊔ C) := fun e => hC.2.2 (e ▸ inf_le_left)
      have res' := hsAC.simC res
      rcases hsAC.sep_parte res' ⟨hC.1, le_sup_right⟩ hCF hCFi hAC.symm with r1 | r2
      · left
        refine ⟨ℓ ⊓ (A ⊔ C), inf_le_left, ?_⟩
        have := hsAC.simC r1
        unfold EntreAf; rw [inf_comm (A ⊔ C) h]; exact this
      · right
        have r3 := hsAC.simA (hsAC.simC r2)
        have res2 := h2 o P _ _ Z hP rAC rBC pAC pBC hZ hZP hZAC hZBC _ _ _ _ r3
        have hZB' : Z ≠ (Z ⊔ B) ⊓ (A ⊔ C) := fun e => hZAC (e ▸ inf_le_right)
        have πB' : (Z ⊔ (Z ⊔ B) ⊓ (A ⊔ C)) ⊓ (B ⊔ C) = B := by
          rw [proy_recta rZB hZ hB'p le_sup_left inf_le_left hZB']
          exact proy_fija hP rBC pBC hZ hZP hZBC hB.1 le_sup_left
        have πC : (Z ⊔ C) ⊓ (B ⊔ C) = C := proy_fija hP rBC pBC hZ hZP hZBC hC.1 le_sup_right
        have hZF : Z ≠ ℓ ⊓ (A ⊔ C) := fun e => hZAC (e ▸ inf_le_right)
        have hZFi : Z ≠ h ⊓ (A ⊔ C) := fun e => hZAC (e ▸ inf_le_right)
        have πF : (Z ⊔ ℓ ⊓ (A ⊔ C)) ⊓ (B ⊔ C) = ℓ ⊓ (B ⊔ C) :=
          proy_recta hℓ hZ hFp hZℓ inf_le_left hZF
        have πFi : (Z ⊔ h ⊓ (A ⊔ C)) ⊓ (B ⊔ C) = h ⊓ (B ⊔ C) :=
          proy_recta hh hZ hFip hZh inf_le_left hZFi
        rw [πB', πC, πF, πFi] at res2
        refine ⟨ℓ ⊓ (B ⊔ C), inf_le_left, ?_⟩
        unfold EntreAf; rw [inf_comm (B ⊔ C) h]; exact res2

end Carta

/-! ## El orden vive donde el defecto de distributividad es positivo -/

/-- **Tres puntos distintos de una recta (sobre cualquier fondo) tienen defecto `D = 1`.** -/
theorem D_tres_puntos {o ℓ W X Y : α} (hℓ : Rec o ℓ) (hW : W ∈ Ptos o ℓ) (hX : X ∈ Ptos o ℓ)
    (hY : Y ∈ Ptos o ℓ) (hWX : W ≠ X) (hWY : W ≠ Y) (hXY : X ≠ Y) : D W X Y = 1 := by
  have e1 := sup_eq_rec hℓ hW.1 hX.1 hW.2 hX.2 hWX
  have e2 := sup_eq_rec hℓ hW.1 hY.1 hW.2 hY.2 hWY
  have e3 := sup_eq_rec hℓ hX.1 hY.1 hX.2 hY.2 hXY
  have e4 : ℓ ⊔ Y = ℓ := sup_eq_left.2 hY.2
  have e5 : W ⊓ X ⊓ Y = o := by rw [(pto_inf hW.1 hX.1 hWX).1]; exact inf_eq_left.2 hY.1.1
  unfold D
  rw [e1, e2, e3, e4, e5, hℓ.2, hW.1.2, hX.1.2, hY.1.2]
  ring

/-- **Con la condición local `D = 0` una recta tiene a lo sumo dos puntos** (no hace falta ningún
axioma distributivo global). -/
theorem dos_puntos_si_D0 {o ℓ W X Y : α} (hℓ : Rec o ℓ) (hW : W ∈ Ptos o ℓ) (hX : X ∈ Ptos o ℓ)
    (hY : Y ∈ Ptos o ℓ) (hD : D W X Y = 0) : W = X ∨ W = Y ∨ X = Y := by
  by_contra hc
  push Not at hc
  have := D_tres_puntos hℓ hW hX hY hc.1 hc.2.1 hc.2.2
  omega

/-- **Si toda terna de puntos de toda recta tiene `D = 0`, los axiomas AxO1 y AxO2 valen con la
separación vacía**: el orden es trivial y en ninguna carta hay dos puntos afines en una recta. -/
theorem orden_vacio_si_D0
    (hD : ∀ o ℓ W X Y : α, Rec o ℓ → W ∈ Ptos o ℓ → X ∈ Ptos o ℓ → Y ∈ Ptos o ℓ → D W X Y = 0) :
    AxO1 (α := α) (fun _ _ _ _ => False) ∧ AxO2 (α := α) (fun _ _ _ _ => False) := by
  refine ⟨fun o ℓ hℓ => ⟨fun h => h.1.elim, fun h => h.1.elim, fun h => h.1.elim,
    fun h => h.1.elim, fun h => h.1.elim, ?_, fun h => h.1.elim, ?_⟩,
    by intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h; exact h.1.elim⟩
  · intro a b c d ha hb hc _ hab hac _ hbc _ _
    rcases dos_puntos_si_D0 hℓ ha hb hc (hD o ℓ a b c hℓ ha hb hc) with e | e | e
    · exact absurd e hab
    · exact absurd e hac
    · exact absurd e hbc
  · intro a b c ha hb hc hab hac hbc
    rcases dos_puntos_si_D0 hℓ ha hb hc (hD o ℓ a b c hℓ ha hb hc) with e | e | e
    · exact absurd e hab
    · exact absurd e hac
    · exact absurd e hbc

end Orden
