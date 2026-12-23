import Dimz.OrdenAlt
import Dimz.Opcion1
import Dimz.Ax1c

/-!
# Secciones 11 a 14 del paper frente a la opción 1

Sistema: estructura de conglomerado (D0–D2) con `M` por el orden (`Ax2O`) y, donde se dice,
`Ax3O` y `Ax1`. Nada aquí supone `δ ≥ 0`: todos los enunciados valen para niveles enteros
cualesquiera. Las flechas son `⇧` (supremo) y `⇩` (ínfimo, si existe `m`).

* §11: `w_*`, `w^*` (`wInf`, `wSup`), Props. 66–71.
* §12: clases `(A)_C` (`claseE`), Props. 72–80 y 84; erratas de 73, 74.b, 77.d, 78.c, 79.d.
* §14: Props. 90.a (signo) y 91.c–d (un isomorfismo de orden preserva `⇧` y `⇩`).
-/

set_option linter.style.longLine false

namespace Dimz

namespace EstructuraConglomerado

open Conglomerado

variable {𝒞 : Type*} [EstructuraConglomerado 𝒞]

/-! ## Herramientas: compatibilidad y asociatividad de `⇧` en la opción 1 -/

theorem arribaO_cong_der [Ax2O 𝒞] {A B C : 𝒞} (h : B ≅ₜ C) : A ⇧ B ≅ₜ A ⇧ C :=
  (prop29dO A B).trans ((prop31bO h).trans (prop29dO C A))

theorem arribaO_cong [Ax2O 𝒞] {A A' B B' : 𝒞} (hA : A ≅ₜ A') (hB : B ≅ₜ B') :
    A ⇧ B ≅ₜ A' ⇧ B' :=
  (prop31bO hA).trans (arribaO_cong_der hB)

/-- Asociatividad de `⇧` (supremo): `(A ⇧ B) ⇧ C ≅ A ⇧ (B ⇧ C)`. -/
theorem arribaO_assoc [Ax2O 𝒞] (A B C : 𝒞) : (A ⇧ B) ⇧ C ≅ₜ A ⇧ (B ⇧ C) := by
  have hA := (prop29bO A (B ⇧ C)).1
  have hBC := (prop29bO A (B ⇧ C)).2
  have hB := prop15c (prop29bO B C).1 hBC
  have hC := prop15c (prop29bO B C).2 hBC
  have h1 : (A ⇧ B) ⇧ C ≤ᵤ A ⇧ (B ⇧ C) := prop34aO (prop34aO hA hB) hC
  have hAB := (prop29bO (A ⇧ B) C).1
  have hA' := prop15c (prop29bO A B).1 hAB
  have hB' := prop15c (prop29bO A B).2 hAB
  have hC' := (prop29bO (A ⇧ B) C).2
  exact prop15b h1 (prop34aO hA' (prop34aO hB' hC'))

/-- Si `X ≤ Y` y `δX = δY`, entonces `X ≅ Y`. -/
theorem cong_of_le_nivel {X Y : 𝒞} (h : X ≤ᵤ Y) (hδ : δ X = δ Y) : X ≅ₜ Y :=
  prop13c.1 ⟨hδ, h⟩

theorem le_of_le_cong {X Y Z : 𝒞} (h : X ≤ᵤ Y) (hYZ : Y ≅ₜ Z) : X ≤ᵤ Z := prop14b h hYZ

theorem le_of_cong_le {X Y Z : 𝒞} (hXY : X ≅ₜ Y) (h : Y ≤ᵤ Z) : X ≤ᵤ Z := prop14a h hXY.symm

/-! ## §11. Las relaciones `w_*` y `w^*` -/

/-- **Def. 11.D w*.a** `w_*(A,B)_z = {C ∈ [z] : A ≅ B ↑ C}`. -/
def wInf [Ax2O 𝒞] (A B : 𝒞) (z : ℤ) : Set 𝒞 := {C | δ C = z ∧ A ≅ₜ B ⇧ C}

/-- **Def. 11.D w*.b** `w^*(A,B)_z = {C ∈ [z] : A ≅ B ↓ C}` (con `m(B,C)` existente). -/
def wSup (A B : 𝒞) (z : ℤ) : Set 𝒞 := {C | δ C = z ∧ mExiste B C ∧ A ≅ₜ B ⇩ C}

/-- **Obs 11.5** `w_*(A,B)_z ⊆ u_*(A)_z`. -/
theorem obs11_5a [Ax2O 𝒞] (A B : 𝒞) (z : ℤ) : wInf A B z ⊆ uInf A z := fun C ⟨hz, h⟩ =>
  ⟨hz, le_of_le_cong (prop29bO B C).2 h.symm⟩

/-- **Obs 11.5** `w^*(A,B)_z ⊆ u^*(A)_z`. -/
theorem obs11_5b (A B : 𝒞) (z : ℤ) : wSup A B z ⊆ uSup A z := fun _ ⟨hz, hm, h⟩ =>
  ⟨hz, le_of_cong_le h (prop30bO hm).2⟩

/-- **Obs 11.4** Si `w_*(A,B)_z ≠ ∅`, entonces `BuA`. -/
theorem obs11_4a [Ax2O 𝒞] {A B : 𝒞} {z : ℤ} (h : (wInf A B z).Nonempty) : B ≤ᵤ A := by
  obtain ⟨C, -, hC⟩ := h
  exact le_of_le_cong (prop29bO B C).1 hC.symm

/-- **Obs 11.4** Si `w^*(A,B)_z ≠ ∅`, entonces `AuB`. -/
theorem obs11_4b {A B : 𝒞} {z : ℤ} (h : (wSup A B z).Nonempty) : A ≤ᵤ B := by
  obtain ⟨C, -, hm, hC⟩ := h
  exact le_of_cong_le hC (prop30bO hm).1

/-- **Proposición 66.a** (vale igual). -/
theorem prop66a [Ax2O 𝒞] {A B : 𝒞} {z : ℤ} (h : wInf A B z = wInf B A z)
    (hne : (wInf A B z).Nonempty ∨ (wInf B A z).Nonempty) : A ≅ₜ B := by
  have h1 : (wInf A B z).Nonempty := hne.elim id (fun h' => h ▸ h')
  have h2 : (wInf B A z).Nonempty := h ▸ h1
  exact prop15b (obs11_4a h2) (obs11_4a h1)

/-- **Proposición 66.b** (vale igual). -/
theorem prop66b {A B : 𝒞} {z : ℤ} (h : wSup A B z = wSup B A z)
    (hne : (wSup A B z).Nonempty ∨ (wSup B A z).Nonempty) : A ≅ₜ B := by
  have h1 : (wSup A B z).Nonempty := hne.elim id (fun h' => h ▸ h')
  have h2 : (wSup B A z).Nonempty := h ▸ h1
  exact prop15b (obs11_4b h1) (obs11_4b h2)

/-- **Proposición 67.a** (vale igual): `A ≅ B ⟺ ∀ z, w_*(A,B)_z = u_*(A)_z`. -/
theorem prop67a [Ax2O 𝒞] {A B : 𝒞} : A ≅ₜ B ↔ ∀ z, wInf A B z = uInf A z := by
  constructor
  · intro hAB z
    refine Set.Subset.antisymm (obs11_5a A B z) fun C ⟨hz, hC⟩ => ⟨hz, ?_⟩
    have hCB : C ≤ᵤ B := le_of_le_cong hC hAB
    exact hAB.trans (((prop29dO B C).trans (prop29cO.1 hCB)).symm)
  · intro h
    have hA : A ∈ wInf A B (δ A) := by rw [h]; exact ⟨rfl, prop15a A⟩
    have hBA : B ≤ᵤ A := obs11_4a ⟨A, hA⟩
    have hB : B ∈ wInf A B (δ B) := by rw [h]; exact ⟨rfl, hBA⟩
    exact hB.2.trans (prop29aO B)

/-- **Proposición 67.b** (vale igual): `A ≅ B ⟺ ∀ z, w^*(A,B)_z = u^*(A)_z`. -/
theorem prop67b {A B : 𝒞} : A ≅ₜ B ↔ ∀ z, wSup A B z = uSup A z := by
  constructor
  · intro hAB z
    refine Set.Subset.antisymm (obs11_5b A B z) fun C ⟨hz, hC⟩ => ⟨hz, ?_⟩
    have hBC : B ≤ᵤ C := le_of_cong_le hAB.symm hC
    have hm : mExiste B C := prop22cO (prop15a B) hBC
    exact ⟨hm, hAB.trans ((prop30cO hm).1 hBC).symm⟩
  · intro h
    have hA : A ∈ wSup A B (δ A) := by rw [h]; exact ⟨rfl, prop15a A⟩
    have hAB : A ≤ᵤ B := obs11_4b ⟨A, hA⟩
    have hB : B ∈ wSup A B (δ B) := by rw [h]; exact ⟨rfl, hAB⟩
    exact hB.2.2.trans (prop30aO B)

/-- **Proposición 68.a** (vale igual): versión global `w_*(A,B) = u_*(A)`. -/
theorem prop68a [Ax2O 𝒞] {A B : 𝒞} : A ≅ₜ B ↔ (⋃ z, wInf A B z) = orbInf A := by
  constructor
  · intro h
    simp only [orbInf, prop67a.1 h]
  · intro h
    have hA : A ∈ ⋃ z, wInf A B z := by rw [h]; exact mem_orbInf.2 (prop15a A)
    obtain ⟨-, ⟨z, rfl⟩, hz⟩ := hA
    have hBA : B ≤ᵤ A := obs11_4a ⟨A, hz⟩
    have hB : B ∈ ⋃ z, wInf A B z := by rw [h]; exact mem_orbInf.2 hBA
    obtain ⟨-, ⟨z', rfl⟩, hz'⟩ := hB
    exact hz'.2.trans (prop29aO B)

/-- **Proposición 69 (Ax1c)**: cambia el enunciado (corrección del 16-dic, independiente de la
opción 1). Ax1 ⟺ `t_*(A) ⊆ t_*(B) ⟹ t^*(B) ⊆ t^*(A)`. La forma del texto falla en `ZTres`
(`Dimz.ax1c_falla`). -/
theorem prop69 : Ax1 𝒞 ↔ Ax1c 𝒞 := ax1_iff_ax1c

/-- **Proposición 70 (Ax2c.b)**: vale igual con `M` por el orden. -/
theorem prop70b [Ax2O 𝒞] (A B : 𝒞) : ∃ E : 𝒞, δ E = MValO A B ∧ orbSup2 A B = orbSup E :=
  ax2_orbitasO A B

/-- **Proposición 71 (Ax3c)**: vale igual. Ax3 (forma de la opción 1) equivale a su versión
conjuntista con `w_*`, `w^*`. -/
theorem prop71 [Ax2O 𝒞] : Ax3O 𝒞 ↔ ∀ A B : 𝒞, δ A < δ B → A ≤ᵤ B →
    (∀ z, z < δ B → (wInf B A z).Nonempty) ∧ (∀ w, δ A < w → (wSup A B w).Nonempty) := by
  constructor
  · intro h A B hAB hu
    refine ⟨fun z hz => ?_, fun w hw => ?_⟩
    · obtain ⟨C, hC, hB⟩ := h.ax3a A B hAB hu z hz
      exact ⟨C, hC, hB⟩
    · obtain ⟨D, hD, hm, hA⟩ := h.ax3b A B hAB hu w hw
      exact ⟨D, hD, hm, hA⟩
  · intro h
    refine ⟨fun A B hAB hu z hz => ?_, fun A B hAB hu w hw => ?_⟩
    · obtain ⟨C, hC, hB⟩ := (h A B hAB hu).1 z hz
      exact ⟨C, hC, hB⟩
    · obtain ⟨D, hD, hm, hA⟩ := (h A B hAB hu).2 w hw
      exact ⟨D, hD, hm, hA⟩

/-! ## §12. Clases `(A)_C` -/

/-- **Def. 12.D Clases de e_C** `(A)_C = {B ∈ [δA] : B ↑ C ≅ A ↑ C}`. -/
def claseE [Ax2O 𝒞] (A C : 𝒞) : Set 𝒞 := {B | δ B = δ A ∧ B ⇧ C ≅ₜ A ⇧ C}

/-- **Proposición 72** (vale igual): `e_C` es de equivalencia en cada `[x]`. -/
theorem prop72 [Ax2O 𝒞] (C : 𝒞) :
    Equivalence (fun A B : 𝒞 => δ A = δ B ∧ A ⇧ C ≅ₜ B ⇧ C) where
  refl _ := ⟨rfl, cong_refl _⟩
  symm h := ⟨h.1.symm, h.2.symm⟩
  trans h h' := ⟨h.1.trans h'.1, h.2.trans h'.2⟩

theorem mem_claseE_self [Ax2O 𝒞] (A C : 𝒞) : A ∈ claseE A C := ⟨rfl, cong_refl _⟩

/-- **Proposición 73: cae tal como está** (también en el sistema oficial). Si `CuA`, la clase
`(A)_C` es la clase de congruencia de `A`; y en todo modelo cada `A` tiene un tal `C` en otro
nivel (por debajo). -/
theorem prop73_falla [Ax2O 𝒞] (A : 𝒞) :
    ∃ C : 𝒞, δ C ≠ δ A ∧ ∀ B ∈ claseE A C, B ≅ₜ A := by
  obtain ⟨C, hC, hCA⟩ := prop16b A (z := δ A - 1) (by omega)
  refine ⟨C, by omega, fun B ⟨hδ, hB⟩ => ?_⟩
  have hAC : A ⇧ C ≅ₜ A := (prop29dO A C).trans (prop29cO.1 hCA)
  exact cong_of_le_nivel (le_of_le_cong (prop29bO B C).1 (hB.trans hAC)) hδ

/-- **Proposición 73 corregida** (prueba nueva): si existe `m(A,C)` y no `CuA`, hay
`B ∈ (A)_C` con `B ≇ A`. Cubre el caso `AuC`, y todos los pares en modelos sin paralelas. -/
theorem prop73_corregida [Ax2O 𝒞] [Ax3O 𝒞] {A C : 𝒞} (hm : mExiste A C) (hn : ¬ C ≤ᵤ A) :
    ∃ B ∈ claseE A C, ¬ B ≅ₜ A := by
  obtain ⟨hLδ, hLA, hLC⟩ := abajo_specO hm
  set L := A ⇩ C
  set E := A ⇧ C
  obtain ⟨hEδ, hAE, hCE⟩ := arriba_specO A C
  have hlt : δ A < δ E := by
    rcases (obs3_1 hAE).lt_or_eq with h | h
    · exact h
    · exact absurd (le_of_le_cong hCE (cong_of_le_nivel hAE h).symm) hn
  have hLE : L ≤ᵤ E := prop15c hLA hAE
  have hLlt : δ L < δ E := lt_of_le_of_lt (obs3_1 hLA) hlt
  obtain ⟨B, hBδ, hEB⟩ := Ax3O.ax3a L E hLlt hLE (δ A) hlt
  refine ⟨B, ⟨hBδ, ?_⟩, fun hBA => ?_⟩
  · have hBE : B ≤ᵤ E := le_of_le_cong (prop29bO L B).2 hEB.symm
    have h1 : B ⇧ C ≤ᵤ E := prop34aO hBE hCE
    have hLBC : L ≤ᵤ B ⇧ C := prop15c hLC (prop29bO B C).2
    have h2 : E ≤ᵤ B ⇧ C := le_of_cong_le hEB (prop34aO hLBC (prop29bO B C).1)
    exact prop15b h1 h2
  · have h1 : L ⇧ B ≅ₜ A := (arribaO_cong_der hBA).trans (prop29cO.1 hLA)
    have := (hEB.trans h1).1
    omega

/-- **Proposición 74.a** (vale igual; prueba: asociatividad del supremo). -/
theorem prop74a [Ax2O 𝒞] (A C D : 𝒞) : claseE A C ⊆ claseE A (C ⇧ D) := fun B ⟨hδ, hB⟩ =>
  ⟨hδ, (arribaO_assoc B C D).symm.trans ((prop31bO hB).trans (arribaO_assoc A C D))⟩

/-- **Proposición 74.b: cae** en todo modelo: hay `E ∈ (A)_C` con `(A)_C ⊄ (A ↑ E)_C`
(los niveles no coinciden). -/
theorem prop74b_falla [Ax2O 𝒞] [Ax3O 𝒞] (A : 𝒞) :
    ∃ C E : 𝒞, E ∈ claseE A C ∧ ¬ claseE A C ⊆ claseE (A ⇧ E) C := by
  obtain ⟨C, hC, hAC⟩ := prop16a A (y := δ A + 1) (by omega)
  have hm : mExiste A C := prop22cO (prop15a A) hAC
  have hn : ¬ C ≤ᵤ A := fun h => by have := obs3_1 h; omega
  obtain ⟨E, ⟨hEδ, hE⟩, hEA⟩ := prop73_corregida hm hn
  refine ⟨C, E, ⟨hEδ, hE⟩, fun hsub => ?_⟩
  have hlt := (obs4_9O hEδ.symm (fun h => hEA h.symm)).1
  have h := (hsub (mem_claseE_self A C)).1
  rw [(arriba_specO A E).1] at h
  omega

/-- **Proposición 74.b corregida** (lo que la prueba del paper demuestra):
si `E ∈ (A)_C`, entonces `(A ↑ E) ↑ C ≅ A ↑ C`. -/
theorem prop74b_corregida [Ax2O 𝒞] {A C E : 𝒞} (hE : E ∈ claseE A C) :
    (A ⇧ E) ⇧ C ≅ₜ A ⇧ C := by
  have h1 : A ⇧ (E ⇧ C) ≅ₜ A ⇧ (A ⇧ C) := arribaO_cong_der hE.2
  have h2 : A ⇧ (A ⇧ C) ≅ₜ A ⇧ C :=
    (arribaO_assoc A A C).symm.trans (prop31bO (prop29aO A))
  exact (arribaO_assoc A E C).trans (h1.trans h2)

/-- **Proposición 74.c** (vale igual): si `AuC`, `(A)_C = u_*(C)_{δA}`. -/
theorem prop74c [Ax2O 𝒞] {A C : 𝒞} (hAC : A ≤ᵤ C) : claseE A C = uInf C (δ A) := by
  have hA : A ⇧ C ≅ₜ C := prop29cO.1 hAC
  ext B
  constructor
  · rintro ⟨hδ, hB⟩
    exact ⟨hδ, prop29cO.2 (hB.trans hA)⟩
  · rintro ⟨hδ, hB⟩
    exact ⟨hδ, (prop29cO.1 hB).trans hA.symm⟩

/-- **Proposición 74.d** (vale igual): si `CuA`, `(A)_C = w_*(A,C)_{δA}`. -/
theorem prop74d [Ax2O 𝒞] {A C : 𝒞} (hCA : C ≤ᵤ A) : claseE A C = wInf A C (δ A) := by
  have hA : A ⇧ C ≅ₜ A := (prop29dO A C).trans (prop29cO.1 hCA)
  ext B
  constructor
  · rintro ⟨hδ, hB⟩
    exact ⟨hδ, ((prop29dO B C).symm.trans (hB.trans hA)).symm⟩
  · rintro ⟨hδ, hB⟩
    exact ⟨hδ, ((prop29dO B C).trans hB.symm).trans hA.symm⟩

/-- **Proposición 75** (vale igual). -/
theorem prop75 [Ax2O 𝒞] {A B C : 𝒞} (hB : δ B = δ A) (hC : δ C = δ A) :
    (B ∈ claseE A C ∧ C ∈ claseE A B) ↔ (A ⇧ B ≅ₜ A ⇧ C ∧ A ⇧ C ≅ₜ B ⇧ C) := by
  constructor
  · rintro ⟨⟨-, h1⟩, ⟨-, h2⟩⟩
    exact ⟨((h2.symm.trans (prop29dO C B)).trans h1), h1.symm⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨hB, h2.symm⟩, ⟨hC, (prop29dO C B).trans (h2.symm.trans h1.symm)⟩⟩

/-! ### Separación de `u_*` (Props. 76 y 84) -/

/-- Núcleo de las separaciones: si `BtA`, `CuA ⟺ CuB ∨ A ≅ B ↑ C`, y no ambas. -/
theorem sep_nucleo [Ax2O 𝒞] {A B : 𝒞} (hBA : t B A) (C : 𝒞) :
    (C ≤ᵤ A ↔ C ≤ᵤ B ∨ A ≅ₜ B ⇧ C) ∧ ¬ (C ≤ᵤ B ∧ A ≅ₜ B ⇧ C) := by
  have hδ : δ A = δ B + 1 := D0 B A hBA
  have hBA' : B ≤ᵤ A := prop13a hBA
  refine ⟨⟨fun hCA => ?_, ?_⟩, ?_⟩
  · have hsup : B ⇧ C ≤ᵤ A := prop34aO hBA' hCA
    have h1 := obs3_1 hsup
    have h2 := obs3_1 (prop29bO B C).1
    rcases (show δ (B ⇧ C) = δ B ∨ δ (B ⇧ C) = δ A by omega) with h | h
    · left
      exact le_of_le_cong (prop29bO B C).2 (cong_of_le_nivel (prop29bO B C).1 h.symm).symm
    · right
      exact (cong_of_le_nivel hsup h).symm
  · rintro (h | h)
    · exact prop15c h hBA'
    · exact le_of_le_cong (prop29bO B C).2 h.symm
  · rintro ⟨hCB, hA⟩
    have := (hA.trans (prop29cO.1 hCB |> (prop29dO B C).trans)).1
    omega

/-- **Proposición 76** (vale igual): si `BtA`, `u_*(A)_x = u_*(B)_x ⊔ w_*(A,B)_x`. -/
theorem prop76 [Ax2O 𝒞] {A B : 𝒞} (hBA : t B A) (x : ℤ) :
    uInf A x = uInf B x ∪ wInf A B x ∧ Disjoint (uInf B x) (wInf A B x) := by
  refine ⟨?_, Set.disjoint_left.2 fun C ⟨_, hC⟩ ⟨_, hw⟩ => (sep_nucleo hBA C).2 ⟨hC, hw⟩⟩
  ext C
  simp only [uInf, wInf, Set.mem_union, Set.mem_ofPred_eq]
  have h := (sep_nucleo hBA C).1
  tauto

/-- **Proposición 84** (vale igual): versión global `u_*(A) = u_*(B) ⊔ w_*(A,B)`. -/
theorem prop84 [Ax2O 𝒞] {A B : 𝒞} (hBA : t B A) :
    orbInf A = orbInf B ∪ (⋃ z, wInf A B z) ∧ Disjoint (orbInf B) (⋃ z, wInf A B z) := by
  refine ⟨?_, Set.disjoint_left.2 fun C hC hw => ?_⟩
  · ext C
    simp only [Set.mem_union, mem_orbInf, Set.mem_iUnion, wInf, Set.mem_ofPred_eq]
    rw [(sep_nucleo hBA C).1]
    exact ⟨fun h => h.elim Or.inl fun h => Or.inr ⟨δ C, rfl, h⟩,
      fun h => h.elim Or.inl fun ⟨_, _, h⟩ => Or.inr h⟩
  · obtain ⟨_, ⟨z, rfl⟩, hz⟩ := hw
    exact (sep_nucleo hBA C).2 ⟨mem_orbInf.1 hC, hz.2⟩

/-- **Proposición 80** (vale igual): si `BtA`,
`[x] = u_*(B)_x ⊔ w_*(A,B)_x ⊔ ([x] − u_*(A)_x)`; las partes `p`/no `p` son álgebra de
conjuntos (Props. 77–79, 81–83). -/
theorem prop80 [Ax2O 𝒞] {A B : 𝒞} (hBA : t B A) (x : ℤ) :
    Zesp x = uInf B x ∪ wInf A B x ∪ (Zesp x \ uInf A x) ∧
      Disjoint (uInf B x ∪ wInf A B x) (Zesp x \ uInf A x) := by
  rw [← (prop76 hBA x).1]
  refine ⟨?_, Set.disjoint_sdiff_right⟩
  ext C
  constructor
  · intro hC
    by_cases h : C ∈ uInf A x
    · exact Or.inl h
    · exact Or.inr ⟨hC, h⟩
  · rintro (h | h)
    · exact h.1
    · exact h.1

/-! ### El operador `p` y las Props. 77.d, 78.c y 79.d -/

/-- `p(B)_x = {C ∈ [x] : ∄ m(B,C)}`. -/
def pSet (B : 𝒞) (x : ℤ) : Set 𝒞 := {C | δ C = x ∧ ¬ mExiste B C}

/-- `cp_*(A,B)_x = ([x] − u_*(A)_x) ∩ p(B)_x`. -/
def cpInf (A B : 𝒞) (x : ℤ) : Set 𝒞 := (Zesp x \ uInf A x) ∩ pSet B x

/-- `cp^*(A,B)_x = ([x] − u^*(A)_x) ∩ p(B)_x`. -/
def cpSup (A B : 𝒞) (x : ℤ) : Set 𝒞 := (Zesp x \ uSup A x) ∩ pSet B x

/-- **Proposición 77.d corregida**: con `BuA` (en el texto se usa `BtA` sin ponerlo en el
enunciado), `up_*(A,B)_{δA} = u_*(A)_{δA} ∩ p(B)_{δA} = ∅`. -/
theorem prop77d {A B : 𝒞} (hBA : B ≤ᵤ A) : uInf A (δ A) ∩ pSet B (δ A) = ∅ := by
  ext C
  simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
  rintro ⟨hδ, hCA⟩ ⟨-, hm⟩
  exact hm (prop22cO (prop15a B) (le_of_le_cong hBA (cong_of_le_nivel hCA hδ).symm))

/-- **Proposición 78.c corregida**: con `BuA`, `cp_*(A,B)_{δA} = p(B)_{δA}` (el texto dice `∅`;
coinciden solo si no hay paralelas a `B` en el nivel de `A`). -/
theorem prop78c {A B : 𝒞} (hBA : B ≤ᵤ A) : cpInf A B (δ A) = pSet B (δ A) := by
  ext C
  refine ⟨fun h => h.2, fun h => ⟨⟨h.1, fun hC => ?_⟩, h⟩⟩
  exact h.2 (prop22cO (prop15a B) (le_of_le_cong hBA (cong_of_le_nivel hC.2 hC.1).symm))

/-- **Proposición 78.f corregida**: con `BuA`, `cp^*(A,B)_{δA} = p(B)_{δA}`. -/
theorem prop78f {A B : 𝒞} (hBA : B ≤ᵤ A) : cpSup A B (δ A) = pSet B (δ A) := by
  ext C
  refine ⟨fun h => h.2, fun h => ⟨⟨h.1, fun hC => ?_⟩, h⟩⟩
  have hAC : A ≅ₜ C := cong_of_le_nivel hC.2 hC.1.symm
  exact h.2 (prop22cO (prop15a B) (le_of_le_cong hBA hAC))

/-- **Proposición 79.d**: `w_*(A,B)_{δA}` es la clase de `A` si `BuA`, y es vacía si no
(el texto afirma `wn_*(A,B)_{δA} = {A}` sin la hipótesis `BtA`). -/
theorem prop79d [Ax2O 𝒞] (A B : 𝒞) :
    (B ≤ᵤ A → wInf A B (δ A) = {C | C ≅ₜ A}) ∧ (¬ B ≤ᵤ A → wInf A B (δ A) = ∅) := by
  refine ⟨fun hBA => ?_, fun hn => ?_⟩
  · ext C
    constructor
    · rintro ⟨hδ, hC⟩
      exact cong_of_le_nivel (le_of_le_cong (prop29bO B C).2 hC.symm) hδ
    · intro hC
      exact ⟨hC.1, (hC.symm.trans (prop29cO.1 (le_of_le_cong hBA hC.symm)).symm).trans
        (arribaO_cong_der (cong_refl C))⟩
  · ext C
    simp only [Set.mem_empty_iff_false, iff_false]
    exact fun hC => hn (obs11_4a ⟨C, hC⟩)

/-! ## §14. Relaciones entre conglomerados -/

/-- **Proposición 90.a: errata de signo** (no depende de la opción 1). Para una relación-T
`φ`, de `AtB` se sigue `γ(φB) = γ(φA) + 1`; el texto escribe `γ(φA) = γ(φB) + 1`, que nunca
vale cuando `AtB` (basta `φ = id`). -/
theorem prop90a_texto_falla {A B : 𝒞} (h : t A B) : ¬ δ A = δ B + 1 := by
  have := D0 A B h
  omega

variable {𝒜 : Type*} [EstructuraConglomerado 𝒜]

/-- **Proposición 91.c** (vale igual; prueba corta en la opción 1): un isomorfismo de orden
(sobreyectivo y que refleja `u`) preserva `⇧`, porque `⇧` es el supremo. -/
theorem prop91c [Ax2O 𝒞] [Ax2O 𝒜] (φ : 𝒞 → 𝒜) (hs : Function.Surjective φ)
    (hu : ∀ A B : 𝒞, A ≤ᵤ B ↔ φ A ≤ᵤ φ B) (A B : 𝒞) : φ (A ⇧ B) ≅ₜ φ A ⇧ φ B := by
  have h1 : φ A ⇧ φ B ≤ᵤ φ (A ⇧ B) :=
    prop34aO ((hu _ _).1 (prop29bO A B).1) ((hu _ _).1 (prop29bO A B).2)
  obtain ⟨X, hX⟩ := hs (φ A ⇧ φ B)
  have hA : A ≤ᵤ X := (hu _ _).2 (hX ▸ (prop29bO (φ A) (φ B)).1)
  have hB : B ≤ᵤ X := (hu _ _).2 (hX ▸ (prop29bO (φ A) (φ B)).2)
  have h2 : φ (A ⇧ B) ≤ᵤ φ X := (hu _ _).1 (prop34aO hA hB)
  exact prop15b (hX ▸ h2) h1

/-- **Proposición 91.d** (vale igual): un isomorfismo de orden preserva `⇩`. -/
theorem prop91d [Ax2O 𝒞] [Ax2O 𝒜] (φ : 𝒞 → 𝒜) (hs : Function.Surjective φ)
    (hu : ∀ A B : 𝒞, A ≤ᵤ B ↔ φ A ≤ᵤ φ B) {A B : 𝒞} (hm : mExiste A B) :
    mExiste (φ A) (φ B) ∧ φ (A ⇩ B) ≅ₜ φ A ⇩ φ B := by
  have hA := (hu _ _).1 (prop30bO hm).1
  have hB := (hu _ _).1 (prop30bO hm).2
  have hm' : mExiste (φ A) (φ B) := prop22cO hA hB
  refine ⟨hm', ?_⟩
  have h1 : φ (A ⇩ B) ≤ᵤ φ A ⇩ φ B := prop34bO hm' hA hB
  obtain ⟨Y, hY⟩ := hs (φ A ⇩ φ B)
  have hYA : Y ≤ᵤ A := (hu _ _).2 (hY ▸ (prop30bO hm').1)
  have hYB : Y ≤ᵤ B := (hu _ _).2 (hY ▸ (prop30bO hm').2)
  have h2 : φ Y ≤ᵤ φ (A ⇩ B) := (hu _ _).1 (prop34bO hm hYA hYB)
  exact prop15b h1 (hY ▸ h2)

end EstructuraConglomerado

end Dimz
