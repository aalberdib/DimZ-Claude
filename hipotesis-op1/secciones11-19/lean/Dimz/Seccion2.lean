import Dimz.Seccion1


/-!
# Dimensiones en ℤ, Sección 2: Congruencia y Axioma de Coherencia

Formalización de la Sección 2 de *Dimensiones en ℤ* v6.1 (líneas 529 a 621 del .tex).

## Decisiones de representación

* El texto define `A ≺ A'` y `A ≅ A'` **solo** para `A, A' ∈ [x]` (Obs 2.4). Aquí la
  condición `δ(A) = δ(A')` es parte de la definición, de modo que entre niveles distintos
  las relaciones son falsas (la lectura conjuntista de "no está definida").
* El Axioma de Coherencia (Ax1) se agrega como una clase aparte (`Ax1 𝒞`), para poder
  distinguir qué resultados dependen de él y cuáles solo de D0, D1 y D2.
-/

-- Los linters de estilo de Mathlib (`show`, proyecciones numéricas `.1`/`.2`) se desactivan:
-- solo afectan la presentación, no la validez de las pruebas.
set_option linter.style.show false
set_option linter.style.numericProjections false

namespace Dimz

namespace EstructuraConglomerado

open Conglomerado

variable {𝒞 : Type*} [EstructuraConglomerado 𝒞]

/-- **Definición 8** (l. 535). `A ≺ A'` (*A es semicongruente a A'*): `A, A' ∈ [x]` y
`∀ B ∈ [x-1], BtA ⟹ BtA'`. -/
def Semicong (A A' : 𝒞) : Prop :=
  δ A = δ A' ∧ ∀ B : 𝒞, δ B = δ A - 1 → t B A → t B A'

/-- **Definición 9** (l. 539). `A ≅ A'` (*A y A' son congruentes*): `A, A' ∈ [x]` y
`∀ B ∈ [x-1], BtA ⟺ BtA'`. -/
def Cong (A A' : 𝒞) : Prop :=
  δ A = δ A' ∧ ∀ B : 𝒞, δ B = δ A - 1 → (t B A ↔ t B A')

@[inherit_doc] scoped infix:50 " ≺ₜ " => EstructuraConglomerado.Semicong
@[inherit_doc] scoped infix:50 " ≅ₜ " => EstructuraConglomerado.Cong

/-- Por D0, la restricción `B ∈ [x-1]` en la Definición 9 es redundante: basta con
`∀ B ∈ 𝒞, BtA ⟺ BtA'`. -/
theorem cong_iff_sin_nivel (A A' : 𝒞) :
    A ≅ₜ A' ↔ δ A = δ A' ∧ ∀ B : 𝒞, t B A ↔ t B A' := by
  constructor
  · rintro ⟨h, hB⟩
    refine ⟨h, fun B => ⟨fun hBA => ?_, fun hBA' => ?_⟩⟩
    · exact (hB B (by have := D0 B A hBA; omega)).1 hBA
    · exact (hB B (by have := D0 B A' hBA'; omega)).2 hBA'
  · rintro ⟨h, hB⟩
    exact ⟨h, fun B _ => hB B⟩

/-- Lo mismo para `≺`. -/
theorem semicong_iff_sin_nivel (A A' : 𝒞) :
    A ≺ₜ A' ↔ δ A = δ A' ∧ ∀ B : 𝒞, t B A → t B A' := by
  constructor
  · rintro ⟨h, hB⟩
    exact ⟨h, fun B hBA => hB B (by have := D0 B A hBA; omega) hBA⟩
  · rintro ⟨h, hB⟩
    exact ⟨h, fun B _ => hB B⟩

/-- **Axioma 1** (Axioma de coherencia, l. 542). Si `A, B ∈ [x]` y `C ∈ [x+1]`, entonces
`(BtC ∧ A ≺ B) ⟹ AtC`. -/
class Ax1 (𝒞 : Type*) [EstructuraConglomerado 𝒞] : Prop where
  ax1 : ∀ A B C : 𝒞, δ A = δ B → δ C = δ A + 1 → t B C → A ≺ₜ B → t A C

/-! ## Observaciones -/

/-- **Obs 2.1** (l. 553). `A ≅ B ⟺ (A ≺ B) ∧ (B ≺ A)`. -/
theorem obs2_1 (A B : 𝒞) : A ≅ₜ B ↔ A ≺ₜ B ∧ B ≺ₜ A := by
  constructor
  · rintro ⟨h, hB⟩
    exact ⟨⟨h, fun D hD => (hB D hD).1⟩, ⟨h.symm, fun D hD => (hB D (by omega)).2⟩⟩
  · rintro ⟨⟨h, h₁⟩, ⟨-, h₂⟩⟩
    exact ⟨h, fun D hD => ⟨h₁ D hD, h₂ D (by omega)⟩⟩

/-- **Obs 2.5** (l. 557). `A ≅ B ⟺ B ≅ A`. -/
theorem obs2_5 (A B : 𝒞) : A ≅ₜ B ↔ B ≅ₜ A := by
  constructor <;>
  · rintro ⟨h, hB⟩
    exact ⟨h.symm, fun D hD => (hB D (by omega)).symm⟩

/-- **Obs 2.6** (l. 558). Por Ax1: si `A, B ∈ [x]`, `C ∈ [x+1]`, entonces
`t_*(A) ⊂ t_*(B)` y `B ∈ t_*(C)` implican `A ∈ t_*(C)`. -/
theorem obs2_6 [Ax1 𝒞] {A B C : 𝒞} (hAB : δ A = δ B) (hC : δ C = δ A + 1)
    (h₁ : tInf A ⊆ tInf B) (h₂ : B ∈ tInf C) : A ∈ tInf C := by
  have hsc : A ≺ₜ B := ⟨hAB, fun D hD hDA => (h₁ ⟨hD, hDA⟩).2⟩
  exact ⟨by omega, Ax1.ax1 A B C hAB hC h₂.2 hsc⟩

/-- **Obs 2.7** (l. 560). Si `A, B ∈ [x]`: `A ≅ B ⟺ t_*(A) = t_*(B)`. -/
theorem obs2_7 {A B : 𝒞} (hAB : δ A = δ B) : A ≅ₜ B ↔ tInf A = tInf B := by
  constructor
  · rintro ⟨-, hD⟩
    ext D
    exact ⟨fun ⟨h₁, h₂⟩ => ⟨by omega, (hD D h₁).1 h₂⟩,
           fun ⟨h₁, h₂⟩ => ⟨by omega, (hD D (by omega)).2 h₂⟩⟩
  · intro h
    refine ⟨hAB, fun D hD => ⟨fun hDA => ?_, fun hDB => ?_⟩⟩
    · have : D ∈ tInf B := h ▸ (⟨hD, hDA⟩ : D ∈ tInf A)
      exact this.2
    · have : D ∈ tInf A := h.symm ▸ (⟨by omega, hDB⟩ : D ∈ tInf B)
      exact this.2

/-- **Obs 2.8** (l. 561). Si `A, B ∈ [x]`: `A ≺ B ⟺ t_*(A) ⊂ t_*(B)`. -/
theorem obs2_8 {A B : 𝒞} (hAB : δ A = δ B) : A ≺ₜ B ↔ tInf A ⊆ tInf B := by
  constructor
  · rintro ⟨-, hD⟩ D ⟨h₁, h₂⟩
    exact ⟨by omega, hD D h₁ h₂⟩
  · intro h
    exact ⟨hAB, fun D hD hDA => (h ⟨hD, hDA⟩).2⟩

/-- Reformulación de Ax1 con los operadores de la Definición 7: si `A ≺ B`, entonces
`t^*(B) ⊂ t^*(A)` (la semicongruencia "por abajo" se invierte "por arriba"). -/
theorem ax1_tSup [Ax1 𝒞] {A B : 𝒞} (h : A ≺ₜ B) : tSup B ⊆ tSup A := by
  rintro C ⟨hC, hBC⟩
  exact ⟨by rw [hC, h.1], Ax1.ax1 A B C h.1 (by rw [hC, h.1]) hBC h⟩

/-! ## Propiedades -/

/-- **Proposición 9.a** (l. 569). Si `A, B ∈ [x]`, `C ∈ [x+1]`:
`(BtC ∧ A ≅ B) ⟹ AtC`. Usa Ax1. -/
theorem prop9a [Ax1 𝒞] {A B C : 𝒞} (hC : δ C = δ A + 1) (hBC : t B C) (h : A ≅ₜ B) :
    t A C :=
  Ax1.ax1 A B C h.1 hC hBC ((obs2_1 A B).1 h).1

/-- **Proposición 9.b** (l. 570). Para todo `x ∈ ℤ` existen `A, B ∈ [x]` con `A ≇ B`.

**Nota.** La prueba del texto (l. 579 a 583) usa la Proposición 9.a, y por tanto Ax1. Aquí se
prueba **sin Ax1**, solo con D1 y D2: si todos los elementos de `[x]` fueran congruentes, el
`C' ∈ [x-1]` que da D2 para un `A ∈ [x]` no estaría debajo de ningún elemento de `[x]`, en
contra de D1 aplicado a `C'`. -/
theorem prop9b (x : ℤ) :
    ∃ A ∈ (Zesp x : Set 𝒞), ∃ B ∈ (Zesp x : Set 𝒞), ¬ A ≅ₜ B := by
  by_contra hcon
  push Not at hcon
  obtain ⟨A, hA⟩ := Zesp_no_vacio (𝒞 := 𝒞) x
  have hA' : δ A = x := hA
  obtain ⟨-, ⟨C', hC', hC'A⟩⟩ := D2 A
  obtain ⟨⟨B, hB, hC'B⟩, -⟩ := D1 C'
  have hBx : δ B = x := by omega
  have hcong : A ≅ₜ B := hcon A hA B hBx
  exact hC'A ((hcong.2 C' hC').2 hC'B)

/-- Versión con la prueba del texto (vía Proposición 9.a, que usa Ax1). -/
theorem prop9b_texto [Ax1 𝒞] (x : ℤ) :
    ∃ A ∈ (Zesp x : Set 𝒞), ∃ B ∈ (Zesp x : Set 𝒞), ¬ A ≅ₜ B := by
  by_contra hcon
  push Not at hcon
  obtain ⟨C, hC⟩ := Zesp_no_vacio (𝒞 := 𝒞) (x + 1)
  have hC' : δ C = x + 1 := hC
  obtain ⟨-, ⟨A', hA', hA'C⟩⟩ := D1 C
  obtain ⟨-, ⟨B', hB', hB'C⟩⟩ := D2 C
  -- hipótesis (1) del texto: `B' ≅ A'` (el texto escribe por errata `A' ≅ B`)
  have h1 : B' ≅ₜ A' := hcon B' (by show δ B' = x; omega) A' (by show δ A' = x; omega)
  exact hB'C (prop9a (by omega) hA'C h1)

/-- **Proposición 10** (l. 588). `≅` es una relación de equivalencia. -/
theorem prop10_cong_equivalencia : Equivalence (Cong (𝒞 := 𝒞)) where
  refl A := ⟨rfl, fun _ _ => Iff.rfl⟩
  symm h := (obs2_5 _ _).1 h
  trans h₁ h₂ := ⟨h₁.1.trans h₂.1, fun D hD => (h₁.2 D hD).trans (h₂.2 D (by rw [hD, h₁.1]))⟩

/-- `≅` como `Setoid` de Mathlib, para poder tomar el cociente `𝒞/≅` más adelante. -/
def congSetoid : Setoid 𝒞 := ⟨Cong, prop10_cong_equivalencia⟩

/-- **Proposición 11** (l. 598). `≺` es "de orden respecto a `≅`": reflexiva, transitiva y
antisimétrica módulo `≅` (es un preorden cuya equivalencia asociada es `≅`). -/
theorem prop11_semicong_orden :
    (∀ A : 𝒞, A ≺ₜ A) ∧
    (∀ A B : 𝒞, A ≺ₜ B → B ≺ₜ A → A ≅ₜ B) ∧
    (∀ A B C : 𝒞, A ≺ₜ B → B ≺ₜ C → A ≺ₜ C) := by
  refine ⟨fun A => ⟨rfl, fun _ _ h => h⟩, fun A B h₁ h₂ => (obs2_1 A B).2 ⟨h₁, h₂⟩, ?_⟩
  rintro A B C ⟨h₁, k₁⟩ ⟨h₂, k₂⟩
  exact ⟨h₁.trans h₂, fun D hD hDA => k₂ D (by omega) (k₁ D hD hDA)⟩

/-- **Proposición 12** (l. 610). `≅` es compatible con `t` por ambos lados: si `A ≅ B` (en
`[x]`) y `C ≅ D` (en `[x-1]`), entonces `CtA ⟺ DtB`. Usa Ax1 (vía Proposición 9.a). -/
theorem prop12_cong_compatible_t [Ax1 𝒞] {A B C D : 𝒞} (hAB : A ≅ₜ B) (hCD : C ≅ₜ D)
    (hC : δ C = δ A - 1) : t C A ↔ t D B := by
  have hD : δ D = δ A - 1 := by rw [← hCD.1]; exact hC
  constructor
  · intro hCA
    have hDA : t D A := prop9a (by omega) hCA ((obs2_5 C D).1 hCD)
    exact (hAB.2 D hD).1 hDA
  · intro hDB
    have hDA : t D A := (hAB.2 D hD).2 hDB
    exact prop9a (by omega) hDA hCD

/-- La mitad "derecha" de la Proposición 12 no necesita Ax1: es la definición de `≅`. -/
theorem cong_compatible_t_derecha {A B C : 𝒞} (hAB : A ≅ₜ B) (hC : δ C = δ A - 1) :
    t C A ↔ t C B :=
  hAB.2 C hC

end EstructuraConglomerado

end Dimz
