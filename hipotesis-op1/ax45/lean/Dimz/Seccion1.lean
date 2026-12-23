import Mathlib


/-!
# Dimensiones en ℤ, Sección 1: Estructura de Conglomerado

Formalización en Lean 4 + Mathlib de la Sección 1 de
A. Alberdi Baptista, *Dimensiones en ℤ*, versión 6.1
(líneas 261 a 527 de `Propuesta_6.1_utf8.tex`).

## Decisiones de representación

* El conjunto 𝒞 del texto es un **tipo** `𝒞`. En la lectura conjuntista de Lean, un tipo
  es un conjunto de un universo; todo lo que se afirma "para todo `A ∈ 𝒞`" pasa a ser
  "para todo `A : 𝒞`".
* Los subconjuntos de 𝒞 (las clases `Ā`, los ℤ-espacios `[x]`, `t^*(A)`, `t_*(A)`) son
  `Set 𝒞`, es decir, predicados sobre 𝒞, como en la teoría de conjuntos con comprensión.
* `C̄ = 𝒞/≡` se construye **literalmente como conjunto de subconjuntos** de 𝒞
  (`Set (Set 𝒞)`), igual que en ZFC, y no como el cociente abstracto de Lean, para que
  la afirmación "`∅ ∉ C̄`" (Obs 0.4) tenga sentido tal como está escrita.
* La relación `t ⊂ 𝒞 × 𝒞` es un predicado binario `t : 𝒞 → 𝒞 → Prop`; `AtB` es `t A B`.
* La numeración (Definición 1, Proposición 4, ...) es la que produce LaTeX al compilar el
  documento: los contadores son globales y no se reinician por sección.
-/

-- Los linters de estilo de Mathlib (`show`, proyecciones numéricas `.1`/`.2`) se desactivan:
-- solo afectan la presentación, no la validez de las pruebas.
set_option linter.style.show false
set_option linter.style.numericProjections false

namespace Dimz

/-! ## Conglomerado y su estructura -/

/-- **Definición 1** (l. 268). Un *Conglomerado* es un conjunto no vacío `𝒞` junto con una
función `δ : 𝒞 → ℤ`. -/
class Conglomerado (𝒞 : Type*) where
  /-- La función de clasificación ("dotar de dimensión"). -/
  δ : 𝒞 → ℤ
  /-- `𝒞 ≠ ∅`. -/
  no_vacio : Nonempty 𝒞

namespace Conglomerado

variable {𝒞 : Type*} [Conglomerado 𝒞]

/-- El grafo de `δ`, como subconjunto de `𝒞 × ℤ` (la función vista como conjunto de pares). -/
def grafo : Set (𝒞 × ℤ) := {p | δ p.1 = p.2}

/-- **Proposición 1** (l. 277). `δ` no es la función vacía: su grafo es no vacío. -/
theorem prop1_delta_no_vacia : (grafo : Set (𝒞 × ℤ)).Nonempty := by
  obtain ⟨A⟩ := (no_vacio : Nonempty 𝒞)
  exact ⟨(A, δ A), rfl⟩

/-- **Definición 2** (l. 284). `A ≡ B ⟺ δ(A) = δ(B)`. -/
def Equiv (A B : 𝒞) : Prop := δ A = δ B

@[inherit_doc] scoped infix:50 " ≡δ " => Conglomerado.Equiv

/-- **Proposición 2** (l. 288). `≡` es una relación de equivalencia. -/
theorem prop2_equiv_es_equivalencia : Equivalence (Equiv (𝒞 := 𝒞)) where
  refl _ := rfl
  symm h := h.symm
  trans h₁ h₂ := h₁.trans h₂

/-- La clase de equivalencia `Ā = {B ∈ 𝒞 : A ≡ B}`. -/
def clase (A : 𝒞) : Set 𝒞 := {B | A ≡δ B}

/-- **Definición 3** (l. 301). `C̄ = 𝒞/≡`, construido como el conjunto de las clases `Ā`. -/
def Cbar : Set (Set 𝒞) := Set.range (clase (𝒞 := 𝒞))

/-- La proyección `p : 𝒞 → C̄`, `A ↦ Ā` (Definición 3). Se llama `proy` para no chocar con el
operador `p` de la Sección 8. -/
def proy (A : 𝒞) : (Cbar : Set (Set 𝒞)) := ⟨clase A, A, rfl⟩

/-- La clase de `A` es el conjunto de elementos con la misma imagen por `δ`. -/
theorem clase_eq (A : 𝒞) : clase A = {B | δ B = δ A} := by
  ext B; exact ⟨Eq.symm, Eq.symm⟩

/-- **Definición 4** (l. 305). El levantamiento `[ ] : δ(𝒞) → C̄`, `x ↦ {B : δ(B) = x}`. -/
def corchete (x : Set.range (δ (𝒞 := 𝒞))) : (Cbar : Set (Set 𝒞)) :=
  ⟨{B | δ B = x.1}, by
    obtain ⟨A, hA⟩ := x.2
    exact ⟨A, by rw [clase_eq, hA]⟩⟩

/-- **Definición 4**: el diagrama conmuta, `[ ] ∘ δ = p`. -/
theorem corchete_comp_delta (A : 𝒞) : corchete ⟨δ A, A, rfl⟩ = proy A := by
  apply Subtype.ext
  simp [corchete, proy, clase_eq]

/-- **Obs 0.3** (l. 317) y **Definición 4**: `[ ]` está bien definida y es la *única* función
`δ(𝒞) → C̄` que hace conmutar el diagrama. -/
theorem corchete_unica (f : Set.range (δ (𝒞 := 𝒞)) → (Cbar : Set (Set 𝒞)))
    (hf : ∀ A : 𝒞, f ⟨δ A, A, rfl⟩ = proy A) : f = corchete := by
  funext x
  obtain ⟨A, hA⟩ := x.2
  have hx : x = ⟨δ A, A, rfl⟩ := Subtype.ext hA.symm
  rw [hx, hf, corchete_comp_delta]

/-- **Obs 0.1** (l. 315). `B ∈ Ā ⟺ δ(A) = δ(B)`. -/
theorem obs0_1 (A B : 𝒞) : B ∈ clase A ↔ δ A = δ B := Iff.rfl

/-- **Obs 0.2** (l. 316). `Ā = p(A) = [δ(A)]`. -/
theorem obs0_2 (A : 𝒞) :
    clase A = (proy A).1 ∧ (proy A) = corchete ⟨δ A, A, rfl⟩ :=
  ⟨rfl, (corchete_comp_delta A).symm⟩

/-- **Obs 0.4** (l. 319). `∅ ∉ C̄`. -/
theorem obs0_4 : (∅ : Set 𝒞) ∉ (Cbar : Set (Set 𝒞)) := by
  rintro ⟨A, hA⟩
  have : A ∈ clase A := rfl
  rw [hA] at this
  exact this

/-- **Obs 0.5** (l. 320). `C̄ ≠ ∅`. -/
theorem obs0_5 : (Cbar : Set (Set 𝒞)).Nonempty := by
  obtain ⟨A⟩ := (no_vacio : Nonempty 𝒞)
  exact ⟨clase A, A, rfl⟩

/-- **Proposición 3** (l. 323). `[ ]` no depende del representante: si `B ∈ Ā` entonces
`p(A) = [δ(A)] = [δ(B)] = p(B)`. -/
theorem prop3_corchete_indep_rep {A B : 𝒞} (h : B ∈ clase A) :
    corchete ⟨δ A, A, rfl⟩ = corchete ⟨δ B, B, rfl⟩ ∧ proy A = proy B := by
  have hAB : δ A = δ B := h
  refine ⟨?_, ?_⟩
  · apply Subtype.ext; simp [corchete, hAB]
  · rw [← corchete_comp_delta, ← corchete_comp_delta]
    apply Subtype.ext; simp [corchete, hAB]

end Conglomerado

/-! ## Relación `t` -/

open Conglomerado

/-- **Definición 5** (l. 337). Una *Estructura de Conglomerado* `(𝒞, δ, t)`: un Conglomerado con
una relación `t ⊂ 𝒞 × 𝒞` que cumple D0, D1 y D2. -/
class EstructuraConglomerado (𝒞 : Type*) extends Conglomerado 𝒞 where
  /-- La relación `t` ("está totalmente en"). `t A B` se lee `AtB`. -/
  t : 𝒞 → 𝒞 → Prop
  /-- **D0**: `AtB ⟹ δ(B) = δ(A) + 1`. -/
  D0 : ∀ A B : 𝒞, t A B → δ B = δ A + 1
  /-- **D1**: todo `A` tiene un `B` arriba con `AtB` y un `C` abajo con `CtA`. -/
  D1 : ∀ A : 𝒞, (∃ B, δ B = δ A + 1 ∧ t A B) ∧ (∃ C, δ C = δ A - 1 ∧ t C A)
  /-- **D2**: todo `A` tiene un `B'` arriba sin `AtB'` y un `C'` abajo sin `C'tA`. -/
  D2 : ∀ A : 𝒞, (∃ B', δ B' = δ A + 1 ∧ ¬ t A B') ∧ (∃ C', δ C' = δ A - 1 ∧ ¬ t C' A)

namespace EstructuraConglomerado

variable {𝒞 : Type*} [EstructuraConglomerado 𝒞]

/-- Paso auxiliar: desde cualquier `A` se alcanza el nivel `δ(A) + n`. -/
private theorem existe_nivel_arriba (A : 𝒞) : ∀ n : ℕ, ∃ B : 𝒞, δ B = δ A + n := by
  intro n
  induction n with
  | zero => exact ⟨A, by simp⟩
  | succ k ih =>
    obtain ⟨B, hB⟩ := ih
    obtain ⟨⟨B', hB', -⟩, -⟩ := D1 B
    exact ⟨B', by rw [hB', hB]; push_cast; ring⟩

/-- Paso auxiliar: desde cualquier `A` se alcanza el nivel `δ(A) - n`. -/
private theorem existe_nivel_abajo (A : 𝒞) : ∀ n : ℕ, ∃ B : 𝒞, δ B = δ A - n := by
  intro n
  induction n with
  | zero => exact ⟨A, by simp⟩
  | succ k ih =>
    obtain ⟨B, hB⟩ := ih
    obtain ⟨-, ⟨C, hC, -⟩⟩ := D1 B
    exact ⟨C, by rw [hC, hB]; push_cast; ring⟩

/-- **Proposición 4** (l. 384). En una Estructura de Conglomerado, `δ` es sobreyectiva. -/
theorem prop4_delta_sobreyectiva : Function.Surjective (δ (𝒞 := 𝒞)) := by
  intro y
  obtain ⟨A⟩ := (no_vacio : Nonempty 𝒞)
  rcases le_or_gt (δ A) y with h | h
  · obtain ⟨B, hB⟩ := existe_nivel_arriba A (y - δ A).toNat
    exact ⟨B, by rw [hB, Int.toNat_of_nonneg (by omega)]; ring⟩
  · obtain ⟨B, hB⟩ := existe_nivel_abajo A (δ A - y).toNat
    exact ⟨B, by rw [hB, Int.toNat_of_nonneg (by omega)]; ring⟩

/-- **Definición 6** (l. 431). El ℤ-espacio `[x] = {A ∈ 𝒞 : δ(A) = x}`. -/
def Zesp (x : ℤ) : Set 𝒞 := {A | δ A = x}

/-- Los ℤ-espacios son elementos de `C̄` (Definición 6). -/
theorem Zesp_mem_Cbar (x : ℤ) : (Zesp x : Set 𝒞) ∈ (Cbar : Set (Set 𝒞)) := by
  obtain ⟨A, hA⟩ := prop4_delta_sobreyectiva (𝒞 := 𝒞) x
  exact ⟨A, by rw [clase_eq, hA]; rfl⟩

/-- `[ ] : ℤ → C̄`, que existe en todo ℤ gracias a la Proposición 4. -/
def corcheteZ (x : ℤ) : (Cbar : Set (Set 𝒞)) := ⟨Zesp x, Zesp_mem_Cbar x⟩

/-- Diagrama conmutativo de la l. 424: `[ ] ∘ δ = p`. -/
theorem corcheteZ_comp_delta (A : 𝒞) : corcheteZ (δ A) = proy A := by
  apply Subtype.ext
  simp [corcheteZ, Zesp, proy, clase_eq]

/-- **Definición 6**: los ℤ-espacios son no vacíos. -/
theorem Zesp_no_vacio (x : ℤ) : (Zesp x : Set 𝒞).Nonempty :=
  prop4_delta_sobreyectiva x

/-- **Proposición 5** (l. 403). `[ ] : ℤ → C̄` es biyectiva. -/
theorem prop5_corchete_biyectiva : Function.Bijective (corcheteZ (𝒞 := 𝒞)) := by
  constructor
  · intro x y hxy
    obtain ⟨A, hA⟩ := prop4_delta_sobreyectiva (𝒞 := 𝒞) x
    have hmem : A ∈ (corcheteZ y : (Cbar : Set (Set 𝒞))).1 := by
      rw [← hxy]; exact hA
    have : δ A = y := hmem
    omega
  · rintro ⟨S, A, rfl⟩
    exact ⟨δ A, corcheteZ_comp_delta A⟩

/-- **Obs 1.2** (l. 442). La inversa `[ ]⁻¹ : C̄ → ℤ` (la "dimensión" de un ℤ-espacio). -/
noncomputable def dimension : (Cbar : Set (Set 𝒞)) ≃ ℤ :=
  (Equiv.ofBijective _ (prop5_corchete_biyectiva (𝒞 := 𝒞))).symm

/-- **Obs 1.5** (l. 445). `A ∈ [δ(A)]` y `x = [[x]]⁻¹`. -/
theorem obs1_5 (A : 𝒞) (x : ℤ) : A ∈ (Zesp (δ A) : Set 𝒞) ∧ dimension (corcheteZ (𝒞 := 𝒞) x) = x :=
  ⟨rfl, (Equiv.ofBijective _ (prop5_corchete_biyectiva (𝒞 := 𝒞))).symm_apply_apply x⟩

/-- **Obs 1.1** (l. 441). `t ⊂ ⋃_{x ∈ ℤ} [x] × [x+1]`. -/
theorem obs1_1 : {p : 𝒞 × 𝒞 | t p.1 p.2} ⊆ ⋃ x : ℤ, Zesp x ×ˢ Zesp (x + 1) := by
  rintro ⟨A, B⟩ h
  simp only [Set.mem_iUnion, Set.mem_prod]
  exact ⟨δ A, rfl, D0 A B h⟩

/-- **Obs 1.3** (l. 443). Es contradictorio que `AtB` y `BtA` simultáneamente. -/
theorem obs1_3 (A B : 𝒞) : ¬ (t A B ∧ t B A) := by
  rintro ⟨h₁, h₂⟩
  have := D0 A B h₁
  have := D0 B A h₂
  omega

/-- **Obs 1.4** (l. 444), en la lectura conjuntista: si `δ(B) ≠ δ(A) + 1`, entonces
`(A,B) ∉ t` (la relación no "queda indefinida": es falsa). -/
theorem obs1_4 {A B : 𝒞} (h : δ B ≠ δ A + 1) : ¬ t A B := fun hAB => h (D0 A B hAB)

/-- **Obs 1.9** (l. 449). Si `x ≠ y`, entonces `[x] ∩ [y] = ∅`. -/
theorem obs1_9 {x y : ℤ} (h : x ≠ y) : Disjoint (Zesp x : Set 𝒞) (Zesp y) := by
  rw [Set.disjoint_left]
  intro A hx hy
  exact h (hx.symm.trans hy)

/-! ## Propiedades -/

/-- **Proposición 6** (l. 457). Todo ℤ-espacio tiene dos elementos distintos. -/
theorem prop6_elementos_diferentes (x : ℤ) :
    ∃ A ∈ (Zesp x : Set 𝒞), ∃ B ∈ (Zesp x : Set 𝒞), A ≠ B := by
  obtain ⟨A, hA⟩ := Zesp_no_vacio (𝒞 := 𝒞) x
  obtain ⟨⟨C, hC, hAC⟩, -⟩ := D1 A
  obtain ⟨-, ⟨B, hB, hBC⟩⟩ := D2 C
  refine ⟨A, hA, B, ?_, ?_⟩
  · show δ B = x
    have : δ A = x := hA
    omega
  · rintro rfl; exact hBC hAC

/-- Paso auxiliar de la Proposición 7: escalera de longitud `n` hacia arriba. Se arma una
función `D : ℤ → 𝒞` (la familia `(D_i)_{i ∈ I}` del texto). -/
private theorem escala_arriba_aux (A : 𝒞) : ∀ n : ℕ, ∃ D : ℤ → 𝒞,
    D (δ A) = A ∧
    (∀ i, δ A ≤ i → i ≤ δ A + n → δ (D i) = i) ∧
    (∀ i, δ A ≤ i → i < δ A + n → t (D i) (D (i + 1))) := by
  intro n
  induction n with
  | zero =>
    refine ⟨fun _ => A, rfl, fun i h₁ h₂ => ?_, fun i h₁ h₂ => ?_⟩
    · show δ A = i; push_cast at h₂; omega
    · push_cast at h₂; omega
  | succ k ih =>
    obtain ⟨D, hD0, hDδ, hDt⟩ := ih
    obtain ⟨⟨E, hE, hDE⟩, -⟩ := D1 (D (δ A + k))
    refine ⟨fun i => if i ≤ δ A + k then D i else E, ?_, ?_, ?_⟩
    · simp [hD0]
    · intro i h₁ h₂
      push_cast at h₂
      by_cases hi : i ≤ δ A + k
      · simp only [hi, ite_true]; exact hDδ i h₁ hi
      · simp only [hi, ite_false]
        rw [hE, hDδ _ (by omega) le_rfl]; omega
    · intro i h₁ h₂
      push_cast at h₂
      by_cases hi : i + 1 ≤ δ A + k
      · simp only [hi, show i ≤ δ A + k by omega, ite_true]
        exact hDt i h₁ (by omega)
      · have hik : i = δ A + k := by omega
        simp only [hi, show i ≤ δ A + k by omega, ite_true, ite_false]
        rw [hik]; exact hDE

/-- **Proposición 7** (l. 469, "escala hacia arriba"). Si `x < y` y `A ∈ [x]`, existen
`B ∈ [y]` y una familia `(D_i)_{x ≤ i ≤ y}` con `D_i ∈ [i]`, `D_x = A`, `D_y = B` y
`D_i t D_{i+1}` para `i ≠ y`. -/
theorem prop7_escala_arriba {x y : ℤ} (hxy : x < y) {A : 𝒞} (hA : A ∈ (Zesp x : Set 𝒞)) :
    ∃ B ∈ (Zesp y : Set 𝒞), ∃ D : ℤ → 𝒞, D x = A ∧ D y = B ∧
      (∀ i, x ≤ i → i ≤ y → D i ∈ (Zesp i : Set 𝒞)) ∧
      (∀ i, x ≤ i → i < y → t (D i) (D (i + 1))) := by
  have hA' : δ A = x := hA
  obtain ⟨D, hD0, hDδ, hDt⟩ := escala_arriba_aux A (y - x).toNat
  have hn : ((y - x).toNat : ℤ) = y - x := Int.toNat_of_nonneg (by omega)
  refine ⟨D y, hDδ y (by omega) (by omega), D, by rw [← hA']; exact hD0, rfl,
    fun i h₁ h₂ => hDδ i (by omega) (by omega), fun i h₁ h₂ => hDt i (by omega) (by omega)⟩

/-- Paso auxiliar de la Proposición 8: escalera de longitud `n` hacia abajo. -/
private theorem escala_abajo_aux (A : 𝒞) : ∀ n : ℕ, ∃ E : ℤ → 𝒞,
    E (δ A) = A ∧
    (∀ i, δ A - n ≤ i → i ≤ δ A → δ (E i) = i) ∧
    (∀ i, δ A - n ≤ i → i < δ A → t (E i) (E (i + 1))) := by
  intro n
  induction n with
  | zero =>
    refine ⟨fun _ => A, rfl, fun i h₁ h₂ => ?_, fun i h₁ h₂ => ?_⟩
    · show δ A = i; push_cast at h₁; omega
    · push_cast at h₁; omega
  | succ k ih =>
    obtain ⟨E, hE0, hEδ, hEt⟩ := ih
    obtain ⟨-, ⟨F, hF, hFE⟩⟩ := D1 (E (δ A - k))
    refine ⟨fun i => if δ A - k ≤ i then E i else F, ?_, ?_, ?_⟩
    · simp [hE0]
    · intro i h₁ h₂
      push_cast at h₁
      by_cases hi : δ A - k ≤ i
      · simp only [hi, ite_true]; exact hEδ i hi h₂
      · simp only [hi, ite_false]
        rw [hF, hEδ _ le_rfl (by omega)]; omega
    · intro i h₁ h₂
      push_cast at h₁
      by_cases hi : δ A - k ≤ i
      · simp only [hi, show δ A - k ≤ i + 1 by omega, ite_true]
        exact hEt i hi h₂
      · have hik : i + 1 = δ A - k := by omega
        simp only [hi, show δ A - k ≤ i + 1 by omega, ite_true, ite_false]
        rw [hik]; exact hFE

/-- **Proposición 8** (l. 488, "escala hacia abajo"). Si `z < x` y `A ∈ [x]`, existen
`C ∈ [z]` y una familia `(E_i)_{z ≤ i ≤ x}` con `E_i ∈ [i]`, `E_z = C`, `E_x = A` y
`E_i t E_{i+1}` para `i ≠ x`. -/
theorem prop8_escala_abajo {x z : ℤ} (hzx : z < x) {A : 𝒞} (hA : A ∈ (Zesp x : Set 𝒞)) :
    ∃ C ∈ (Zesp z : Set 𝒞), ∃ E : ℤ → 𝒞, E z = C ∧ E x = A ∧
      (∀ i, z ≤ i → i ≤ x → E i ∈ (Zesp i : Set 𝒞)) ∧
      (∀ i, z ≤ i → i < x → t (E i) (E (i + 1))) := by
  have hA' : δ A = x := hA
  obtain ⟨E, hE0, hEδ, hEt⟩ := escala_abajo_aux A (x - z).toNat
  have hn : ((x - z).toNat : ℤ) = x - z := Int.toNat_of_nonneg (by omega)
  refine ⟨E z, hEδ z (by omega) (by omega), E, rfl, by rw [← hA']; exact hE0,
    fun i h₁ h₂ => hEδ i (by omega) (by omega), fun i h₁ h₂ => hEt i (by omega) (by omega)⟩

/-! ## Operadores `t^*` y `t_*` -/

/-- **Definición 7** (l. 510). `t^*(A) = {B ∈ [δ(A)+1] : AtB}`. -/
def tSup (A : 𝒞) : Set 𝒞 := {B | δ B = δ A + 1 ∧ t A B}

/-- **Definición 7** (l. 510). `t_*(A) = {C ∈ [δ(A)-1] : CtA}`. -/
def tInf (A : 𝒞) : Set 𝒞 := {C | δ C = δ A - 1 ∧ t C A}

/-- **Obs 1.11** (l. 519). `t^*(A) ≠ ∅` y `t_*(A) ≠ ∅`. -/
theorem obs1_11 (A : 𝒞) : (tSup A).Nonempty ∧ (tInf A).Nonempty :=
  ⟨(D1 A).1, (D1 A).2⟩

/-- **Obs 1.12** (l. 520). `t^*(A) ⊂ [x+1]` y `t_*(A) ⊂ [x-1]`. -/
theorem obs1_12 (A : 𝒞) : tSup A ⊆ Zesp (δ A + 1) ∧ tInf A ⊆ Zesp (δ A - 1) :=
  ⟨fun _ h => h.1, fun _ h => h.1⟩

/-- **Obs 1.13** (l. 521). `[x+1] - t^*(A) ≠ ∅` y `[x-1] - t_*(A) ≠ ∅`. -/
theorem obs1_13 (A : 𝒞) :
    (Zesp (δ A + 1) \ tSup A).Nonempty ∧ (Zesp (δ A - 1) \ tInf A).Nonempty := by
  obtain ⟨⟨B, hB, hAB⟩, ⟨C, hC, hCA⟩⟩ := D2 A
  exact ⟨⟨B, hB, fun h => hAB h.2⟩, ⟨C, hC, fun h => hCA h.2⟩⟩

/-- **Obs 1.16** (l. 524). `A ∈ t^*(B) ⟺ BtA ⟺ B ∈ t_*(A)`. -/
theorem obs1_16 (A B : 𝒞) : (A ∈ tSup B ↔ t B A) ∧ (t B A ↔ B ∈ tInf A) := by
  refine ⟨⟨fun h => h.2, fun h => ⟨D0 B A h, h⟩⟩, ⟨fun h => ⟨?_, h⟩, fun h => h.2⟩⟩
  have := D0 B A h; omega

end EstructuraConglomerado

end Dimz
