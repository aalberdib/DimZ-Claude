import Dimz.Seccion2

/-!
# Dimensiones en ℤ: la Proposición "Ax1c" de la Sección 11

La Sección 11 (l. 2815 a 2832 del .tex) afirma que Ax1 equivale a

  `t_*(A) ⊂ t_*(B) ⟹ t^*(A) ⊂ t^*(B)`   (versión del texto, `Ax1cTexto`).

El 16 de diciembre de 2026 se decidió corregir Ax1c invirtiendo solo la segunda inclusión.
La forma oficial es ahora

  **Ax1c:** `t_*(A) ⊂ t_*(B) ⟹ t^*(B) ⊂ t^*(A)`.

Aquí se prueba en Lean que:

1. `ax1_iff_ax1c`: Ax1 ⟺ Ax1c (corregido), para `A, B` cualesquiera, como en el texto. La
   hipótesis `δA = δB` no hace falta: `t_*(A) ⊂ t_*(B)` ya la implica (por D1).
2. `ax1cTexto_falla`: hay una Estructura de Conglomerado (`ZTres`, sobre `ℤ × {a, b, c}`) que
   cumple Ax1 y Ax1c corregido, y **no** cumple la versión del texto. Por eso la versión del texto
   era errónea.
-/

-- Los linters de estilo de Mathlib (`show`, proyecciones numéricas `.1`/`.2`) se desactivan:
-- solo afectan la presentación, no la validez de las pruebas.
set_option linter.style.show false
set_option linter.style.numericProjections false

namespace Dimz

open Conglomerado EstructuraConglomerado

/-- **Ax1 en términos de conjuntos (forma correcta).** Ax1 equivale a que, dentro de cada
ℤ-espacio, `t_*(A) ⊂ t_*(B)` implique `t^*(B) ⊂ t^*(A)` (antítona, no monótona). -/
theorem ax1_iff_conjuntista {𝒞 : Type*} [EstructuraConglomerado 𝒞] :
    Ax1 𝒞 ↔ ∀ A B : 𝒞, δ A = δ B → tInf A ⊆ tInf B → tSup B ⊆ tSup A := by
  constructor
  · intro h A B hAB hinf
    exact ax1_tSup ((obs2_8 hAB).2 hinf)
  · intro h
    refine ⟨fun A B C hAB hC hBC hsc => ?_⟩
    have := h A B hAB ((obs2_8 hAB).1 hsc) ⟨by rw [hC, hAB], hBC⟩
    exact this.2

/-- Si `t_*(A) ⊂ t_*(B)`, entonces `A` y `B` están en el mismo nivel (usa D1: `t_*(A) ≠ ∅`). -/
theorem nivel_de_tInf_sub {𝒞 : Type*} [EstructuraConglomerado 𝒞] {A B : 𝒞}
    (h : tInf A ⊆ tInf B) : δ A = δ B := by
  obtain ⟨C, hC⟩ := (obs1_11 A).2
  have h1 := hC.1
  have h2 := (h hC).1
  omega

/-- **Ax1c (forma corregida, oficial desde el 16-dic).** Para todo `A, B ∈ 𝒞`,
`t_*(A) ⊂ t_*(B) ⟹ t^*(B) ⊂ t^*(A)`. -/
def Ax1c (𝒞 : Type*) [EstructuraConglomerado 𝒞] : Prop :=
  ∀ A B : 𝒞, tInf A ⊆ tInf B → tSup B ⊆ tSup A

/-- **Proposición 69 (Ax1c), corregida.** Ax1 equivale a Ax1c. -/
theorem ax1_iff_ax1c {𝒞 : Type*} [EstructuraConglomerado 𝒞] : Ax1 𝒞 ↔ Ax1c 𝒞 := by
  rw [ax1_iff_conjuntista]
  constructor
  · intro h A B hinf
    exact h A B (nivel_de_tInf_sub hinf) hinf
  · intro h A B _ hinf
    exact h A B hinf

/-- Ax1c **tal como lo escribe el texto** (l. 2817), con la segunda inclusión en el sentido
equivocado. Se conserva solo como referencia del error. -/
def Ax1cTexto (𝒞 : Type*) [EstructuraConglomerado 𝒞] : Prop :=
  ∀ A B : 𝒞, tInf A ⊆ tInf B → tSup A ⊆ tSup B

/-! ## El contraejemplo `ZTres` -/

/-- La tabla de `t` entre etiquetas: `a→a`, `a→b`, `b→b`, `c→c` (con `a = 0, b = 1, c = 2`). -/
def R : Fin 3 → Fin 3 → Bool
  | 0, 0 => true
  | 0, 1 => true
  | 1, 1 => true
  | 2, 2 => true
  | _, _ => false

/-- Tipo del modelo `ℤ × {a, b, c}`. -/
def ZTres := ℤ × Fin 3

instance : EstructuraConglomerado ZTres where
  δ a := a.1
  no_vacio := ⟨((0 : ℤ), 0)⟩
  t a b := b.1 = a.1 + 1 ∧ R a.2 b.2 = true
  D0 _ _ h := h.1
  D1 a := by
    refine ⟨⟨(a.1 + 1, a.2), rfl, rfl, ?_⟩,
      ⟨(a.1 - 1, a.2), rfl, by show a.1 = a.1 - 1 + 1; ring, ?_⟩⟩
      <;> (obtain ⟨x, s⟩ := a; fin_cases s <;> rfl)
  D2 a := by
    obtain ⟨x, s⟩ := a
    -- arriba: `a ↛ c`, `b ↛ a`, `c ↛ a`; abajo: `b ↛ a`, `c ↛ b`, `a ↛ c`
    refine ⟨⟨(x + 1, if s = 0 then 2 else 0), rfl, ?_⟩,
            ⟨(x - 1, if s = 0 then 1 else if s = 1 then 2 else 0), rfl, ?_⟩⟩ <;>
    · rintro ⟨-, h⟩; fin_cases s <;> simp_all [R]

/-- Constructor de elementos de `ZTres`. -/
def ZTres.mk (x : ℤ) (s : Fin 3) : ZTres := (x, s)

/-- La condición de Ax1 al nivel de etiquetas, verificada por cómputo exhaustivo. -/
theorem R_ax1 : ∀ a b c : Fin 3, (∀ d : Fin 3, R d a = true → R d b = true) →
    R b c = true → R a c = true := by decide

instance : Ax1 ZTres where
  ax1 A B C hAB hC hBC hsc := by
    obtain ⟨x, a⟩ := A
    obtain ⟨y, b⟩ := B
    obtain ⟨z, c⟩ := C
    have hlab : ∀ d : Fin 3, R d a = true → R d b = true := by
      intro d hd
      have := hsc.2 (x - 1, d) rfl ⟨by show x = x - 1 + 1; ring, hd⟩
      exact this.2
    exact ⟨hC, R_ax1 a b c hlab hBC.2⟩

/-- **La "Proposición Ax1c" de la Sección 11 es falsa**: en `ZTres` se cumplen D0, D1, D2 y
Ax1, pero falla Ax1c con `A = (0, a)`, `B = (0, b)`: `t_*(A) = {(-1, a)} ⊂ t_*(B)` y sin
embargo `(1, a) ∈ t^*(A)` no está en `t^*(B)`. -/
theorem ax1c_falla :
    ¬ ∀ A B : ZTres, δ A = δ B → tInf A ⊆ tInf B → tSup A ⊆ tSup B := by
  intro h
  have hinf : tInf (ZTres.mk 0 0) ⊆ tInf (ZTres.mk 0 1) := by
    rintro ⟨y, d⟩ ⟨hy, -, hd⟩
    have hy' : y = -1 := hy
    have hd' : R d 0 = true := hd
    have hd1 : R d 1 = true := by
      clear hy hy' hd; revert hd'; fin_cases d <;> decide
    exact ⟨hy, by show (0 : ℤ) = y + 1; omega, hd1⟩
  have hsup : ZTres.mk 1 0 ∈ tSup (ZTres.mk 0 0) := ⟨rfl, rfl, rfl⟩
  have h3 : R 1 0 = true := (h (ZTres.mk 0 0) (ZTres.mk 0 1) rfl hinf hsup).2.2
  exact absurd h3 (by decide)

/-- Y, sin embargo, `ZTres` sí cumple Ax1 (instancia de arriba). -/
example : Ax1 ZTres := inferInstance

/-- `ZTres` cumple Ax1c corregido. -/
theorem ZTres_ax1c : Ax1c ZTres := ax1_iff_ax1c.1 inferInstance

/-- **La versión del texto de Ax1c falla en `ZTres`**, que cumple Ax1 y Ax1c corregido. Por lo
tanto la versión del texto no equivale a Ax1. -/
theorem ax1cTexto_falla : ¬ Ax1cTexto ZTres :=
  fun h => ax1c_falla fun A B _ hinf => h A B hinf

/-- La versión del texto no se deduce de Ax1. -/
theorem ax1_no_implica_ax1cTexto :
    ¬ ∀ (𝒞 : Type) [EstructuraConglomerado 𝒞], Ax1 𝒞 → Ax1cTexto 𝒞 :=
  fun h => ax1cTexto_falla (h ZTres inferInstance)

end Dimz
