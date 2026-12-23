import Orden.Axiomas

/-!
# Contraejemplos en `ℤ³` (exponentes de 2, 3, 5: el modelo de Canedo, distributivo)

`ℤ × ℤ × ℤ` con el orden por coordenadas y `v = suma` (instancia de `Resto/Pivotal.lean`).
En Canedo: `(a, b, c) ↔ 2^a 3^b 5^c`.

* `no_vacuidad_falla`: `A = 3`, `R = 4` (`(0,1,0)`, `(2,0,0)`): par 1-pivotal con pivote derecho
  `{2}`; la Prop. «No vacuidad de 1-pivotes derechos» y la Prop. siguiente («existen `B, C` con
  `Δ{A,B,C}`») fallan.
* `pivote_dos_puntos`: `A = 5`, `R = 6`: el pivote es `{2, 3}`; todo rayo con Ax4 (a) es constante
  en él.
* `II3_sin_pivote_comun`: tres puntos de nivel 0 distintos, con `δ(A ↑ B ↑ C) = 1`, que no están
  en ningún pivote común: la Prop. II.3 de la versión con rayos falla para toda elección de rayos.
* `II2_paso_falla`: un `P` con `(P, A ↑ C)` 1-pivotal y `C ∉ [P; A ↑ C⟩` (paso de la prueba de II.2).
* `constante_no_II2_Z3`: con rayos constantes valen Ax4 y Ax5 y falla II.2.
-/

namespace Orden

open Resto Resto.Valuado

abbrev Z3 := ℤ × ℤ × ℤ

theorem v_Z3 (a b c : ℤ) : v ((a, b, c) : Z3) = a + b + c := rfl

theorem le_Z3 {a b c d e f : ℤ} : ((a, b, c) : Z3) ≤ (d, e, f) ↔ a ≤ d ∧ b ≤ e ∧ c ≤ f := by
  simp [Prod.mk_le_mk]

theorem distrib_Z3 : ∀ a b c : Z3, a ⊓ (b ⊔ c) = a ⊓ b ⊔ a ⊓ c := fun a b c => inf_sup_left a b c

/-- `A = 3`, `R = 4`: el 1-pivote derecho es `{2}`. -/
theorem no_vacuidad_falla :
    ParPivotal ((0, 1, 0) : Z3) (2, 0, 0) ∧
      PivDer ((0, 1, 0) : Z3) (2, 0, 0) = {(1, 0, 0)} ∧
      ¬ ∃ B ∈ PivDer ((0, 1, 0) : Z3) (2, 0, 0), ∃ C ∈ PivDer ((0, 1, 0) : Z3) (2, 0, 0),
        B ≠ C ∧ Acotada1 ((0, 1, 0) : Z3) B C ∧ B ⊔ C = (2, 0, 0) := by
  have hp : ParPivotal ((0, 1, 0) : Z3) (2, 0, 0) := by
    simp only [ParPivotal]; decide
  have hS : PivDer ((0, 1, 0) : Z3) (2, 0, 0) = {(1, 0, 0)} := by
    ext ⟨a, b, c⟩
    rw [mem_pivDer_iff hp]
    simp only [Set.mem_singleton_iff, Prod.mk.injEq]
    have e : ((0, 1, 0) : Z3) ⊓ (2, 0, 0) = (0, 0, 0) := by decide
    rw [e, le_Z3, le_Z3, v_Z3, v_Z3]
    omega
  refine ⟨hp, hS, ?_⟩
  rintro ⟨B, hB, C, hC, hne, -⟩
  rw [hS] at hB hC
  exact hne (hB.trans hC.symm)

/-- La Prop. que sigue a «No vacuidad» (existen `B, C` del pivote con `Δ{A,B,C}`) también falla. -/
theorem existe_triang_falla :
    ¬ ∃ B ∈ PivDer ((0, 1, 0) : Z3) (2, 0, 0), ∃ C ∈ PivDer ((0, 1, 0) : Z3) (2, 0, 0),
      Triang ((0, 1, 0) : Z3) B C := by
  rintro ⟨B, hB, C, hC, hT⟩
  rw [no_vacuidad_falla.2.1] at hB hC
  exact hT.1.2.2.1 (hB.trans hC.symm)

/-- `A = 5`, `R = 6`: el 1-pivote derecho es `{2, 3}`. -/
theorem pivote_dos_puntos :
    ParPivotal ((0, 0, 1) : Z3) (1, 1, 0) ∧
      ∀ B, B ∈ PivDer ((0, 0, 1) : Z3) (1, 1, 0) ↔ B = (1, 0, 0) ∨ B = (0, 1, 0) := by
  have hp : ParPivotal ((0, 0, 1) : Z3) (1, 1, 0) := by
    simp only [ParPivotal]; decide
  refine ⟨hp, fun ⟨a, b, c⟩ => ?_⟩
  rw [mem_pivDer_iff hp]
  have e : ((0, 0, 1) : Z3) ⊓ (1, 1, 0) = (0, 0, 0) := by decide
  rw [e, le_Z3, le_Z3, v_Z3, v_Z3]
  simp only [Prod.mk.injEq]
  omega

/-- En el pivote `{2, 3}` todo rayo que cumple Ax4 (a) es constante: no hay orden estricto. -/
theorem pivote_dos_rayo_trivial (r : Z3 → Set Z3)
    (hr : EsRayo (PivDer ((0, 0, 1) : Z3) (1, 1, 0)) r)
    (h4 : Ax4a (PivDer ((0, 0, 1) : Z3) (1, 1, 0)) r) : r (1, 0, 0) = r (0, 1, 0) := by
  have hS := pivote_dos_puntos.2
  exact rayo_trivial_dos hr ((hS _).2 (Or.inl rfl)) ((hS _).2 (Or.inr rfl))
    (fun D hD => (hS D).1 hD) h4

/-- Tres puntos `A = (1,0,-1)`, `B = (0,1,-1)`, `C = (1,1,-2)` de nivel 0, distintos, sobre la recta
`(1,1,-1)` de nivel 1, sin fondo común: no hay par pivotal cuyo pivote los contenga a los tres. -/
theorem II3_sin_pivote_comun :
    let A : Z3 := (1, 0, -1); let B : Z3 := (0, 1, -1); let C : Z3 := (1, 1, -2)
    v A = 0 ∧ v B = 0 ∧ v C = 0 ∧ A ≠ B ∧ A ≠ C ∧ B ≠ C ∧ v (A ⊔ B ⊔ C) = 1 ∧
      ¬ ∃ P R : Z3, ParPivotal P R ∧ A ∈ PivDer P R ∧ B ∈ PivDer P R ∧ C ∈ PivDer P R := by
  intro A B C
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  rintro ⟨P, R, hp, hA, hB, hC⟩
  have hoA := ((mem_pivDer_iff hp).1 hA).1
  have hoB := ((mem_pivDer_iff hp).1 hB).1
  have hoC := ((mem_pivDer_iff hp).1 hC).1
  have hle : P ⊓ R ≤ A ⊓ B ⊓ C := le_inf (le_inf hoA hoB) hoC
  have h1 := v_mono hle
  have h2 := v_fondo hp
  have h3 := hA.2.1
  have e : v (A ⊓ B ⊓ C) = -2 := by decide
  have e' : v A = 0 := by decide
  omega

/-- II.3 en la forma de la versión con rayos («uno de los tres está entre los otros dos»). -/
def HilbertII3 {α : Type*} [Lattice α] [Valuado α] (ρ : Rayos α) : Prop :=
  ∀ A B C : α, A ≠ B → A ≠ C → B ≠ C → v B = v A → v C = v A → v (A ⊔ B ⊔ C) = v A + 1 →
    Entre ρ A B C ∨ Entre ρ B A C ∨ Entre ρ C A B

/-- **La Prop. II.3 de la versión con rayos falla en Canedo para toda elección de rayos.** -/
theorem II3_falla (ρ : Rayos Z3) : ¬ HilbertII3 ρ := by
  intro h
  obtain ⟨hvA, hvB, hvC, hAB, hAC, hBC, hv, hno⟩ := II3_sin_pivote_comun
  have := h _ _ _ hAB hAC hBC (by rw [hvA, hvB]) (by rw [hvA, hvC]) (by rw [hv, hvA]; rfl)
  rcases this with ⟨P, R, hp, h1, h2, h3, -⟩ | ⟨P, R, hp, h1, h2, h3, -⟩ |
    ⟨P, R, hp, h1, h2, h3, -⟩
  · exact hno ⟨P, R, hp, h1, h2, h3⟩
  · exact hno ⟨P, R, hp, h2, h1, h3⟩
  · exact hno ⟨P, R, hp, h2, h3, h1⟩

/-- Paso de la prueba de II.2: `A = (1,0,0)`, `C = (0,1,0)`, `P = (1,-1,1)`. `(P, A ↑ C)` es
1-pivotal pero `C ∉ [P; A ↑ C⟩` (el fondo de `P` es `(1,-1,0)`, no `A ↓ C`). -/
theorem II2_paso_falla :
    ParPivotal ((1, -1, 1) : Z3) ((1, 0, 0) ⊔ (0, 1, 0)) ∧
      ((0, 1, 0) : Z3) ∉ PivDer ((1, -1, 1) : Z3) ((1, 0, 0) ⊔ (0, 1, 0)) := by
  refine ⟨by simp only [ParPivotal]; decide, ?_⟩
  simp only [PivDer, Set.mem_setOf_eq]
  decide

/-- Con rayos constantes en Canedo valen C-linealizable, Ax4 y Ax5 de la versión con rayos, y falla II.2. -/
theorem constante_no_II2_Z3 :
    Linealizacion (ρ₀ : Rayos Z3) ∧ AxOrden (ρ₀ : Rayos Z3) ∧ AxPasch (ρ₀ : Rayos Z3) ∧
      ¬ HilbertII2 (ρ₀ : Rayos Z3) := by
  obtain ⟨hp, hB, hC, -, -⟩ := ejemplo_Z3
  exact ⟨constante_lineal, constante_orden, constante_pasch,
    constante_no_II2 hp hB hC (by decide)⟩

/-- **Con el orden de Canedo (distributivo) y Ax4, ningún objeto está entre otros dos.** -/
theorem canedo_sin_entre (ρ : Rayos Z3) (hρ : Linealizacion ρ) (h4 : AxOrden ρ) (B C D : Z3) :
    ¬ Entre ρ B C D :=
  distrib_sin_entre distrib_Z3 hρ h4 B C D

end Orden
