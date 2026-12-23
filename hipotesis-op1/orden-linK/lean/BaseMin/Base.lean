import IndepD.Puente

/-!
# Base mínima del sistema de la opción 1: D0 como normalización y D★ en lugar de D1 y D2

Sobre una preestructura `(δ, t)` sin condiciones:

* `BaseMinima`: D★ (hay dos objetos de nivel distinto) y el sistema mínimo
  (Ax1, Ax2.b, Ax3.a, Ax3.b, Ax4, Ax5.i). No figura D0, D1 ni D2.
* `norm`: la misma preestructura con `t` recortada a niveles consecutivos. Cumple D0 por
  construcción (`norm_D0`), tiene los mismos `δ`, `u`, `≅` (`norm_ord`) y deja fija toda
  preestructura que ya cumple D0 (`norm_de_D0`).
* `base_iff`: **una preestructura cumple la base mínima ⟺ su normalizada cumple el sistema
  clásico D0 + D1 + D2 + sistema mínimo.**
* `clasico_iff`: con D0, el sistema clásico ⟺ la base mínima.
* `base_estructura`: de la base mínima sale una estructura de conglomerado (D0, D1, D2) que cumple
  el sistema mínimo oficial, con los mismos `δ`, `u`, `≅`: todo lo demostrado para el sistema
  clásico vale.
* `dstar_iff_paso`, `dstar_iff_niveles`, `dstar_iff_no_cong`: formas equivalentes de D★.
* `base_independiente`: D★ no se deduce del sistema mínimo, en cualquier nivel entero `d`.

Nada supone signo en los niveles.
-/

set_option linter.style.show false

namespace Dimz.IndepD

namespace Pre

variable {𝒞 : Type*} (S : Pre 𝒞)

/-- **Base mínima**: D★ y el sistema mínimo de la opción 1. Sin D0, D1 ni D2. -/
def BaseMinima : Prop := S.Dstar ∧ S.SistemaMinimo

/-- **Normalización**: `t` recortada a pares de niveles consecutivos. -/
def norm : Pre 𝒞 := S.conT S.tNorm

variable {S}

@[simp] theorem norm_δ : S.norm.δ = S.δ := rfl

theorem norm_t (A B : 𝒞) : S.norm.t A B ↔ S.t A B ∧ S.δ B = S.δ A + 1 := Iff.rfl

/-- La normalizada cumple D0 por construcción. -/
theorem norm_D0 : S.norm.D0 := fun _ _ h => h.2

/-- La normalización no cambia `δ`, `u` ni `≅`. -/
theorem norm_ord : S.norm.ord = S.ord := ord_conT tNorm_iff

theorem norm_sistema : S.norm.SistemaMinimo ↔ S.SistemaMinimo := sistema_conT tNorm_iff

theorem norm_dstar : S.norm.Dstar ↔ S.Dstar := Iff.rfl

theorem norm_base : S.norm.BaseMinima ↔ S.BaseMinima :=
  and_congr norm_dstar norm_sistema

/-- Una preestructura que ya cumple D0 es su propia normalizada. -/
theorem norm_de_D0 (h0 : S.D0) : S.norm = S := by
  obtain ⟨δ, t⟩ := S
  simp only [norm, conT, Pre.mk.injEq, true_and]
  funext A B
  exact propext ⟨fun h => h.1, fun h => ⟨h, h0 A B h⟩⟩

/-- La normalización es idempotente. -/
theorem norm_norm : S.norm.norm = S.norm := norm_de_D0 norm_D0

/-- D0 dice exactamente que `t` ya está normalizada. -/
theorem D0_iff_norm : S.D0 ↔ S.norm = S :=
  ⟨norm_de_D0, fun h => h ▸ norm_D0⟩

/-! ## Equivalencia con el sistema clásico -/

/-- **Con D0, el sistema clásico (D0, D1, D2 y el sistema mínimo) equivale a D0 y la base
mínima.** -/
theorem clasico_iff [Nonempty 𝒞] :
    (S.D0 ∧ S.D1 ∧ S.D2 ∧ S.SistemaMinimo) ↔ (S.D0 ∧ S.BaseMinima) := by
  rw [sistemas_equiv]
  rfl

/-- **Teorema de la base mínima.** Una preestructura no vacía cumple la base mínima (D★ y el
sistema mínimo, sin D0, D1 ni D2) si y solo si su normalizada cumple el sistema clásico completo
(D0, D1, D2 y el sistema mínimo). La normalizada tiene los mismos `δ`, `u` y `≅`. -/
theorem base_iff [Nonempty 𝒞] :
    S.BaseMinima ↔ (S.norm.D0 ∧ S.norm.D1 ∧ S.norm.D2 ∧ S.norm.SistemaMinimo) := by
  rw [clasico_iff, norm_base]
  exact ⟨fun h => ⟨norm_D0, h⟩, fun h => h.2⟩

/-- D1 y D2 se cumplen para la `t` normalizada de toda preestructura con la base mínima. -/
theorem base_D1_D2 [Nonempty 𝒞] (h : S.BaseMinima) : S.norm.D1 ∧ S.norm.D2 :=
  ⟨(base_iff.1 h).2.1, (base_iff.1 h).2.2.1⟩

/-- **De la base mínima sale una estructura de conglomerado** (D0, D1, D2) que cumple el sistema
mínimo oficial y tiene los mismos `δ`, `u` y `≅` que la preestructura de partida. Así todo lo
demostrado sobre `EstructuraConglomerado` con el sistema mínimo vale con la base mínima. -/
theorem base_estructura [Nonempty 𝒞] (h : S.BaseMinima) :
    ∃ (h0 : S.norm.D0) (h1 : S.norm.D1) (h2 : S.norm.D2),
      @EstructuraConglomerado.SistemaMinimo 𝒞 (toEstructura S.norm h0 h1 h2) ∧
        S.norm.ord = S.ord := by
  obtain ⟨h1, h2, h⟩ := reemplazo S.norm norm_D0 h.1 (norm_sistema.2 h.2)
  exact ⟨norm_D0, h1, h2, h, norm_ord⟩

/-- **Con la base mínima, todo nivel entero está ocupado** (también los negativos). -/
theorem base_niveles (h : S.BaseMinima) (z : ℤ) : ∃ X, S.δ X = z :=
  niveles h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.1 z

/-! ## Formas equivalentes de D★ -/

/-- D★ ⟺ hay un par `AtB` entre niveles consecutivos (dentro del sistema mínimo). -/
theorem dstar_iff_paso (h : S.SistemaMinimo) :
    S.Dstar ↔ ∃ A B, S.t A B ∧ S.δ B = S.δ A + 1 := by
  constructor
  · rintro ⟨A, B, hAB⟩
    rcases lt_or_gt_of_ne hAB with hlt | hlt
    · obtain ⟨C, hC, hAC⟩ := d1_arriba h.1 h.2.1 hlt
      exact ⟨A, C, hAC, hC⟩
    · obtain ⟨C, hC, hBC⟩ := d1_arriba h.1 h.2.1 hlt
      exact ⟨B, C, hBC, hC⟩
  · rintro ⟨A, B, -, hB⟩
    exact ⟨A, B, by omega⟩

/-- D★ ⟺ todo nivel entero está ocupado (dentro del sistema mínimo, conjunto no vacío). -/
theorem dstar_iff_niveles [Nonempty 𝒞] (h : S.SistemaMinimo) :
    S.Dstar ↔ ∀ z : ℤ, ∃ X, S.δ X = z := by
  constructor
  · exact fun hs => base_niveles ⟨hs, h⟩
  · intro hz
    obtain ⟨A⟩ := (inferInstance : Nonempty 𝒞)
    obtain ⟨B, hB⟩ := hz (S.δ A + 1)
    exact ⟨A, B, by omega⟩

/-- D★ ⟺ hay dos objetos no congruentes (sin ningún axioma). -/
theorem dstar_iff_no_cong : S.Dstar ↔ ∃ A B, ¬ S.Cong A B := by
  constructor
  · rintro ⟨A, B, h⟩
    exact ⟨A, B, fun hc => h hc.1⟩
  · rintro ⟨A, B, hc⟩
    by_contra hs
    have hs' : ∀ X Y, S.δ X = S.δ Y := fun X Y => by
      by_contra h
      exact hs ⟨X, Y, h⟩
    refine hc ⟨hs' A B, fun C hC => ?_⟩
    have := hs' C A
    omega

/-! ## Independencia de D★ -/

/-- **D★ es independiente del sistema mínimo**, en todo nivel entero `d` (también negativo): la
estructura de un solo objeto en el nivel `d` cumple D0 y el sistema mínimo, y no D★. -/
theorem base_independiente (d : ℤ) :
    (nivelUnico d).D0 ∧ (nivelUnico d).SistemaMinimo ∧ ¬ (nivelUnico d).BaseMinima :=
  ⟨(sep_d12 d).1, (sep_d12 d).2.1, fun h => (sep_d12 d).2.2.2.2 h.1⟩

end Pre

/-! ## Las estructuras de conglomerado del sistema mínimo -/

section Estructuras

open Dimz Conglomerado EstructuraConglomerado

variable {𝒞 : Type*} [EstructuraConglomerado 𝒞]

/-- **Todo modelo del sistema mínimo cumple la base mínima**, su `t` ya está normalizada y todo
nivel entero (negativo incluido) está ocupado. -/
theorem modelo_base (h : EstructuraConglomerado.SistemaMinimo 𝒞) :
    (pre 𝒞).BaseMinima ∧ (pre 𝒞).norm = pre 𝒞 ∧ ∀ z : ℤ, ∃ X : 𝒞, δ X = z := by
  have : Nonempty 𝒞 := Conglomerado.no_vacio
  refine ⟨?_, Pre.norm_de_D0 pre_D0, pre_todo_nivel⟩
  exact (Pre.clasico_iff.1 ⟨pre_D0, pre_D1, pre_D2, pre_minimo_iff.2 h⟩).2

/-- **Quitar D0 no pierde nada**: la preestructura de un modelo con `t` agrandada fuera de
niveles consecutivos (que falla D0) cumple la base mínima, y su normalizada es el modelo. -/
theorem sinD0_base (h : EstructuraConglomerado.SistemaMinimo 𝒞) :
    ¬ (sinD0 𝒞).D0 ∧ (sinD0 𝒞).BaseMinima ∧ (sinD0 𝒞).norm = pre 𝒞 := by
  obtain ⟨a, b, -, -, -, -⟩ := sepD0_de h
  refine ⟨a, ⟨(modelo_base h).1.1, b⟩, ?_⟩
  -- las dos `t` normalizadas coinciden
  simp only [Pre.norm, sinD0, Pre.conT, pre, Pre.mk.injEq, true_and]
  funext A B
  apply propext
  constructor
  · rintro ⟨h1 | h1, h2⟩
    · exact h1
    · exact absurd h2 h1
  · intro h1
    exact ⟨Or.inl h1, EstructuraConglomerado.D0 A B h1⟩

end Estructuras

end Dimz.IndepD
