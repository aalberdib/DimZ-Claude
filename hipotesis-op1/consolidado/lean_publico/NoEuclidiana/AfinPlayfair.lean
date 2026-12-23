import Transitividad.PorDireccion

/-!
# Playfair en el modelo afín, sobre el fondo ideal

En `Afin K` (subespacios conmensurables fuera del hiperplano `H = {f 0 = 0}`), para `a ≤ 0` la
cola `S a` está dentro de `H`, así que **no** es objeto del modelo: es un fondo ideal. Sobre él,
los puntos son `S a + ⟨v⟩` con `v 0 ≠ 0` (nivel `a + 1`), las rectas tienen nivel `a + 2` y los
planos `a + 3`.

`afin_playfair_existencia`: dados un plano `π`, una recta `ℓ` de `π` y un punto `P` de `π` fuera
de `ℓ`, todos sobre `S a`, la recta `ℓ' = P + (ℓ ∩ H)` pasa por `P`, está en `π` y es paralela
por dirección a `ℓ`. Con la unicidad (teorema general), **por `P` pasa exactamente una paralela**:
el postulado de Playfair completo, sobre un fondo ideal de cualquier nivel `a ≤ 0`.
-/

set_option linter.style.show false
set_option linter.deprecated false
set_option linter.style.longLine false

namespace Dimz

open Conglomerado EstructuraConglomerado

namespace Sato

open Finsupp Module

variable {K : Type*} [Field K]

namespace Afin

theorem delta_afin (X : Afin K) : δ X = dimRel X.1 := rfl

theorem S_le_H0 {a : ℤ} (ha : a ≤ 0) : S K a ≤ H0 := fun _ hf =>
  mem_H0.2 (apply_eq_zero_of_mem_S hf ha)

/-- **Existencia de Playfair en `Afin K` sobre el fondo ideal `S a`.** -/
theorem afin_playfair_existencia {a : ℤ} (ha : a ≤ 0) {P ℓ π : Afin K}
    (hP : S K a ≤ P.1) (hℓ : S K a ≤ ℓ.1) (dP : dimRel P.1 = a + 1)
    (dℓ : dimRel ℓ.1 = a + 2) (dπ : dimRel π.1 = a + 3)
    (hℓπ : ℓ ≤ π) (hPπ : P ≤ π) (hPℓ : ¬ P ≤ ℓ) :
    ∃ ℓ' : Afin K, S K a ≤ ℓ'.1 ∧ dimRel ℓ'.1 = a + 2 ∧ P ≤ ℓ' ∧ ℓ' ≤ π ∧
      ParaleloDir ℓ' ℓ := by
  obtain ⟨c0, b, hc0, hP0, hℓ0, hπ0⟩ := ventana3 P.2.1 ℓ.2.1 π.2.1
  set c := min c0 a with hcdef
  have hc : c ≤ 0 := (min_le_left _ _).trans hc0
  have hPw : Ventana P.1 c b := hP0.ext (min_le_left _ _) le_rfl
  have hℓw : Ventana ℓ.1 c b := hℓ0.ext (min_le_left _ _) le_rfl
  have hπw : Ventana π.1 c b := hπ0.ext (min_le_left _ _) le_rfl
  have hSw : Ventana (S K a) c b :=
    ⟨(min_le_left _ _).trans hP0.1, S_mono (min_le_right _ _), hP.trans hP0.2.2⟩
  set L := ℓ.1 ⊓ H0 with hLdef
  have hLw : Ventana L c b := ventana_H0 hℓw hc
  obtain ⟨f, hf, hf0⟩ := ℓ.2.2
  have dL : dimRel L = a + 1 := by
    have := dimRel_H0 hℓw hc hf hf0; rw [← hLdef] at this; omega
  have hSL : S K a ≤ L := le_inf hℓ (S_le_H0 ha)
  obtain ⟨g, hg, hg0⟩ := P.2.2
  have dPL : dimRel (P.1 ⊓ L) = a := by
    have h1 := dimRel_H0 hPw hc hg hg0
    have h2 := dimRel_le (hPw.inf hLw) (ventana_H0 hPw hc) (inf_le_inf_left _ inf_le_right)
    have h3 := dimRel_le hSw (hPw.inf hLw) (le_inf hP hSL)
    rw [dimRel_S] at h3
    omega
  set L' := P.1 ⊔ L with hL'def
  have hL'w : Ventana L' c b := hPw.sup hLw
  have dL' : dimRel L' = a + 2 := by
    have := dimRel_modular hPw hLw; rw [← hL'def] at this; omega
  let ℓ' : Afin K := ⟨L', ⟨c, b, hL'w⟩, g, Submodule.mem_sup_left hg, hg0⟩
  have hPℓ' : P ≤ ℓ' := le_def.2 le_sup_left
  have hℓ'π : ℓ' ≤ π := le_def.2 (sup_le (le_def.1 hPπ) (inf_le_left.trans (le_def.1 hℓπ)))
  have key : ¬ ℓ.1 ≤ L' := fun h => by
    have e := eq_of_le_dimRel hℓw hL'w h (by rw [dℓ, dL'])
    exact hPℓ (le_def.2 (by rw [e]; exact le_sup_left))
  have hns : ParaleloO ℓ' ℓ := by
    refine ⟨show dimRel L' = dimRel ℓ.1 by rw [dL', dℓ], Or.inr ⟨fun hm => ?_, ?_⟩⟩
    · obtain ⟨E, hE1, hE2⟩ := RedGraduada.mExiste_iff.1 hm
      obtain ⟨h, hh, hh0⟩ := E.2.2
      have hM : h ∈ L' ⊓ ℓ.1 := Submodule.mem_inf.2 ⟨le_def.1 hE1 hh, le_def.1 hE2 hh⟩
      have hLM : L ≤ L' ⊓ ℓ.1 := le_inf le_sup_right inf_le_left
      have hlt : L < L' ⊓ ℓ.1 := lt_of_le_of_ne hLM fun e => by
        rw [← e] at hM
        exact hh0 (mem_H0.1 (Submodule.mem_inf.1 hM).2)
      have d1 := dimRel_lt hLw (hL'w.inf hℓw) hlt
      have d2 := dimRel_le (hL'w.inf hℓw) hℓw inf_le_right
      have e := eq_of_le_dimRel (hL'w.inf hℓw) hℓw inf_le_right (by omega)
      exact key (by rw [← e]; exact inf_le_left)
    · rw [RedGraduada.MValO_eq]
      show dimRel (L' ⊔ ℓ.1) = dimRel L' + 1
      have d1 := dimRel_lt hL'w (hL'w.sup hℓw) (lt_of_le_of_ne le_sup_left fun e =>
        key (by rw [e]; exact le_sup_right))
      have d2 := dimRel_le (hL'w.sup hℓw) hπw
        (sup_le (le_def.1 hℓ'π) (le_def.1 hℓπ))
      omega
  exact ⟨ℓ', hP.trans le_sup_left, dL', hPℓ', hℓ'π, afin_dir_iff.2 hns⟩

end Afin

end Sato

end Dimz
