import Dimz.Ax45
import Dimz.ModeloLibreP

/-!
# Paralelismo en `LibreP` (Ax1, Ax2O, Ax3O, Ax4, Ax5 con parejas sin `m`)

Pregunta: ¿Ax5 obliga a la transitividad del paralelismo y a Playfair? En `LibreP`:
* `∥` **es transitivo** y por cada objeto pasa **a lo sumo una** paralela (no hay contraejemplo
  aquí; la pregunta general sigue abierta).
* **Falla la existencia de Playfair**: hay un objeto `Pq` de nivel `0` y una «recta» `2` de
  nivel `1` tales que ninguna paralela a `2` pasa por `Pq`. Así, Ax1–Ax5 no implican la parte de
  existencia de Playfair.

`ModeloLibreP.lean` es copia del archivo de la tarea de la variante de exponentes, con la única
diferencia de importar `Dimz.Direccion` (las definiciones originales de dimz-inicio) en lugar de
`Dimz.OpcionBase`: compila igual, lo que confirma que `OpcionBase` copia fielmente los enunciados.
-/

set_option linter.style.show false
set_option linter.deprecated false

namespace Dimz

namespace LibreP

open Conglomerado EstructuraConglomerado

/-- Un par paralelo distinto reparte las coordenadas especiales y coincide en las demás. -/
theorem paralelo_distinto {C D : LibreP} (h : ParaleloO C D) (hne : C ≠ D) :
    C.v 0 + D.v 0 = 1 ∧ C.v 1 + D.v 1 = 1 ∧ ∀ j, 2 ≤ j → C.v j = D.v j := by
  rcases paralelo_cases h with e | ⟨hn, hdeg⟩
  · exact absurd e hne
  obtain ⟨hC1, hD1, h0, h1⟩ := especiales_sin_m hn
  have hCok := C.ok
  have hDok := D.ok
  unfold okP at hCok hDok
  have z0 : (C.v ⊓ D.v) 0 = 0 := by rw [infAp]; omega
  have z1 : (C.v ⊓ D.v) 1 = 0 := by rw [infAp]; omega
  have hδ : δ C = δ D := h.1
  -- `C⊓D` más las especiales de `C` es `C`; lo mismo con `D`.
  have eC : C.v ⊓ D.v + Finsupp.single 0 (C.v 0) + Finsupp.single 1 (C.v 1) = C.v := by
    apply eq_of_le_of_degP
    · rw [Finsupp.le_def]; intro j
      rw [ev, infAp]
      split_ifs <;> subst_vars <;> omega
    · simp only [map_add, degP_single]; rw [← delta_eq]; omega
  have eD : C.v ⊓ D.v + Finsupp.single 0 (D.v 0) + Finsupp.single 1 (D.v 1) = D.v := by
    apply eq_of_le_of_degP
    · rw [Finsupp.le_def]; intro j
      rw [ev, infAp]
      split_ifs <;> subst_vars <;> omega
    · simp only [map_add, degP_single]; rw [← delta_eq, ← hδ]; omega
  refine ⟨h0, h1, fun j hj => ?_⟩
  have a := congrArg (· j) eC
  have b := congrArg (· j) eD
  simp only [ev] at a b
  have j0 : j ≠ 0 := by omega
  have j1 : j ≠ 1 := by omega
  simp only [j0, j1, if_false, add_zero] at a b
  rw [← a, ← b]

/-- **En `LibreP` el paralelismo es transitivo.** -/
theorem paralelo_transitivo {C D E : LibreP} (h1 : ParaleloO C D) (h2 : ParaleloO D E) :
    ParaleloO C E := by
  by_cases e1 : C = D
  · subst e1; exact h2
  by_cases e2 : D = E
  · subst e2; exact h1
  obtain ⟨a0, a1, a⟩ := paralelo_distinto h1 e1
  obtain ⟨b0, b1, b⟩ := paralelo_distinto h2 e2
  have : C = E := by
    ext j
    rcases Nat.lt_or_ge j 2 with hj | hj
    · interval_cases j <;> omega
    · rw [a j hj, b j hj]
  subst this; exact paraleloO_refl C

/-- **En `LibreP` por cada objeto pasa a lo sumo una paralela** a una recta dada. -/
theorem paralela_unica {P C C' D : LibreP} (hC : P ≤ᵤ C) (hC' : P ≤ᵤ C')
    (h1 : ParaleloO C D) (h2 : ParaleloO C' D) : C = C' :=
  (cong_iff C C').1 (unicidad_de_transitividad (fun _ _ _ => paralelo_transitivo) hC hC' h1 h2)

theorem ok_Pq : okP (Finsupp.single 0 1 + Finsupp.single 2 1 - Finsupp.single 3 2) := by
  unfold okP; simp

/-- El objeto `2·5/7²` (`e₀ + e₂ − 2e₃`), de nivel `0`. -/
noncomputable def Pq : LibreP := ⟨_, ok_Pq⟩

theorem delta_Pq : δ Pq = 0 := by
  simp [delta_eq, Pq, map_add, map_sub, degP_single]

theorem delta_P2 : δ P2 = 1 := by simp [delta_eq, P2, degP_single]

/-- **Falla la existencia de Playfair con Ax1–Ax5**: ninguna paralela a `2` pasa por `Pq`,
aunque `δ Pq = δ 2 − 1`. -/
theorem sin_paralela_por_Pq : δ Pq = δ P2 - 1 ∧ ¬ ∃ C : LibreP, Pq ≤ᵤ C ∧ ParaleloO C P2 := by
  refine ⟨by rw [delta_Pq, delta_P2]; norm_num, ?_⟩
  rintro ⟨C, hPC, hP⟩
  have h2 : (2 : ℤ) ≠ 0 := by norm_num
  have hle := Finsupp.le_def.1 ((u_iff Pq C).1 hPC) 2
  have hPq2 : Pq.v 2 = 1 := by simp [Pq]
  have hC2 : C.v 2 = 0 := by
    by_cases e : C = P2
    · subst e; simp [P2, Finsupp.single_apply]
    · rw [(paralelo_distinto hP e).2.2 2 le_rfl]; simp [P2, Finsupp.single_apply]
  omega

/-- Resumen: en `LibreP` (que cumple todo el sistema con parejas sin `m`) `∥` es transitivo,
cumple la unicidad de Playfair y falla su existencia. -/
theorem resumen_paralelismo :
    (∀ C D E : LibreP, ParaleloO C D → ParaleloO D E → ParaleloO C E) ∧
      (∀ P C C' D : LibreP, P ≤ᵤ C → P ≤ᵤ C' → ParaleloO C D → ParaleloO C' D → C = C') ∧
      ¬ ∃ C : LibreP, Pq ≤ᵤ C ∧ ParaleloO C P2 :=
  ⟨fun _ _ _ => paralelo_transitivo, fun _ _ _ _ => paralela_unica, sin_paralela_por_Pq.2⟩

end LibreP

end Dimz
