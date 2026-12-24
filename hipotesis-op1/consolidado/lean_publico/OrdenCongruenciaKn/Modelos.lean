import OrdenCongruenciaKn.Fondos
import OrdenCongruenciaKn.Separacion
import EspacioKn.Modelos
import OrdenFondos.LinK

/-!
# El modelo lineal, en todo nivel

En `Lin K`, `K` cuerpo, con cualquier separación compatible, una ventana de altura `n + 1 ≥ 4` sobre un
fondo de cualquier nivel admite congruencia si y solo si `K` es pitagórico. En `Lin ℝ` siempre; en `Lin ℚ`
nunca. Con la separación del signo de un orden de `K`, que es coherente entre niveles, la congruencia pasa a
todos los fondos `o'` de `[o, I]`.
-/

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace HilbertIIIV

open Dimz Dimz.Sato Orden Resto Congruencia OrdenFondos

universe u

theorem lin_espAf {K : Type u} [Field K] {o Ω I : Sato.Lin K} (hoI : o ≤ I) (hI : I ≤ Ω)
    (hvI : Valuado.v I + 1 = Valuado.v Ω) (h4 : Valuado.v o + 4 ≤ Valuado.v Ω) : EspAf o Ω I :=
  .de_altura (lin_generada o Ω) (lin_tresPuntos o Ω) h4 hoI hI hvI

/-- **`Lin K`: hay congruencia en el espacio si y solo si el cuerpo es pitagórico**, en todo nivel. -/
theorem lin_congruencia {K : Type u} [Field K] {R : Sato.Lin K → Sato.Lin K → Sato.Lin K → Sato.Lin K → Prop}
    (h1 : AxO1 R) (h2 : AxO2 R) {o Ω I : Sato.Lin K} (hoI : o ≤ I) (hI : I ≤ Ω)
    (hvI : Valuado.v I + 1 = Valuado.v Ω) (h4 : Valuado.v o + 4 ≤ Valuado.v Ω) :
    TieneIIIE (EntreP R o Ω I) (PlP o Ω I) ↔ Pitagorico K := by
  have S := lin_espAf hoI hI hvI h4
  obtain ⟨O, E, C⟩ := S.hay_coord
  obtain ⟨π, hπ, hπΩ, c, e, -⟩ := S.plano3 C.hO C.hE C.hE
  have hh := S.rec_inf hπ hπΩ fun h => C.hO.2.2 (c.trans h)
  obtain ⟨H, ⟨g⟩⟩ := anillo_lin_K hπ hh inf_le_left (EspAf.bajaC C c e)
  let _ := H.anillo (EspAf.bajaC C c e)
  let f : Kc S C ≃+* K := (S.eqAnillo C hπ hπΩ c e).trans g.symm
  rw [S.espacio_III C h1 h2, (pitagorico_iso f).1, (pitagorico_iso f).2]
  exact and_iff_right mul_comm

/-- En `Lin ℝ` siempre hay congruencia, en todo nivel. -/
theorem lin_real {R : Sato.Lin ℝ → Sato.Lin ℝ → Sato.Lin ℝ → Sato.Lin ℝ → Prop}
    (h1 : AxO1 R) (h2 : AxO2 R) {o Ω I : Sato.Lin ℝ} (hoI : o ≤ I) (hI : I ≤ Ω)
    (hvI : Valuado.v I + 1 = Valuado.v Ω) (h4 : Valuado.v o + 4 ≤ Valuado.v Ω) :
    TieneIIIE (EntreP R o Ω I) (PlP o Ω I) :=
  (lin_congruencia h1 h2 hoI hI hvI h4).2 pitagorico_real

/-- En `Lin ℚ` no hay ninguna, en ningún nivel. -/
theorem lin_racional {R : Sato.Lin ℚ → Sato.Lin ℚ → Sato.Lin ℚ → Sato.Lin ℚ → Prop}
    (h1 : AxO1 R) (h2 : AxO2 R) {o Ω I : Sato.Lin ℚ} (hoI : o ≤ I) (hI : I ≤ Ω)
    (hvI : Valuado.v I + 1 = Valuado.v Ω) (h4 : Valuado.v o + 4 ≤ Valuado.v Ω) :
    ¬ TieneIIIE (EntreP R o Ω I) (PlP o Ω I) := by
  rw [lin_congruencia h1 h2 hoI hI hvI h4]
  intro hp
  obtain ⟨z, hz⟩ := hp 1 1
  have h : IsSquare (2 : ℚ) := ⟨z, by rw [← hz]; norm_num⟩
  exact (by norm_num : ¬ IsSquare (2 : ℚ)) h

/-- **No vacuidad, en todo nivel**: para todo `m ∈ ℤ` y toda altura `N ≥ 4`, en `Lin ℝ` con la separación
usual hay una ventana sobre un fondo de nivel `m` con congruencia, y esta pasa a todos los fondos `o'` de
`[o, I]`. -/
theorem lin_real_todo_nivel (m : ℤ) {N : ℕ} (hN : 4 ≤ N) :
    ∃ o Ω I : Sato.Lin ℝ, Valuado.v o = m ∧ Valuado.v Ω = m + N ∧ o ≤ I ∧ I ≤ Ω ∧
      Valuado.v I + 1 = Valuado.v Ω ∧
      ∀ o', o ≤ o' → o' ≤ I →
        TieneIIIE (EntreP (OrdenFinal.OK.linSep (K := ℝ)) o' Ω I) (PlP o' Ω I) := by
  obtain ⟨o, Ω, hoΩ, ho, hΩ⟩ := lin_ventanas_en_todo_nivel ℝ m N
  obtain ⟨I, hoI, hI, hvI⟩ := EspAf.crece_gen (lin_generada o Ω) (z := Valuado.v Ω - 1) (by omega)
    (Valuado.v Ω - 1 - Valuado.v o).toNat o le_rfl hoΩ (by omega)
  have hvI' : Valuado.v I + 1 = Valuado.v Ω := by omega
  refine ⟨o, Ω, I, ho, hΩ, hoI, hI, hvI', fun o' h h' => ?_⟩
  have h1 := OrdenFinal.OK.lin_AxO1 (K := ℝ)
  have h2 := OrdenFinal.OK.lin_AxO2 (K := ℝ)
  have S := lin_espAf hoI hI hvI' (by omega)
  obtain ⟨seg, ang, M⟩ := lin_real h1 h2 hoI hI hvI' (by omega)
  obtain ⟨O, E, C⟩ := S.hay_coord
  obtain ⟨τ, hτ, hp⟩ := S.ortocomplemento_de_III C h1 h2 M
  obtain ⟨seg', ang', M', -⟩ := S.congruencia_fondo lin_escalonado h1 linSep_coherente M hτ hp h h'
  exact ⟨seg', ang', M'⟩

end HilbertIIIV
