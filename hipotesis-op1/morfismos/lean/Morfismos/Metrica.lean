import CongruenciaIII.Dato

/-!
# La igualdad métrica hacia atrás por una incrustación

`E`, `seg` en la meta y `f` una función de puntos que conserva y refleja «entre». La igualdad traída,
`seg(fA, fB, fC, fD)`, conserva la simetría, III.2, III.3 y **la unicidad** de III.1. La existencia de
III.1 no: de `ℝ²` a `ℚ²` se pierde, y ninguna otra igualdad métrica la recupera en `ℚ²`.
-/

set_option linter.style.show false
set_option linter.unusedSectionVars false

namespace Dimz.Morfismos

open Congruencia

section Atras

variable {P Q : Type*} {EP : P → P → P → Prop} {EQ : Q → Q → Q → Prop} {seg : Q → Q → Q → Q → Prop}
  {ang : Q → Q → Q → Q → Q → Q → Prop} {f : P → Q}

/-- **Lo universal se refleja**: la igualdad traída por `f` cumple la simetría, III.2 y III.3. -/
theorem metrica_atras (h : SinTransporte EQ seg ang) (hf : Function.Injective f)
    (hE : ∀ A B C, EP A B C → EQ (f A) (f B) (f C)) :
    (∀ A B C D, seg (f A) (f B) (f C) (f D) → seg (f B) (f A) (f C) (f D)) ∧
    (∀ A B C D X Y, A ≠ B → C ≠ D → X ≠ Y → seg (f A) (f B) (f X) (f Y) →
      seg (f C) (f D) (f X) (f Y) → seg (f A) (f B) (f C) (f D)) ∧
    (∀ A B C A' B' C', EP A B C → EP A' B' C' → seg (f A) (f B) (f A') (f B') →
      seg (f B) (f C) (f B') (f C') → seg (f A) (f C) (f A') (f C')) :=
  ⟨fun _ _ _ _ => h.seg_sim,
    fun _ _ _ _ _ _ a b c => h.III2 (hf.ne a) (hf.ne b) (hf.ne c),
    fun _ _ _ _ _ _ a b => h.III3 (hE _ _ _ a) (hE _ _ _ b)⟩

end Atras

/-! ## De `ℝ²` a `ℚ²` -/

/-- La inclusión `ℚ² → ℝ²`. -/
noncomputable def inc (v : Fin 2 → ℚ) : Fin 2 → ℝ := fun i => (v i : ℝ)

theorem inc_iny : Function.Injective inc := fun v w h => funext fun i => by
  have := congrFun h i
  simpa [inc] using this

theorem inc_entre (A B C : Fin 2 → ℚ) : Ent ℚ A B C ↔ Ent ℝ (inc A) (inc B) (inc C) := by
  have hc : ∀ t : ℚ, B = A + t • (C - A) ↔ inc B = inc A + (t : ℝ) • (inc C - inc A) := fun t => by
    rw [funext_iff, funext_iff]
    refine forall_congr' fun i => ?_
    simp only [inc, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    exact_mod_cast Iff.rfl
  constructor
  · rintro ⟨h, t, h0, h1, e⟩
    exact ⟨inc_iny.ne h, t, by exact_mod_cast h0, by exact_mod_cast h1, (hc t).1 e⟩
  · rintro ⟨h, t, h0, h1, e⟩
    have hne : A ≠ C := fun q => h (by rw [q])
    -- `t` es racional: se lee en una coordenada donde `A` y `C` difieren
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
    have hi' : (C i - A i : ℝ) ≠ 0 := sub_ne_zero.2 fun q => hi (by exact_mod_cast q.symm)
    have ht : t = ((B i - A i) / (C i - A i) : ℚ) := by
      have := congrFun e i
      simp only [inc, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at this
      push_cast
      rw [eq_div_iff hi', this]; ring
    rw [ht] at h0 h1 e
    exact ⟨hne, _, by exact_mod_cast h0, by exact_mod_cast h1, (hc _).2 e⟩

/-- La igualdad de segmentos usual de `ℝ²`. -/
def segR (A B C D : Fin 2 → ℝ) : Prop :=
  (B 0 - A 0) ^ 2 + (B 1 - A 1) ^ 2 = (D 0 - C 0) ^ 2 + (D 1 - C 1) ^ 2

/-- El segmento de `(0,0)` a `(1,0)` no se puede llevar a la semirrecta de `(0,0)` a `(1,1)` en `ℚ²`. -/
theorem III1_se_pierde : ¬ ∃ B : Fin 2 → ℚ, Rayo (Ent ℚ) ![0, 0] ![1, 1] B ∧
    segR (inc ![0, 0]) (inc ![1, 0]) (inc ![0, 0]) (inc B) := by
  rintro ⟨B, hB, hs⟩
  have h01 : B 0 = B 1 := by
    rcases hB with rfl | ⟨-, t, -, -, rfl⟩ | ⟨h, t, ht, -, e⟩
    · simp
    · simp
    · have e0 := congrFun e 0
      have e1 := congrFun e 1
      simp at e0 e1
      change 1 = t * B 0 at e0
      change 1 = t * B 1 at e1
      have : t * (B 0 - B 1) = 0 := by linarith
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left ht.ne')
  simp [segR, inc] at hs
  rw [h01] at hs
  have hs' : (1 : ℚ) = B 1 ^ 2 + B 1 ^ 2 := by exact_mod_cast hs
  have : IsSquare (2 : ℚ) := ⟨2 * B 1, by linarith⟩
  exact (by norm_num : ¬ IsSquare (2 : ℚ)) this

/-- **De `ℝ` a `ℚ` se pierde III.1 y no tiene remedio**: `ℝ²` tiene una igualdad métrica con todo el
grupo III; `ℚ² ⊂ ℝ²` conserva y refleja «entre», y `ℚ²` no tiene ninguna. -/
theorem metrica_no_baja : TieneIII (Ent ℝ (V := Fin 2 → ℝ)) ∧
    (∀ A B C, Ent ℚ A B C ↔ Ent ℝ (inc A) (inc B) (inc C)) ∧ ¬ TieneIII (Ent ℚ (V := Fin 2 → ℚ)) :=
  ⟨si_real, inc_entre, no_racional⟩

end Dimz.Morfismos
