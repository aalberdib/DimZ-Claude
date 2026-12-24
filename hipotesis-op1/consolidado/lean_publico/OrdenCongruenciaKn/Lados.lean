import OrdenCongruenciaKn.Orden

/-!
# Un objeto separa en dos lados al objeto que lo contiene con un nivel más

`y < z` en la ventana, `v z = v y + 1`, `y` no está en `I`. Los puntos afines de `z` que no están en `y`
quedan en exactamente dos lados: el segmento de dos puntos del mismo lado no corta a `y`, y el de dos
puntos de lados distintos lo corta. Casos: un punto en una recta, una recta en un plano (Hilbert,
consecuencia de II.4), un plano en un espacio de tres dimensiones, un hiperplano en `Kⁿ`; en todo nivel.
-/

set_option linter.unusedSectionVars false

namespace HilbertIIIV

open Resto Resto.Valuado Orden Congruencia

variable {α : Type*} [Lattice α] [Valuado α]
variable {R : α → α → α → α → Prop} {o Ω I O E : α}

namespace EspAf

variable {S : EspAf o Ω I} {C : Carta.Coord o Ω I O E}

/-- El segmento `XY` corta a `y`: algún punto de `y` está entre `X` e `Y`. -/
def Corta (R : α → α → α → α → Prop) (S : EspAf o Ω I) (C : Carta.Coord o Ω I O E) (y : α)
    (X Y : Vc S C) : Prop := ∃ Z : Vc S C, Z.1 ≤ y ∧ EntreV R S C X Z Y

/-- **Dos lados.** Hay una coordenada `t : V → K` (la distancia afín a `y`) que se anula justo en `y`
entre los puntos de `z`, y dos puntos de `z` fuera de `y` están separados por `y` si y solo si sus
coordenadas tienen signos opuestos. -/
theorem coordenada_lado (h1 : AxO1 R) (h2 : AxO2 R) {y z : α} (hoy : o ≤ y) (hyz : y ≤ z)
    (hz : z ≤ Ω) (hyI : ¬ y ≤ I) (hv : v z = v y + 1) :
    ∃ (_ : LinearOrder (Kc S C)) (t : Vc S C → Kc S C), IsStrictOrderedRing (Kc S C) ∧
      (∀ X : Vc S C, X.1 ≤ z → (t X = 0 ↔ X.1 ≤ y)) ∧
      (∃ X Y : Vc S C, X.1 ≤ z ∧ Y.1 ≤ z ∧ 0 < t X ∧ t Y < 0) ∧
      ∀ X Y : Vc S C, X.1 ≤ z → Y.1 ≤ z → ¬ X.1 ≤ y → ¬ Y.1 ≤ y →
        (Corta R S C y X Y ↔ (0 < t X ∧ t Y < 0) ∨ (t X < 0 ∧ 0 < t Y)) := by
  obtain ⟨lo, hs, -, hent⟩ := orden_espacio S C h1 h2
  obtain ⟨P, hP, hPy⟩ := S.hay_afin hoy (hyz.trans hz) hyI
  have hzI : ¬ z ≤ I := fun h => hyI (hyz.trans h)
  -- un punto afín de `z` fuera de `y`
  obtain ⟨U, hUz, hUy⟩ : ∃ U : Vc S C, U.1 ≤ z ∧ ¬ U.1 ≤ y := by
    by_contra hno
    push Not at hno
    have := v_mono (S.genera (hoy.trans hyz) hz hzI fun Q hQ hQz => hno ⟨Q, hQ⟩ hQz)
    omega
  let P0 : Vc S C := S.pt C hP
  have hP0 : P0.1 ≤ y := hPy
  set u := U - P0 with hu
  -- la dirección de `y`
  let D : Submodule (Kc S C) (Vc S C) := (S.subesp C y).direction
  have hD : ∀ X : Vc S C, X - P0 ∈ D ↔ X.1 ≤ y := fun X => by
    have := AffineSubspace.vsub_right_mem_direction_iff_mem (s := S.subesp C y) hP0 X
    exact this
  have huD : u ∉ D := fun h => hUy ((hD U).1 h)
  have hzU : z = y ⊔ U.1 := by
    have h3 := (sube_uno hoy U.2.1 hUy).1
    exact (eq_of_le_v (sup_le hyz hUz) (by omega)).symm
  have hrep : ∀ X : Vc S C, X.1 ≤ z → ∃ t : Kc S C, X - P0 - t • u ∈ D := by
    intro X hX
    let W : AffineSubspace (Kc S C) (Vc S C) := AffineSubspace.mk' P0 (D ⊔ Submodule.span _ {u})
    have hmW : ∀ Q, Q ∈ W ↔ Q - P0 ∈ D ⊔ Submodule.span _ {u} := fun Q =>
      AffineSubspace.mem_mk'
    have : X ∈ W := une (S := S) (C := C) hoy (hyz.trans hz) hyI hUy (hX.trans hzU.le)
      (fun Q hQ => (hmW Q).2 (Submodule.mem_sup_left ((hD Q).2 hQ)))
      ((hmW U).2 (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)))
    obtain ⟨d, hd, w, hw, e⟩ := Submodule.mem_sup.1 ((hmW X).1 this)
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hw
    exact ⟨t, by rw [← e, add_sub_cancel_right]; exact hd⟩
  classical
  choose! t ht using hrep
  have tuniq : ∀ {X : Vc S C} {s : Kc S C}, X.1 ≤ z → X - P0 - s • u ∈ D → t X = s := by
    intro X s hX hs'
    by_contra hne
    have h3 := D.sub_mem hs' (ht X hX)
    have h4 : (t X - s) • u ∈ D := by
      have : X - P0 - s • u - (X - P0 - t X • u) = (t X - s) • u := by rw [sub_smul]; abel
      rwa [this] at h3
    have h5 := D.smul_mem (t X - s)⁻¹ h4
    rw [smul_smul, inv_mul_cancel₀ (sub_ne_zero.2 hne), one_smul] at h5
    exact huD h5
  have t0 : ∀ X : Vc S C, X.1 ≤ z → (t X = 0 ↔ X.1 ≤ y) := by
    intro X hX
    constructor
    · intro h; have := ht X hX; rw [h, zero_smul, sub_zero] at this; exact (hD X).1 this
    · intro h; exact tuniq hX (by rw [zero_smul, sub_zero]; exact (hD X).2 h)
  have hmem : ∀ s : Kc S C, (P0 + s • u).1 ≤ z := by
    intro s
    have hne : P0 ≠ U := fun e => hUy (e ▸ hP0)
    exact ((rectasE hne).2 ⟨s, rfl⟩).trans (sup_le (hP0.trans hyz) hUz)
  have tval : ∀ s : Kc S C, t (P0 + s • u) = s := fun s =>
    tuniq (hmem s) (by rw [add_sub_cancel_left, sub_self]; exact D.zero_mem)
  refine ⟨lo, t, hs, t0, ⟨P0 + (1 : Kc S C) • u, P0 + (-1 : Kc S C) • u, hmem _, hmem _, ?_, ?_⟩,
    ?_⟩
  · rw [tval]; exact one_pos
  · rw [tval]; exact neg_lt_zero.2 one_pos
  intro X Y hX hY hXy hYy
  have nX : t X ≠ 0 := fun e => hXy ((t0 X hX).1 e)
  have nY : t Y ≠ 0 := fun e => hYy ((t0 Y hY).1 e)
  -- la coordenada en la recta `XY`
  have tline : ∀ s : Kc S C, X ≠ Y → (X + s • (Y - X)).1 ≤ z ∧
      t (X + s • (Y - X)) = t X + s * (t Y - t X) := by
    intro s hne
    have hle := ((rectasE hne).2 ⟨s, rfl⟩).trans (sup_le hX hY)
    refine ⟨hle, tuniq hle ?_⟩
    have := D.add_mem (ht X hX) (D.smul_mem s (D.sub_mem (ht Y hY) (ht X hX)))
    convert this using 1
    simp only [add_smul, sub_smul, mul_smul, smul_sub]; abel
  constructor
  · rintro ⟨Z, hZy, hZ⟩
    obtain ⟨hne, s, s0, s1, rfl⟩ := (hent X Z Y).1 hZ
    obtain ⟨hle, e⟩ := tline s hne
    rw [(t0 _ hle).2 hZy] at e
    have e' : (1 - s) * t X = -(s * t Y) := by
      rw [sub_mul, one_mul, eq_neg_iff_add_eq_zero, e, mul_sub]; abel
    have s2 := sub_pos.2 s1
    rcases lt_or_gt_of_ne nX with h | h
    · right
      refine ⟨h, ?_⟩
      have h3 := mul_neg_of_pos_of_neg s2 h
      rw [e'] at h3
      exact pos_of_mul_pos_right (neg_lt_zero.1 h3) s0.le
    · left
      refine ⟨h, ?_⟩
      have h3 := mul_pos s2 h
      rw [e'] at h3
      exact neg_of_mul_neg_right (neg_pos.1 h3) s0.le
  · intro h
    have hne : X ≠ Y := by
      rintro rfl
      rcases h with ⟨a, b⟩ | ⟨a, b⟩ <;> exact lt_asymm a b
    have hd : t X - t Y ≠ 0 := sub_ne_zero.2 fun e => by
      rw [e] at h; rcases h with ⟨a, b⟩ | ⟨a, b⟩ <;> exact lt_asymm a b
    obtain ⟨hle, e⟩ := tline (t X * (t X - t Y)⁻¹) hne
    refine ⟨_, (t0 _ hle).1 ?_, (hent _ _ _).2 ⟨hne, t X * (t X - t Y)⁻¹, ?_, ?_, rfl⟩⟩
    · rw [e, mul_assoc, ← neg_sub (t X) (t Y), mul_neg, inv_mul_cancel₀ hd, mul_neg, mul_one,
        add_neg_cancel]
    · rcases h with ⟨a, b⟩ | ⟨a, b⟩
      · exact mul_pos a (inv_pos.2 (sub_pos.2 (b.trans a)))
      · exact mul_pos_of_neg_of_neg a (inv_lt_zero.2 (sub_neg.2 (a.trans b)))
    · have h1' : 1 - t X * (t X - t Y)⁻¹ = -t Y * (t X - t Y)⁻¹ := by
        nth_rw 1 [← mul_inv_cancel₀ hd]
        rw [← sub_mul]; congr 1; abel
      rw [← sub_pos, h1']
      rcases h with ⟨a, b⟩ | ⟨a, b⟩
      · exact mul_pos (neg_pos.2 b) (inv_pos.2 (sub_pos.2 (b.trans a)))
      · exact mul_pos_of_neg_of_neg (neg_lt_zero.2 b) (inv_lt_zero.2 (sub_neg.2 (a.trans b)))

/-- **`y` separa a `z` en exactamente dos lados**: «el segmento `XY` no corta a `y`» es transitiva en
los puntos de `z` que no están en `y`; hay dos puntos separados, y de tres puntos dos están del mismo
lado (Pasch para objetos de cualquier dimensión). -/
theorem dos_lados_objeto (h1 : AxO1 R) (h2 : AxO2 R) {y z : α} (hoy : o ≤ y) (hyz : y ≤ z)
    (hz : z ≤ Ω) (hyI : ¬ y ≤ I) (hv : v z = v y + 1) :
    (∃ X Y : Vc S C, X.1 ≤ z ∧ Y.1 ≤ z ∧ ¬ X.1 ≤ y ∧ ¬ Y.1 ≤ y ∧ Corta R S C y X Y) ∧
    ∀ X Y Z : Vc S C, X.1 ≤ z → Y.1 ≤ z → Z.1 ≤ z → ¬ X.1 ≤ y → ¬ Y.1 ≤ y → ¬ Z.1 ≤ y →
      (¬ Corta R S C y X Y → ¬ Corta R S C y Y Z → ¬ Corta R S C y X Z) ∧
      ¬ (Corta R S C y X Y ∧ Corta R S C y Y Z ∧ Corta R S C y X Z) := by
  obtain ⟨lo, t, hs, t0, ⟨X, Y, hX, hY, pX, nY⟩, ht⟩ :=
    coordenada_lado (S := S) (C := C) h1 h2 hoy hyz hz hyI hv
  have nx : ¬ X.1 ≤ y := fun h => pX.ne' ((t0 X hX).2 h)
  have ny : ¬ Y.1 ≤ y := fun h => nY.ne ((t0 Y hY).2 h)
  refine ⟨⟨X, Y, hX, hY, nx, ny, (ht X Y hX hY nx ny).2 (Or.inl ⟨pX, nY⟩)⟩, ?_⟩
  intro X Y Z hX hY hZ nX nY nZ
  have sX := lt_or_gt_of_ne (fun e => nX ((t0 X hX).1 e))
  have sY := lt_or_gt_of_ne (fun e => nY ((t0 Y hY).1 e))
  have sZ := lt_or_gt_of_ne (fun e => nZ ((t0 Z hZ).1 e))
  rw [ht X Y hX hY nX nY, ht Y Z hY hZ nY nZ, ht X Z hX hZ nX nZ]
  rcases sX with a | a <;> rcases sY with b | b <;> rcases sZ with c | c <;>
    simp [a, b, c, a.not_gt, b.not_gt, c.not_gt]

end EspAf

end HilbertIIIV
