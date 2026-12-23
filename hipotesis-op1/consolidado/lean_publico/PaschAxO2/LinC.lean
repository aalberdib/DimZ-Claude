import PaschAxO2.Equivalencia
import OrdenFinal.Cuadrados

/-!
# `Lin ℂ`: con (O1), Pasch falla en alguna carta, en cada nivel

Versión local (un solo plano sobre un solo fondo) del argumento de los cuadrados de
`OrdenFinal.Cuadrados`, con (O2) restringido al plano `S (n+3)` sobre `S n`. Junto con
`axO2En_de_pasch` da:

* `sin_pasch_si_cuadrados`: si todo elemento de `K` es un cuadrado, ninguna relación que cumpla
  (O1) en el plano `S (n+3)` sobre `S n` cumple II.4 en todas sus cartas. Vale para todo `n ∈ ℤ`.
* `linC_sin_pasch`: en `Lin ℂ`, en **cada** nivel `n ∈ ℤ` (también negativo), toda relación que
  cumpla (O1) en ese plano falla Pasch en alguna de sus cartas.
* `linC_sin_pasch_global`: ninguna relación sobre `Lin ℂ` cumple (O1) y Pasch en todas las cartas.
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace PaschAxO2

open Orden Resto Resto.Valuado OrdenFinal Dimz Dimz.Sato Finsupp

section Local

variable {α : Type*} [Lattice α] [Valuado α] {o P ℓ m Z : α} {S : α → α → α → α → Prop}

/-- Con (O2) en el plano, una perspectividad conserva y refleja la separación. -/
theorem persp_iff_en (h2 : AxO2En S o P) (hP : Pla o P) (hℓ : Rec o ℓ) (hm : Rec o m)
    (hℓP : ℓ ≤ P) (hmP : m ≤ P) (hZ : Pto o Z) (hZP : Z ≤ P) (hZℓ : ¬ Z ≤ ℓ) (hZm : ¬ Z ≤ m)
    {a b c d : α} (ha : a ∈ Ptos o ℓ) (hb : b ∈ Ptos o ℓ) (hc : c ∈ Ptos o ℓ)
    (hd : d ∈ Ptos o ℓ) :
    SepEn S o ℓ a b c d ↔
      SepEn S o m ((Z ⊔ a) ⊓ m) ((Z ⊔ b) ⊓ m) ((Z ⊔ c) ⊓ m) ((Z ⊔ d) ⊓ m) := by
  constructor
  · exact h2 ℓ m Z hℓ hm hℓP hmP hZ hZP hZℓ hZm a b c d
  · intro hs
    have := h2 m ℓ Z hm hℓ hmP hℓP hZ hZP hZm hZℓ _ _ _ _ hs
    rwa [proy_vuelta hP hℓ hm hℓP hmP hZ hZP hZℓ hZm ha,
      proy_vuelta hP hℓ hm hℓP hmP hZ hZP hZℓ hZm hb,
      proy_vuelta hP hℓ hm hℓP hmP hZ hZP hZℓ hZm hc,
      proy_vuelta hP hℓ hm hℓP hmP hZ hZP hZℓ hZm hd] at this

/-- Con (O2) en el plano, una proyectividad `ℓ → m → ℓ` conserva y refleja la separación. -/
theorem proyectividad_iff_en {Z₁ Z₂ : α} (h2 : AxO2En S o P) (hP : Pla o P)
    (hℓ : Rec o ℓ) (hm : Rec o m) (hℓP : ℓ ≤ P) (hmP : m ≤ P) (hZ₁ : Pto o Z₁) (hZ₁P : Z₁ ≤ P)
    (hZ₁ℓ : ¬ Z₁ ≤ ℓ) (hZ₁m : ¬ Z₁ ≤ m) (hZ₂ : Pto o Z₂) (hZ₂P : Z₂ ≤ P) (hZ₂ℓ : ¬ Z₂ ≤ ℓ)
    (hZ₂m : ¬ Z₂ ≤ m) {a b c d : α} (ha : a ∈ Ptos o ℓ) (hb : b ∈ Ptos o ℓ) (hc : c ∈ Ptos o ℓ)
    (hd : d ∈ Ptos o ℓ) :
    SepEn S o ℓ a b c d ↔ SepEn S o ℓ (proyec Z₁ Z₂ m ℓ a) (proyec Z₁ Z₂ m ℓ b)
      (proyec Z₁ Z₂ m ℓ c) (proyec Z₁ Z₂ m ℓ d) := by
  have p := fun {X} (hX : X ∈ Ptos o ℓ) => proy_pto hP hℓ hm hℓP hmP hZ₁ hZ₁P hZ₁ℓ hZ₁m hX
  rw [persp_iff_en h2 hP hℓ hm hℓP hmP hZ₁ hZ₁P hZ₁ℓ hZ₁m ha hb hc hd,
    persp_iff_en h2 hP hm hℓ hmP hℓP hZ₂ hZ₂P hZ₂m hZ₂ℓ (p ha) (p hb) (p hc) (p hd)]
  rfl

end Local

variable {K : Type*} [Field K] {n : ℤ}

/-- Los cuadrados quedan del lado de `1`, con (O2) solo en el plano `S (n+3)` sobre `S n`. -/
theorem cuadrados_en {S : Lin K → Lin K → Lin K → Lin K → Prop}
    (h1 : Sep (Ptos (pisoN n) (techoN n)) (SepEn S (pisoN n) (techoN n)))
    (h2 : AxO2En S (pisoN n) (planoN n)) {b : K} (hb0 : b ≠ 0) (hb1 : b ≠ 1) :
    ¬ SepEn S (pisoN n) (techoN n) (P3 n 1 0 0) (P3 n 0 1 0) (P3 n 1 1 0) (P3 n 1 (b * b) 0) := by
  have hZ1 : Pto (pisoN n) (P3 n (0 : K) 1 1) := pto_P3 (ne_b1 0 1)
  have hZ2 : Pto (pisoN n) (P3 n (0 : K) b 1) := pto_P3 (ne_b1 0 b)
  have hg := fun {A B C D : Lin K} (hA : A ∈ Ptos (pisoN n) (techoN n))
      (hB : B ∈ Ptos (pisoN n) (techoN n)) (hC : C ∈ Ptos (pisoN n) (techoN n))
      (hD : D ∈ Ptos (pisoN n) (techoN n)) =>
    proyectividad_iff_en (S := S) h2 (pla_planoN n) (OrdenFinal.rec_techoN n) rec_mN (techoN_le_planoN n)
      mN_le_planoN hZ1 (P3_le_planoN _ _ _) Z1_no_techo (fun h => one_ne_zero (P3_le_mN h))
      hZ2 (P3_le_planoN _ _ _) (Z2_no_techo b) (Z2_no_m hb0) hA hB hC hD
  have e0 : mult n b (P3 n 1 0 0) = P3 n 1 0 0 := by rw [mult_X hb0, mul_zero]
  have e1 : mult n b (P3 n 1 1 0) = P3 n 1 b 0 := by rw [mult_X hb0, mul_one]
  have e2 : mult n b (P3 n 1 b 0) = P3 n 1 (b * b) 0 := mult_X hb0 b
  have key := cuadrado h1 (mult n b) (p := P3 n 1 0 0) (q := P3 n 0 1 0) (x := P3 n 1 1 0)
    (hg (X_mem 0) Q_mem (X_mem 1) (by rw [e1]; exact X_mem b)) e0 (mult_Q hb0)
    (by rw [e1]; exact X_mem b) (by rw [e1]; exact fun e => hb0 (X_inj e))
    (by rw [e1]; exact X_ne_Q b) (by rw [e1]; exact fun e => hb1 (X_inj e))
  rwa [e1, e2] at key

/-- **Si todo elemento de `K` es un cuadrado**, ninguna relación que cumpla (O1) en el plano
`S (n+3)` sobre `S n` cumple II.4 en todas sus cartas. Vale en todo nivel `n ∈ ℤ`. -/
theorem sin_pasch_si_cuadrados (hsq : ∀ a : K, ∃ b, b * b = a) (n : ℤ)
    (S : Lin K → Lin K → Lin K → Lin K → Prop) (h1 : AxO1En S (pisoN n) (planoN n)) :
    ¬ PaschEn S (pisoN n) (planoN n) := by
  intro hp
  have h2 := axO2En_de_pasch (pla_planoN n) h1 hp
  have hs := h1 (techoN n) (OrdenFinal.rec_techoN n) (techoN_le_planoN n)
  obtain ⟨d, hd⟩ := hs.ext (X_mem (n := n) 0) Q_mem (X_mem 1) (X_ne_Q 0)
    (fun e => zero_ne_one (X_inj e)) (Ne.symm (X_ne_Q 1))
  obtain ⟨-, -, -, hdm⟩ := hs.mem hd
  obtain ⟨-, -, hd0, -, hdq, hd1⟩ := hs.dist hd
  rcases punto_de_recta hdm with rfl | ⟨a, rfl⟩
  · exact hdq rfl
  · obtain ⟨b, hba⟩ := hsq a
    have ha0 : a ≠ 0 := fun h => hd0 (by rw [h])
    have ha1 : a ≠ 1 := fun h => hd1 (by rw [h])
    have hb0 : b ≠ 0 := fun h => ha0 (by rw [← hba, h, mul_zero])
    have hb1 : b ≠ 1 := fun h => ha1 (by rw [← hba, h, mul_one])
    apply cuadrados_en hs h2 hb0 hb1
    rw [hba]; exact hd

/-- **`Lin ℂ`, nivel por nivel**: para todo `n ∈ ℤ`, toda relación que cumpla (O1) en el plano
`S (n+3)` sobre `S n` falla Pasch en alguna carta de ese plano. -/
theorem linC_sin_pasch (n : ℤ) (S : Lin ℂ → Lin ℂ → Lin ℂ → Lin ℂ → Prop)
    (h1 : AxO1En S (pisoN n) (planoN n)) : ¬ PaschEn S (pisoN n) (planoN n) :=
  sin_pasch_si_cuadrados (fun a => by
    obtain ⟨b, hb⟩ := IsAlgClosed.isSquare a; exact ⟨b, hb.symm⟩) n S h1

/-- **`Lin ℂ`**: ninguna relación cumple (O1) y Pasch en todas las cartas. -/
theorem linC_sin_pasch_global (S : Lin ℂ → Lin ℂ → Lin ℂ → Lin ℂ → Prop) (h1 : AxO1 S) :
    ¬ PaschCartas S := fun hp =>
  linC_sin_pasch (-7) S (axO1En_de S h1 _ _) (hp _ _ (pla_planoN (-7)))

end PaschAxO2
