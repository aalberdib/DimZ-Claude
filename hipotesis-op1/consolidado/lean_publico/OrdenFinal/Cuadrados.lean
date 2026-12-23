import OrdenFinal.LinK

/-!
# La multiplicación es una proyectividad; cuerpos con raíces cuadradas no admiten orden

Sobre el fondo `S n` (todo nivel `n ∈ ℤ`), con `X t = S n + ⟨e + t f⟩`, `Q = S n + ⟨f⟩`:

* `proy1`, `proy2`, `mult_X`, `mult_Q`: la proyectividad `ℓ → m → ℓ` con centros
  `Z₁ = ⟨f + w⟩` y `Z₂ = ⟨b f + w⟩` manda `X t` a `X (b t)` y fija `Q` y `X 0`.
* `cuadrados_mismo_lado`: con AxO1 y AxO2, `X 0` y `Q` nunca separan a `X 1` de `X (b²)`:
  **los cuadrados quedan del lado de `1`**.
* `sin_orden_si_cuadrados`: si todo elemento de `K` es un cuadrado, ninguna relación cumple a la
  vez AxO1 en la recta `S (n+2)` y AxO2: `Lin ℂ` no tiene orden compatible en ningún nivel.
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace OrdenFinal

open Orden Resto Resto.Valuado Dimz Dimz.Sato Finsupp

variable {K : Type*} [Field K] {n : ℤ}

theorem Z1_no_techo : ¬ P3 n (0 : K) 1 1 ≤ techoN n := fun h =>
  one_ne_zero ((P3_le_techo_iff _ _ _).1 h)

theorem Z2_no_techo (b : K) : ¬ P3 n (0 : K) b 1 ≤ techoN n := fun h =>
  one_ne_zero ((P3_le_techo_iff _ _ _).1 h)

theorem Z2_no_m {b : K} (hb : b ≠ 0) : ¬ P3 n (0 : K) b 1 ≤ mN n := fun h => hb (P3_le_mN h)

theorem ne_of_techo {A B : Lin K} (hA : ¬ A ≤ techoN n) (hB : B ≤ techoN n) : A ≠ B :=
  fun e => hA (e ▸ hB)

theorem ne_of_m {A B : Lin K} (hA : ¬ A ≤ mN n) (hB : B ≤ mN n) : A ≠ B :=
  fun e => hA (e ▸ hB)

/-- Primera perspectividad: `X t ↦ S n + ⟨e − t w⟩` (centro `⟨f + w⟩`). -/
theorem proy1 (t : K) : (P3 n 0 1 1 ⊔ P3 n 1 t 0) ⊓ mN n = P3 n 1 0 (-t) := by
  have hX : P3 n (1 : K) t 0 ≤ techoN n := (P3_le_techo_iff _ _ _).2 rfl
  refine proy_lin (pto_P3 (ne_b1 0 1)) (pto_P3 (ne1t t 0)) (ne_of_techo Z1_no_techo hX)
    rec_mN (P3_le_planoN _ _ _) (P3_le_planoN _ _ _) mN_le_planoN
    (fun h => one_ne_zero (P3_le_mN h)) (vv_mem _ _ _) (vv_nm (ne1t 0 _)) ?_ ?_
  · exact mem_sup_pt (vv_mem _ _ _) (vv_mem _ _ _) (-t) 1
      (by rw [vv_smul, vv_smul, vv_add]; congr 1 <;> ring)
  · exact mem_sup_pt (vv_mem _ _ _) (vv_mem _ _ _) 1 (-t)
      (by rw [vv_smul, vv_smul, vv_add]; congr 1 <;> ring)

/-- Segunda perspectividad: `S n + ⟨e − t w⟩ ↦ X (b t)` (centro `⟨b f + w⟩`). -/
theorem proy2 {b : K} (hb : b ≠ 0) (t : K) :
    (P3 n 0 b 1 ⊔ P3 n 1 0 (-t)) ⊓ techoN n = P3 n 1 (b * t) 0 := by
  refine proy_lin (pto_P3 (ne_b1 0 b)) (pto_P3 (ne1t 0 _)) (ne_of_m (Z2_no_m hb) P3_le_mN_of)
    (rec_techoN n) (P3_le_planoN _ _ _) (P3_le_planoN _ _ _) (techoN_le_planoN n)
    (Z2_no_techo b) (vv_mem _ _ _) (vv_nm (ne1t _ _)) ?_ (vv_mem2 _ _)
  exact mem_sup_pt (vv_mem _ _ _) (vv_mem _ _ _) t 1
    (by rw [vv_smul, vv_smul, vv_add]; congr 1 <;> ring)

theorem proyQ1 : (P3 n (0 : K) 1 1 ⊔ P3 n 0 1 0) ⊓ mN n = P3 n 0 0 1 := by
  have hQ : P3 n (0 : K) 1 0 ≤ techoN n := (P3_le_techo_iff _ _ _).2 rfl
  refine proy_lin (pto_P3 (ne_b1 0 1)) (pto_P3 ne010) (ne_of_techo Z1_no_techo hQ)
    rec_mN (P3_le_planoN _ _ _) (P3_le_planoN _ _ _) mN_le_planoN
    (fun h => one_ne_zero (P3_le_mN h)) (vv_mem _ _ _) (vv_nm ne001) ?_ ?_
  · exact mem_sup_pt (vv_mem _ _ _) (vv_mem _ _ _) 1 (-1)
      (by rw [vv_smul, vv_smul, vv_add]; congr 1 <;> ring)
  · exact mem_sup_pt (vv_mem _ _ _) (vv_mem _ _ _) 0 1
      (by rw [vv_smul, vv_smul, vv_add]; congr 1 <;> ring)

theorem proyQ2 {b : K} (hb : b ≠ 0) :
    (P3 n 0 b 1 ⊔ P3 n 0 0 1) ⊓ techoN n = P3 n 0 1 0 := by
  have h : (P3 n 0 b 1 ⊔ P3 n 0 0 1) ⊓ techoN n = P3 n 0 b 0 := by
    refine proy_lin (pto_P3 (ne_b1 0 b)) (pto_P3 ne001) (ne_of_m (Z2_no_m hb) P3_le_mN_of)
      (rec_techoN n) (P3_le_planoN _ _ _) (P3_le_planoN _ _ _) (techoN_le_planoN n)
      (Z2_no_techo b) (vv_mem _ _ _) (vv_nm (fun h => hb h.2.1)) ?_ (vv_mem2 _ _)
    exact mem_sup_pt (vv_mem _ _ _) (vv_mem _ _ _) 1 (-1)
      (by rw [vv_smul, vv_smul, vv_add]; congr 1 <;> ring)
  rw [h]
  have := P3_smul (n := n) (a := (0 : K)) (b := 1) (c := 0) hb
  simpa using this

/-- La proyectividad de multiplicar por `b`. -/
noncomputable def mult (n : ℤ) (b : K) : Lin K → Lin K :=
  proyec (P3 n 0 1 1) (P3 n 0 b 1) (mN n) (techoN n)

/-- **La multiplicación por `b ≠ 0` es una proyectividad**: `X t ↦ X (b t)`. -/
theorem mult_X {b : K} (hb : b ≠ 0) (t : K) : mult n b (P3 n 1 t 0) = P3 n 1 (b * t) 0 := by
  unfold mult proyec; rw [proy1, proy2 hb]

theorem mult_Q {b : K} (hb : b ≠ 0) : mult n b (P3 n 0 1 0) = P3 n 0 1 0 := by
  unfold mult proyec; rw [proyQ1, proyQ2 hb]

/-- **Los cuadrados quedan del lado de `1`.** Con AxO1 en la recta `S (n+2)` y AxO2, `X 0` y `Q`
no separan a `X 1` de `X (b²)`, para todo `b ≠ 0, 1`. -/
theorem cuadrados_mismo_lado {S : Lin K → Lin K → Lin K → Lin K → Prop}
    (h1 : Sep (Ptos (pisoN n) (techoN n)) (SepEn S (pisoN n) (techoN n))) (h2 : AxO2 S)
    {b : K} (hb0 : b ≠ 0) (hb1 : b ≠ 1) :
    ¬ SepEn S (pisoN n) (techoN n) (P3 n 1 0 0) (P3 n 0 1 0) (P3 n 1 1 0) (P3 n 1 (b * b) 0) := by
  have hZ1 : Pto (pisoN n) (P3 n (0 : K) 1 1) := pto_P3 (ne_b1 0 1)
  have hZ2 : Pto (pisoN n) (P3 n (0 : K) b 1) := pto_P3 (ne_b1 0 b)
  have hg := fun {A B C D : Lin K} (hA : A ∈ Ptos (pisoN n) (techoN n))
      (hB : B ∈ Ptos (pisoN n) (techoN n)) (hC : C ∈ Ptos (pisoN n) (techoN n))
      (hD : D ∈ Ptos (pisoN n) (techoN n)) =>
    proyectividad_iff (S := S) h2 (pla_planoN n) (rec_techoN n) rec_mN (techoN_le_planoN n)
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

/-- **Si todo elemento de `K` es un cuadrado, no hay orden**: ninguna relación cumple AxO1 en la
recta `S (n+2)` sobre `S n` y AxO2. Vale para todo nivel `n ∈ ℤ`. -/
theorem sin_orden_si_cuadrados (hsq : ∀ a : K, ∃ b, b * b = a) (n : ℤ)
    (S : Lin K → Lin K → Lin K → Lin K → Prop)
    (h1 : Sep (Ptos (pisoN n) (techoN n)) (SepEn S (pisoN n) (techoN n))) (h2 : AxO2 S) : False := by
  obtain ⟨d, hd⟩ := h1.ext (X_mem (n := n) 0) Q_mem (X_mem 1) (X_ne_Q 0)
    (fun e => zero_ne_one (X_inj e)) (Ne.symm (X_ne_Q 1))
  obtain ⟨-, -, -, hdm⟩ := h1.mem hd
  obtain ⟨-, -, hd0, -, hdq, hd1⟩ := h1.dist hd
  rcases punto_de_recta hdm with rfl | ⟨a, rfl⟩
  · exact hdq rfl
  · obtain ⟨b, hba⟩ := hsq a
    have ha0 : a ≠ 0 := fun h => hd0 (by rw [h])
    have ha1 : a ≠ 1 := fun h => hd1 (by rw [h])
    have hb0 : b ≠ 0 := fun h => ha0 (by rw [← hba, h, mul_zero])
    have hb1 : b ≠ 1 := fun h => ha1 (by rw [← hba, h, mul_one])
    apply cuadrados_mismo_lado h1 h2 hb0 hb1
    rw [hba]; exact hd

/-- **`Lin ℂ` no admite orden compatible** (AxO1 y AxO2), en ningún nivel. -/
theorem linC_sin_orden (n : ℤ) (S : Lin ℂ → Lin ℂ → Lin ℂ → Lin ℂ → Prop)
    (h1 : Sep (Ptos (pisoN n) (techoN n)) (SepEn S (pisoN n) (techoN n))) (h2 : AxO2 S) : False :=
  sin_orden_si_cuadrados (fun a => by
    obtain ⟨b, hb⟩ := IsAlgClosed.isSquare a; exact ⟨b, hb.symm⟩) n S h1 h2

end OrdenFinal
