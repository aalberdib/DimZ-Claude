import OrdenLinK.Cono
import OrdenFinal.Modelos

/-!
# `Lin K` admite orden compatible si y solo si `K` es ordenable

Sobre el fondo `S n` (todo nivel `n ∈ ℤ`, también negativo), con `X t = S n + ⟨e + t f⟩`,
`Q = S n + ⟨f⟩`:

* `trans_X`, `trans_Q`: **la traslación `t ↦ t + c` es una proyectividad**: `ℓ → m' → ℓ` con
  `m' = S n + ⟨f, w⟩` y centros `⟨e + w⟩`, `⟨e + c f + w⟩`.
* `datos`: AxO1 en la recta `S (n+2)` y AxO2 dan los datos de `OrdenLinK.Cono`.
* `ordenable_de_sep`: **de una separación compatible sale un orden de `K`**.
* `linK_orden_iff`: hay una relación con AxO1 y AxO2 en `Lin K` si y solo si `K` admite un orden de
  cuerpo; `linK_orden_iff_nivel`: lo mismo mirando un solo fondo `S n`, de cualquier nivel.
* `sin_orden_si_i`: si `-1` es un cuadrado (por ejemplo `K = ℚ(i)`), no hay orden compatible.
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace OrdenFinal

open Orden Resto Resto.Valuado Dimz Dimz.Sato Finsupp

variable {K : Type*} [Field K] {n : ℤ}

/-! ## La traslación como proyectividad -/

variable (n) in
/-- La recta `m' = S n + ⟨f, w⟩`, que pasa por `Q`. -/
noncomputable def m2 : Lin K := P3 n 0 1 0 ⊔ P3 n 0 0 1

theorem rec_m2 : Rec (pisoN n) (m2 (K := K) n) := by
  refine (pto_inf (pto_P3 ne010) (pto_P3 ne001) ?_).2
  intro e
  have h1 : P3 n (0 : K) 1 0 ≤ techoN n := (P3_le_techo_iff _ _ _).2 rfl
  rw [e, P3_le_techo_iff] at h1
  exact one_ne_zero h1

theorem m2_le_planoN : m2 (K := K) n ≤ planoN n := sup_le (P3_le_planoN _ _ _) (P3_le_planoN _ _ _)

/-- Los puntos de `m'` tienen la coordenada `n` nula. -/
theorem P3_le_m2 {a b c : K} (h : P3 n a b c ≤ m2 n) : a = 0 := by
  have hv : vv n a b c ∈ (m2 (K := K) n).1 := h (mem_pt (vv_mem a b c))
  have := coord_sup_pt (vv_mem (n := n) (0 : K) 1 0) (vv_mem (n := n) (0 : K) 0 1)
    (le_refl n) (vv_n _ _ _) (vv_n _ _ _) hv
  rwa [vv_n] at this

theorem P3_le_m2_of {b c : K} : P3 n 0 b c ≤ m2 n :=
  P3_le_sup b c (by rw [vv_smul, vv_smul, vv_add]; congr 1 <;> ring)

theorem W1_no_techo (c : K) : ¬ P3 n (1 : K) c 1 ≤ techoN n := fun h =>
  one_ne_zero ((P3_le_techo_iff _ _ _).1 h)

theorem W1_no_m2 (c : K) : ¬ P3 n (1 : K) c 1 ≤ m2 n := fun h => one_ne_zero (P3_le_m2 h)

theorem pto_W (c : K) : Pto (pisoN n) (P3 n (1 : K) c 1) := pto_P3 (ne1t c 1)

/-- Primera perspectividad: `X t ↦ S n + ⟨t f − w⟩` (centro `⟨e + w⟩`). -/
theorem proyT1 (t : K) : (P3 n 1 0 1 ⊔ P3 n 1 t 0) ⊓ m2 n = P3 n 0 t (-1) := by
  have hX : P3 n (1 : K) t 0 ≤ techoN n := (P3_le_techo_iff _ _ _).2 rfl
  refine proy_lin (pto_W 0) (pto_P3 (ne1t t 0)) (ne_of_techo (W1_no_techo 0) hX)
    rec_m2 (P3_le_planoN _ _ _) (P3_le_planoN _ _ _) m2_le_planoN
    (W1_no_m2 0) (vv_mem _ _ _) (vv_nm (fun h => one_ne_zero (neg_eq_zero.1 h.2.2))) ?_ ?_
  · exact mem_sup_pt (vv_mem _ _ _) (vv_mem _ _ _) (-1) 1
      (by rw [vv_smul, vv_smul, vv_add]; congr 1 <;> ring)
  · exact mem_sup_pt (vv_mem _ _ _) (vv_mem _ _ _) t (-1)
      (by rw [vv_smul, vv_smul, vv_add]; congr 1 <;> ring)

/-- Segunda perspectividad: `S n + ⟨t f − w⟩ ↦ X (t + c)` (centro `⟨e + c f + w⟩`). -/
theorem proyT2 (c t : K) : (P3 n 1 c 1 ⊔ P3 n 0 t (-1)) ⊓ techoN n = P3 n 1 (t + c) 0 := by
  have hY : P3 n (0 : K) t (-1) ≤ m2 n := P3_le_m2_of
  refine proy_lin (pto_W c) (pto_P3 (fun h => one_ne_zero (neg_eq_zero.1 h.2.2)))
    (fun e => W1_no_m2 c (e ▸ hY)) (rec_techoN n) (P3_le_planoN _ _ _) (P3_le_planoN _ _ _)
    (techoN_le_planoN n) (W1_no_techo c) (vv_mem _ _ _) (vv_nm (ne1t _ _)) ?_ (vv_mem2 _ _)
  exact mem_sup_pt (vv_mem _ _ _) (vv_mem _ _ _) 1 1
    (by rw [vv_smul, vv_smul, vv_add]; congr 1 <;> ring)

variable (n) in
/-- La proyectividad «trasladar por `c`». -/
noncomputable def trasl (c : K) : Lin K → Lin K :=
  proyec (P3 n 1 0 1) (P3 n 1 c 1) (m2 n) (techoN n)

/-- **La traslación es una proyectividad**: `X t ↦ X (t + c)`. -/
theorem trasl_X (c t : K) : trasl n c (P3 n 1 t 0) = P3 n 1 (t + c) 0 := by
  unfold trasl proyec; rw [proyT1, proyT2]

theorem trasl_Q (c : K) : trasl n c (P3 n 0 1 0) = P3 n 0 1 0 := by
  unfold trasl proyec
  have hQm : P3 n (0 : K) 1 0 ≤ m2 n := P3_le_m2_of
  have hQl : P3 n (0 : K) 1 0 ≤ techoN n := (P3_le_techo_iff _ _ _).2 rfl
  rw [proy_fija (pla_planoN n) rec_m2 m2_le_planoN (pto_W 0) (P3_le_planoN _ _ _) (W1_no_m2 0)
    (pto_P3 ne010) hQm]
  exact proy_fija (pla_planoN n) (rec_techoN n) (techoN_le_planoN n) (pto_W c)
    (P3_le_planoN _ _ _) (W1_no_techo c) (pto_P3 ne010) hQl

/-! ## Los datos de la recta -/

/-- AxO1 en la recta `S (n+2)` sobre `S n` y AxO2 dan los datos de `Cono`. -/
noncomputable def datosLin (n : ℤ) (S : Lin K → Lin K → Lin K → Lin K → Prop)
    (h1 : Sep (Ptos (pisoN n) (techoN n)) (SepEn S (pisoN n) (techoN n))) (h2 : AxO2 S) :
    OrdenLinK.DatosRecta K (Lin K) (Ptos (pisoN n) (techoN n)) (SepEn S (pisoN n) (techoN n)) where
  X t := P3 n 1 t 0
  Q := P3 n 0 1 0
  sep := h1
  hX t := X_mem t
  hQ := Q_mem
  inj _ _ e := X_inj e
  ne t := X_ne_Q t
  todos p hp := by
    rcases punto_de_recta hp with h | ⟨t, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨t, h⟩
  mul b := mult n b
  mul_Q b hb := mult_Q hb
  mul_X b hb t := mult_X hb t
  mul_sep b hb p hp q hq r hr s hs :=
    proyectividad_iff h2 (pla_planoN n) (rec_techoN n) rec_mN (techoN_le_planoN n)
      mN_le_planoN (pto_P3 (ne_b1 0 1)) (P3_le_planoN _ _ _) Z1_no_techo
      (fun h => one_ne_zero (P3_le_mN h)) (pto_P3 (ne_b1 0 b)) (P3_le_planoN _ _ _)
      (Z2_no_techo b) (Z2_no_m hb) hp hq hr hs
  tr c := trasl n c
  tr_Q c := trasl_Q c
  tr_X c t := trasl_X c t
  tr_sep c p hp q hq r hr s hs :=
    proyectividad_iff h2 (pla_planoN n) (rec_techoN n) rec_m2 (techoN_le_planoN n)
      m2_le_planoN (pto_W 0) (P3_le_planoN _ _ _) (W1_no_techo 0) (W1_no_m2 0) (pto_W c)
      (P3_le_planoN _ _ _) (W1_no_techo c) (W1_no_m2 c) hp hq hr hs

/-! ## El teorema -/

/-- **De una separación compatible sale un orden del cuerpo**, mirando un solo fondo `S n`
de cualquier nivel. -/
theorem ordenable_de_sep (n : ℤ) (S : Lin K → Lin K → Lin K → Lin K → Prop)
    (h1 : Sep (Ptos (pisoN n) (techoN n)) (SepEn S (pisoN n) (techoN n))) (h2 : AxO2 S) :
    ∃ lo : LinearOrder K, @IsStrictOrderedRing K _ lo.toPartialOrder :=
  (datosLin n S h1 h2).ordenable

/-- **`Lin K` admite una separación compatible (AxO1 y AxO2) si y solo si `K` es ordenable.** -/
theorem linK_orden_iff :
    (∃ S : Lin K → Lin K → Lin K → Lin K → Prop, AxO1 S ∧ AxO2 S) ↔
      ∃ lo : LinearOrder K, @IsStrictOrderedRing K _ lo.toPartialOrder := by
  constructor
  · rintro ⟨S, h1, h2⟩
    exact ordenable_de_sep 0 S (h1 _ _ (rec_techoN 0)) h2
  · rintro ⟨lo, h⟩
    let _ := lo
    exact ⟨OK.linSep, OK.lin_AxO1, OK.lin_AxO2⟩

/-- **Versión por nivel**: para cada `n ∈ ℤ`, hay una relación con AxO1 en la recta `S (n+2)`
sobre `S n` y AxO2 si y solo si `K` es ordenable. -/
theorem linK_orden_iff_nivel (n : ℤ) :
    (∃ S : Lin K → Lin K → Lin K → Lin K → Prop,
      Sep (Ptos (pisoN n) (techoN n)) (SepEn S (pisoN n) (techoN n)) ∧ AxO2 S) ↔
      ∃ lo : LinearOrder K, @IsStrictOrderedRing K _ lo.toPartialOrder := by
  constructor
  · rintro ⟨S, h1, h2⟩
    exact ordenable_de_sep n S h1 h2
  · rintro ⟨lo, h⟩
    let _ := lo
    exact ⟨OK.linSep, OK.lin_AxO1 _ _ (rec_techoN n), OK.lin_AxO2⟩

/-- En un cuerpo ordenable `-1` no es un cuadrado. -/
theorem no_ordenable_si_i (hi : ∃ i : K, i * i = -1) :
    ¬ ∃ lo : LinearOrder K, @IsStrictOrderedRing K _ lo.toPartialOrder := by
  rintro ⟨lo, h⟩
  letI := lo
  obtain ⟨i, hi⟩ := hi
  have h0 : (0 : K) ≤ i * i := mul_self_nonneg i
  rw [hi] at h0
  exact absurd h0 (not_le.2 (neg_neg_of_pos one_pos))

/-- **Si `-1` es un cuadrado (por ejemplo `K = ℚ(i)`), `Lin K` no tiene orden compatible**, en
ningún nivel. -/
theorem sin_orden_si_i (hi : ∃ i : K, i * i = -1) (n : ℤ) (S : Lin K → Lin K → Lin K → Lin K → Prop)
    (h1 : Sep (Ptos (pisoN n) (techoN n)) (SepEn S (pisoN n) (techoN n))) (h2 : AxO2 S) : False :=
  no_ordenable_si_i hi (ordenable_de_sep n S h1 h2)

/-- Lo mismo dicho con `IsFormallyReal`: con una separación compatible, `K` es formalmente real
(`-1` no es suma de cuadrados). -/
theorem formalmente_real_de_sep (n : ℤ) (S : Lin K → Lin K → Lin K → Lin K → Prop)
    (h1 : Sep (Ptos (pisoN n) (techoN n)) (SepEn S (pisoN n) (techoN n))) (h2 : AxO2 S) :
    IsFormallyReal K := by
  obtain ⟨lo, h⟩ := ordenable_de_sep n S h1 h2
  letI := lo
  infer_instance

end OrdenFinal
