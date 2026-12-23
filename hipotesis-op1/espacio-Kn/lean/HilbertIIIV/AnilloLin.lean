import HilbertIIIV.PequenosLin

/-!
# El anillo de coordenadas de `Lin K` es `K`

En el modelo `Lin K` (subespacios conmensurables de `ℤ →₀ K`, para cualquier cuerpo `K`), el anillo
de división de toda recta afín de todo plano, sobre un fondo de cualquier nivel, es **isomorfo a
`K`**. Con `K = ℝ` (el modelo `ℝⁿ`), el anillo de coordenadas es `ℝ`.

La prueba es un cálculo con vectores: si `x` representa a `O`, `z` a la dirección de `L = O ⊔ E`
(con `x + z` en `E`) y `u` a otra dirección de la recta impropia, el punto `x + k z` corresponde a
`k ∈ K`, y la suma y el producto de la carta, calculados con el punto auxiliar `x + u`, dan
`x + (k + k') z` y `x + k k' z`.
-/

namespace HilbertIIIV

open Dimz Dimz.Sato Orden Resto

variable {K : Type*} [Field K]

namespace LinK

/-! ## Puntos dados por vectores -/

theorem pt_ex {o Ω : Sato.Lin K} (hoΩ : o ≤ Ω) {v : ℤ →₀ K} (hv : v ∈ Ω.1) (hvo : v ∉ o.1) :
    ∃ P : Sato.Lin K, Pto o P ∧ P ≤ Ω ∧ P.1 = o.1 ⊔ K ∙ v := by
  obtain ⟨P, hP, hPΩ, hvP⟩ := pto_de hoΩ hv hvo
  exact ⟨P, hP, hPΩ, pto_val hP hvP hvo⟩

theorem vec_mem {o P : Sato.Lin K} {p : ℤ →₀ K} (hP : P.1 = o.1 ⊔ K ∙ p) : p ∈ P.1 := by
  rw [hP]; exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self p)

theorem fondo_le {o P : Sato.Lin K} {p : ℤ →₀ K} (hP : P.1 = o.1 ⊔ K ∙ p) : o.1 ≤ P.1 := by
  rw [hP]; exact le_sup_left

/-- Un punto con vector `p` está debajo de `M` si `o ≤ M` y `p ∈ M`. -/
theorem le_vec {o P M : Sato.Lin K} {p : ℤ →₀ K} (hP : P.1 = o.1 ⊔ K ∙ p) (hoM : o ≤ M)
    (hpM : p ∈ M.1) : P ≤ M := by
  show P.1 ≤ M.1
  rw [hP]; exact sup_le hoM ((Submodule.span_singleton_le_iff_mem _ _).2 hpM)

theorem comb {o P Q : Sato.Lin K} {p q : ℤ →₀ K} (hP : P.1 = o.1 ⊔ K ∙ p)
    (hQ : Q.1 = o.1 ⊔ K ∙ q) (a b : K) : a • p + b • q ∈ (P ⊔ Q).1 :=
  Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.smul_mem _ a (vec_mem hP)))
    (Submodule.mem_sup_right (Submodule.smul_mem _ b (vec_mem hQ)))

theorem dec {o P Q : Sato.Lin K} {p q : ℤ →₀ K} (hP : P.1 = o.1 ⊔ K ∙ p)
    (hQ : Q.1 = o.1 ⊔ K ∙ q) {w : ℤ →₀ K} (hw : w ∈ (P ⊔ Q).1) :
    ∃ s ∈ o.1, ∃ a b : K, w = s + a • p + b • q := by
  obtain ⟨w1, h1, w2, h2, rfl⟩ := Submodule.mem_sup.1 (show w ∈ P.1 ⊔ Q.1 from hw)
  rw [hP] at h1; rw [hQ] at h2
  obtain ⟨s1, hs1, t1, ht1, rfl⟩ := Submodule.mem_sup.1 h1
  obtain ⟨s2, hs2, t2, ht2, rfl⟩ := Submodule.mem_sup.1 h2
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 ht1
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 ht2
  exact ⟨s1 + s2, Submodule.add_mem _ hs1 hs2, a, b, by abel⟩

/-- Dos puntos con el mismo vector son iguales. -/
theorem pto_igual {o P Q : Sato.Lin K} {p : ℤ →₀ K} (hP : P.1 = o.1 ⊔ K ∙ p)
    (hQ : Q.1 = o.1 ⊔ K ∙ p) : P = Q := Subtype.ext (hP.trans hQ.symm)

/-- Un punto cuyo vector está en `M ⊓ N`, cuando `M ⊓ N` es un punto, es ese punto. -/
theorem corte_vec {o P M N : Sato.Lin K} {p : ℤ →₀ K} (hPt : Pto o P) (hP : P.1 = o.1 ⊔ K ∙ p)
    (hMN : Pto o (M ⊓ N)) (hpM : p ∈ M.1) (hpN : p ∈ N.1) : M ⊓ N = P :=
  (pto_eq hPt hMN (le_inf (le_vec hP (hMN.1.trans inf_le_left) hpM)
    (le_vec hP (hMN.1.trans inf_le_right) hpN))).symm

/-! ## Los vectores de una carta -/

variable {o π h O E : Sato.Lin K}

/-- Datos vectoriales: `x` para `O`, `z` para la dirección de `L` con `x + z` para `E`, y `u` para
otra dirección. -/
structure Vec (o π h O E : Sato.Lin K) (x z u : ℤ →₀ K) : Prop where
  hO : O.1 = o.1 ⊔ K ∙ x
  hE : E.1 = o.1 ⊔ K ∙ (x + z)
  hd : ((O ⊔ E) ⊓ h).1 = o.1 ⊔ K ∙ z
  huh : u ∈ h.1
  hud : u ∉ ((O ⊔ E) ⊓ h).1
  hzo : z ∉ o.1

theorem vec_existe (H : Carta o π h) (C : Carta.Coord o π h O E) : ∃ x z u, Vec o π h O E x z u := by
  have hd := H.dir C.hO C.hE C.hOE
  set d := (O ⊔ E) ⊓ h with hdd
  obtain ⟨x, hx, hxo⟩ := pto_vector C.hO.1
  have hOv := pto_val C.hO.1 hx hxo
  obtain ⟨z0, hz0, hz0o⟩ := pto_vector hd
  have hdv := pto_val hd hz0 hz0o
  obtain ⟨ev, hev, hevo⟩ := pto_vector C.hE.1
  have hEv := pto_val C.hE.1 hev hevo
  have rL := C.recta H
  have hOd : O ≠ d := fun e => C.hO.2.2 (e ▸ inf_le_right)
  have eL : O ⊔ d = O ⊔ E := sup_eq_rec rL C.hO.1 hd le_sup_left inf_le_left hOd
  have hevL : ev ∈ (O ⊔ d).1 := by rw [eL]; exact (le_sup_right : E ≤ O ⊔ E) hev
  obtain ⟨s, hs, c, c', hevd⟩ := dec hOv hdv (show ev ∈ (O ⊔ d).1 from hevL)
  have hc : c ≠ 0 := by
    rintro rfl
    apply C.hE.2.2
    have hevd' : ev ∈ d.1 := by
      rw [hevd, zero_smul, add_zero]
      exact Submodule.add_mem _ (hd.1 hs) (Submodule.smul_mem _ _ (vec_mem hdv))
    exact (le_vec hEv hd.1 hevd').trans inf_le_right
  have hc' : c' ≠ 0 := by
    rintro rfl
    apply C.hOE
    have hevO : ev ∈ O.1 := by
      rw [hevd, zero_smul, add_zero]
      exact Submodule.add_mem _ (C.hO.1.1 hs) (Submodule.smul_mem _ _ (vec_mem hOv))
    exact pto_eq C.hE.1 C.hO.1 (le_vec hEv C.hO.1.1 hevO) |>.symm
  have hzd : c⁻¹ • (c' • z0) ∈ d.1 := Submodule.smul_mem _ _ (Submodule.smul_mem _ _ hz0)
  have hzo : c⁻¹ • (c' • z0) ∉ o.1 := by
    intro hzo
    apply hz0o
    have := Submodule.smul_mem _ (c'⁻¹ * c) hzo
    rwa [smul_smul, smul_smul, show c'⁻¹ * c * c⁻¹ * c' = 1 by field_simp, one_smul] at this
  have hhd : ¬ h ≤ d := fun hle => by
    have h1 := Valuado.v_mono hle
    have h2 := hd.2
    have h4 : Valuado.v h = Valuado.v o + 2 := (H.rh).2
    omega
  obtain ⟨u, hu, hud⟩ : ∃ u ∈ h.1, u ∉ d.1 := by
    by_contra hc''; push Not at hc''; exact hhd (fun w hw => hc'' w hw)
  refine ⟨x, c⁻¹ • (c' • z0), u, hOv, ?_, pto_val hd hzd hzo, hu, hud, hzo⟩
  have hm : x + c⁻¹ • (c' • z0) ∈ E.1 := by
    have : x + c⁻¹ • (c' • z0) = c⁻¹ • (ev - s) := by
      rw [hevd]; module_nf; rw [mul_inv_cancel₀ hc, one_smul]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _ hev (C.hE.1.1 hs))
  have hmo : x + c⁻¹ • (c' • z0) ∉ o.1 := by
    intro hm'
    apply C.hO.2.2
    have hxd : x ∈ d.1 := by
      have := Submodule.sub_mem _ (hd.1 hm') hzd
      rwa [add_sub_cancel_right] at this
    exact (le_vec hOv hd.1 hxd).trans inf_le_right
  exact pto_val C.hE.1 hm hmo

theorem dec1 {o P : Sato.Lin K} {p : ℤ →₀ K} (hP : P.1 = o.1 ⊔ K ∙ p) {w : ℤ →₀ K}
    (hw : w ∈ P.1) : ∃ s ∈ o.1, ∃ a : K, w = s + a • p := by
  rw [hP] at hw
  obtain ⟨s, hs, t, ht, rfl⟩ := Submodule.mem_sup.1 hw
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 ht
  exact ⟨s, hs, a, rfl⟩

section Vecs

variable {x z u : ℤ →₀ K} (H : Carta o π h) (C : Carta.Coord o π h O E) (V : Vec o π h O E x z u)
include H C V

theorem z_d : z ∈ ((O ⊔ E) ⊓ h).1 := vec_mem V.hd
theorem z_h : z ∈ h.1 := (inf_le_right : (O ⊔ E) ⊓ h ≤ h) (z_d H C V)
theorem x_nh : x ∉ h.1 := fun hx => C.hO.2.2 (le_vec V.hO H.rh.1 hx)

/-- Si `a x + b z + c u` está en `h`, entonces `a = 0`. -/
theorem indep_h {a b c : K} (e : a • x + b • z + c • u ∈ h.1) : a = 0 := by
  by_contra ha
  apply x_nh H C V
  have ex : x = a⁻¹ • (a • x + b • z + c • u - c • u - b • z) := by
    rw [add_sub_cancel_right, add_sub_cancel_right, smul_smul, inv_mul_cancel₀ ha, one_smul]
  rw [ex]
  exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.sub_mem _ e
    (Submodule.smul_mem _ _ V.huh)) (Submodule.smul_mem _ _ (z_h H C V)))

/-- **Independencia** de `x, z, u` sobre el fondo. -/
theorem indep {s : ℤ →₀ K} (hs : s ∈ o.1) {a b c : K} (e : a • x + b • z + c • u = s) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have ha : a = 0 := indep_h H C V (e ▸ H.rh.1 hs)
  subst ha
  rw [zero_smul, zero_add] at e
  have hod : o.1 ≤ ((O ⊔ E) ⊓ h).1 := fondo_le V.hd
  have hc : c = 0 := by
    by_contra hc
    apply V.hud
    have eu : u = c⁻¹ • (b • z + c • u - b • z) := by
      rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hc, one_smul]
    rw [eu, e]
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (hod hs)
      (Submodule.smul_mem _ _ (z_d H C V)))
  subst hc
  rw [zero_smul, add_zero] at e
  refine ⟨rfl, ?_, rfl⟩
  by_contra hb
  apply V.hzo
  have ez : z = b⁻¹ • (b • z) := by rw [smul_smul, inv_mul_cancel₀ hb, one_smul]
  rw [ez, e]
  exact Submodule.smul_mem _ _ hs

/-! ## Puntos de la construcción -/

theorem pi_O : O ≤ π := C.hO.2.1
theorem L_pi : O ⊔ E ≤ π := sup_le C.hO.2.1 C.hE.2.1

theorem pt_L (k : K) : ∃ P : Sato.Lin K, Pto o P ∧ P ≤ O ⊔ E ∧ P.1 = o.1 ⊔ K ∙ (x + k • z) :=
  pt_ex (C.recta H).1
    (Submodule.add_mem _ ((le_sup_left : O ≤ O ⊔ E) (vec_mem V.hO))
      (Submodule.smul_mem _ k ((inf_le_left : (O ⊔ E) ⊓ h ≤ O ⊔ E) (z_d H C V))))
    (fun h0 => one_ne_zero (indep H C V h0 (a := 1) (b := k) (c := 0) (by simp)).1)

theorem pt_W (b c : K) : ∃ P : Sato.Lin K, Pto o P ∧ P ≤ π ∧
    P.1 = o.1 ⊔ K ∙ (x + b • z + c • u) :=
  pt_ex (C.hO.1.1.trans C.hO.2.1)
    (Submodule.add_mem _ (Submodule.add_mem _ (C.hO.2.1 (vec_mem V.hO))
      (Submodule.smul_mem _ b (H.hle (z_h H C V)))) (Submodule.smul_mem _ c (H.hle V.huh)))
    (fun h0 => one_ne_zero (indep H C V h0 (a := 1) (b := b) (c := c) (by simp)).1)

theorem pt_D (c : K) : ∃ P : Sato.Lin K, Pto o P ∧ P ≤ h ∧ P.1 = o.1 ⊔ K ∙ (u + c • z) :=
  pt_ex H.rh.1 (Submodule.add_mem _ V.huh (Submodule.smul_mem _ c (z_h H C V)))
    (fun h0 => one_ne_zero (indep H C V h0 (a := 0) (b := c) (c := 1)
      (by rw [zero_smul, one_smul, zero_add, add_comm])).2.2)

/-- Un punto con vector `x + b z + c u` es afín. -/
theorem afin_vec {P : Sato.Lin K} (hP : Pto o P) (hPπ : P ≤ π) {b c : K}
    (hv : P.1 = o.1 ⊔ K ∙ (x + b • z + c • u)) : Afin o π h P :=
  ⟨hP, hPπ, fun hle => one_ne_zero (indep_h H C V (a := 1) (b := b) (c := c)
    (by simpa using hle (vec_mem hv)))⟩

/-- Igualdad de puntos afines por los coeficientes. -/
theorem vec_eq {P Q : Sato.Lin K} {b c b' c' : K}
    (hP : P.1 = o.1 ⊔ K ∙ (x + b • z + c • u)) (hQ : Q.1 = o.1 ⊔ K ∙ (x + b' • z + c' • u))
    (e : P = Q) : b = b' ∧ c = c' := by
  have hm : x + b • z + c • u ∈ Q.1 := e ▸ vec_mem hP
  obtain ⟨s, hs, a, ha⟩ := dec1 hQ hm
  have e' : (1 - a) • x + (b - a * b') • z + (c - a * c') • u = s := by
    rw [show (1 - a) • x + (b - a * b') • z + (c - a * c') • u =
      (x + b • z + c • u) - a • (x + b' • z + c' • u) by module, ha]
    abel
  obtain ⟨h1, h2, h3⟩ := indep H C V hs e'
  have ha1 : a = 1 := by linear_combination -h1
  subst ha1
  exact ⟨by linear_combination h2, by linear_combination h3⟩

/-- Un punto con componente en `u` no está en `L`. -/
theorem fuera_L {P : Sato.Lin K} {b c : K} (hP : P.1 = o.1 ⊔ K ∙ (x + b • z + c • u)) (hc : c ≠ 0) :
    ¬ P ≤ O ⊔ E := by
  intro hle
  obtain ⟨s, hs, a, a', e⟩ := dec V.hO V.hE (hle (vec_mem hP))
  have e' : (1 - a - a') • x + (b - a') • z + c • u = s := by
    rw [show (1 - a - a') • x + (b - a') • z + c • u =
      (x + b • z + c • u) - a • x - a' • (x + z) by module, e]
    abel
  exact hc (indep H C V hs e').2.2

theorem O_vec : O.1 = o.1 ⊔ K ∙ (x + (0:K) • z + (0:K) • u) := by simpa using V.hO

theorem d_pto : Pto o ((O ⊔ E) ⊓ h) := H.dir C.hO C.hE C.hOE

/-- **La suma de la carta en `Lin K`**: `(x + k z) + (x + k' z) = x + (k + k') z`. -/
theorem suma_vec {k k' : K} {A Y R : Sato.Lin K}
    (hA : Pto o A) (hAL : A ≤ O ⊔ E) (hAv : A.1 = o.1 ⊔ K ∙ (x + k • z + (0:K) • u))
    (hY : Pto o Y) (hYL : Y ≤ O ⊔ E) (hYv : Y.1 = o.1 ⊔ K ∙ (x + k' • z + (0:K) • u))
    (hR : Pto o R) (hRv : R.1 = o.1 ⊔ K ∙ (x + (k + k') • z + (0:K) • u)) :
    suma o π h O A Y = R := by
  have hOv := O_vec H C V
  have aA := afin_vec H C V hA (hAL.trans (L_pi H C V)) hAv
  have aY := afin_vec H C V hY (hYL.trans (L_pi H C V)) hYv
  by_cases hk : k = 0
  · subst hk
    rw [pto_igual hAv hOv, Carta.cero_suma]
    rw [zero_add] at hRv
    exact pto_igual hYv hRv
  obtain ⟨W, hW, hWπ, hWv⟩ := pt_W H C V 0 1
  obtain ⟨W', hW', hW'π, hW'v⟩ := pt_W H C V k 1
  obtain ⟨E0, hE0, hE0h, hE0v⟩ := pt_D H C V 0
  obtain ⟨D', hD', hD'h, hD'v⟩ := pt_D H C V (-k')
  have aW := afin_vec H C V hW hWπ hWv
  have aW' := afin_vec H C V hW' hW'π hW'v
  have hOA : O ≠ A := fun e => hk (vec_eq H C V hOv hAv e).1.symm
  have eOA : O ⊔ A = O ⊔ E := sup_eq_rec (C.recta H) C.hO.1 hA le_sup_left hAL hOA
  have hdA : (O ⊔ A) ⊓ h = (O ⊔ E) ⊓ h := by rw [eOA]
  have hWL := fuera_L H C V hWv one_ne_zero
  have hWl : ¬ W ≤ O ⊔ A := by rw [eOA]; exact hWL
  have hYW : ¬ Y ≤ W ⊔ (O ⊔ A) ⊓ h := by
    rw [hdA]
    intro hle
    obtain ⟨s, hs, a, b, e⟩ := dec hWv V.hd (hle (vec_mem hYv))
    have e' : (1 - a) • x + (k' - b) • z + (0 - a) • u = s := by
      rw [show (1 - a) • x + (k' - b) • z + (0 - a) • u =
        (x + k' • z + (0:K) • u) - a • (x + (0:K) • z + (1:K) • u) - b • z by module, e]
      abel
    obtain ⟨h1, -, h3⟩ := indep H C V hs e'
    exact one_ne_zero (by linear_combination h1 - h3 : (1:K) = 0)
  rw [suma, H.T_rep C.hO aA aW aY hOA hWl hYW]
  -- primer paso: la imagen de `W`
  have hOW : O ≠ W := fun e => one_ne_zero (vec_eq H C V hOv hWv e).2.symm
  have he0 : (O ⊔ W) ⊓ h = E0 := by
    refine corte_vec hE0 hE0v (H.dir C.hO aW hOW) ?_ (hE0h (vec_mem hE0v))
    have := comb hOv hWv (-1) 1
    rwa [show (-1 : K) • (x + (0:K) • z + (0:K) • u) + (1:K) • (x + (0:K) • z + (1:K) • u) =
      u + (0:K) • z by module] at this
  have st1 : Carta.tr h O A W = W' := by
    have hP1 := (H.tr_spec C.hO aA aW hOA hWl).1.1
    have e1 : Carta.tr h O A W = (W ⊔ (O ⊔ E) ⊓ h) ⊓ (A ⊔ E0) := by
      show (W ⊔ (O ⊔ A) ⊓ h) ⊓ (A ⊔ (O ⊔ W) ⊓ h) = _
      rw [hdA, he0]
    rw [e1] at hP1 ⊢
    refine corte_vec hW' hW'v hP1 ?_ ?_
    · have := comb hWv V.hd 1 k
      rwa [show (1:K) • (x + (0:K) • z + (1:K) • u) + k • z = x + k • z + (1:K) • u by module]
        at this
    · have := comb hAv hE0v 1 1
      rwa [show (1:K) • (x + k • z + (0:K) • u) + (1:K) • (u + (0:K) • z) =
        x + k • z + (1:K) • u by module] at this
  rw [st1]
  -- segundo paso: la imagen de `Y`
  have hWW' : W ≠ W' := fun e => hk (vec_eq H C V hWv hW'v e).1.symm
  have hYl : ¬ Y ≤ W ⊔ W' := by
    intro hle
    obtain ⟨s, hs, a, b, e⟩ := dec hWv hW'v (hle (vec_mem hYv))
    have e' : (1 - a - b) • x + (k' - b * k) • z + (0 - a - b) • u = s := by
      rw [show (1 - a - b) • x + (k' - b * k) • z + (0 - a - b) • u =
        (x + k' • z + (0:K) • u) - a • (x + (0:K) • z + (1:K) • u) -
          b • (x + k • z + (1:K) • u) by module, e]
      abel
    obtain ⟨h1, -, h3⟩ := indep H C V hs e'
    exact one_ne_zero (by linear_combination h1 - h3 : (1:K) = 0)
  have hP2 := (H.tr_spec aW aW' aY hWW' hYl).1.1
  have dd : (W ⊔ W') ⊓ h = (O ⊔ E) ⊓ h := by
    refine corte_vec (d_pto H C V) V.hd (H.dir aW aW' hWW') ?_ (z_h H C V)
    have := comb hWv hW'v (-k⁻¹) k⁻¹
    rwa [show (-k⁻¹) • (x + (0:K) • z + (1:K) • u) + k⁻¹ • (x + k • z + (1:K) • u) =
      (k⁻¹ * k) • z by module, inv_mul_cancel₀ hk, one_smul] at this
  have hWY : W ≠ Y := fun e => hWL (e ▸ hYL)
  have dY : (W ⊔ Y) ⊓ h = D' := by
    refine corte_vec hD' hD'v (H.dir aW aY hWY) ?_ (hD'h (vec_mem hD'v))
    have := comb hWv hYv 1 (-1)
    rwa [show (1:K) • (x + (0:K) • z + (1:K) • u) + (-1:K) • (x + k' • z + (0:K) • u) =
      u + (-k') • z by module] at this
  have e2 : Carta.tr h W W' Y = (Y ⊔ (O ⊔ E) ⊓ h) ⊓ (W' ⊔ D') := by
    show (Y ⊔ (W ⊔ W') ⊓ h) ⊓ (W' ⊔ (W ⊔ Y) ⊓ h) = _
    rw [dd, dY]
  rw [e2] at hP2 ⊢
  refine corte_vec hR hRv hP2 ?_ ?_
  · have := comb hYv V.hd 1 k
    rwa [show (1:K) • (x + k' • z + (0:K) • u) + k • z = x + (k + k') • z + (0:K) • u by module]
      at this
  · have := comb hW'v hD'v 1 (-1)
    rwa [show (1:K) • (x + k • z + (1:K) • u) + (-1:K) • (u + (-k') • z) =
      x + (k + k') • z + (0:K) • u by module] at this

theorem E_vec : E.1 = o.1 ⊔ K ∙ (x + (1:K) • z + (0:K) • u) := by simpa using V.hE

/-- **El producto de la carta en `Lin K`**: `(x + k z) · (x + k' z) = x + k k' z`. -/
theorem mul_vec {k k' : K} {A Y R : Sato.Lin K}
    (hA : Pto o A) (hAL : A ≤ O ⊔ E) (hAv : A.1 = o.1 ⊔ K ∙ (x + k • z + (0:K) • u))
    (hY : Pto o Y) (hYL : Y ≤ O ⊔ E) (hYv : Y.1 = o.1 ⊔ K ∙ (x + k' • z + (0:K) • u))
    (hR : Pto o R) (hRv : R.1 = o.1 ⊔ K ∙ (x + (k * k') • z + (0:K) • u)) :
    mul o π h O E A Y = R := by
  have hOv := O_vec H C V
  have hEv := E_vec H C V
  have aA := afin_vec H C V hA (hAL.trans (L_pi H C V)) hAv
  have aY := afin_vec H C V hY (hYL.trans (L_pi H C V)) hYv
  by_cases hk : k = 0
  · subst hk
    rw [pto_igual hAv hOv, Carta.mul_cero_izq]
    rw [zero_mul] at hRv
    exact pto_igual hOv hRv
  by_cases hk' : k' = 0
  · subst hk'
    rw [pto_igual hYv hOv, H.mul_cero C ⟨aA, hAL⟩]
    rw [mul_zero] at hRv
    exact pto_igual hOv hRv
  by_cases hk1 : k = 1
  · subst hk1
    rw [pto_igual hAv hEv, Carta.uno_mul C]
    rw [one_mul] at hRv
    exact pto_igual hYv hRv
  have hOA : O ≠ A := fun e => hk (vec_eq H C V hOv hAv e).1.symm
  have hEA : E ≠ A := fun e => hk1 (vec_eq H C V hEv hAv e).1.symm
  have Kh : Carta.Hom o π h O E A := ⟨C.hO, C.hE, aA, C.hOE, hOA, hAL⟩
  obtain ⟨W, hW, hWπ, hWv⟩ := pt_W H C V 0 1
  obtain ⟨W', hW', hW'π, hW'v⟩ := pt_W H C V 0 k
  obtain ⟨Dm, hDm, hDmh, hDmv⟩ := pt_D H C V (-1)
  obtain ⟨D', hD', hD'h, hD'v⟩ := pt_D H C V (-k')
  have aW := afin_vec H C V hW hWπ hWv
  have aW' := afin_vec H C V hW' hW'π hW'v
  have hWl := fuera_L H C V hWv one_ne_zero
  have hYW : ¬ Y ≤ O ⊔ W := by
    intro hle
    obtain ⟨s, hs, a, b, e⟩ := dec hOv hWv (hle (vec_mem hYv))
    have e' : (1 - a - b) • x + k' • z + (0 - b) • u = s := by
      rw [show (1 - a - b) • x + k' • z + (0 - b) • u =
        (x + k' • z + (0:K) • u) - a • (x + (0:K) • z + (0:K) • u) -
          b • (x + (0:K) • z + (1:K) • u) by module, e]
      abel
    exact hk' (indep H C V hs e').2.1
  rw [Carta.mul_de (Ne.symm hOA), H.Hm_rep Kh aW aY (Ne.symm hEA).symm hWl hYW]
  -- primer paso: la imagen de `W` es `x + k u`
  have hEW : E ≠ W := fun e => hWl (e ▸ le_sup_right)
  have he : (E ⊔ W) ⊓ h = Dm := by
    refine corte_vec hDm hDmv (H.dir C.hE aW hEW) ?_ (hDmh (vec_mem hDmv))
    have := comb hEv hWv (-1) 1
    rwa [show (-1 : K) • (x + (1:K) • z + (0:K) • u) + (1:K) • (x + (0:K) • z + (1:K) • u) =
      u + (-1:K) • z by module] at this
  have mW'1 : x + (0:K) • z + k • u ∈ (O ⊔ W).1 := by
    have := comb hOv hWv (1 - k) k
    rwa [show (1 - k) • (x + (0:K) • z + (0:K) • u) + k • (x + (0:K) • z + (1:K) • u) =
      x + (0:K) • z + k • u by module] at this
  have st1 : Carta.hm h O E A W = W' := by
    have hP1 := (H.hm_spec C.hO C.hE aA aW C.hOE hOA hAL hWl).1.1
    have e1 : Carta.hm h O E A W = (O ⊔ W) ⊓ (A ⊔ Dm) := by
      show (O ⊔ W) ⊓ (A ⊔ (E ⊔ W) ⊓ h) = _
      rw [he]
    rw [e1] at hP1 ⊢
    refine corte_vec hW' hW'v hP1 mW'1 ?_
    have := comb hAv hDmv 1 k
    rwa [show (1:K) • (x + k • z + (0:K) • u) + k • (u + (-1:K) • z) =
      x + (0:K) • z + k • u by module] at this
  rw [st1]
  -- segundo paso
  have hOW : O ≠ W := fun e => one_ne_zero (vec_eq H C V hOv hWv e).2.symm
  have hOW' : O ≠ W' := fun e => hk (vec_eq H C V hOv hW'v e).2.symm
  have hW'l : W' ≤ O ⊔ W := le_vec hW'v (C.hO.1.1.trans le_sup_left) mW'1
  have hP2 := (H.hm_spec C.hO aW aW' aY hOW hOW' hW'l hYW).1.1
  have hWY : W ≠ Y := fun e => hWl (e ▸ hYL)
  have dY : (W ⊔ Y) ⊓ h = D' := by
    refine corte_vec hD' hD'v (H.dir aW aY hWY) ?_ (hD'h (vec_mem hD'v))
    have := comb hWv hYv 1 (-1)
    rwa [show (1:K) • (x + (0:K) • z + (1:K) • u) + (-1:K) • (x + k' • z + (0:K) • u) =
      u + (-k') • z by module] at this
  have e2 : Carta.hm h O W W' Y = (O ⊔ Y) ⊓ (W' ⊔ D') := by
    show (O ⊔ Y) ⊓ (W' ⊔ (W ⊔ Y) ⊓ h) = _
    rw [dY]
  rw [e2] at hP2 ⊢
  refine corte_vec hR hRv hP2 ?_ ?_
  · have := comb hOv hYv (1 - k) k
    rwa [show (1 - k) • (x + (0:K) • z + (0:K) • u) + k • (x + k' • z + (0:K) • u) =
      x + (k * k') • z + (0:K) • u by module] at this
  · have := comb hW'v hD'v 1 (-k)
    rwa [show (1:K) • (x + (0:K) • z + k • u) + (-k) • (u + (-k') • z) =
      x + (k * k') • z + (0:K) • u by module] at this

/-! ## El isomorfismo -/

theorem pt_L0 (k : K) : ∃ P : Sato.Lin K, Pto o P ∧ P ≤ O ⊔ E ∧
    P.1 = o.1 ⊔ K ∙ (x + k • z + (0:K) • u) := by
  obtain ⟨P, hP, hPL, hv⟩ := pt_L H C V k
  exact ⟨P, hP, hPL, by simpa using hv⟩

/-- El punto `x + k z` de la recta `L`, como elemento del anillo de coordenadas. -/
noncomputable def psi (k : K) : Carta.Lin o π h O E :=
  ⟨Classical.choose (pt_L0 H C V k),
    afin_vec H C V (Classical.choose_spec (pt_L0 H C V k)).1
      ((Classical.choose_spec (pt_L0 H C V k)).2.1.trans (L_pi H C V))
      (Classical.choose_spec (pt_L0 H C V k)).2.2,
    (Classical.choose_spec (pt_L0 H C V k)).2.1⟩

theorem psi_spec (k : K) : Pto o (psi H C V k).1 ∧ (psi H C V k).1 ≤ O ⊔ E ∧
    (psi H C V k).1.1 = o.1 ⊔ K ∙ (x + k • z + (0:K) • u) :=
  Classical.choose_spec (pt_L0 H C V k)

theorem psi_zero : (psi H C V 0).1 = O := pto_igual (psi_spec H C V 0).2.2 (O_vec H C V)

theorem psi_one : (psi H C V 1).1 = E := pto_igual (psi_spec H C V 1).2.2 (E_vec H C V)

theorem psi_add (k k' : K) :
    (psi H C V (k + k')).1 = suma o π h O (psi H C V k).1 (psi H C V k').1 :=
  (suma_vec H C V (psi_spec H C V k).1 (psi_spec H C V k).2.1 (psi_spec H C V k).2.2
    (psi_spec H C V k').1 (psi_spec H C V k').2.1 (psi_spec H C V k').2.2
    (psi_spec H C V (k + k')).1 (psi_spec H C V (k + k')).2.2).symm

theorem psi_mul (k k' : K) :
    (psi H C V (k * k')).1 = mul o π h O E (psi H C V k).1 (psi H C V k').1 :=
  (mul_vec H C V (psi_spec H C V k).1 (psi_spec H C V k).2.1 (psi_spec H C V k).2.2
    (psi_spec H C V k').1 (psi_spec H C V k').2.1 (psi_spec H C V k').2.2
    (psi_spec H C V (k * k')).1 (psi_spec H C V (k * k')).2.2).symm

theorem psi_biy : Function.Bijective (psi H C V) := by
  constructor
  · intro k k' e
    exact (vec_eq H C V (psi_spec H C V k).2.2 (psi_spec H C V k').2.2
      (congrArg Subtype.val e)).1
  · rintro ⟨a, ha, haL⟩
    obtain ⟨w, hw, hwo⟩ := pto_vector ha.1
    obtain ⟨s, hs, α', β, hwd⟩ := dec V.hO V.hE (haL hw)
    have hg : α' + β ≠ 0 := by
      intro hg
      apply ha.2.2
      have hwh : w ∈ h.1 := by
        rw [hwd, show s + α' • x + β • (x + z) = s + (α' + β) • x + β • z by module, hg,
          zero_smul, add_zero]
        exact Submodule.add_mem _ (H.rh.1 hs) (Submodule.smul_mem _ _ (z_h H C V))
      exact le_vec (pto_val ha.1 hw hwo) H.rh.1 hwh
    refine ⟨(α' + β)⁻¹ * β, Subtype.ext ?_⟩
    have hP := psi_spec H C V ((α' + β)⁻¹ * β)
    refine pto_eq hP.1 ha.1 (le_vec hP.2.2 ha.1.1 ?_)
    have e : x + ((α' + β)⁻¹ * β) • z + (0:K) • u = (α' + β)⁻¹ • (w - s) := by
      rw [hwd, show s + α' • x + β • (x + z) - s = (α' + β) • x + β • z by module, smul_add,
        smul_smul, inv_mul_cancel₀ hg, one_smul, smul_smul, zero_smul, add_zero]
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _ hw (ha.1.1 hs))

/-- **El anillo de coordenadas de la carta es `K`.** -/
theorem anillo_K : letI := H.anillo C; Nonempty (K ≃+* Carta.Lin o π h O E) := by
  letI := H.anillo C
  let f : K →+* Carta.Lin o π h O E :=
    { toFun := psi H C V
      map_one' := Subtype.ext (psi_one H C V)
      map_mul' := fun a b => Subtype.ext (psi_mul H C V a b)
      map_zero' := Subtype.ext (psi_zero H C V)
      map_add' := fun a b => Subtype.ext (psi_add H C V a b) }
  exact ⟨RingEquiv.ofBijective f (psi_biy H C V)⟩

end Vecs

end LinK

/-- **En `Lin K`, todo nivel, todo plano: el anillo de coordenadas es `K`.** Para cualquier cuerpo
`K`, todo fondo `o` (de nivel positivo o negativo), todo plano `π` sobre `o`, toda recta impropia
`h ≤ π` y todo par `O ≠ E` de puntos afines, el plano tiene carta y el anillo de división de la
recta `O ⊔ E` es isomorfo a `K`. -/
theorem anillo_lin_K {o π h O E : Sato.Lin K} (hπ : Pla o π) (hh : Rec o h) (hhπ : h ≤ π)
    (C : Carta.Coord o π h O E) :
    ∃ H : Carta o π h, letI := H.anillo C; Nonempty (K ≃+* Carta.Lin o π h O E) := by
  obtain ⟨Ω, hπΩ, hΩ, -⟩ := RedModular.fuera π π le_rfl
  have h4 : Valuado.v o + 4 ≤ Valuado.v Ω := by
    have h1 : Valuado.v Ω = Valuado.v π + 1 := hΩ
    have h2 := hπ.2
    omega
  have H := carta_en_ventana (lin_generada o Ω) (lin_tresPuntos o Ω) h4 hπ hπΩ hh hhπ ⟨O, C.hO⟩
  obtain ⟨x, z, u, V⟩ := LinK.vec_existe H C
  exact ⟨H, LinK.anillo_K H C V⟩

/-- **El modelo `ℝⁿ`**: en `Lin ℝ`, el anillo de coordenadas de toda recta afín de todo plano, en
todo nivel, es `ℝ`. -/
theorem anillo_lin_real {o π h O E : Sato.Lin ℝ} (hπ : Pla o π) (hh : Rec o h) (hhπ : h ≤ π)
    (C : Carta.Coord o π h O E) :
    ∃ H : Carta o π h, letI := H.anillo C; Nonempty (ℝ ≃+* Carta.Lin o π h O E) :=
  anillo_lin_K hπ hh hhπ C

end HilbertIIIV
