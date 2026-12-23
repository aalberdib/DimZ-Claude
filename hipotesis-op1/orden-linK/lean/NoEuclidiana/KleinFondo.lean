import NoEuclidiana.Klein
import NoEuclidiana.Fondo

/-!
# Grupo I de Hilbert sobre los fondos ideales del modelo de Klein

Para `a ≤ 0`, el conjunto `F_a` de los objetos de `Klein` que contienen a la cola `S a` es un
**fondo** de nivel `a` (`fondoKlein`), es **ideal** (`fondoKlein_ideal`: ningún objeto está
debajo de todos ellos) y **toda** ventana sobre él es generada (`fondoKlein_generado`). Por los
teoremas de `NoEuclidiana/Fondo.lean`, sobre `F_a` valen GI1–GI8: es el espacio hiperbólico de
Klein, en los niveles `a + 1` (puntos), `a + 2` (rectas), `a + 3` (planos), `a + 4` (espacio),
con `a ≤ 0` cualquiera; por ejemplo `a = −5` pone todo en los niveles `−4, …, −1`.

La generación sale de que la región `q < 0` es «abierta en rectas» (`abierto_klein`): si
`q(w) < 0`, para todo `x` hay `t ≠ 0` con `q(w + t x) < 0`.
-/

set_option linter.style.show false
set_option linter.deprecated false
set_option linter.style.longLine false
set_option linter.unusedSectionVars false

namespace Dimz

open Conglomerado EstructuraConglomerado

/-! ## En un orden graduado afín, el ínfimo ideal de la teoría es `μ` -/

namespace RedGraduada

variable {P : Type*} [SemilatticeSup P] [RedAfin P]

theorem infimoIdeal_eq_mu (A B : P) : infimoIdeal A B = RedAfin.μ A B := by
  classical
  rw [infimoIdeal, dComun_eq_mu]
  by_cases h : ∃ E, E ≤ A ∧ E ≤ B
  · rw [if_pos h, if_pos (mExiste_iff.2 h)]; ring
  · rw [if_neg h, if_neg (fun hm => h (mExiste_iff.1 hm))]; ring

end RedGraduada

namespace Sato

open Finsupp Module

/-! ## La región `q < 0` es abierta en rectas -/

theorem qL_eq_sum {f : ℤ →₀ ℚ} {s : Finset ℤ} (hs : f.support ⊆ s) :
    qL f = (∑ i ∈ s, f i ^ 2) - 2 * f 0 ^ 2 := by
  unfold qL
  rw [Finsupp.sum_of_support_subset f hs (fun _ x => x ^ 2) (by intros; simp)]

/-- La forma bilineal asociada a `q`. -/
noncomputable def Bq (w x : ℤ →₀ ℚ) : ℚ :=
  (∑ i ∈ w.support ∪ x.support, w i * x i) - 2 * w 0 * x 0

theorem qL_add_smul (w x : ℤ →₀ ℚ) (t : ℚ) :
    qL (w + t • x) = qL w + 2 * t * Bq w x + t ^ 2 * qL x := by
  classical
  have hw : w.support ⊆ w.support ∪ x.support := Finset.subset_union_left
  have hx : x.support ⊆ w.support ∪ x.support := Finset.subset_union_right
  have hwx : (w + t • x).support ⊆ w.support ∪ x.support :=
    Finsupp.support_add.trans (Finset.union_subset_union le_rfl Finsupp.support_smul)
  rw [qL_eq_sum hwx, qL_eq_sum hw, qL_eq_sum hx, Bq]
  simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have e : ∀ i, (w i + t * x i) ^ 2 = w i ^ 2 + 2 * t * (w i * x i) + t ^ 2 * x i ^ 2 :=
    fun i => by ring
  simp_rw [e, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- **La región de Klein es abierta en rectas.** -/
theorem abierto_klein {w : ℤ →₀ ℚ} (hw : w ∈ OmegaH) (x : ℤ →₀ ℚ) :
    ∃ t : ℚ, t ≠ 0 ∧ w + t • x ∈ OmegaH := by
  have hA : qL w < 0 := hw
  set A := qL w
  set B := Bq w x
  set C := qL x
  set K := 2 * |B| + |C| - A with hKdef
  have hK : 0 < K := by have := abs_nonneg B; have := abs_nonneg C; linarith
  set t := -A / (2 * K) with htdef
  have ht0 : 0 < t := div_pos (by linarith) (by linarith)
  have htK : t * K = -A / 2 := by rw [htdef]; field_simp
  have ht1 : t ≤ 1 := by
    rw [htdef, div_le_one (by linarith)]
    have := abs_nonneg B; have := abs_nonneg C; linarith
  refine ⟨t, ht0.ne', ?_⟩
  show qL (w + t • x) < 0
  rw [qL_add_smul]
  have h1 : 2 * t * B ≤ 2 * t * |B| :=
    mul_le_mul_of_nonneg_left (le_abs_self B) (by linarith)
  have h2 : t ^ 2 * C ≤ t ^ 2 * |C| := mul_le_mul_of_nonneg_left (le_abs_self C) (sq_nonneg t)
  have h3 : t ^ 2 * |C| ≤ t * |C| := by
    have : t ^ 2 ≤ t := by nlinarith
    exact mul_le_mul_of_nonneg_right this (abs_nonneg C)
  have h4 : t * (2 * |B| + |C|) = t * K + t * A := by rw [hKdef]; ring
  nlinarith

/-! ## Puntos sobre la cola -/

theorem no_omega_de_S {a : ℤ} (ha : a ≤ 0) {g : ℤ →₀ ℚ} (hg : g ∈ S ℚ a) : g ∉ OmegaH := by
  intro hgΩ
  have h0 : g 0 = 0 := apply_eq_zero_of_mem_S hg ha
  exact absurd (show qL g < 0 from hgΩ) (not_lt.2 (qL_nonneg (by rw [h0]; positivity)))

theorem conm_S (a : ℤ) : Conm (S ℚ a) := ⟨a, a, le_rfl, le_rfl, le_rfl⟩

/-- El punto `S a + ⟨v⟩` sobre la cola, para `v` temporal en un objeto que contiene a `S a`. -/
theorem punto_de {a : ℤ} (ha : a ≤ 0) {W : Klein} (_hv : ∃ v ∈ W.1, v ∈ OmegaH)
    (_hSW : S ℚ a ≤ W.1) {v : ℤ →₀ ℚ} (hvW : v ∈ W.1) (hvΩ : v ∈ OmegaH) :
    ∃ p : Klein, p.1 = S ℚ a ⊔ ℚ ∙ v ∧ dimRel p.1 = a + 1 := by
  obtain ⟨a₀, b, -, hS, hWv⟩ := ventana2 (conm_S a) W.2.1
  obtain ⟨a', ha', -, hvd⟩ := ventana_vec hWv hvW
  obtain ⟨hvp, hd⟩ := paso (hS.ext ha' le_rfl) hvd (fun h => no_omega_de_S ha h hvΩ)
  refine ⟨⟨S ℚ a ⊔ ℚ ∙ v, ⟨a', b, hvp⟩, v,
    Submodule.mem_sup_right (Submodule.mem_span_singleton_self _), hvΩ⟩, rfl, ?_⟩
  rw [hd, dimRel_S]

/-! ## El fondo ideal `F_a` -/

theorem dimRel_lt_of {X Y : Submodule ℚ (ℤ →₀ ℚ)} (hX : Conm X) (hY : Conm Y) (h : X < Y) :
    dimRel X < dimRel Y := by
  obtain ⟨a, b, -, h1, h2⟩ := ventana2 hX hY
  exact dimRel_lt h1 h2 h

theorem dimRel_le_of {X Y : Submodule ℚ (ℤ →₀ ℚ)} (hX : Conm X) (hY : Conm Y) (h : X ≤ Y) :
    dimRel X ≤ dimRel Y := by
  obtain ⟨a, b, -, h1, h2⟩ := ventana2 hX hY
  exact dimRel_le h1 h2 h

/-- **El fondo `F_a`**: los objetos de `Klein` que contienen a la cola `S a`, con `a ≤ 0`. -/
noncomputable def fondoKlein {a : ℤ} (ha : a ≤ 0) : Fondo Klein where
  sobre := {W | S ℚ a ≤ W.1}
  nivel := a
  arriba := fun {_ _} hX hXY => by
    simp only [Set.mem_setOf_eq] at hX ⊢
    exact hX.trans (LinOmega.le_def.1 (RedGraduada.u_iff.1 hXY))
  encima := by
    intro X hX
    simp only [Set.mem_setOf_eq] at hX
    have hlt : S ℚ a < X.1 := lt_of_le_of_ne hX fun h => by
      obtain ⟨g, hg, hgΩ⟩ := X.2.2
      exact no_omega_de_S ha (h ▸ hg) hgΩ
    have := dimRel_lt_of (conm_S a) X.2.1 hlt
    rw [dimRel_S] at this
    show a + 1 ≤ dimRel X.1
    omega
  mu_ge := by
    intro X Y hX hY
    simp only [Set.mem_setOf_eq] at hX hY
    rw [RedGraduada.infimoIdeal_eq_mu]
    show a ≤ dimRel (X.1 ⊓ Y.1)
    have := dimRel_le_of (conm_S a) (LinOmega.conm_inf X Y) (le_inf hX hY)
    rwa [dimRel_S] at this
  punto_bajo := by
    intro X hX
    simp only [Set.mem_setOf_eq] at hX ⊢
    obtain ⟨v, hvX, hvΩ⟩ := X.2.2
    obtain ⟨p, hp, hd⟩ := punto_de ha ⟨v, hvX, hvΩ⟩ hX hvX hvΩ
    refine ⟨p, by rw [hp]; exact le_sup_left, hd, RedGraduada.u_iff.2 ?_⟩
    exact LinOmega.le_def.2 (by
      rw [hp]; exact sup_le hX ((Submodule.span_singleton_le_iff_mem _ _).2 hvX))

theorem mem_fondoKlein {a : ℤ} (ha : a ≤ 0) {W : Klein} :
    W ∈ (fondoKlein ha).sobre ↔ S ℚ a ≤ W.1 := Iff.rfl

/-- **`F_a` es un fondo ideal**: ningún objeto de `Klein` está debajo de todos sus objetos. -/
theorem fondoKlein_ideal {a : ℤ} (ha : a ≤ 0) : (fondoKlein ha).Ideal := by
  rintro ⟨o, ho⟩
  have v1 : (2 : ℚ) • E 0 + E 1 ∈ Wd ℚ 0 3 :=
    add_mem (Submodule.smul_mem _ _ (E_Wd le_rfl (by norm_num)))
      (E_Wd (i := 1) (by norm_num) (by norm_num))
  have v1Ω : (2 : ℚ) • E 0 + E 1 ∈ OmegaH := by
    show qL _ < 0
    rw [qL_Wd v1]; simp
  -- dos puntos concretos sobre la cola
  have hS1 : S ℚ a ≤ S ℚ 3 := S_mono (by omega)
  let W3 : Klein := ⟨S ℚ 3, ⟨3, 3, le_rfl, le_rfl, le_rfl⟩, E 0,
    single_mem_supported ℚ _ (show (0 : ℤ) < 3 by norm_num), E0_omega⟩
  have mem3 : ∀ {v : ℤ →₀ ℚ}, v ∈ Wd ℚ 0 3 → v ∈ W3.1 := fun hv => Wd_le_S 0 3 hv
  obtain ⟨P, hP, -⟩ := punto_de ha ⟨E 0, mem3 (E_Wd le_rfl (by norm_num)), E0_omega⟩ hS1
    (W := W3) (mem3 (E_Wd le_rfl (by norm_num))) E0_omega
  obtain ⟨P', hP', -⟩ := punto_de ha ⟨E 0, mem3 (E_Wd le_rfl (by norm_num)), E0_omega⟩ hS1
    (W := W3) (mem3 v1) v1Ω
  have hoP := LinOmega.le_def.1 (RedGraduada.u_iff.1 (ho P ((mem_fondoKlein ha).2 (by
    rw [hP]; exact le_sup_left))))
  have hoP' := LinOmega.le_def.1 (RedGraduada.u_iff.1 (ho P' ((mem_fondoKlein ha).2 (by
    rw [hP']; exact le_sup_left))))
  obtain ⟨g, hg, hgΩ⟩ := o.2.2
  have g1 := hoP hg
  have g2 := hoP' hg
  rw [hP] at g1
  rw [hP'] at g2
  have e1 := mem_Pl.1 ((sup_le (S_le_Pl ha 0 1 0) (span_le_Pl (by simp))) g1)
  have e2 := mem_Pl.1 ((sup_le (S_le_Pl ha 1 (-2) 0) (span_le_Pl (by simp))) g2)
  have h1 : g 1 = 0 := by linarith
  have h0 : g 0 = 0 := by linarith
  exact absurd (show qL g < 0 from hgΩ) (not_lt.2 (qL_nonneg (by rw [h0]; positivity)))

/-- **Toda ventana sobre `F_a` es generada.** -/
theorem fondoKlein_generado {a : ℤ} (ha : a ≤ 0) (Ω : Klein) : (fondoKlein ha).Generado Ω := by
  intro X Y hX hY _ hYX hne
  rw [mem_fondoKlein] at hX hY
  have hle : Y.1 ≤ X.1 := LinOmega.le_def.1 (RedGraduada.u_iff.1 hYX)
  have hneq : Y.1 ≠ X.1 := fun h => hne (RedGraduada.cong_iff.2 (Subtype.ext h))
  obtain ⟨x, hxX, hxY⟩ := SetLike.exists_of_lt (lt_of_le_of_ne hle hneq)
  obtain ⟨w, hwY, hwΩ⟩ := Y.2.2
  obtain ⟨t, ht, hvΩ⟩ := abierto_klein hwΩ x
  have hvX : w + t • x ∈ X.1 := add_mem (hle hwY) (Submodule.smul_mem _ _ hxX)
  have hvY : w + t • x ∉ Y.1 := fun h => by
    have : t • x ∈ Y.1 := by simpa using sub_mem h hwY
    exact hxY (by simpa [ht] using Submodule.smul_mem _ t⁻¹ this)
  obtain ⟨p, hp, hd⟩ := punto_de ha X.2.2 hX hvX hvΩ
  refine ⟨p, ⟨(mem_fondoKlein ha).2 (by rw [hp]; exact le_sup_left), hd⟩,
    RedGraduada.u_iff.2 (LinOmega.le_def.2 ?_), fun h => hvY ?_⟩
  · rw [hp]; exact sup_le hX ((Submodule.span_singleton_le_iff_mem _ _).2 hvX)
  · have := LinOmega.le_def.1 (RedGraduada.u_iff.1 h)
    rw [hp] at this
    exact this (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))

/-- Un espacio de dimensión 3 sobre `F_a`: `S a + ⟨e₀, e₁, e₂, e₃⟩`, de nivel `a + 4`. -/
theorem espacio_klein {a : ℤ} (ha : a ≤ 0) : ∃ Ω : Klein, (fondoKlein ha).Espacio3 Ω := by
  obtain ⟨hv, he⟩ := obj_window (show a ≤ 4 by omega) (Wd_mono_left (K := ℚ) (b := 4) ha)
  have hE0 : E 0 ∈ Wd ℚ 0 4 := single_mem_supported ℚ _ ⟨le_rfl, by norm_num⟩
  refine ⟨⟨S ℚ a ⊔ Wd ℚ 0 4, ⟨a, 4, hv⟩, E 0, Submodule.mem_sup_right hE0, E0_omega⟩,
    (mem_fondoKlein ha).2 (show S ℚ a ≤ S ℚ a ⊔ Wd ℚ 0 4 from le_sup_left), ?_⟩
  show dimRel (S ℚ a ⊔ Wd ℚ 0 4) = a + 4
  rw [dimRel_eq hv, he, finrank_Wd (K := ℚ) (show (0 : ℤ) ≤ 4 by norm_num)]; ring

/-- **Grupo I de Hilbert en el espacio hiperbólico de Klein, sobre un fondo ideal de nivel
`a ≤ 0`.** El fondo `F_a` es ideal, toda ventana es generada y hay un espacio de dimensión 3;
por lo tanto valen GI1–GI8 (teoremas de `Fondo.lean`). Aquí se muestra GI8 y GI6 en ese
espacio. -/
theorem klein_hilbert_fondo_ideal {a : ℤ} (ha : a ≤ 0) :
    (fondoKlein ha).Ideal ∧ (∀ Ω, (fondoKlein ha).Generado Ω) ∧
    ∃ Ω : Klein, (fondoKlein ha).Espacio3 Ω ∧
      ∃ p q s w : Klein, (fondoKlein ha).Punto p ∧ (fondoKlein ha).Punto q ∧
        (fondoKlein ha).Punto s ∧ (fondoKlein ha).Punto w ∧
        p ≤ᵤ Ω ∧ q ≤ᵤ Ω ∧ s ≤ᵤ Ω ∧ w ≤ᵤ Ω ∧
        ¬ p ≅ₜ q ∧ ¬ s ≤ᵤ p ⇧ q ∧ ¬ w ≤ᵤ (p ⇧ q) ⇧ s := by
  obtain ⟨Ω, hΩ⟩ := espacio_klein ha
  exact ⟨fondoKlein_ideal ha, fondoKlein_generado ha, Ω, hΩ,
    Fondo.GI8 (fondoKlein_generado ha Ω) hΩ⟩

/-- Caso `a = −5`: el espacio hiperbólico tridimensional en los niveles `−4` (puntos) a `−1`. -/
theorem klein_hilbert_negativo :
    (fondoKlein (a := -5) (by norm_num)).Ideal ∧
    ∃ Ω : Klein, δ Ω = -1 ∧ (fondoKlein (a := -5) (by norm_num)).Espacio3 Ω := by
  obtain ⟨Ω, hΩ⟩ := espacio_klein (a := -5) (by norm_num)
  exact ⟨fondoKlein_ideal _, Ω, by rw [hΩ.2]; show (-5 : ℤ) + 4 = -1; norm_num, hΩ⟩

/-- **En Klein falla la existencia de Playfair sobre el fondo ideal**: hay un plano, una recta y
un punto fuera de ella, todos sobre `F_a`, sin ninguna paralela por dirección por el punto. -/
theorem klein_no_playfair {a : ℤ} (ha : a ≤ 0) : ¬ (fondoKlein ha).PlayfairExiste := by
  intro hpf
  obtain ⟨-, P, ℓ, ℓ₁, -, Pn, dP, dℓ, -, -, dPn, hSP, hSℓ, hℓPn, hℓ₁Pn, -, hP1, -, hPℓ, -, -, -,
    hnone⟩ := klein_plano_hiperbolico ha
  have mP : P ∈ (fondoKlein ha).sobre := hSP
  have mℓ : ℓ ∈ (fondoKlein ha).sobre := hSℓ
  have mPn : Pn ∈ (fondoKlein ha).sobre := hSℓ.trans (LinOmega.le_def.1 hℓPn)
  obtain ⟨ℓ', -, hPℓ', -, hd⟩ := hpf Pn ℓ P ⟨mPn, dPn⟩ ⟨mℓ, dℓ⟩ ⟨mP, dP⟩
    (RedGraduada.u_iff.2 hℓPn) (RedGraduada.u_iff.2 (hP1.trans hℓ₁Pn))
    (fun h => hPℓ (RedGraduada.u_iff.1 h))
  exact hnone ℓ' (RedGraduada.u_iff.1 hPℓ') hd

end Sato

end Dimz
