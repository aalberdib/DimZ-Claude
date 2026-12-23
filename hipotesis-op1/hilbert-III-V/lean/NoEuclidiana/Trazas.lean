import NoEuclidiana.DosHiperplanos

/-!
# Paralelas por dirección = mismas trazas en los hiperplanos quitados

Modelo `LinΩ K Ω` con `Ω = Ω_I = {f : f i ≠ 0 para todo i ∈ I}`: el espacio sin los hiperplanos
coordenados `H_i = {f i = 0}`, `i ∈ I`, para un conjunto finito `I` no vacío y un cuerpo `K`
cualquiera.

Teorema (`paraleloDir_iff_trazas`): dos objetos son **paralelos por dirección** si y solo si
tienen el mismo nivel y **la misma traza en cada hiperplano quitado**:

  `C ∥ D ⟺ δC = δD ∧ ∀ i ∈ I, C ∩ H_i = D ∩ H_i`.

Con `I = {0}` es el modelo afín (ya estaba: `Afin.afin_dir_iff`); con `I = {0, …, k−1}` es la
familia `Ω_k` (`paraleloDir_iff_trazas_K`), con `k ≥ 1` cualquiera. Vale para objetos de todo
nivel, también negativo, y no solo sobre un fondo.

Además (`trazas_comunes`): si `C ≠ D` son paralelas, todas sus trazas son una misma `T = C ∩ D`,
que tiene un nivel menos y está en la intersección de todos los hiperplanos quitados.
-/

set_option linter.style.show false
set_option linter.deprecated false
set_option linter.style.longLine false
set_option linter.unusedSectionVars false

namespace Dimz

namespace Sato

open Finsupp Module Conglomerado EstructuraConglomerado

variable {K : Type*} [Field K]

/-! ## Hiperplanos coordenados y la región -/

/-- El hiperplano `H_i = {f : f i = 0}`. -/
noncomputable def Hi (i : ℤ) : Submodule K (ℤ →₀ K) := LinearMap.ker (Finsupp.lapply i)

theorem mem_Hi {i : ℤ} {f : ℤ →₀ K} : f ∈ (Hi i : Submodule K (ℤ →₀ K)) ↔ f i = 0 := by
  simp [Hi, Finsupp.lapply_apply]

variable (K) in
/-- La región `Ω_I`: los vectores fuera de todos los hiperplanos `H_i`, `i ∈ I`. -/
def OmegaI (I : Finset ℤ) : Set (ℤ →₀ K) := {f | ∀ i ∈ I, f i ≠ 0}

/-- Un vector de `Ω_I` que además tiene coordenada no nula en `N ∉ I`. -/
noncomputable def testigo (I : Finset ℤ) (N : ℤ) : ℤ →₀ K :=
  Finsupp.single N 1 + ∑ i ∈ I, Finsupp.single i 1

theorem testigo_apply (I : Finset ℤ) (N j : ℤ) (hN : N ∉ I) :
    (testigo I N : ℤ →₀ K) j = (if j = N then 1 else 0) + if j ∈ I then 1 else 0 := by
  classical
  unfold testigo
  rw [Finsupp.add_apply, _root_.sum_apply]
  simp only [Finsupp.single_apply]
  rw [Finset.sum_ite_eq I j (fun _ => (1 : K))]

theorem testigo_mem (I : Finset ℤ) (N : ℤ) (hN : N ∉ I) : (testigo I N : ℤ →₀ K) ∈ OmegaI K I := by
  intro i hi
  have hiN : i ≠ N := fun e => hN (e ▸ hi)
  rw [testigo_apply I N i hN, if_neg hiN, if_pos hi]
  simp

theorem testigo_N (I : Finset ℤ) (N : ℤ) (hN : N ∉ I) : (testigo I N : ℤ →₀ K) N = 1 := by
  rw [testigo_apply I N N hN, if_pos rfl, if_neg hN]; simp

instance factOmegaI (I : Finset ℤ) : Fact (OmegaI K I).Nonempty := by
  obtain ⟨M, hM⟩ := I.bddAbove
  have hN : M + 1 ∉ I := fun h => by have := hM h; omega
  exact ⟨⟨_, testigo_mem I (M + 1) hN⟩⟩

/-! ## La traza en un hiperplano baja un nivel -/

theorem ventana_Hi {W : Submodule K (ℤ →₀ K)} {a b i : ℤ} (h : Ventana W a b) (ha : a ≤ i) :
    Ventana (W ⊓ Hi i) a b :=
  ⟨h.1, le_inf h.2.1 fun _ hf => mem_Hi.2 (apply_eq_zero_of_mem_S hf ha), inf_le_left.trans h.2.2⟩

theorem window_i {W : Submodule K (ℤ →₀ K)} {a b i : ℤ} (h : Ventana W a b) (ha : a ≤ i)
    {f : ℤ →₀ K} (hf : f ∈ W) (hfi : f i ≠ 0) : ∃ x ∈ W, x ∈ Wd K a b ∧ x i ≠ 0 := by
  rw [← decomp h] at hf
  obtain ⟨s, hs, x, hx, rfl⟩ := Submodule.mem_sup.1 hf
  have hs0 : s i = 0 := apply_eq_zero_of_mem_S hs ha
  refine ⟨x, hx.1, hx.2, ?_⟩
  simpa [hs0] using hfi

/-- Si `W ⊄ H_i`, la traza `W ∩ H_i` está un nivel abajo de `W`. -/
theorem dimRel_Hi {W : Submodule K (ℤ →₀ K)} {a b i : ℤ} (h : Ventana W a b) (ha : a ≤ i)
    {f : ℤ →₀ K} (hf : f ∈ W) (hfi : f i ≠ 0) : dimRel W = dimRel (W ⊓ Hi i) + 1 := by
  obtain ⟨x, hxW, hx, hx0⟩ := window_i h ha hf hfi
  have hv := ventana_Hi h ha
  obtain ⟨hv', hd⟩ := paso hv hx fun hm => hx0 (mem_Hi.1 (Submodule.mem_inf.1 hm).2)
  have e : W ⊓ Hi i ⊔ K ∙ x = W := by
    refine le_antisymm (sup_le inf_le_left ((Submodule.span_singleton_le_iff_mem _ _).2 hxW))
      fun w hw => ?_
    have hsplit : w = (w - (w i / x i) • x) + (w i / x i) • x := by abel
    rw [hsplit]
    refine Submodule.add_mem_sup (Submodule.mem_inf.2 ⟨sub_mem hw (Submodule.smul_mem _ _ hxW),
      mem_Hi.2 ?_⟩) (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self x))
    simp [div_mul_cancel₀ _ hx0]
  rw [show dimRel W = dimRel (W ⊓ Hi i ⊔ K ∙ x) by rw [e], hd]

/-- Agregar un vector fuera de `Y` a un `U ≤ Y` no cambia la intersección con `Y`. -/
theorem sup_span_inf {U Y : Submodule K (ℤ →₀ K)} {w : ℤ →₀ K} (hU : U ≤ Y) (hw : w ∉ Y) :
    (U ⊔ K ∙ w) ⊓ Y = U := by
  refine le_antisymm (fun v hv => ?_) (le_inf le_sup_left hU)
  obtain ⟨hv1, hv2⟩ := Submodule.mem_inf.1 hv
  obtain ⟨u, hu, y, hy, rfl⟩ := Submodule.mem_sup.1 hv1
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
  by_cases hc : c = 0
  · simpa [hc] using hu
  · exfalso
    have : c • w ∈ Y := by
      have := sub_mem hv2 (hU hu)
      simpa using this
    exact hw (by simpa [hc] using Y.smul_mem c⁻¹ this)

/-! ## La dirección común en `LinΩ` -/

variable {I : Finset ℤ}

namespace LinOmega

open scoped Classical in
/-- `d(C, X) = dimRel (C ∩ X) + ε`, con `ε = 0` si `C ∩ X` tiene un vector de `Ω` y `1` si no. -/
theorem dComun_omega (C X : LinOmega K (OmegaI K I)) :
    dComun C X = dimRel (C.1 ⊓ X.1) +
      if (∃ E : LinOmega K (OmegaI K I), E ≤ C ∧ E ≤ X) then 0 else 1 :=
  RedGraduada.dComun_eq_mu C X

theorem existe_iff (C X : LinOmega K (OmegaI K I)) :
    (∃ E : LinOmega K (OmegaI K I), E ≤ C ∧ E ≤ X) ↔ ∃ f ∈ C.1 ⊓ X.1, f ∈ OmegaI K I := by
  constructor
  · rintro ⟨E, hEC, hEX⟩
    obtain ⟨f, hf, hfΩ⟩ := E.2.2
    exact ⟨f, Submodule.mem_inf.2 ⟨le_def.1 hEC hf, le_def.1 hEX hf⟩, hfΩ⟩
  · rintro ⟨f, hf, hfΩ⟩
    exact ⟨⟨C.1 ⊓ X.1, conm_inf C X, f, hf, hfΩ⟩, show C.1 ⊓ X.1 ≤ C.1 from inf_le_left,
      show C.1 ⊓ X.1 ≤ X.1 from inf_le_right⟩

theorem delta_omega' (C : LinOmega K (OmegaI K I)) : δ C = dimRel C.1 := rfl

/-- Una ventana común con borde inferior debajo de `I`. -/
theorem ventana_comun (C D : LinOmega K (OmegaI K I)) :
    ∃ a b, (∀ i ∈ I, a ≤ i) ∧ Ventana C.1 a b ∧ Ventana D.1 a b := by
  obtain ⟨a, b, -, hC, hD⟩ := ventana2 C.2.1 D.2.1
  obtain ⟨c, hc⟩ := I.bddBelow
  exact ⟨min a c, b, fun i hi => (min_le_right _ _).trans (hc hi),
    hC.ext (min_le_left _ _) le_rfl, hD.ext (min_le_left _ _) le_rfl⟩

/-- Si todas las trazas de `C` son `T`, la dirección común de `C` con todo `X` es
`dimRel (T ∩ X) + 1`. -/
theorem dComun_traza (hI : I.Nonempty) (C X : LinOmega K (OmegaI K I))
    {T : Submodule K (ℤ →₀ K)} (hT : ∀ i ∈ I, C.1 ⊓ Hi i = T) :
    dComun C X = dimRel (T ⊓ X.1) + 1 := by
  classical
  obtain ⟨i₀, hi₀⟩ := hI
  obtain ⟨a, b, ha, hC, hX⟩ := ventana_comun C X
  rw [dComun_omega]
  by_cases h : ∃ E : LinOmega K (OmegaI K I), E ≤ C ∧ E ≤ X
  · rw [if_pos h, add_zero]
    obtain ⟨f, hf, hfΩ⟩ := (existe_iff C X).1 h
    have := dimRel_Hi (hC.inf hX) (ha i₀ hi₀) hf (hfΩ i₀ hi₀)
    rw [this, ← hT i₀ hi₀, inf_right_comm]
  · rw [if_neg h]
    have hsub : C.1 ⊓ X.1 ≤ T := by
      intro v hv
      by_contra hvT
      apply h
      refine (existe_iff C X).2 ⟨v, hv, fun i hi hvi => hvT ?_⟩
      rw [← hT i hi]
      exact Submodule.mem_inf.2 ⟨(Submodule.mem_inf.1 hv).1, mem_Hi.2 hvi⟩
    have hTC : T ≤ C.1 := by rw [← hT i₀ hi₀]; exact inf_le_left
    rw [show C.1 ⊓ X.1 = T ⊓ X.1 from
      le_antisymm (le_inf hsub inf_le_right) (inf_le_inf_right X.1 hTC)]

/-! ## Mismas trazas ⟹ paralelas por dirección -/

theorem paraleloDir_de_trazas (hI : I.Nonempty) {C D : LinOmega K (OmegaI K I)}
    (hδ : δ C = δ D) (hT : ∀ i ∈ I, C.1 ⊓ Hi i = D.1 ⊓ Hi i) : ParaleloDir C D := by
  by_cases e : C = D
  · subst e; exact paraleloDir_refl C
  obtain ⟨a, b, ha, hC, hD⟩ := ventana_comun C D
  have hδ' : dimRel C.1 = dimRel D.1 := hδ
  obtain ⟨f, hf, hfΩ⟩ := C.2.2
  -- `C ∩ D` está un nivel abajo de `C`
  have hCD : C.1 ⊓ D.1 < C.1 := lt_of_le_of_ne inf_le_left fun h => e (Subtype.ext
    (eq_of_le_dimRel hC hD (inf_eq_left.1 h) hδ'))
  have dCD := dimRel_lt (hC.inf hD) hC hCD
  -- cada traza es `C ∩ D`
  have traza_eq : ∀ i ∈ I, C.1 ⊓ Hi i = C.1 ⊓ D.1 := by
    intro i hi
    have hle : C.1 ⊓ Hi i ≤ C.1 ⊓ D.1 :=
      le_inf inf_le_left (by rw [hT i hi]; exact inf_le_left)
    have d1 := dimRel_Hi hC (ha i hi) hf (hfΩ i hi)
    exact eq_of_le_dimRel (ventana_Hi hC (ha i hi)) (hC.inf hD) hle
      (le_antisymm (dimRel_le (ventana_Hi hC (ha i hi)) (hC.inf hD) hle) (by omega))
  refine ⟨hδ, fun X => ?_⟩
  rw [dComun_traza hI C X traza_eq,
    dComun_traza hI D X (fun i hi => by rw [← hT i hi]; exact traza_eq i hi)]

/-! ## Paralelas por dirección ⟹ mismas trazas -/

theorem le_uno (p : Prop) [Decidable p] : (if p then (0 : ℤ) else 1) ≤ 1 := by
  split_ifs <;> omega

theorem trazas_comunes (hI : I.Nonempty) {C D : LinOmega K (OmegaI K I)} (h : ParaleloDir C D)
    (e : C ≠ D) : ∀ i ∈ I, C.1 ⊓ Hi i = C.1 ⊓ D.1 ∧ D.1 ⊓ Hi i = C.1 ⊓ D.1 := by
  classical
  obtain ⟨hδ, hX⟩ := h
  have hδ' : dimRel C.1 = dimRel D.1 := hδ
  obtain ⟨a₀, b₀, ha₀, hC₀, hD₀⟩ := ventana_comun C D
  -- testigo fuera de `C ⊔ D`
  obtain ⟨M, hM⟩ := I.bddAbove
  set N := max b₀ (M + 1) with hNdef
  have hNI : N ∉ I := fun h => by have := hM h; omega
  set w : ℤ →₀ K := testigo I N with hwdef
  have hwΩ : w ∈ OmegaI K I := testigo_mem I N hNI
  have hwS : w ∉ S K b₀ := fun h => by
    have := apply_eq_zero_of_mem_S h (le_max_left b₀ (M + 1))
    rw [testigo_N I N hNI] at this; exact one_ne_zero this
  have hwCD : w ∉ C.1 ⊔ D.1 := fun h => hwS (sup_le hC₀.2.2 hD₀.2.2 h)
  -- una ventana que contiene a `C`, `D` y `w`
  have hb : b₀ ≤ N + 1 := by omega
  have hC := hC₀.ext le_rfl hb
  have hD := hD₀.ext le_rfl hb
  have hw : w ∈ Wd K a₀ (N + 1) := by
    rw [Wd, mem_supported]
    intro j hj
    have hj' : w j ≠ 0 := Finsupp.mem_support_iff.1 hj
    rw [hwdef, testigo_apply I N j hNI] at hj'
    by_cases hjI : j ∈ I
    · have := hM hjI; have := ha₀ j hjI
      exact ⟨by omega, by omega⟩
    · rw [if_neg hjI] at hj'
      by_cases hNj : j = N
      · subst hNj; have := hC₀.1; exact ⟨by omega, by omega⟩
      · rw [if_neg hNj] at hj'; simp at hj'
  intro i hi
  have ha := ha₀ i hi
  obtain ⟨f, hf, hfΩ⟩ := C.2.2
  obtain ⟨g, hg, hgΩ⟩ := D.2.2
  -- con `X = C`: `C ∩ D` está un nivel abajo
  have h1 := hX C
  rw [dComun_omega C C, dComun_omega D C, if_pos ⟨C, le_rfl, le_rfl⟩, inf_idem,
    inf_comm D.1 C.1] at h1
  have hCD : C.1 ⊓ D.1 < C.1 := lt_of_le_of_ne inf_le_left fun h => e (Subtype.ext
    (eq_of_le_dimRel hC hD (inf_eq_left.1 h) hδ'))
  have dCD := dimRel_lt (hC.inf hD) hC hCD
  have hε := le_uno (∃ E : LinOmega K (OmegaI K I), E ≤ D ∧ E ≤ C)
  -- `C ∩ D ≤ H_i`
  have hTi : C.1 ⊓ D.1 ≤ Hi i := by
    by_contra hn
    obtain ⟨t, htT, htH⟩ := SetLike.not_le_iff_exists.1 hn
    have hti : t i ≠ 0 := fun h0 => htH (mem_Hi.2 h0)
    have hU := ventana_Hi hC ha
    have hwU : w ∉ C.1 ⊓ Hi i := fun h => hwCD (Submodule.mem_sup_left (Submodule.mem_inf.1 h).1)
    obtain ⟨hXv, -⟩ := paso hU hw hwU
    let X : LinOmega K (OmegaI K I) := ⟨C.1 ⊓ Hi i ⊔ K ∙ w, ⟨_, _, hXv⟩, w,
      Submodule.mem_sup_right (Submodule.mem_span_singleton_self w), hwΩ⟩
    have eC : X.1 ⊓ C.1 = C.1 ⊓ Hi i :=
      sup_span_inf inf_le_left fun h => hwCD (Submodule.mem_sup_left h)
    have eCD : X.1 ⊓ (C.1 ⊔ D.1) = C.1 ⊓ Hi i :=
      sup_span_inf (inf_le_left.trans le_sup_left) hwCD
    have eD : X.1 ⊓ D.1 = C.1 ⊓ D.1 ⊓ Hi i := by
      calc X.1 ⊓ D.1 = X.1 ⊓ (C.1 ⊔ D.1) ⊓ D.1 := by
            rw [inf_assoc, inf_eq_right.2 (le_sup_right : D.1 ≤ C.1 ⊔ D.1)]
        _ = C.1 ⊓ Hi i ⊓ D.1 := by rw [eCD]
        _ = C.1 ⊓ D.1 ⊓ Hi i := inf_right_comm _ _ _
    have nC : ¬ ∃ E : LinOmega K (OmegaI K I), E ≤ C ∧ E ≤ X := fun hE => by
      obtain ⟨v, hv, hvΩ⟩ := (existe_iff C X).1 hE
      rw [inf_comm, eC] at hv
      exact hvΩ i hi (mem_Hi.1 (Submodule.mem_inf.1 hv).2)
    have h2 := hX X
    rw [dComun_omega C X, dComun_omega D X, if_neg nC, inf_comm C.1, eC, inf_comm D.1, eD] at h2
    have dU := dimRel_Hi hC ha hf (hfΩ i hi)
    have dT := dimRel_Hi (hC.inf hD) ha htT hti
    have := le_uno (∃ E : LinOmega K (OmegaI K I), E ≤ D ∧ E ≤ X)
    omega
  have dU := dimRel_Hi hC ha hf (hfΩ i hi)
  have dV := dimRel_Hi hD ha hg (hgΩ i hi)
  constructor
  · exact (eq_of_le_dimRel (hC.inf hD) (ventana_Hi hC ha) (le_inf inf_le_left hTi)
      (by omega)).symm
  · exact (eq_of_le_dimRel (hC.inf hD) (ventana_Hi hD ha) (le_inf inf_le_right hTi)
      (by omega)).symm

/-- **Paralelas por dirección = mismo nivel y mismas trazas en los hiperplanos quitados.** -/
theorem paraleloDir_iff_trazas (hI : I.Nonempty) {C D : LinOmega K (OmegaI K I)} :
    ParaleloDir C D ↔ δ C = δ D ∧ ∀ i ∈ I, C.1 ⊓ Hi i = D.1 ⊓ Hi i := by
  constructor
  · intro h
    refine ⟨h.1, fun i hi => ?_⟩
    by_cases e : C = D
    · subst e; rfl
    · obtain ⟨h1, h2⟩ := trazas_comunes hI h e i hi
      rw [h1, h2]
  · rintro ⟨hδ, hT⟩
    exact paraleloDir_de_trazas hI hδ hT

end LinOmega

/-- `Ω_k` (hiperplanos `x₀ = 0, …, x_{k−1} = 0` quitados) es `Ω_I` con `I = {0, …, k − 1}`. -/
theorem omegaK_eq (k : ℤ) : OmegaK k = OmegaI ℚ (Finset.Ico 0 k) := by
  ext f
  simp only [OmegaK, OmegaI, Set.mem_setOf_eq, Finset.mem_Ico, and_imp]

/-- **La conjetura de las trazas, para todo `k ≥ 1`**: en `Ω_k`, dos objetos son paralelos por
dirección si y solo si tienen el mismo nivel y la misma traza en cada hiperplano quitado. -/
theorem paraleloDir_iff_trazas_K {k : ℤ} (hk : 1 ≤ k)
    {C D : LinOmega ℚ (OmegaI ℚ (Finset.Ico 0 k))} :
    ParaleloDir C D ↔ δ C = δ D ∧ ∀ i ∈ Finset.Ico 0 k, C.1 ⊓ Hi i = D.1 ⊓ Hi i :=
  LinOmega.paraleloDir_iff_trazas ⟨0, Finset.mem_Ico.2 ⟨le_rfl, by omega⟩⟩

end Sato

end Dimz
