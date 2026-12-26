import AnillosFondos.Unicidad

/-!
# Teorema fundamental de la geometría proyectiva, en la forma que se usa aquí

Un isomorfismo de orden entre los retículos de subespacios de `E` y `E'`, con `dim E ≥ 3`, viene de una
aplicación semilineal biyectiva (`semilineal`). La prueba sigue la de `AnillosFondos.anillo_de_orden`.
-/

set_option linter.unusedSectionVars false

namespace CongruenciaGlobal

open AnillosFondos Module
open Submodule hiding span_smul

variable {D D' V V' : Type*} [DivisionRing D] [DivisionRing D'] [AddCommGroup V] [AddCommGroup V']
  [Module D V] [Module D' V'] {e : Submodule D V ≃o Submodule D' V'}

/-- El isomorfismo de anillos de `anillo_de_orden`, con los coeficientes que le corresponden. -/
theorem anillo_par {x y z : V} (h : I3 D x y z) {x' y' : V'} (hx : e (D ∙ x) = D' ∙ x')
    (hy : Par e x x' y y') : ∃ F : D ≃+* D', ∀ a : D, a ≠ 0 → Par e x x' (a • y) (F a • y') := by
  classical
  obtain ⟨z', hz⟩ := Par.ex hx h.swap
  have hy0 : y' ≠ 0 := ne_im h.ny hy.1
  choose! σ hσ using fun (a : D) (ha : a ≠ 0) => Par.coef hx h hy ha
  choose! τ hτ using fun (a : D) (ha : a ≠ 0) => Par.coef hx h.swap hz ha
  have στ (a : D) (ha : a ≠ 0) : σ a = τ a := Par.comp hx h hy hz ha (hσ a ha) (hτ a ha)
  let f : D → D' := fun a => if a = 0 then 0 else σ a
  have f0 : f 0 = 0 := ite_eq_left rfl
  have fa {a : D} (ha : a ≠ 0) : f a = σ a := ite_eq_right ha
  have uni {a : D} (ha : a ≠ 0) {s : D'} (hs : Par e x x' (a • y) (s • y')) : f a = s := by
    rw [fa ha]
    exact smul_left_injective D' hy0 (Par.uniq hx (h.smul_y ha) (hσ a ha) hs)
  have fneg (a : D) : f (-a) = -f a := by
    by_cases ha : a = 0
    · subst ha; rw [neg_zero, f0, neg_zero]
    refine uni (neg_ne_zero.2 ha) ?_
    rw [neg_smul, neg_smul, fa ha]
    exact Par.neg hx (h.smul_y ha).swap (hσ a ha)
  let F : D →+* D' :=
    { toFun := f
      map_zero' := f0
      map_one' := uni one_ne_zero (by simpa using hy)
      map_add' := by
        intro a b
        by_cases ha : a = 0
        · subst ha; rw [zero_add, f0, zero_add]
        by_cases hb : b = 0
        · subst hb; rw [add_zero, f0, add_zero]
        by_cases hab : a + b = 0
        · obtain rfl : b = -a := (neg_eq_of_add_eq_zero_right hab).symm
          rw [hab, f0, fneg, add_neg_cancel]
        refine uni hab ?_
        have h1 : I3 D x (b • y) (-z) := by
          simpa using (h.smul_y hb).smul_z (neg_ne_zero.2 one_ne_zero)
        have h2 : I3 D x (a • y + z) (b • y + -z) := fun p q r E => by
          obtain ⟨e1, e2, e3⟩ := h p (q * a + r * b) (q - r) (by
            rw [← E]; simp only [smul_add, add_smul, sub_smul, mul_smul, smul_neg]; abel)
          have hqr : q = r := sub_eq_zero.1 e3
          subst hqr
          rw [← mul_add] at e2
          have := (mul_eq_zero.1 e2).resolve_right hab
          exact ⟨e1, this, this⟩
        have h3 := Par.add hx h2 (Par.add hx (h.smul_y ha) (hσ a ha) hz)
          (Par.add hx h1 (hσ b hb) (Par.neg hx h hz))
        rw [fa ha, fa hb]
        convert h3 using 1
        · rw [add_smul]; abel
        · rw [add_smul]; abel
      map_mul' := by
        intro a b
        by_cases ha : a = 0
        · subst ha; rw [zero_mul, f0, zero_mul]
        by_cases hb : b = 0
        · subst hb; rw [mul_zero, f0, mul_zero]
        refine uni (mul_ne_zero ha hb) ?_
        have h1 := h.smul_y hb
        obtain ⟨s, hs⟩ := Par.coef hx h1 (hσ b hb) ha
        have h2 := Par.comp hx h1 (hσ b hb) hz ha hs (hτ a ha)
        rw [fa ha, fa hb, στ a ha, ← h2, mul_smul, mul_smul]
        exact hs }
  refine ⟨RingEquiv.ofBijective F ⟨F.injective, fun c => ?_⟩, fun a ha => by
    show Par e x x' (a • y) (f a • y')
    rw [fa ha]; exact hσ a ha⟩
  by_cases hc : c = 0
  · exact ⟨0, by rw [hc]; exact f0⟩
  have hx0 := ne_im h.nx hx
  have J := h.im hx hy.1 hz.1
  have n1 : x' + c • y' ≠ 0 := fun E => one_ne_zero (J 1 c 0 (by simpa using E)).1
  obtain ⟨s, hs, es⟩ := gen e.symm n1
  have es' : e (D ∙ s) = D' ∙ (x' + c • y') := by rw [← es, e.apply_symm_apply]
  obtain ⟨a, b, hab⟩ := mem2.1 ((mem2_im hx hy.1 es').1 (mem2.2 ⟨1, c, by simp⟩))
  have ha : a ≠ 0 := by
    rintro rfl
    obtain ⟨d, hd⟩ := mem_span_singleton.1 ((mem1_im hy.1 es').2
      (mem_span_singleton.2 ⟨b, by simpa using hab⟩))
    exact one_ne_zero (J 1 (c - d) 0 (by rw [sub_smul, hd]; modu)).1
  have hb : b ≠ 0 := by
    rintro rfl
    obtain ⟨d, hd⟩ := mem_span_singleton.1 ((mem1_im hx es').2
      (mem_span_singleton.2 ⟨a, by simpa using hab⟩))
    exact hc (J (1 - d) c 0 (by rw [sub_smul, hd]; modu)).2.1
  have hab0 : a⁻¹ * b ≠ 0 := mul_ne_zero (inv_ne_zero ha) hb
  refine ⟨a⁻¹ * b, uni hab0 ⟨?_, ?_⟩⟩
  · rw [span_smul hab0, span_smul hc, hy.1]
  · have : x + (a⁻¹ * b) • y = a⁻¹ • s := by
      rw [← hab, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ ha, one_smul]
    rw [this, span_smul (inv_ne_zero ha), es']


theorem i3_de_base {ι : Type*} (b : Basis ι D V) {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    I3 D (b i) (b j) (b k) := by
  intro p q r E
  have h1 := DFunLike.congr_fun (congrArg b.repr E) i
  have h2 := DFunLike.congr_fun (congrArg b.repr E) j
  have h3 := DFunLike.congr_fun (congrArg b.repr E) k
  simp [hij, hik, hjk, hij.symm, hik.symm, hjk.symm] at h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-- **Teorema fundamental.** -/
theorem semilineal {n : ℕ} (hn : 3 ≤ n) (b : Basis (Fin n) D V) (e : Submodule D V ≃o Submodule D' V') :
    ∃ (F : D ≃+* D') (f : V → V'), (∀ u v, f (u + v) = f u + f v) ∧ (∀ (a : D) v, f (a • v) = F a • f v) ∧
      Function.Bijective f ∧ ∀ v, e (D ∙ v) = D' ∙ f v := by
  classical
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let i2 : Fin n := ⟨2, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1]
  have h02 : i0 ≠ i2 := by simp [i0, i2]
  have h12 : i1 ≠ i2 := by simp [i1, i2]
  have H := i3_de_base b h01 h02 h12
  obtain ⟨x', -, hx⟩ := gen e H.nx
  have otro : ∀ i, i ≠ i0 → ∃ k, k ≠ i0 ∧ k ≠ i := fun i hi => by
    by_cases h : i = i1
    · exact ⟨i2, h02.symm, by rw [h]; exact h12.symm⟩
    · exact ⟨i1, h01.symm, fun e => h e.symm⟩
  have ex : ∀ i, i ≠ i0 → ∃ y', Par e (b i0) x' (b i) y' := fun i hi => by
    obtain ⟨k, k0, ki⟩ := otro i hi
    exact Par.ex hx (i3_de_base b hi.symm k0.symm ki.symm)
  choose! y hy using ex
  obtain ⟨F, hF⟩ := anillo_par H hx (hy i1 h01.symm)
  have hFi : ∀ i, i ≠ i0 → ∀ a : D, a ≠ 0 → Par e (b i0) x' (a • b i) (F a • y i) := by
    intro i hi a ha
    by_cases h : i = i1
    · subst h; exact hF a ha
    have h3 := i3_de_base b h01 hi.symm (Ne.symm h)
    obtain ⟨s, hs⟩ := Par.coef hx h3.swap (hy i hi) ha
    rwa [Par.comp hx h3 (hy i1 h01.symm) (hy i hi) ha (hF a ha) hs]
  let w : Fin n → V' := fun i => if i = i0 then x' else y i
  have w0 : w i0 = x' := ite_eq_left rfl
  have wi : ∀ {i}, i ≠ i0 → w i = y i := fun hi => ite_eq_right hi
  let f : V → V' := fun v => ∑ i, F (b.repr v i) • w i
  have fadd : ∀ u v, f (u + v) = f u + f v := fun u v => by
    simp only [f, map_add, add_apply, add_smul, Finset.sum_add_distrib]
  have fsmul : ∀ (a : D) v, f (a • v) = F a • f v := fun a v => by
    simp only [f, map_smul, smul_apply, smul_eq_mul, map_mul, mul_smul, Finset.smul_sum]
  -- vectores sin componente en `b i0`
  have key : ∀ s : Finset (Fin n), i0 ∉ s → ∀ c : Fin n → D, ∑ i ∈ s, c i • b i ≠ 0 →
      Par e (b i0) x' (∑ i ∈ s, c i • b i) (∑ i ∈ s, F (c i) • w i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _ c h; exact absurd (by simp) h
    | insert i s his ih =>
      intro hs c h
      have hi : i ≠ i0 := fun e => hs (by rw [e]; exact Finset.mem_insert_self _ _)
      have hs' : i0 ∉ s := fun e => hs (Finset.mem_insert_of_mem e)
      rw [Finset.sum_insert his] at h ⊢
      rw [Finset.sum_insert his]
      by_cases hc : c i = 0
      · rw [hc, zero_smul, zero_add] at h ⊢
        rw [map_zero, zero_smul, zero_add]
        exact ih hs' c h
      by_cases hr : ∑ i ∈ s, c i • b i = 0
      · have hz : ∀ j ∈ s, c j = 0 := linearIndependent_iff'.1 b.linearIndependent s c hr
        have : ∑ j ∈ s, F (c j) • w j = 0 := Finset.sum_eq_zero fun j hj => by rw [hz j hj]; simp
        rw [hr, this, add_zero, add_zero, wi hi]
        exact hFi i hi _ hc
      have hI : I3 D (b i0) (c i • b i) (∑ i ∈ s, c i • b i) := by
        intro p q r E
        have e0 : ∑ j ∈ insert i0 (insert i s), (if j = i0 then p else if j = i then q * c i else r * c j) • b j
            = 0 := by
          rw [Finset.sum_insert hs, Finset.sum_insert his, ← E, add_assoc]
          refine congrArg₂ (· + ·) (by simp) (congrArg₂ (· + ·) (by simp [hi, mul_smul]) ?_)
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun j hj => ?_
          have h1 : j ≠ i0 := fun e => hs' (e ▸ hj)
          have h2 : j ≠ i := fun e => his (e ▸ hj)
          simp [h1, h2, mul_smul]
        have hz := linearIndependent_iff'.1 b.linearIndependent _ _ e0
        have a1 := hz i0 (Finset.mem_insert_self _ _)
        have a2 := hz i (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
        simp only [ite_true, hi, ite_false] at a1 a2
        refine ⟨a1, (mul_eq_zero.1 a2).resolve_right hc, ?_⟩
        by_contra hr0
        apply hr
        refine Finset.sum_eq_zero fun j hj => ?_
        have a3 := hz j (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hj))
        have h1 : j ≠ i0 := fun e => hs' (e ▸ hj)
        have h2 : j ≠ i := fun e => his (e ▸ hj)
        simp only [h1, h2, ite_false] at a3
        rw [(mul_eq_zero.1 a3).resolve_left hr0, zero_smul]
      rw [wi hi]
      exact Par.add hx hI (hFi i hi _ hc) (ih hs' c hr)
  have fx : f (b i0) = x' := by
    simp only [f, Basis.repr_self]
    rw [Finset.sum_eq_single i0 (fun j _ hj => by simp [hj.symm]) (by simp)]
    simp [w0]
  have sin0 : ∀ v, b.repr v i0 = 0 → v ≠ 0 → Par e (b i0) x' v (f v) := by
    intro v h0 hv
    have e1 : ∑ i ∈ Finset.univ.erase i0, b.repr v i • b i = v := by
      conv_rhs => rw [← b.sum_repr v, ← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
      rw [h0, zero_smul, zero_add]
    have e2 : ∑ i ∈ Finset.univ.erase i0, F (b.repr v i) • w i = f v := by
      show _ = ∑ i, _
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0), h0, map_zero, zero_smul, zero_add]
    have := key _ (Finset.notMem_erase _ _) (fun i => b.repr v i) (by rw [e1]; exact hv)
    rwa [e1, e2] at this
  have punto : ∀ v, e (D ∙ v) = D' ∙ f v := by
    intro v
    by_cases hv : v = 0
    · subst hv
      have : f 0 = 0 := by simp [f]
      rw [this, span_zero_singleton, span_zero_singleton]; exact map_bot e
    by_cases h0 : b.repr v i0 = 0
    · exact (sin0 v h0 hv).1
    set a := b.repr v i0
    set u := a⁻¹ • v - b i0 with hu
    have ev : v = a • (b i0 + u) := by rw [hu, add_sub_cancel, smul_smul, mul_inv_cancel₀ h0, one_smul]
    have u0 : b.repr u i0 = 0 := by
      rw [hu, map_sub, map_smul, sub_apply, smul_apply]; simp [a, h0]
    have : e (D ∙ (b i0 + u)) = D' ∙ f (b i0 + u) := by
      by_cases hu0 : u = 0
      · rw [hu0, add_zero, fx]; exact hx
      · rw [fadd, fx]; exact (sin0 u u0 hu0).2
    rw [ev, fsmul, span_smul h0, span_smul (by simpa using h0), this]
  have inj0 : ∀ v, f v = 0 → v = 0 := fun v h => by
    have := punto v
    rw [h, span_zero_singleton, ← map_bot e] at this
    exact span_singleton_eq_bot.1 (e.injective this)
  refine ⟨F, f, fadd, fsmul, ⟨fun u v h => ?_, fun t => ?_⟩, punto⟩
  · have h1 := fadd (u - v) v
    rw [sub_add_cancel, h] at h1
    exact sub_eq_zero.1 (inj0 _ (by simpa using h1.symm))
  · by_cases ht : t = 0
    · exact ⟨0, by rw [ht]; simp [f]⟩
    obtain ⟨s, hs, es⟩ := gen e.symm ht
    have e1 : D' ∙ t = D' ∙ f s := by rw [← punto, ← es, e.apply_symm_apply]
    obtain ⟨c, hc⟩ := mem_span_singleton.1 (e1 ▸ mem_span_singleton_self t : t ∈ D' ∙ f s)
    exact ⟨F.symm c • s, by rw [fsmul, F.apply_symm_apply, hc]⟩

end CongruenciaGlobal
