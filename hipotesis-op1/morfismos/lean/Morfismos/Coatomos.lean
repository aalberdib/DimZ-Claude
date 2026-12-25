import Morfismos.Paralelas
import Morfismos.Lineal
import NoEuclidiana.Omega

/-!
# No basta mirar el nivel de `C` y `D` para decidir `C ∥ D`

En `LinΩ`, con `Ω` los vectores fuera de `S_{a+2} ∪ (S_a + ⟨e_{a+3}⟩)`, sean `C = S_{a+3}`,
`D = S_{a+2} + ⟨e_{a+3}⟩` y `E = S_{a+4}`. `C` y `D` son no secantes, todo `X u E` del mismo nivel
corta a `C` si y solo si corta a `D`, y sin embargo `C ∦ D`: la «recta» `S_a + ⟨e_{a+2}, e_{a+3}⟩`,
un nivel más abajo, corta a `C` y no a `D`. Pasa para todo `a ∈ ℤ`.
-/

set_option linter.style.show false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace Dimz.Morfismos

open Conglomerado EstructuraConglomerado Sato Finsupp

variable {K : Type*} [Field K]

theorem S_suma (n : ℤ) : S K (n + 1) = S K n ⊔ Submodule.span K {single n (1 : K)} := by
  refine le_antisymm (fun x hx => ?_) (sup_le (S_mono (by omega))
    ((Submodule.span_singleton_le_iff_mem _ _).2 (single_mem_supported K _ (show n < n + 1 by omega))))
  have h : x - x n • single n (1 : K) ∈ S K n := (mem_supported K _).2 fun i hi => by
    have hi' := Finsupp.mem_support_iff.1 hi
    have hne : i ≠ n := fun e => hi' (by subst e; simp)
    have hx' : x i ≠ 0 := fun q => hi' (by
      rw [Finsupp.sub_apply, Finsupp.smul_apply, single_eq_of_ne hne, q]; simp)
    have : i < n + 1 := (mem_supported K x).1 hx (Finsupp.mem_support_iff.2 hx')
    show i < n
    omega
  have := Submodule.add_mem_sup h (Submodule.smul_mem _ (x n)
    (Submodule.mem_span_singleton_self (single n (1 : K))))
  rwa [sub_add_cancel] at this

theorem no_S (n i : ℤ) (h : n ≤ i) : single i (1 : K) ∉ S K n := fun q => by
  have : i < n := (mem_supported K _).1 q (by simp)
  omega

/-- `S_n + ⟨e_i⟩`. -/
noncomputable def Se (n i : ℤ) : Submodule K (ℤ →₀ K) := S K n ⊔ Submodule.span K {single i (1 : K)}

theorem e_Se (n i : ℤ) : single i (1 : K) ∈ Se (K := K) n i :=
  Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)

theorem Se_le (n i m : ℤ) (h : n ≤ m) (hi : i < m) : Se (K := K) n i ≤ S K m :=
  sup_le (S_mono h) ((Submodule.span_singleton_le_iff_mem _ _).2 (single_mem_supported K _ hi))

theorem Se_dim (n i : ℤ) (h : n ≤ i) : dimRel (Se (K := K) n i) = n + 1 := by
  rw [Se, paso_libre ⟨n, n, le_rfl, le_rfl, le_rfl⟩ (no_S n i h), dimRel_S]

theorem Se_conm (n i : ℤ) (h : n ≤ i) : Conm (Se (K := K) n i) :=
  ⟨n, i + 1, by omega, le_sup_left, Se_le n i _ (by omega) (by omega)⟩

theorem S_conm (n : ℤ) : Conm (S K n) := ⟨n, n, le_rfl, le_rfl, le_rfl⟩

/-- `x ∈ S_n + ⟨e_i⟩` y `x_i = 0` da `x ∈ S_n`. -/
theorem Se_cero {n i : ℤ} (h : n ≤ i) {x : ℤ →₀ K} (hx : x ∈ Se n i) (h0 : x i = 0) : x ∈ S K n := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hb
  have ai : a i = 0 := by
    by_contra k
    have : i < n := (mem_supported K a).1 ha (Finsupp.mem_support_iff.2 k)
    omega
  have : c = 0 := by simpa [ai] using h0
  rw [this, zero_smul, add_zero]; exact ha

variable (K) in
/-- La región visible. -/
def Om (a : ℤ) : Set (ℤ →₀ K) := {x | x ∉ S K (a + 2) ∧ x ∉ Se (K := K) a (a + 3)}

theorem e2_Om (a : ℤ) : single (a + 2) (1 : K) ∈ Om K a := by
  refine ⟨no_S _ _ le_rfl, fun h => ?_⟩
  exact no_S a (a + 2) (by omega) (Se_cero (by omega) h (single_eq_of_ne (by omega)))

instance (a : ℤ) : Fact (Om K a).Nonempty := ⟨⟨_, e2_Om a⟩⟩

theorem omega_m {Ω : Set (ℤ →₀ K)} [Fact Ω.Nonempty] (A B : LinOmega K Ω) :
    mExiste A B ↔ ∃ x ∈ A.1 ⊓ B.1, x ∈ Ω := by
  rw [RedGraduada.mExiste_iff]
  constructor
  · rintro ⟨E, h1, h2⟩
    obtain ⟨x, hx, hΩ⟩ := E.2.2
    exact ⟨x, Submodule.mem_inf.2 ⟨h1 hx, h2 hx⟩, hΩ⟩
  · rintro ⟨x, hx, hΩ⟩
    exact ⟨⟨A.1 ⊓ B.1, LinOmega.conm_inf A B, x, hx, hΩ⟩, show A.1 ⊓ B.1 ≤ A.1 from inf_le_left,
      show A.1 ⊓ B.1 ≤ B.1 from inf_le_right⟩

theorem eq_de_dim {W W' : Submodule K (ℤ →₀ K)} (h : Conm W) (h' : Conm W') (hle : W ≤ W')
    (hd : dimRel W = dimRel W') : W = W' := by
  by_contra hne
  obtain ⟨a, b, -, h1, h2⟩ := ventana2 h h'
  have := dimRel_lt h1 h2 (lt_of_le_of_ne hle hne)
  omega

/-- Un subespacio dentro de la unión de otros dos está dentro de uno. -/
theorem en_uno {W A B : Submodule K (ℤ →₀ K)} (h : ∀ x ∈ W, x ∈ A ∨ x ∈ B) : W ≤ A ∨ W ≤ B := by
  by_contra hn
  push Not at hn
  obtain ⟨x, hx, hxA⟩ := Set.not_subset.1 hn.1
  obtain ⟨y, hy, hyB⟩ := Set.not_subset.1 hn.2
  have xB := (h x hx).resolve_left hxA
  have yA := (h y hy).resolve_right hyB
  rcases h (x + y) (add_mem hx hy) with k | k
  · exact hxA (by have := sub_mem k yA; rwa [add_sub_cancel_right] at this)
  · exact hyB (by have := sub_mem k xB; rwa [add_sub_cancel_left] at this)

section Ejemplo
variable (a : ℤ)

noncomputable def coC : LinOmega K (Om K a) :=
  ⟨S K (a + 3), S_conm _, _, single_mem_supported K _ (show a + 2 < a + 3 by omega), e2_Om a⟩

theorem e23_Om : single (a + 1) (1 : K) + single (a + 3) 1 ∈ Om K a := by
  have v3 : (single (a + 1) (1 : K) + single (a + 3) 1 : ℤ →₀ K) (a + 3) = 1 := by
    rw [Finsupp.add_apply, single_eq_of_ne (by omega)]; simp
  have v1 : (single (a + 1) (1 : K) + single (a + 3) 1 : ℤ →₀ K) (a + 1) = 1 := by
    rw [Finsupp.add_apply, single_eq_of_ne (show a + 1 ≠ a + 3 by omega)]; simp
  constructor
  · intro h
    have : a + 3 < a + 2 := (mem_supported K _).1 h (Finsupp.mem_support_iff.2 (by
      rw [v3]; exact one_ne_zero))
    omega
  · intro h
    have k := sub_mem h (e_Se (K := K) a (a + 3))
    rw [add_sub_cancel_right] at k
    exact no_S a (a + 1) (by omega) (Se_cero (by omega) k (single_eq_of_ne (by omega)))

noncomputable def coD : LinOmega K (Om K a) :=
  ⟨Se (a + 2) (a + 3), Se_conm _ _ (by omega), _, add_mem
    (Submodule.mem_sup_left (single_mem_supported K _ (show a + 1 < a + 2 by omega)))
    (e_Se (a + 2) (a + 3)), e23_Om a⟩

/-- La recta por el punto ideal `e_{a+3}` y el punto `e_{a+2}` de `C`. -/
noncomputable def coX : LinOmega K (Om K a) :=
  ⟨Se a (a + 2) ⊔ Submodule.span K {single (a + 3) (1 : K)},
    ⟨a, a + 4, by omega, le_sup_left.trans le_sup_left, sup_le (Se_le _ _ _ (by omega) (by omega))
      ((Submodule.span_singleton_le_iff_mem _ _).2 (single_mem_supported K _ (show a + 3 < a + 4 by omega)))⟩,
    _, Submodule.mem_sup_left (e_Se a (a + 2)), e2_Om a⟩

theorem CinfD : S K (a + 3) ⊓ Se (a + 2) (a + 3) = S K (a + 2) := by
  refine le_antisymm (fun x hx => ?_) (le_inf (S_mono (by omega)) le_sup_left)
  obtain ⟨h1, h2⟩ := Submodule.mem_inf.1 hx
  refine Se_cero (by omega) h2 ?_
  by_contra k
  have : a + 3 < a + 3 := (mem_supported K x).1 h1 (Finsupp.mem_support_iff.2 k)
  omega

theorem CsupD : S K (a + 3) ⊔ Se (a + 2) (a + 3) = S K (a + 4) := by
  rw [show a + 4 = (a + 3) + 1 by ring, S_suma (a + 3), Se, ← sup_assoc (S K (a + 3)),
    sup_eq_left.2 (S_mono (K := K) (show a + 2 ≤ a + 3 by omega))]

theorem co_no_secantes : ParaleloO (coC (K := K) a) (coD a) := by
  have hd : δ (coC (K := K) a) = a + 3 := dimRel_S (K := K) _
  have hd' : δ (coD (K := K) a) = a + 3 := by
    show dimRel (Se (K := K) (a + 2) (a + 3)) = _
    rw [Se_dim _ _ (by omega)]; ring
  refine ⟨by rw [hd, hd'], Or.inr ⟨fun h => ?_, ?_⟩⟩
  · obtain ⟨x, hx, hΩ⟩ := (omega_m _ _).1 h
    have hx' : x ∈ S K (a + 3) ⊓ Se (K := K) (a + 2) (a + 3) := hx
    rw [CinfD] at hx'
    exact hΩ.1 hx'
  · have h1 : (coC (K := K) a) ⊔ coD a ≤ coC a ⇧ coD a :=
      sup_le (RedGraduada.u_iff.1 (prop29bO _ _).1) (RedGraduada.u_iff.1 (prop29bO _ _).2)
    have h2 : (coC (K := K) a) ⇧ coD a ≤ coC a ⊔ coD a := RedGraduada.u_iff.1
      (prop34aO (RedGraduada.u_iff.2 le_sup_left) (RedGraduada.u_iff.2 le_sup_right))
    have e : (coC (K := K) a) ⇧ coD a = coC a ⊔ coD a := le_antisymm h2 h1
    rw [← (arriba_specO _ _).1, e, hd]
    show dimRel (S K (a + 3) ⊔ Se (K := K) (a + 2) (a + 3)) = _
    rw [CsupD, dimRel_S]; ring

/-- **En el nivel de `C` y `D` no se ve diferencia.** -/
theorem co_coatomos (X : LinOmega K (Om K a)) (hX : X.1 ≤ S K (a + 4)) (hd : δ X = a + 3)
    (h1 : X ≠ coC a) (h2 : X ≠ coD a) : mExiste X (coC a) ↔ mExiste X (coD a) := by
  have hd' : dimRel X.1 = a + 3 := hd
  -- la intersección con cada uno tiene dimensión `a + 2`
  have dim : ∀ Y : LinOmega K (Om K a), Y.1 ≤ S K (a + 4) → dimRel Y.1 = a + 3 → X ≠ Y →
      dimRel (X.1 ⊓ Y.1) = a + 2 := fun Y hY hdY hne => by
    obtain ⟨c, d, -, v1, v2⟩ := ventana2 X.2.1 Y.2.1
    have m := dimRel_modular v1 v2
    have s1 : X.1 ⊔ Y.1 ≤ S K (a + 4) := sup_le hX hY
    obtain ⟨c', d', -, w1, w2⟩ := ventana2 ⟨c, d, v1.sup v2⟩ (S_conm (K := K) (a + 4))
    have s2 := dimRel_le w1 w2 s1
    rw [dimRel_S] at s2
    have s3 : dimRel X.1 < dimRel (X.1 ⊔ Y.1) := dimRel_lt v1 (v1.sup v2)
      (lt_of_le_of_ne le_sup_left fun e => hne (Subtype.ext
        (eq_de_dim Y.2.1 X.2.1 (e ▸ le_sup_right) (by rw [hd', hdY])).symm))
    omega
  have dC := dim (coC a) (S_mono (by omega)) (dimRel_S _) h1
  have dD := dim (coD a) (Se_le _ _ _ (by omega) (by omega)) (by
    show dimRel (Se (K := K) (a + 2) (a + 3)) = _
    rw [Se_dim _ _ (by omega)]; ring) h2
  -- sin `m` si y solo si contiene a `S_{a+2}`
  have k1 : ¬ mExiste X (coC a) → S K (a + 2) ≤ X.1 := fun h => by
    have hsub : X.1 ⊓ (coC (K := K) a).1 ≤ S K (a + 2) := fun x hx => by
      by_contra n1
      refine h ((omega_m _ _).2 ⟨x, hx, n1, fun q => n1 ?_⟩)
      refine S_mono (by omega) (Se_cero (n := a) (i := a + 3) (by omega) q ?_)
      by_contra k
      have : a + 3 < a + 3 := (mem_supported K x).1 (Submodule.mem_inf.1 hx).2
        (Finsupp.mem_support_iff.2 k)
      omega
    have := eq_de_dim (LinOmega.conm_inf X (coC a)) (S_conm _) hsub (by rw [dC, dimRel_S])
    rw [← this]; exact inf_le_left
  have k2 : ¬ mExiste X (coD a) → S K (a + 2) ≤ X.1 := fun h => by
    have hsub : ∀ x ∈ X.1 ⊓ (coD (K := K) a).1, x ∈ S K (a + 2) ∨ x ∈ Se (K := K) a (a + 3) :=
      fun x hx => by
        by_contra n1
        push Not at n1
        exact h ((omega_m _ _).2 ⟨x, hx, n1.1, n1.2⟩)
    rcases en_uno hsub with q | q
    · have := eq_de_dim (LinOmega.conm_inf X (coD a)) (S_conm _) q (by rw [dD, dimRel_S])
      rw [← this]; exact inf_le_left
    · obtain ⟨c, d, -, v1, v2⟩ := ventana2 (LinOmega.conm_inf X (coD a)) (Se_conm (K := K) a (a + 3) (by omega))
      have := dimRel_le v1 v2 q
      rw [dD, Se_dim _ _ (by omega)] at this
      omega
  have r1 : S K (a + 2) ≤ X.1 → ¬ mExiste X (coC a) := fun h q => by
    obtain ⟨x, hx, hΩ⟩ := (omega_m _ _).1 q
    have := eq_de_dim (S_conm _) (LinOmega.conm_inf X (coC a)) (le_inf h (S_mono (by omega)))
      (by rw [dC, dimRel_S])
    exact hΩ.1 (this ▸ hx)
  have r2 : S K (a + 2) ≤ X.1 → ¬ mExiste X (coD a) := fun h q => by
    obtain ⟨x, hx, hΩ⟩ := (omega_m _ _).1 q
    have := eq_de_dim (S_conm _) (LinOmega.conm_inf X (coD a)) (le_inf h le_sup_left)
      (by rw [dD, dimRel_S])
    exact hΩ.1 (this ▸ hx)
  exact ⟨fun h => by_contra fun q => r1 (k2 q) h, fun h => by_contra fun q => r2 (k1 q) h⟩

/-- La recta `coX` es testigo, así que `C ∦ D`. -/
theorem co_no_paralelas : Testigo (coC (K := K) a) (coD a) (coX a) ∧
    δ (coX (K := K) a) = a + 2 ∧ ¬ ParaleloDir (coC (K := K) a) (coD a) := by
  have hp := co_no_secantes (K := K) a
  have n3 : single (a + 3) (1 : K) ∉ S K (a + 3) := no_S _ _ le_rfl
  have hw : Testigo (coC (K := K) a) (coD a) (coX a) := by
    refine ⟨?_, fun h => ?_, ?_, fun h => ?_⟩
    · have h1 : (coC (K := K) a) ⊔ coD a ≤ coC a ⇧ coD a :=
        sup_le (RedGraduada.u_iff.1 (prop29bO _ _).1) (RedGraduada.u_iff.1 (prop29bO _ _).2)
      have h2 : coX (K := K) a ≤ coC a ⊔ coD a := by
        show (coX (K := K) a).1 ≤ S K (a + 3) ⊔ Se (a + 2) (a + 3)
        rw [CsupD]
        exact sup_le (Se_le _ _ _ (by omega) (by omega)) ((Submodule.span_singleton_le_iff_mem _ _).2
          (single_mem_supported K _ (show a + 3 < a + 4 by omega)))
      exact RedGraduada.u_iff.2 (h2.trans h1)
    · have h' : coX (K := K) a ≤ coC a := RedGraduada.u_iff.1 h
      exact n3 (h' (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)))
    · exact (omega_m _ _).2 ⟨_, Submodule.mem_inf.2 ⟨Submodule.mem_sup_left (e_Se a (a + 2)),
        single_mem_supported K _ (show a + 2 < a + 3 by omega)⟩, e2_Om a⟩
    · obtain ⟨x, hx, hΩ⟩ := (omega_m _ _).1 h
      obtain ⟨x1, x2⟩ := Submodule.mem_inf.1 hx
      obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 x1
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
      -- la coordenada `a + 2` es nula en `D`
      have q2 : ∀ w ∈ Se (K := K) (a + 2) (a + 3), w (a + 2) = 0 := fun w hw => by
        have : Se (K := K) (a + 2) (a + 3) ≤ LinearMap.ker (Finsupp.lapply (R := K) (M := K) (a + 2)) := by
          refine sup_le (fun v hv => ?_) ((Submodule.span_singleton_le_iff_mem _ _).2 ?_)
          · show v (a + 2) = 0
            by_contra k
            have : a + 2 < a + 2 := (mem_supported K v).1 hv (Finsupp.mem_support_iff.2 k)
            omega
          · show (single (a + 3) (1 : K)) (a + 2) = 0
            exact single_eq_of_ne (by omega)
        exact this hw
      have y0 : y (a + 2) = 0 := by
        have := q2 _ x2
        rwa [Finsupp.add_apply, Finsupp.smul_apply, single_eq_of_ne (show a + 2 ≠ a + 3 by omega),
          smul_zero, add_zero] at this
      exact hΩ.2 (Submodule.add_mem_sup (Se_cero (by omega) hy y0)
        (Submodule.smul_mem _ c (Submodule.mem_span_singleton_self _)))
  refine ⟨hw, ?_, fun h => ?_⟩
  · show dimRel (Se (K := K) a (a + 2) ⊔ Submodule.span K {single (a + 3) (1 : K)}) = _
    rw [paso_libre (Se_conm _ _ (by omega)) (fun h => n3 (Se_le a (a + 2) (a + 3) (by omega) (by omega) h)),
      Se_dim _ _ (by omega)]; ring
  · refine ((paraleloDir_iff_testigo hp fun e => ?_).1 h).1 _ hw
    have : coC (K := K) a = coD a := RedGraduada.cong_iff.1 e
    have q : single (a + 3) (1 : K) ∈ (coC (K := K) a).1 := this ▸ e_Se (a + 2) (a + 3)
    exact n3 q

end Ejemplo

end Dimz.Morfismos
