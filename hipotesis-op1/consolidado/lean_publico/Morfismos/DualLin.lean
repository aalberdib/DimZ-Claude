import Morfismos.Lineal

/-!
# La dualidad en `Lin K`

Con la forma `b(e_i, e_j) = 1` si `i + j = −1` y `0` si no, `W ↦ W^⊥` es un antiisomorfismo de
`Lin K`: invierte `u` y `t`, `δ(W^⊥) = −δW`, `W^⊥⊥ = W`, `S_n^⊥ = S_{−n}`, y cambia `⇧` por `⇩`.
En la ventana `[S_{−n}, S_n]` es la dualidad usual de `K^{2n}`.
-/

set_option linter.style.show false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Dimz.Morfismos

open Conglomerado EstructuraConglomerado Sato Finsupp

variable {K : Type*} [Field K]

/-- La forma `b(v, w) = Σ v_i · w_{−1−i}`. -/
noncomputable def forma : (ℤ →₀ K) →ₗ[K] (ℤ →₀ K) →ₗ[K] K :=
  Finsupp.lsum K fun i => LinearMap.toSpanSingleton K _ (Finsupp.lapply (-1 - i))

theorem forma_single (i : ℤ) (a : K) (w : ℤ →₀ K) : forma (single i a) w = a * w (-1 - i) := by
  simp only [forma, lsum_single, LinearMap.toSpanSingleton_apply, LinearMap.smul_apply, smul_eq_mul]
  rfl

theorem forma_sim (v w : ℤ →₀ K) : forma v w = forma w v := by
  have h : (forma (K := K)) = (forma (K := K)).flip := by
    ext i j
    simp only [LinearMap.comp_apply, lsingle_apply, LinearMap.flip_apply, forma_single, one_mul]
    by_cases h : i + j = -1
    · rw [show -1 - i = j by omega, show -1 - j = i by omega]; simp
    · rw [single_eq_of_ne (by omega), single_eq_of_ne (by omega)]
  exact congrArg (fun f => f v w) h

/-- `W^⊥`. -/
def perpS (W : Submodule K (ℤ →₀ K)) : Submodule K (ℤ →₀ K) where
  carrier := {v | ∀ w ∈ W, forma v w = 0}
  add_mem' h h' w hw := by rw [map_add, LinearMap.add_apply, h w hw, h' w hw, add_zero]
  zero_mem' w _ := by simp
  smul_mem' a v h w hw := by rw [map_smul, LinearMap.smul_apply, h w hw, smul_zero]

theorem mem_perpS {W : Submodule K (ℤ →₀ K)} {v : ℤ →₀ K} : v ∈ perpS W ↔ ∀ w ∈ W, forma v w = 0 :=
  Iff.rfl

theorem perpS_anti {W W' : Submodule K (ℤ →₀ K)} (h : W ≤ W') : perpS W' ≤ perpS W :=
  fun _ hv w hw => hv w (h hw)

/-- `S_n^⊥ = S_{−n}`. -/
theorem perpS_S (n : ℤ) : perpS (S K n) = S K (-n) := by
  ext v
  constructor
  · intro h
    rw [S, mem_supported]
    intro i hi
    by_contra hn
    have hn' : ¬ i < -n := hn
    have := h (single (-1 - i) 1) (single_mem_supported K _ (show -1 - i < n by omega))
    rw [forma_sim, forma_single, one_mul, show -1 - (-1 - i) = i by omega] at this
    exact (Finsupp.mem_support_iff.1 hi) this
  · intro hv w hw
    rw [S, mem_supported] at hv hw
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add f g _ _ => 
      rw [forma_sim]
      rw [← Finsupp.sum_single w, map_finsuppSum, LinearMap.finsupp_sum_apply]
      refine Finset.sum_eq_zero fun j hj => ?_
      show forma (single j (w j)) (f + g) = 0
      rw [forma_single]
      by_cases k : (f + g) (-1 - j) = 0
      · rw [k, mul_zero]
      · have h1 : j < n := hw hj
        have h2 : -1 - j < -n := hv (Finsupp.mem_support_iff.2 k)
        omega
    | single i a =>
      rw [forma_single]
      by_cases k : a = 0
      · rw [k, zero_mul]
      · by_cases k' : w (-1 - i) = 0
        · rw [k', mul_zero]
        · have h1 : i < -n := hv (Finsupp.mem_support_iff.2 (by simpa using k))
          have h2 : -1 - i < n := hw (Finsupp.mem_support_iff.2 k')
          omega

theorem conm_perp {W : Submodule K (ℤ →₀ K)} (h : Conm W) : Conm (perpS W) := by
  obtain ⟨a, b, hab, h1, h2⟩ := h
  refine ⟨-b, -a, by omega, ?_, ?_⟩
  · rw [← perpS_S]; exact perpS_anti h2
  · rw [← perpS_S]; exact perpS_anti h1

/-- **`W^⊥⊥ = W`** para `W` conmensurable. -/
theorem perp_perp {W : Submodule K (ℤ →₀ K)} (h : Conm W) : perpS (perpS W) = W := by
  classical
  refine le_antisymm (fun v hv => ?_) fun v hv w hw => by rw [forma_sim]; exact hw v hv
  obtain ⟨a, b, -, h1, h2⟩ := h
  by_contra hn
  have hvb : v ∈ S K b := by
    have := perpS_anti (perpS_anti h2) hv
    rwa [perpS_S, perpS_S, neg_neg] at this
  obtain ⟨f, hf, hfW⟩ := Submodule.exists_le_ker_of_notMem hn
  -- el vector que representa a `f` en `S_b`
  let u : ℤ →₀ K := ∑ i ∈ Finset.Ico a b, single (-1 - i) (f (single i 1))
  have hu : ∀ w ∈ S K b, forma u w = f w := by
    intro w hw
    have e1 : f w = w.sum fun i c => c * f (single i 1) := by
      conv_lhs => rw [← Finsupp.sum_single w]
      rw [map_finsuppSum]
      refine Finsupp.sum_congr fun i _ => ?_
      rw [← mul_one (w i), ← smul_eq_mul, ← Finsupp.smul_single, map_smul, smul_eq_mul, smul_eq_mul,
        mul_one]
    rw [e1, map_sum, LinearMap.sum_apply]
    simp only [forma_single, sub_sub_cancel]
    rw [Finsupp.sum]
    have hw' : (w.support : Set ℤ) ⊆ Set.Iio b := (mem_supported K w).1 hw
    refine Finset.sum_bij_ne_zero (fun i _ _ => i) (fun i _ hi => ?_) (fun _ _ _ _ _ _ e => e)
      (fun i hi hi' => ⟨i, ?_, ?_, rfl⟩) (fun i _ _ => mul_comm _ _)
    · exact Finsupp.mem_support_iff.2 (right_ne_zero_of_mul hi)
    · refine Finset.mem_Ico.2 ⟨?_, hw' hi⟩
      by_contra hlt
      have : single i (1 : K) ∈ W := h1 (single_mem_supported K _ (show i < a by omega))
      exact right_ne_zero_of_mul hi' (hfW this)
    · rwa [mul_comm]
  have hup : u ∈ perpS W := fun w hw => by rw [hu w (h2 hw)]; exact hfW hw
  exact hf (by rw [← hu v hvb, forma_sim]; exact hv u hup)

/-- La dualidad de `Lin K`. -/
def perp (A : Lin K) : Lin K := ⟨perpS A.1, conm_perp A.2⟩

theorem perp_inv (A : Lin K) : perp (perp A) = A := Subtype.ext (perp_perp A.2)

theorem perp_le {A B : Lin K} : perp B ≤ perp A ↔ A ≤ B := by
  have h : ∀ {A B : Lin K}, A ≤ B → perp B ≤ perp A := fun h => perpS_anti h
  exact ⟨fun e => by have := h e; rwa [perp_inv, perp_inv] at this, h⟩

/-- En un modelo reticulado `A t B` dice que `B` cubre a `A`. -/
theorem lin_t_cubre (A B : Lin K) : t A B ↔ A ⋖ B := by
  rw [RedModular.t_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨lt_of_le_of_ne h1 fun e => by rw [e] at h2; omega, fun C h h' => ?_⟩
    have := RedModular.mono _ _ h
    have := RedModular.mono _ _ h'
    omega
  · intro h
    obtain ⟨C, h1, h2, h3⟩ := RedModular.intermedio _ _ h.le (RedModular.mono _ _ h.lt)
    have hne : A < C := lt_of_le_of_ne h1 fun e => by rw [e] at h3; omega
    rcases h2.lt_or_eq with k | k
    · exact absurd k (h.2 hne)
    · exact ⟨h.le, k ▸ h3⟩

theorem perp_t {A B : Lin K} : t (perp B) (perp A) ↔ t A B := by
  rw [lin_t_cubre, lin_t_cubre]
  have h : ∀ {A B : Lin K}, A ⋖ B → perp B ⋖ perp A := fun {A B} h =>
    ⟨lt_of_le_not_ge (perp_le.2 h.le) fun e => h.lt.not_ge (perp_le.1 e), fun C h1 h2 =>
      h.2 (c := perp C) (lt_of_le_not_ge (by rw [← perp_le, perp_inv]; exact h2.le)
          fun e => h2.not_ge (by rw [← perp_le, perp_inv] at e; exact e))
        (lt_of_le_not_ge (by rw [← perp_le, perp_inv]; exact h1.le)
          fun e => h1.not_ge (by rw [← perp_le, perp_inv] at e; exact e))⟩
  exact ⟨fun e => by have := h e; rwa [perp_inv, perp_inv] at this, h⟩

/-- **`W ↦ W^⊥` es un antiisomorfismo de `Lin K`**: involución que invierte `u` y `t`, cambia el signo
del nivel, lleva `S_n` en `S_{−n}` y cambia `⇧` por `⇩`. -/
theorem dualidad_lin :
    (∀ A : Lin K, perp (perp A) = A) ∧ (∀ A B : Lin K, perp B ≤ᵤ perp A ↔ A ≤ᵤ B) ∧
    (∀ A B : Lin K, t (perp B) (perp A) ↔ t A B) ∧ (∀ A : Lin K, δ (perp A) = -δ A) ∧
    (∀ n : ℤ, (perp (⟨S K n, n, n, le_rfl, le_rfl, le_rfl⟩ : Lin K)).1 = S K (-n)) ∧
    (∀ A B : Lin K, perp (A ⊔ B) = perp A ⊓ perp B ∧ perp (A ⊓ B) = perp A ⊔ perp B) := by
  refine ⟨perp_inv, fun A B => ?_, fun A B => perp_t, fun A => ?_, perpS_S, fun A B => ⟨?_, ?_⟩⟩
  · rw [RedModular.u_iff, RedModular.u_iff]; exact perp_le
  · have hT : EsT (𝒜 := Op (Lin K)) (fun A : Lin K => Op.op (perp A)) := fun A B e => perp_t.2 e
    obtain ⟨s, hs⟩ := hT.traslada Ax2O.cota
    have hs' : ∀ A : Lin K, -δ (perp A) = δ A + s := hs
    have k := hs' ⟨S K 0, 0, 0, le_rfl, le_rfl, le_rfl⟩
    have k' : -dimRel (perpS (S K 0)) = dimRel (S K 0) + s := k
    rw [perpS_S, neg_zero, dimRel_S] at k'
    have := hs' A
    omega
  · refine le_antisymm (le_inf (perp_le.2 le_sup_left) (perp_le.2 le_sup_right)) ?_
    rw [← perp_le, perp_inv]
    exact sup_le (by rw [← perp_le, perp_inv]; exact inf_le_left)
      (by rw [← perp_le, perp_inv]; exact inf_le_right)
  · refine le_antisymm ?_ (sup_le (perp_le.2 inf_le_left) (perp_le.2 inf_le_right))
    rw [← perp_le, perp_inv]
    exact le_inf (by rw [← perp_le, perp_inv]; exact le_sup_left)
      (by rw [← perp_le, perp_inv]; exact le_sup_right)

end Dimz.Morfismos
