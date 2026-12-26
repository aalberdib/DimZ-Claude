import Morfismos.Lineal

/-!
# Qué aplicaciones lineales biyectivas dan automorfismos de `Lin K`

* `lineal_iso`: si `g : V ≃ V` es lineal y `gS_n`, `g⁻¹S_n` son conmensurables para todo `n`, entonces
  `W ↦ gW` es un isomorfismo de `Lin K` de traslación `δ(gS_0)`.
* `no_basta_uno`: no basta pedirlo para un solo `n`. Con `h e_j = e_j − e_{j+1}` si `j < −1` y
  `h e_j = e_j` si `j ≥ −1`, `h` es biyectiva, `hS_0 = S_0`, y `hS_{−1}` no es conmensurable.
-/

set_option linter.style.show false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Dimz.Morfismos

open Conglomerado EstructuraConglomerado Sato Finsupp

variable {K : Type*} [Field K]

/-- **Automorfismos de `Lin K` que vienen de `V`.** -/
theorem lineal_iso (g : (ℤ →₀ K) ≃ₗ[K] (ℤ →₀ K))
    (hc : ∀ n, Conm ((S K n).map (g : (ℤ →₀ K) →ₗ[K] (ℤ →₀ K))))
    (hc' : ∀ n, Conm ((S K n).map (g.symm : (ℤ →₀ K) →ₗ[K] (ℤ →₀ K)))) :
    Incrustacion (linMap (g : (ℤ →₀ K) →ₗ[K] (ℤ →₀ K)) hc) ∧
    Function.Bijective (linMap (g : (ℤ →₀ K) →ₗ[K] (ℤ →₀ K)) hc) ∧
    Traslada (linMap (g : (ℤ →₀ K) →ₗ[K] (ℤ →₀ K)) hc)
      (dimRel ((S K 0).map (g : (ℤ →₀ K) →ₗ[K] (ℤ →₀ K)))) := by
  have h := lineal_encaja (g : (ℤ →₀ K) →ₗ[K] (ℤ →₀ K)) g.injective hc
  refine ⟨h, ⟨fun A B e => RedModular.cong_iff.1 (h.cIny _ _ (e ▸ cong_refl _)), fun W =>
    ⟨linMap (g.symm : (ℤ →₀ K) →ₗ[K] (ℤ →₀ K)) hc' W, Subtype.ext ?_⟩⟩, ?_⟩
  · show (W.1.map (g.symm : (ℤ →₀ K) →ₗ[K] (ℤ →₀ K))).map (g : (ℤ →₀ K) →ₗ[K] (ℤ →₀ K)) = W.1
    rw [← Submodule.map_comp]
    have : (g : (ℤ →₀ K) →ₗ[K] (ℤ →₀ K)) ∘ₗ (g.symm : (ℤ →₀ K) →ₗ[K] (ℤ →₀ K)) = LinearMap.id := by
      ext1; simp
    rw [this, Submodule.map_id]
  · obtain ⟨s, hs⟩ := h.esT.traslada Ax2O.cota
    have e : dimRel ((S K 0).map (g : (ℤ →₀ K) →ₗ[K] (ℤ →₀ K))) = dimRel (S K 0) + s :=
      hs ⟨S K 0, 0, 0, le_rfl, le_rfl, le_rfl⟩
    rw [dimRel_S, zero_add] at e
    exact e ▸ hs

/-! ## No basta un nivel -/

/-- `h e_j = e_j − e_{j+1}` si `j < −1`, `h e_j = e_j` si no. -/
noncomputable def hN : (ℤ →₀ K) →ₗ[K] (ℤ →₀ K) :=
  Finsupp.linearCombination K fun j : ℤ => if j < -1 then single j (1 : K) - single (j + 1) 1 else single j 1

/-- La inversa: `e_j ↦ e_j + e_{j+1} + … + e_{−1}` si `j < 0`. -/
noncomputable def gN : (ℤ →₀ K) →ₗ[K] (ℤ →₀ K) :=
  Finsupp.linearCombination K fun j : ℤ =>
    if j < 0 then ∑ i ∈ Finset.Ico j 0, single i (1 : K) else single j 1

theorem hN_e (j : ℤ) : hN (single j (1 : K)) =
    if j < -1 then single j (1 : K) - single (j + 1) 1 else single j 1 := by
  rw [hN, Finsupp.linearCombination_single, one_smul]

theorem gN_e (j : ℤ) : gN (single j (1 : K)) =
    if j < 0 then ∑ i ∈ Finset.Ico j 0, single i (1 : K) else single j 1 := by
  rw [gN, Finsupp.linearCombination_single, one_smul]

theorem ico_suma (j : ℤ) (h : j < 0) : ∑ i ∈ Finset.Ico j 0, single i (1 : K) =
    single j 1 + ∑ i ∈ Finset.Ico (j + 1) 0, single i (1 : K) := by
  have e : Finset.Ico j 0 = insert j (Finset.Ico (j + 1) 0) := by
    ext i; simp only [Finset.mem_insert, Finset.mem_Ico]; omega
  rw [e, Finset.sum_insert (by simp)]

theorem gh : (gN (K := K)) ∘ₗ hN = LinearMap.id := by
  ext1 j
  ext1
  show gN (hN (single j 1)) = single j 1
  rw [hN_e]
  split_ifs with h
  · rw [map_sub, gN_e, gN_e, if_pos (by omega), if_pos (by omega), ico_suma j (by omega),
      add_sub_cancel_right]
  · rw [gN_e]
    split_ifs with h'
    · have : j = -1 := by omega
      subst this
      rw [ico_suma _ (by omega)]; simp
    · rfl

theorem hg : (hN (K := K)) ∘ₗ gN = LinearMap.id := by
  have key : ∀ n : ℕ, hN (∑ i ∈ Finset.Ico (-1 - (n : ℤ)) 0, single i (1 : K)) = single (-1 - (n : ℤ)) 1 := by
    intro n
    induction n with
    | zero =>
      rw [ico_suma _ (by omega)]
      have : Finset.Ico (-1 - ((0 : ℕ) : ℤ) + 1) 0 = ∅ := by simp
      rw [this, Finset.sum_empty, add_zero, hN_e, if_neg (by simp)]
    | succ n ih =>
      rw [ico_suma _ (by omega), map_add, show -1 - ((n + 1 : ℕ) : ℤ) + 1 = -1 - (n : ℤ) by push_cast; ring,
        ih, hN_e, if_pos (by push_cast; omega),
        show -1 - ((n + 1 : ℕ) : ℤ) + 1 = -1 - (n : ℤ) by push_cast; ring, sub_add_cancel]
  ext1 j
  ext1
  show hN (gN (single j 1)) = single j 1
  rw [gN_e]
  split_ifs with h
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -1 - j by omega)
    have := key n
    have ej : -1 - (n : ℤ) = j := by have : -1 - j = (n : ℤ) := hn; omega
    rwa [ej] at this
  · rw [hN_e, if_neg (by omega)]

theorem S_gen {n : ℤ} {W : Submodule K (ℤ →₀ K)} (h : ∀ i < n, single i (1 : K) ∈ W) : S K n ≤ W := by
  intro x hx
  rw [← Finsupp.sum_single x]
  refine Submodule.sum_mem _ fun i hi => ?_
  have e : single i (x i) = x i • single i (1 : K) := by simp
  show single i (x i) ∈ _
  rw [e]
  exact Submodule.smul_mem _ _ (h i ((mem_supported K x).1 hx hi))

/-- **No basta que `hS_n` sea conmensurable para un `n`.** -/
theorem no_basta_uno : Function.Bijective (hN (K := K)) ∧ (S K 0).map hN = S K 0 ∧
    ¬ Conm ((S K (-1)).map (hN (K := K))) := by
  have e1 : ∀ x : ℤ →₀ K, gN (hN x) = x := fun x => LinearMap.congr_fun gh x
  have e2 : ∀ x : ℤ →₀ K, hN (gN x) = x := fun x => LinearMap.congr_fun hg x
  refine ⟨⟨Function.LeftInverse.injective e1, fun x => ⟨_, e2 x⟩⟩, le_antisymm ?_ ?_, ?_⟩
  · refine Submodule.map_le_iff_le_comap.2 (S_gen fun i hi => ?_)
    show hN (single i 1) ∈ S K 0
    rw [hN_e]
    split_ifs with h
    · exact sub_mem (single_mem_supported K _ hi) (single_mem_supported K _ (show i + 1 < 0 by omega))
    · exact single_mem_supported K _ hi
  · refine S_gen fun i hi => ⟨gN (single i 1), ?_, e2 _⟩
    rw [gN_e, if_pos hi]
    exact Submodule.sum_mem _ fun j hj => single_mem_supported K _ (Finset.mem_Ico.1 hj).2
  · rintro ⟨a, b, -, h, -⟩
    -- la suma de coordenadas es nula en la imagen
    let f : (ℤ →₀ K) →ₗ[K] K := Finsupp.linearCombination K fun _ => (1 : K)
    have f1 : ∀ i : ℤ, f (single i 1) = 1 := fun i => by
      show Finsupp.linearCombination K _ _ = _
      rw [Finsupp.linearCombination_single, smul_eq_mul, one_mul]
    have k : (S K (-1)).map hN ≤ LinearMap.ker f :=
      Submodule.map_le_iff_le_comap.2 (S_gen fun i hi => by
        show f (hN (single i 1)) = 0
        rw [hN_e, if_pos hi, map_sub, f1, f1, sub_self])
    have : f (single (a - 1) 1) = 0 := k (h (single_mem_supported K _ (show a - 1 < a by omega)))
    rw [f1] at this
    exact one_ne_zero this

end Dimz.Morfismos
