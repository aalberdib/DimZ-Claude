import Morfismos.HilbertOrden
import Morfismos.CFuncion
import Dimz.ModeloAfin
import Dimz.Lineal

/-!
# Incrustaciones entre los modelos

* `afin_en_lin`: `Af K ⊂ Lin K` es una incrustación (nivel con traslación 0) que no refleja `m`:
  dos rectas paralelas pasan a cortarse un nivel abajo.
* `Qpos_en_lin`: `ℚ₊ → Lin K` por subespacios de coordenadas es una incrustación, para todo cuerpo
  `K`. `ℚ₊` es distributivo y `Lin K` no: la distributividad no se conserva.
-/

set_option linter.style.show false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace Dimz.Morfismos

open Conglomerado EstructuraConglomerado Sato Finsupp

variable {K : Type*} [Field K]

/-! ## `Af K ⊂ Lin K` -/

/-- La inclusión. -/
def afLin (A : Afin K) : Lin K := ⟨A.1, A.2.1⟩

theorem afin_en_lin : Incrustacion (afLin (K := K)) ∧ (∀ A : Afin K, δ (afLin A) = δ A) ∧
    ∃ A B : Afin K, ¬ mExiste A B ∧ mExiste (afLin A) (afLin B) := by
  refine ⟨⟨fun A B e => ?_, fun A B e => ?_, fun A B e => ?_⟩, fun A => rfl, ?_⟩
  · obtain ⟨h1, h2⟩ := (RedGraduada.t_iff A B).1 e
    exact (RedModular.t_iff (afLin A) (afLin B)).2 ⟨h1, h2⟩
  · rw [RedGraduada.cong_iff.1 e]; exact cong_refl _
  · refine RedGraduada.cong_iff.2 (Subtype.ext ?_)
    exact congrArg (fun z : Lin K => z.1) (RedModular.cong_iff.1 e)
  · obtain ⟨A, B, h⟩ := afin_sin_m (K := K)
    exact ⟨A, B, h, RedModular.mExiste_siempre _ _⟩

/-! ## `ℚ₊ → Lin K` -/

section Coordenadas

/-- `ℤ` partido en columnas: una biyección con `ℕ × ℤ` que respeta el signo de la altura. -/
theorem existe_beta : ∃ β : ℤ ≃ ℕ × ℤ, ∀ n, (β n).2 < 0 ↔ n < 0 := by
  classical
  have i1 : Infinite {n : ℤ // n < 0} := Set.infinite_coe_iff.2 (Set.Iio_infinite 0)
  have i2 : Infinite {n : ℤ // ¬ n < 0} := by
    have : ({n : ℤ | ¬ n < 0} : Set ℤ) = Set.Ici 0 := by ext; simp
    exact Set.infinite_coe_iff.2 (this ▸ Set.Ici_infinite 0)
  have e1 : Nonempty ({n : ℤ // n < 0} ≃ ℕ × {n : ℤ // n < 0}) := nonempty_equiv_of_countable
  have e2 : Nonempty ({n : ℤ // ¬ n < 0} ≃ ℕ × {n : ℤ // ¬ n < 0}) := nonempty_equiv_of_countable
  obtain ⟨e1⟩ := e1
  obtain ⟨e2⟩ := e2
  let β : ℤ ≃ ℕ × ℤ := (Equiv.sumCompl (fun n : ℤ => n < 0)).symm.trans
    ((Equiv.sumCongr e1 e2).trans ((Equiv.prodSumDistrib _ _ _).symm.trans
      (Equiv.prodCongr (Equiv.refl ℕ) (Equiv.sumCompl (fun n : ℤ => n < 0)))))
  refine ⟨β, fun n => ?_⟩
  by_cases h : n < 0
  · have : (β n).2 = ((e1 ⟨n, h⟩).2 : ℤ) := by
      simp [β, Equiv.sumCompl_symm_apply_of_pos (p := fun n : ℤ => n < 0) h]
    rw [this]; exact iff_of_true (e1 ⟨n, h⟩).2.2 h
  · have : (β n).2 = ((e2 ⟨n, h⟩).2 : ℤ) := by
      simp [β, Equiv.sumCompl_symm_apply_of_neg (p := fun n : ℤ => n < 0) h]
    rw [this]; exact iff_of_false (e2 ⟨n, h⟩).2.2 h

/-- La biyección elegida. -/
noncomputable def β : ℤ ≃ ℕ × ℤ := existe_beta.choose
theorem β_signo (n : ℤ) : (β n).2 < 0 ↔ n < 0 := existe_beta.choose_spec n

/-- Los índices por debajo de `v`. -/
def Tv (v : ℕ →₀ ℤ) : Set ℤ := {n | (β n).2 < v (β n).1}

theorem Tv_cero : Tv 0 = Set.Iio 0 := by ext n; exact β_signo n

/-- `Tv v` y `Iio 0` difieren en un conjunto finito. -/
theorem Tv_finito (v : ℕ →₀ ℤ) : {n | ¬ (n ∈ Tv v ↔ n < 0)}.Finite := by
  classical
  have h : (⋃ i ∈ v.support, ({i} : Set ℕ) ×ˢ Set.Icc (min 0 (v i)) (max 0 (v i))).Finite :=
    v.support.finite_toSet.biUnion fun i _ => (Set.finite_singleton i).prod (Set.finite_Icc _ _)
  refine (h.preimage β.injective.injOn).subset fun n hn => ?_
  have hn' : ¬ ((β n).2 < v (β n).1 ↔ (β n).2 < 0) := by rw [β_signo]; exact hn
  have hv : v (β n).1 ≠ 0 := fun e => hn' (by rw [e])
  simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff, Set.mem_Icc]
  refine ⟨(β n).1, Finsupp.mem_support_iff.2 hv, rfl, ?_⟩
  omega

theorem Tv_ventana (v : ℕ →₀ ℤ) : ∃ a b : ℤ, a ≤ b ∧ (∀ n < a, n ∈ Tv v) ∧ ∀ n ∈ Tv v, n < b := by
  obtain ⟨b, hb⟩ := (Tv_finito v).bddAbove
  obtain ⟨a, ha⟩ := (Tv_finito v).bddBelow
  refine ⟨min a 0, max (b + 1) 0, (min_le_right _ _).trans (le_max_right _ _), fun n hn => ?_,
    fun n hn => ?_⟩
  · by_contra h
    have : a ≤ n := ha (show ¬ (n ∈ Tv v ↔ n < 0) from fun e => h (e.2 (by omega)))
    omega
  · by_contra h
    have : n ≤ b := hb (show ¬ (n ∈ Tv v ↔ n < 0) from fun e => by have := e.1 hn; omega)
    omega

/-- `v ↦` el subespacio de las coordenadas por debajo de `v`. -/
def coordLin (A : Qpos) : Lin K := ⟨supported K K (Tv A.v), by
  obtain ⟨a, b, h, h1, h2⟩ := Tv_ventana A.v
  exact ⟨a, b, h, supported_mono fun n hn => h1 n hn, supported_mono fun n hn => h2 n hn⟩⟩

theorem Tv_mas (v : ℕ →₀ ℤ) (i : ℕ) :
    Tv (v + Finsupp.single i 1) = Tv v ∪ {β.symm (i, v i)} := by
  classical
  ext n
  simp only [Tv, Set.mem_setOf_eq, Finsupp.add_apply, Set.mem_union, Set.mem_singleton_iff,
    Equiv.eq_symm_apply, Prod.ext_iff]
  by_cases h : (β n).1 = i
  · subst h; simp; omega
  · rw [Finsupp.single_eq_of_ne h]; simp [h]

theorem Tv_inj {v w : ℕ →₀ ℤ} (h : Tv v = Tv w) : v = w := by
  have key : ∀ v w : ℕ →₀ ℤ, Tv v = Tv w → ∀ i, v i ≤ w i := fun v w h i => by
    by_contra hn
    have h1 : β.symm (i, w i) ∈ Tv v := by simp [Tv]; omega
    rw [h] at h1
    simp [Tv] at h1
  exact Finsupp.ext fun i => le_antisymm (key v w h i) (key w v h.symm i)

/-- **`ℚ₊` se incrusta en `Lin K`** para todo cuerpo `K`, con traslación `0`. -/
theorem Qpos_en_lin : Incrustacion (coordLin (K := K)) ∧
    δ (coordLin (K := K) ⟨0, ()⟩) = δ (⟨0, ()⟩ : Qpos) := by
  refine ⟨⟨fun A B e => ?_, fun A B e => ?_, fun A B e => ?_⟩, ?_⟩
  · obtain ⟨i, hi⟩ := (Libre.t_iff A B).1 e
    obtain ⟨a, b, h0, h1, h2⟩ := Tv_ventana A.v
    set n := β.symm (i, A.v i) with hn
    have hnA : n ∉ Tv A.v := by simp [Tv, hn]
    have hTB : Tv B.v = Tv A.v ∪ {n} := by rw [hi]; exact Tv_mas _ _
    have hv : Ventana (coordLin (K := K) A).1 a (max b (n + 1)) :=
      ⟨by omega, supported_mono fun m hm => h1 m hm,
        supported_mono fun m hm => lt_of_lt_of_le (h2 m hm) (le_max_left _ _)⟩
    have hna : a ≤ n := by by_contra h; exact hnA (h1 n (by omega))
    have hx : (Finsupp.single n (1 : K)) ∈ Wd K a (max b (n + 1)) :=
      single_mem_supported K _ ⟨hna, by omega⟩
    have hxW : (Finsupp.single n (1 : K)) ∉ (coordLin (K := K) A).1 := fun h => by
      have := (mem_supported K _).1 h
      exact hnA (this (by simp [Finsupp.mem_support_iff]))
    have hsup : (coordLin (K := K) B).1 = (coordLin (K := K) A).1 ⊔
        Submodule.span K {Finsupp.single n (1 : K)} := by
      show supported K K (Tv B.v) = supported K K (Tv A.v) ⊔ _
      rw [hTB, supported_union, supported_eq_span_single K {n}]
      simp
    refine (RedModular.t_iff (coordLin (K := K) A) (coordLin B)).2 ⟨?_, ?_⟩
    · show (coordLin (K := K) A).1 ≤ (coordLin (K := K) B).1
      rw [hsup]; exact le_sup_left
    · show dimRel (coordLin (K := K) B).1 = dimRel (coordLin (K := K) A).1 + 1
      rw [hsup]; exact (paso hv hx hxW).2
  · have : A.v = B.v := Libre.cong_iff.1 e
    have : coordLin (K := K) A = coordLin B := Subtype.ext (by
      show supported K K (Tv A.v) = supported K K (Tv B.v); rw [this])
    rw [this]; exact cong_refl _
  · have h : supported K K (Tv A.v) = supported K K (Tv B.v) :=
      congrArg (fun z : Lin K => z.1) (RedModular.cong_iff.1 e)
    refine Libre.cong_iff.2 (Tv_inj (Set.ext fun n => ?_))
    have k : ∀ s : Set ℤ, n ∈ s ↔ Finsupp.single n (1 : K) ∈ supported K K s := fun s => by
      rw [mem_supported]
      constructor
      · intro hs m hm
        have : m = n := by
          by_contra hne
          exact (Finsupp.mem_support_iff.1 hm) (Finsupp.single_eq_of_ne hne)
        exact this ▸ hs
      · intro hs; exact hs (by simp [Finsupp.mem_support_iff])
    rw [k, k, h]
  · show dimRel (supported K K (Tv 0)) = Libre.deg 0
    rw [Tv_cero]
    show dimRel (S K 0) = _
    rw [dimRel_S, map_zero]

end Coordenadas

end Dimz.Morfismos
