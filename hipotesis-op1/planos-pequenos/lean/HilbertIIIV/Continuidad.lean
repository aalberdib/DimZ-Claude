import Mathlib

/-!
# Continuidad (Hilbert V) en un anillo de división ordenado

Resultados puramente algebraicos que se aplican al anillo de coordenadas ordenado
(`OrdenAnillo.lean`):

* `conm_de_arq` (**teorema de Hilbert**): un anillo de división ordenado arquimediano es
  conmutativo, es decir, un cuerpo.
* `arq_de_completo`: si todo conjunto no vacío acotado superiormente tiene supremo, el anillo es
  arquimediano.
* `iso_real`: un cuerpo ordenado completo es isomorfo a `ℝ` como cuerpo ordenado.
-/

namespace Continuidad

open scoped Pointwise

variable {R : Type*} [DivisionRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Aproximación por un elemento central (un racional `k / N`) con error menor que `1 / N`. -/
theorem aprox [Archimedean R] (x : R) {N : ℕ} (hN : 0 < N) :
    ∃ c : R, (∀ z, c * z = z * c) ∧ |x - c| < (N : R)⁻¹ := by
  have hp : 0 < (N : R)⁻¹ := inv_pos.2 (Nat.cast_pos.2 hN)
  obtain ⟨k, ⟨hk1, hk2⟩, -⟩ := existsUnique_zsmul_near_of_pos' hp x
  refine ⟨(k : R) * (N : R)⁻¹, fun z => ?_, ?_⟩
  · exact ((Int.cast_commute k z).mul_left (Nat.cast_commute N z).inv_left₀).eq
  · rw [zsmul_eq_mul] at hk1 hk2
    rw [abs_lt]
    exact ⟨lt_of_lt_of_le (neg_neg_of_pos hp) hk1, hk2⟩

/-- **Teorema de Hilbert**: en un anillo de división ordenado arquimediano el producto es
conmutativo. -/
theorem conm_de_arq [Archimedean R] (x y : R) : x * y = y * x := by
  by_contra hne
  have hd : 0 < |x * y - y * x| := abs_pos.2 (sub_ne_zero.2 hne)
  obtain ⟨N, hN⟩ := Archimedean.arch (3 : R) hd
  rw [nsmul_eq_mul] at hN
  have hN0 : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · rw [h, Nat.cast_zero, zero_mul] at hN; norm_num at hN
    · exact h
  have hNR : (1 : R) ≤ N := by exact_mod_cast hN0
  set a : R := (N : R)⁻¹ with ha
  have hp : 0 < a := inv_pos.2 (Nat.cast_pos.2 hN0)
  have haN : a * N = 1 := inv_mul_cancel₀ (Nat.cast_pos.2 hN0).ne'
  have ha1 : a ≤ 1 := by
    calc a = a * 1 := (mul_one a).symm
      _ ≤ a * N := mul_le_mul_of_nonneg_left hNR hp.le
      _ = 1 := haN
  obtain ⟨c, hc, hu⟩ := aprox x hN0
  obtain ⟨c', hc', hv⟩ := aprox y hN0
  set u := x - c with hudef
  set v := y - c' with hvdef
  have hx : x = c + u := by rw [hudef]; abel
  have hy : y = c' + v := by rw [hvdef]; abel
  have key : x * y - y * x = u * v - v * u := by
    rw [hx, hy, add_mul, mul_add, mul_add, add_mul, mul_add, mul_add, hc c', hc v, hc' u]
    abel
  have hb : |x * y - y * x| ≤ a * a + a * a := by
    rw [key]
    calc |u * v - v * u| ≤ |u * v| + |v * u| := abs_sub _ _
      _ = |u| * |v| + |v| * |u| := by rw [abs_mul, abs_mul]
      _ ≤ a * a + a * a := add_le_add
          (mul_le_mul hu.le hv.le (abs_nonneg _) hp.le)
          (mul_le_mul hv.le hu.le (abs_nonneg _) hp.le)
  have haa : a * a ≤ a := by
    calc a * a ≤ a * 1 := mul_le_mul_of_nonneg_left ha1 hp.le
      _ = a := mul_one a
  have h3 : a * 3 ≤ |x * y - y * x| := by
    calc a * 3 ≤ a * (N * |x * y - y * x|) := mul_le_mul_of_nonneg_left hN hp.le
      _ = |x * y - y * x| := by rw [← mul_assoc, haN, one_mul]
  have : a + a < a * 3 := by
    have : a * 3 = a + a + a := by rw [show (3 : R) = 1 + 1 + 1 by norm_num, mul_add, mul_add, mul_one]
    rw [this]; exact lt_add_of_pos_right _ hp
  have := (hb.trans (add_le_add haa haa)).trans_lt (this.trans_le h3)
  exact lt_irrefl _ this

/-- Si todo conjunto no vacío y acotado superiormente tiene supremo, el orden es arquimediano. -/
theorem arq_de_completo (hC : ∀ s : Set R, s.Nonempty → BddAbove s → ∃ m, IsLUB s m) :
    Archimedean R := by
  refine ⟨fun x y hy => ?_⟩
  by_contra hno
  push Not at hno
  obtain ⟨m, hm⟩ := hC (Set.range fun n : ℕ => n • y) ⟨_, 0, rfl⟩
    ⟨x, by rintro _ ⟨n, rfl⟩; exact (hno n).le⟩
  have hub : m - y ∈ upperBounds (Set.range fun n : ℕ => n • y) := by
    rintro _ ⟨n, rfl⟩
    have := hm.1 ⟨n + 1, rfl⟩
    simp only [succ_nsmul] at this
    exact le_sub_iff_add_le.2 this
  exact absurd (hm.2 hub) (not_le.2 (sub_lt_self m hy))

/-- Un supremo de cada conjunto no vacío acotado superiormente da un ínfimo de cada conjunto no
vacío acotado inferiormente (por el opuesto). -/
theorem inf_de_sup (hC : ∀ s : Set R, s.Nonempty → BddAbove s → ∃ m, IsLUB s m) :
    ∀ s : Set R, s.Nonempty → BddBelow s → ∃ m, IsGLB s m := by
  intro s hs hb
  obtain ⟨m, hm⟩ := hC (-s) (by simpa using hs.neg) (by simpa using hb.neg)
  refine ⟨-m, ?_⟩
  have := hm.neg
  simpa using this

open Classical in
/-- Orden condicionalmente completo a partir de la completitud de Dedekind. -/
noncomputable def ccl (hC : ∀ s : Set R, s.Nonempty → BddAbove s → ∃ m, IsLUB s m) :
    ConditionallyCompleteLinearOrder R :=
  { (inferInstance : LinearOrder R), (LinearOrder.toLattice : Lattice R) with
    sSup := fun s => if h : s.Nonempty ∧ BddAbove s then Classical.choose (hC s h.1 h.2) else 0
    sInf := fun s => if h : s.Nonempty ∧ BddBelow s then
      Classical.choose (inf_de_sup hC s h.1 h.2) else 0
    isLUB_sSup_of_isLUB := fun s a ha => by
      rcases s.eq_empty_or_nonempty with rfl | hne
      · exfalso
        exact absurd (ha.2 (by simp) : a ≤ a - 1) (not_le.2 (sub_lt_self a one_pos))
      · have h : s.Nonempty ∧ BddAbove s := ⟨hne, ha.bddAbove⟩
        rw [dif_pos h]
        exact Classical.choose_spec (hC s h.1 h.2)
    isGLB_sInf_of_isGLB := fun s a ha => by
      rcases s.eq_empty_or_nonempty with rfl | hne
      · exfalso
        exact absurd (ha.2 (by simp) : a + 1 ≤ a) (not_le.2 (lt_add_of_pos_right a one_pos))
      · have h : s.Nonempty ∧ BddBelow s := ⟨hne, ha.bddBelow⟩
        rw [dif_pos h]
        exact Classical.choose_spec (inf_de_sup hC s h.1 h.2)
    exists_isLUB_of_nonempty_bddAbove := hC
    exists_isGLB_of_nonempty_bddBelow := inf_de_sup hC
    csSup_of_not_bddAbove := fun s h => by
      simp only [h, and_false, dite_false, Set.not_nonempty_empty, false_and]
    csInf_of_not_bddBelow := fun s h => by
      simp only [h, and_false, dite_false, Set.not_nonempty_empty, false_and] }

/-- **Arquímedes ⇒ subcuerpo de `ℝ`.** Un anillo de división ordenado arquimediano es conmutativo
y se sumerge en `ℝ` conservando suma, producto y orden. -/
theorem real_de_arq [Archimedean R] :
    (∀ x y : R, x * y = y * x) ∧
      ∃ f : R →+* ℝ, Function.Injective f ∧ ∀ x y : R, x ≤ y ↔ f x ≤ f y := by
  have hc : ∀ x y : R, x * y = y * x := conm_de_arq
  refine ⟨hc, ?_⟩
  letI F : Field R := { (inferInstance : DivisionRing R) with mul_comm := hc }
  haveI : IsStrictOrderedRing R := ‹IsStrictOrderedRing R›
  let g := ConditionallyCompleteLinearOrderedField.inducedOrderRingHom R ℝ
  have hinj : Function.Injective g.toRingHom := g.toRingHom.injective
  have hsm : StrictMono g := g.monotone'.strictMono_of_injective hinj
  exact ⟨g.toRingHom, hinj, fun x y => hsm.le_iff_le.symm⟩

/-- **Completitud ⇒ `ℝ`.** Un anillo de división ordenado en el que todo conjunto no vacío acotado
superiormente tiene supremo es conmutativo y es isomorfo a `ℝ` como anillo ordenado. -/
theorem real_de_completo (hC : ∀ s : Set R, s.Nonempty → BddAbove s → ∃ m, IsLUB s m) :
    (∀ x y : R, x * y = y * x) ∧
      ∃ f : R →+* ℝ, Function.Bijective f ∧ ∀ x y : R, x ≤ y ↔ f x ≤ f y := by
  haveI := arq_de_completo hC
  have hc : ∀ x y : R, x * y = y * x := conm_de_arq
  refine ⟨hc, ?_⟩
  letI F : Field R := { (inferInstance : DivisionRing R) with mul_comm := hc }
  letI L : ConditionallyCompleteLinearOrder R := ccl hC
  haveI : IsStrictOrderedRing R := ‹IsStrictOrderedRing R›
  let e := ConditionallyCompleteLinearOrderedField.inducedOrderRingIso R ℝ
  refine ⟨e.toRingEquiv.toRingHom, e.toRingEquiv.bijective, fun x y => ?_⟩
  exact e.map_le_map_iff'.symm

end Continuidad
