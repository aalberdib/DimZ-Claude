import OrdenFinal.Proyectividad
import Orden.ModeloLin
import Orden.LinNivel
import Orden.Independencia

/-!
# `Lin K` sobre un fondo `S n` de cualquier nivel: puntos, perspectividades y multiplicación

Fondo `o = S n` (nivel `n ∈ ℤ`, también negativo), plano `Π = S (n+3)`, recta `ℓ = S (n+2)`.
Con `e = e_n`, `f = e_{n+1}`, `w = e_{n+2}`:

* `X t = S n + ⟨e + t f⟩` y `Q = S n + ⟨f⟩` son **todos** los puntos de `ℓ` (`punto_de_recta`);
* `m = S n + ⟨e, w⟩`, centros `Z₁ = S n + ⟨f + w⟩` y `Z₂ b = S n + ⟨b f + w⟩`;
* la proyectividad `ℓ → m → ℓ` con esos centros es `X t ↦ X (b t)` y fija `Q`
  (`mult_X`, `mult_Q`): **la multiplicación por `b` es una proyectividad**.
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false
set_option linter.style.numericProjections false

namespace OrdenFinal

open Orden Resto Resto.Valuado Dimz Dimz.Sato Finsupp

variable {K : Type*} [Field K]

/-! ## Coordenadas -/

theorem S_le_ker {n i : ℤ} (hi : n ≤ i) :
    S K n ≤ LinearMap.ker (Finsupp.lapply (R := K) (M := K) i) := fun f hf => by
  rw [LinearMap.mem_ker, Finsupp.lapply_apply]; exact apply_eq_zero_of_mem_S hf hi

theorem span_le_ker {i : ℤ} {g : ℤ →₀ K} (hg : g i = 0) :
    K ∙ g ≤ LinearMap.ker (Finsupp.lapply (R := K) (M := K) i) :=
  (Submodule.span_singleton_le_iff_mem _ _).2 (by rw [LinearMap.mem_ker, Finsupp.lapply_apply]; exact hg)

theorem e_app (i j : ℤ) : (e i : ℤ →₀ K) j = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst h; simp [e]
  · simp [e, Finsupp.single_apply, h, Ne.symm h]

theorem e_mem3 (n : ℤ) (i : ℤ) (h2 : i < n + 3) : (e i : ℤ →₀ K) ∈ S K (n + 3) :=
  single_mem_supported K _ (Set.mem_Iio.2 h2)

theorem e_mem2 (n : ℤ) (i : ℤ) (h2 : i < n + 2) : (e i : ℤ →₀ K) ∈ S K (n + 2) :=
  single_mem_supported K _ (Set.mem_Iio.2 h2)

/-! ## El plano y los puntos `S n + ⟨x⟩` -/

/-- El plano `S (n+3)` sobre el fondo `S n`. -/
def planoN (n : ℤ) : Lin K := ⟨S K (n + 3), n, n + 3, ventN n (n + 3) (by omega) le_rfl⟩

theorem pisoN_le_planoN (n : ℤ) : pisoN (K := K) n ≤ planoN n :=
  show S K n ≤ S K (n + 3) from S_mono (by omega)

theorem techoN_le_planoN (n : ℤ) : techoN (K := K) n ≤ planoN n :=
  show S K (n + 2) ≤ S K (n + 3) from S_mono (by omega)

theorem v_planoN (n : ℤ) : v (planoN (K := K) n) = n + 3 := dimRel_S (n + 3)

theorem pla_planoN (n : ℤ) : Pla (pisoN (K := K) n) (planoN n) :=
  ⟨pisoN_le_planoN n, by rw [v_planoN, v_pisoN]⟩

theorem rec_techoN (n : ℤ) : Rec (pisoN (K := K) n) (techoN n) :=
  ⟨pisoN_le_techoN n, by rw [v_techoN, v_pisoN]⟩

/-- El objeto `S n + ⟨x⟩` (si `x ∈ S (n+3)`). -/
noncomputable def pt (n : ℤ) (x : ℤ →₀ K) : Lin K := by
  classical
  exact if hx : x ∈ S K (n + 3) then spanL (pisoN n) (planoN n) (pisoN_le_planoN n) x hx
    else pisoN n

variable {n : ℤ}

theorem pt_val {x : ℤ →₀ K} (hx : x ∈ S K (n + 3)) : (pt n x).1 = S K n ⊔ K ∙ x := by
  unfold pt; rw [dif_pos hx]; rfl

theorem mem_pt {x : ℤ →₀ K} (hx : x ∈ S K (n + 3)) : x ∈ (pt n x).1 := by
  rw [pt_val hx]; exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self x)

theorem pt_le_iff {x : ℤ →₀ K} (hx : x ∈ S K (n + 3)) {W : Lin K} (hoW : pisoN n ≤ W) :
    pt n x ≤ W ↔ x ∈ W.1 := by
  constructor
  · intro h; exact h (mem_pt hx)
  · intro h
    show (pt n x).1 ≤ W.1
    rw [pt_val hx]; exact sup_le hoW ((Submodule.span_singleton_le_iff_mem _ _).2 h)

theorem pto_pt {x : ℤ →₀ K} (hx : x ∈ S K (n + 3)) (hxo : x ∉ S K n) :
    Pto (pisoN n) (pt n x) := by
  unfold pt; rw [dif_pos hx]; exact spanL_pto (pisoN_le_planoN n) hx hxo

theorem pisoN_le_pt' (n : ℤ) (x : ℤ →₀ K) : pisoN (K := K) n ≤ pt n x := by
  unfold pt; split_ifs with hx
  · exact show S K n ≤ S K n ⊔ K ∙ x from le_sup_left
  · exact le_rfl

theorem pt_le_planoN {x : ℤ →₀ K} (hx : x ∈ S K (n + 3)) : pt n x ≤ planoN n :=
  (pt_le_iff hx (pisoN_le_planoN n)).2 hx

/-- Dos vectores proporcionales módulo `S n` dan el mismo punto. -/
theorem pt_eq {x y : ℤ →₀ K} (hx : x ∈ S K (n + 3)) (hy : y ∈ S K (n + 3)) {c : K} (hc : c ≠ 0)
    (h : y - c • x ∈ S K n) : pt n y = pt n x := by
  apply Subtype.ext
  rw [pt_val hx, pt_val hy]
  apply le_antisymm
  · refine sup_le le_sup_left ((Submodule.span_singleton_le_iff_mem _ _).2 ?_)
    have : y = (y - c • x) + c • x := by abel
    rw [this]
    exact Submodule.add_mem _ (Submodule.mem_sup_left h)
      (Submodule.smul_mem _ c (Submodule.mem_sup_right (Submodule.mem_span_singleton_self x)))
  · refine sup_le le_sup_left ((Submodule.span_singleton_le_iff_mem _ _).2 ?_)
    have : x = c⁻¹ • (y - (y - c • x)) := by
      rw [sub_sub_cancel, smul_smul, inv_mul_cancel₀ hc, one_smul]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _
      (Submodule.mem_sup_right (Submodule.mem_span_singleton_self y)) (Submodule.mem_sup_left h))

/-- Membresía de un vector en la suma de dos puntos. -/
theorem mem_sup_pt {x y z : ℤ →₀ K} (hx : x ∈ S K (n + 3)) (hy : y ∈ S K (n + 3)) (a b : K)
    (hz : z = a • x + b • y) : z ∈ (pt n x ⊔ pt n y).1 := by
  rw [hz]
  exact Submodule.add_mem _ (Submodule.smul_mem _ a (Submodule.mem_sup_left (mem_pt hx)))
    (Submodule.smul_mem _ b (Submodule.mem_sup_right (mem_pt hy)))

/-- Si todos los generadores tienen la coordenada `i ≥ n` nula, también los vectores de la suma de
dos puntos. -/
theorem coord_sup_pt {x y : ℤ →₀ K} (hx : x ∈ S K (n + 3)) (hy : y ∈ S K (n + 3)) {i : ℤ}
    (hi : n ≤ i) (hx0 : x i = 0) (hy0 : y i = 0) {z : ℤ →₀ K} (hz : z ∈ (pt n x ⊔ pt n y).1) :
    z i = 0 := by
  have hle : (pt n x ⊔ pt n y).1 ≤ LinearMap.ker (Finsupp.lapply (R := K) (M := K) i) := by
    show (pt n x).1 ⊔ (pt n y).1 ≤ _
    rw [pt_val hx, pt_val hy]
    exact sup_le (sup_le (S_le_ker hi) (span_le_ker hx0)) (sup_le (S_le_ker hi) (span_le_ker hy0))
  have := hle hz
  rwa [LinearMap.mem_ker, Finsupp.lapply_apply] at this

theorem coord_pt {x : ℤ →₀ K} (hx : x ∈ S K (n + 3)) {i : ℤ} (hi : n ≤ i) (hx0 : x i = 0)
    {z : ℤ →₀ K} (hz : z ∈ (pt n x).1) : z i = 0 := by
  rw [pt_val hx] at hz
  have := (sup_le (S_le_ker hi) (span_le_ker hx0)) hz
  rwa [LinearMap.mem_ker, Finsupp.lapply_apply] at this

/-- **Proyección en `Lin K`**: si `y` está en `Z ⊔ X` y en `M`, el corte es `S n + ⟨y⟩`. -/
theorem proy_lin {Z X M : Lin K} (hZ : Pto (pisoN n) Z) (hX : Pto (pisoN n) X) (hZX : Z ≠ X)
    (hM : Rec (pisoN n) M) (hZP : Z ≤ planoN n) (hXP : X ≤ planoN n) (hMP : M ≤ planoN n)
    (hZM : ¬ Z ≤ M) {y : ℤ →₀ K} (hy : y ∈ S K (n + 3)) (hyo : y ∉ S K n)
    (h1 : y ∈ (Z ⊔ X).1) (h2 : y ∈ M.1) : (Z ⊔ X) ⊓ M = pt n y := by
  have hr := (pto_inf hZ hX hZX).2
  exact corte_eq (pla_planoN n) hr hM (sup_le hZP hXP) hMP (fun e => hZM (e ▸ le_sup_left))
    (pto_pt hy hyo) ((pt_le_iff hy hr.1).2 h1) ((pt_le_iff hy hM.1).2 h2)


/-! ## Los vectores `e = e_n`, `f = e_{n+1}`, `w = e_{n+2}` -/

section Concreto

variable (n) in
/-- Coordenadas de `a e + b f + c w` en `n`, `n+1`, `n+2`. -/
theorem coords (a b c : K) :
    (a • e n + b • e (n + 1) + c • e (n + 2) : ℤ →₀ K) n = a ∧
    (a • e n + b • e (n + 1) + c • e (n + 2) : ℤ →₀ K) (n + 1) = b ∧
    (a • e n + b • e (n + 1) + c • e (n + 2) : ℤ →₀ K) (n + 2) = c := by
  simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, e_app, smul_eq_mul]
  refine ⟨?_, ?_, ?_⟩ <;> split_ifs <;> first | omega | simp_all

variable (n) in
theorem mem3 (a b c : K) : (a • e n + b • e (n + 1) + c • e (n + 2) : ℤ →₀ K) ∈ S K (n + 3) :=
  Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (e_mem3 n n (by omega)))
    (Submodule.smul_mem _ _ (e_mem3 n (n + 1) (by omega))))
    (Submodule.smul_mem _ _ (e_mem3 n (n + 2) (by omega)))

/-- Vector `a e + b f + c w`. -/
noncomputable def vv (n : ℤ) (a b c : K) : ℤ →₀ K := a • e n + b • e (n + 1) + c • e (n + 2)

theorem vv_n (a b c : K) : vv n a b c n = a := (coords n a b c).1
theorem vv_n1 (a b c : K) : vv n a b c (n + 1) = b := (coords n a b c).2.1
theorem vv_n2 (a b c : K) : vv n a b c (n + 2) = c := (coords n a b c).2.2
theorem vv_mem (a b c : K) : vv n a b c ∈ S K (n + 3) := mem3 n a b c

theorem vv_nm {a b c : K} (h : ¬ (a = 0 ∧ b = 0 ∧ c = 0)) : vv n a b c ∉ S K n := by
  intro hm
  apply h
  refine ⟨?_, ?_, ?_⟩
  · rw [← vv_n a b c (n := n)]; exact apply_eq_zero_of_mem_S hm le_rfl
  · rw [← vv_n1 a b c (n := n)]; exact apply_eq_zero_of_mem_S hm (by omega)
  · rw [← vv_n2 a b c (n := n)]; exact apply_eq_zero_of_mem_S hm (by omega)

theorem vv_add (a b c a' b' c' : K) : vv n a b c + vv n a' b' c' = vv n (a + a') (b + b') (c + c') := by
  unfold vv; simp only [add_smul]; abel

theorem vv_smul (t a b c : K) : t • vv n a b c = vv n (t * a) (t * b) (t * c) := by
  unfold vv; simp only [smul_add, smul_smul]

theorem vv_sub (a b c a' b' c' : K) : vv n a b c - vv n a' b' c' = vv n (a - a') (b - b') (c - c') := by
  unfold vv; simp only [sub_smul]; abel

/-- `vv` en la recta `S (n+2)` si `c = 0`. -/
theorem vv_mem2 (a b : K) : vv n a b 0 ∈ S K (n + 2) := by
  unfold vv
  rw [zero_smul, add_zero]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (e_mem2 n n (by omega)))
    (Submodule.smul_mem _ _ (e_mem2 n (n + 1) (by omega)))

theorem vv_eq {a b c a' b' c' : K} (h : vv n a b c = vv n a' b' c') : a = a' ∧ b = b' ∧ c = c' := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← vv_n a b c (n := n), ← vv_n a' b' c' (n := n), h]
  · rw [← vv_n1 a b c (n := n), ← vv_n1 a' b' c' (n := n), h]
  · rw [← vv_n2 a b c (n := n), ← vv_n2 a' b' c' (n := n), h]

/-- Punto `S n + ⟨a e + b f + c w⟩`. -/
noncomputable def P3 (n : ℤ) (a b c : K) : Lin K := pt n (vv n a b c)

theorem pto_P3 {a b c : K} (h : ¬ (a = 0 ∧ b = 0 ∧ c = 0)) : Pto (pisoN n) (P3 n a b c) :=
  pto_pt (vv_mem a b c) (vv_nm h)

theorem P3_le_planoN (a b c : K) : P3 n a b c ≤ planoN n := pt_le_planoN (vv_mem a b c)

/-- Un punto está en la recta `S (n+2)` si y solo si `c = 0`. -/
theorem P3_le_techo_iff (a b c : K) : P3 n a b c ≤ techoN n ↔ c = 0 := by
  rw [P3, pt_le_iff (vv_mem a b c) (pisoN_le_techoN n)]
  constructor
  · intro h; rw [← vv_n2 a b c (n := n)]; exact apply_eq_zero_of_mem_S h le_rfl
  · rintro rfl; exact vv_mem2 a b

theorem P3_smul {a b c t : K} (ht : t ≠ 0) : P3 n (t * a) (t * b) (t * c) = P3 n a b c := by
  unfold P3
  apply pt_eq (vv_mem a b c) (vv_mem _ _ _) ht
  rw [vv_smul, sub_self]; exact Submodule.zero_mem _

/-- `P3 n a b c ≤ P3 n a' b' c' ⊔ P3 n a'' b'' c''` si el vector es combinación. -/
theorem P3_le_sup {a b c a' b' c' a'' b'' c'' : K} (s t : K)
    (h : vv n a b c = s • vv n a' b' c' + t • vv n a'' b'' c'') :
    P3 n a b c ≤ P3 n a' b' c' ⊔ P3 n a'' b'' c'' := by
  have hoW : pisoN n ≤ P3 n a' b' c' ⊔ P3 n a'' b'' c'' := (pisoN_le_pt' n _).trans le_sup_left
  exact (pt_le_iff (vv_mem a b c) hoW).2 (mem_sup_pt (vv_mem _ _ _) (vv_mem _ _ _) s t h)


/-- Dos puntos `P3` iguales tienen vectores proporcionales. -/
theorem P3_prop {a b c a' b' c' : K} (h0 : ¬ (a = 0 ∧ b = 0 ∧ c = 0))
    (h : P3 n a b c = P3 n a' b' c') : ∃ k : K, a' = k * a ∧ b' = k * b ∧ c' = k * c := by
  have hp := pto_P3 (n := n) h0
  have hx : vv n a' b' c' ∈ (P3 n a b c).1 := h ▸ mem_pt (vv_mem a' b' c')
  obtain ⟨k, hk⟩ := prop_rep hp (mem_pt (vv_mem a b c)) (vv_nm h0) hx
  rw [vv_smul, vv_sub] at hk
  refine ⟨k, ?_, ?_, ?_⟩
  · have := apply_eq_zero_of_mem_S hk le_rfl; rw [vv_n] at this; linear_combination this
  · have := apply_eq_zero_of_mem_S hk (by omega : n ≤ n + 1); rw [vv_n1] at this
    linear_combination this
  · have := apply_eq_zero_of_mem_S hk (by omega : n ≤ n + 2); rw [vv_n2] at this
    linear_combination this

variable (n) in
/-- La recta `m = S n + ⟨e, w⟩`. -/
noncomputable def mN : Lin K := P3 n 1 0 0 ⊔ P3 n 0 0 1

theorem ne100 : ¬ ((1 : K) = 0 ∧ (0 : K) = 0 ∧ (0 : K) = 0) := fun h => one_ne_zero h.1
theorem ne001 : ¬ ((0 : K) = 0 ∧ (0 : K) = 0 ∧ (1 : K) = 0) := fun h => one_ne_zero h.2.2
theorem ne1t (t c : K) : ¬ ((1 : K) = 0 ∧ t = 0 ∧ c = 0) := fun h => one_ne_zero h.1
theorem ne_b1 (a b : K) : ¬ (a = 0 ∧ b = 0 ∧ (1 : K) = 0) := fun h => one_ne_zero h.2.2
theorem ne010 : ¬ ((0 : K) = 0 ∧ (1 : K) = 0 ∧ (0 : K) = 0) := fun h => one_ne_zero h.2.1

theorem rec_mN : Rec (pisoN n) (mN (K := K) n) := by
  refine (pto_inf (pto_P3 ne100) (pto_P3 ne001) ?_).2
  intro e
  have h1 : P3 n (1 : K) 0 0 ≤ techoN n := (P3_le_techo_iff _ _ _).2 rfl
  rw [e, P3_le_techo_iff] at h1
  exact one_ne_zero h1

theorem mN_le_planoN : mN (K := K) n ≤ planoN n := sup_le (P3_le_planoN _ _ _) (P3_le_planoN _ _ _)

/-- Los puntos de `m` tienen la coordenada `n+1` nula. -/
theorem P3_le_mN {a b c : K} (h : P3 n a b c ≤ mN n) : b = 0 := by
  have hv : vv n a b c ∈ (mN (K := K) n).1 := h (mem_pt (vv_mem a b c))
  have := coord_sup_pt (vv_mem (n := n) (1 : K) 0 0) (vv_mem (n := n) (0 : K) 0 1)
    (by omega : n ≤ n + 1) (vv_n1 _ _ _) (vv_n1 _ _ _) hv
  rwa [vv_n1] at this

theorem P3_le_mN_of {a c : K} : P3 n a 0 c ≤ mN n :=
  P3_le_sup a c (by rw [vv_smul, vv_smul, vv_add]; congr 1 <;> ring)

/-- Puntos de `X t = S n + ⟨e + t f⟩`. -/
theorem X_mem (t : K) : P3 n 1 t 0 ∈ Ptos (pisoN n) (techoN n) :=
  ⟨pto_P3 (ne1t t 0), (P3_le_techo_iff _ _ _).2 rfl⟩

theorem Q_mem : P3 n (0 : K) 1 0 ∈ Ptos (pisoN n) (techoN n) :=
  ⟨pto_P3 ne010, (P3_le_techo_iff _ _ _).2 rfl⟩

theorem X_inj {s t : K} (h : P3 n 1 s 0 = P3 n 1 t 0) : s = t := by
  obtain ⟨k, h1, h2, -⟩ := P3_prop (ne1t s 0) h
  rw [mul_one] at h1; rw [← h1, one_mul] at h2; exact h2.symm

theorem X_ne_Q (t : K) : P3 n 1 t 0 ≠ P3 n 0 1 0 := fun h => by
  obtain ⟨k, h1, h2, -⟩ := P3_prop (ne1t t 0) h
  rw [mul_one] at h1; rw [← h1, zero_mul] at h2; exact one_ne_zero h2

/-- **Los puntos de la recta `S (n+2)` sobre `S n` son `Q` y los `X t`.** -/
theorem punto_de_recta {D : Lin K} (hD : D ∈ Ptos (pisoN n) (techoN n)) :
    D = P3 n 0 1 0 ∨ ∃ t, D = P3 n 1 t 0 := by
  obtain ⟨d, hdD, hdo⟩ := rep_exists hD.1
  have hd2 : d ∈ S K (n + 2) := hD.2 hdD
  have hd3 : d ∈ S K (n + 3) := S_mono (by omega) hd2
  have hDd : D = pt n d := Subtype.ext (by rw [pt_val hd3]; exact pto_span hD.1 hdD hdo)
  have hrest : d - vv n (d n) (d (n + 1)) 0 ∈ S K n := by
    apply mem_S_of (Submodule.sub_mem _ hd2 (vv_mem2 _ _))
    · simp only [Finsupp.coe_sub, Pi.sub_apply, vv_n, sub_self]
    · simp only [Finsupp.coe_sub, Pi.sub_apply, vv_n1, sub_self]
  have hD' : D = P3 n (d n) (d (n + 1)) 0 := by
    rw [hDd]; exact pt_eq (vv_mem _ _ _) hd3 one_ne_zero (by rwa [one_smul])
  by_cases ha : d n = 0
  · left
    have hb : d (n + 1) ≠ 0 := by
      intro hb
      apply hdo
      have := hrest
      rw [ha, hb] at this
      unfold vv at this
      have h' : d ∈ S K n := by simpa using this
      exact h'
    rw [hD', ha]
    have := P3_smul (n := n) (a := (0 : K)) (b := 1) (c := 0) hb
    simpa using this
  · right
    refine ⟨d (n + 1) / d n, ?_⟩
    rw [hD']
    have := P3_smul (n := n) (a := (1 : K)) (b := d (n + 1) / d n) (c := 0) ha
    rw [mul_one, mul_div_cancel₀ _ ha, mul_zero] at this
    exact this

end Concreto

end OrdenFinal
