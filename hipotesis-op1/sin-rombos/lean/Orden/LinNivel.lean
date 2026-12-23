import Orden.Lineal

/-!
# El pivote infinito de `Lin K` sobre un fondo de nivel `n` cualquiera (también negativo)

Fondo `S n` (nivel `n`), recta `S (n+2)`, `A = S n + ⟨e_{n+2}⟩` (nivel `n+1`). Los puntos
`S n + ⟨e_n + t e_{n+1}⟩`, `t ∈ K`, están todos en el 1-pivote derecho de `(A, S (n+2))`.
-/

set_option linter.unusedSectionVars false

namespace Orden

open Resto Resto.Valuado Dimz Dimz.Sato Finsupp

variable {K : Type*} [Field K]

theorem ventN (n : ℤ) (m : ℤ) (h : n ≤ m) (h' : m ≤ n + 3) : Ventana (S K m) n (n + 3) :=
  ⟨by omega, S_mono h, S_mono h'⟩

/-- El fondo `S n`, de nivel `n`. -/
def pisoN (n : ℤ) : Lin K := ⟨S K n, n, n + 3, ventN n n le_rfl (by omega)⟩

/-- La recta `S (n+2)`. -/
def techoN (n : ℤ) : Lin K := ⟨S K (n + 2), n, n + 3, ventN n (n + 2) (by omega) (by omega)⟩

theorem ventPisoN (n : ℤ) : Ventana (pisoN (K := K) n).1 n (n + 3) := ventN n n le_rfl (by omega)

theorem ventTechoN (n : ℤ) : Ventana (techoN (K := K) n).1 n (n + 3) :=
  ventN n (n + 2) (by omega) (by omega)

theorem v_pisoN (n : ℤ) : v (pisoN (K := K) n) = n := dimRel_S n
theorem v_techoN (n : ℤ) : v (techoN (K := K) n) = n + 2 := dimRel_S (n + 2)

theorem coordN (n : ℤ) {f w : ℤ →₀ K} (hf : f ∈ S K n ⊔ K ∙ w) :
    ∃ c : K, f n = c * w n ∧ f (n + 1) = c * w (n + 1) := by
  obtain ⟨s, hs, z, hz, rfl⟩ := Submodule.mem_sup.1 hf
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
  refine ⟨c, ?_, ?_⟩
  · simp [apply_eq_zero_of_mem_S hs le_rfl]
  · simp [apply_eq_zero_of_mem_S hs (by omega : n ≤ n + 1)]

theorem eTN_mem2 (n : ℤ) (t : K) : e (K := K) n + t • e (n + 1) ∈ Wd K n (n + 2) :=
  Submodule.add_mem _ (single_mem_supported K _ ⟨le_rfl, by omega⟩)
    (Submodule.smul_mem _ t (single_mem_supported K _ ⟨by omega, by omega⟩))

theorem eTN_mem (n : ℤ) (t : K) : e (K := K) n + t • e (n + 1) ∈ Wd K n (n + 3) :=
  Wd_mono_right (by omega) (eTN_mem2 n t)

theorem eTN_nm (n : ℤ) (t : K) : e (K := K) n + t • e (n + 1) ∉ (pisoN (K := K) n).1 := by
  intro h
  have := apply_eq_zero_of_mem_S h le_rfl
  simp [e] at this

/-- La recta (de nivel `n+1`) `S n + ⟨e_n + t e_{n+1}⟩`. -/
noncomputable def rTN (n : ℤ) (t : K) : Lin K :=
  (pisoN (K := K) n).mas (ventPisoN n) (eTN_mem n t) (eTN_nm n t)

theorem rTN_inj (n : ℤ) : Function.Injective (rTN (K := K) n) := by
  intro t s h
  have hm : e (K := K) n + s • e (n + 1) ∈ (rTN n t).1 := h ▸ Lin.mem_mas _ _ _ _
  obtain ⟨c, h0, h1⟩ := coordN n hm
  simp [e] at h0 h1
  rw [← h0] at h1
  simpa using h1.symm

theorem e2N_mem (n : ℤ) : e (K := K) (n + 2) ∈ Wd K n (n + 3) :=
  single_mem_supported K _ ⟨by omega, by omega⟩

theorem e2N_nm_piso (n : ℤ) : e (K := K) (n + 2) ∉ (pisoN (K := K) n).1 := fun h => by
  have := apply_eq_zero_of_mem_S h (by omega : n ≤ n + 2)
  simp [e] at this

theorem e2N_nm_techo (n : ℤ) : e (K := K) (n + 2) ∉ (techoN (K := K) n).1 :=
  single_not_mem_S (n + 2)

/-- `A = S n + ⟨e_{n+2}⟩`, de nivel `n + 1`. -/
noncomputable def linAN (n : ℤ) : Lin K :=
  (pisoN (K := K) n).mas (ventPisoN n) (e2N_mem n) (e2N_nm_piso n)

theorem v_linAN (n : ℤ) : v (linAN (K := K) n) = n + 1 := by
  rw [v_lin, linAN, Lin.mas_dim]; exact congrArg (· + 1) (dimRel_S n)

theorem pisoN_le_techoN (n : ℤ) : pisoN (K := K) n ≤ techoN n :=
  show S K n ≤ S K (n + 2) from S_mono (by omega)

theorem techoN_sup_linAN (n : ℤ) :
    techoN n ⊔ linAN (K := K) n =
      (techoN (K := K) n).mas (ventTechoN n) (e2N_mem n)
        (e2N_nm_techo n) := by
  apply Subtype.ext
  change S K (n + 2) ⊔ (S K n ⊔ K ∙ e (n + 2)) = S K (n + 2) ⊔ K ∙ e (n + 2)
  rw [← sup_assoc, sup_eq_left.2 (S_mono (K := K) (show n ≤ n + 2 by omega))]

theorem linN_parPivotal (n : ℤ) : ParPivotal (linAN (K := K) n) (techoN n) := by
  refine ⟨by rw [v_techoN, v_linAN]; ring, ?_⟩
  rw [techoN_sup_linAN, v_lin, Lin.mas_dim, v_techoN]
  exact congrArg (· + 1) (dimRel_S (n + 2))

/-- El fondo del par es `S n`, de nivel `n`. -/
theorem linN_fondo (n : ℤ) : linAN (K := K) n ⊓ techoN n = pisoN n := by
  have h := v_fondo (linN_parPivotal (K := K) n)
  rw [v_linAN] at h
  have hle : pisoN n ≤ linAN (K := K) n ⊓ techoN n :=
    le_inf (Lin.le_mas _ _ _ _) (pisoN_le_techoN n)
  exact (eq_of_le_v hle (by rw [v_pisoN, h]; ring)).symm

theorem rTN_mem (n : ℤ) (t : K) : rTN n t ∈ PivDer (linAN (K := K) n) (techoN n) := by
  rw [mem_pivDer_iff (linN_parPivotal n), linN_fondo]
  refine ⟨Lin.le_mas _ _ _ _, Lin.mas_le _ _ _ _ _ (pisoN_le_techoN n)
    (Wd_le_S n (n + 2) (eTN_mem2 n t)), ?_⟩
  rw [v_linAN, v_lin, rTN, Lin.mas_dim]
  exact congrArg (· + 1) (dimRel_S n)

/-- **Sobre fondos de todo nivel `n ∈ ℤ` (también negativo), si `K` es infinito, el 1-pivote
derecho de `(S n + ⟨e_{n+2}⟩, S (n+2))` es infinito.** -/
theorem linN_pivote_infinito [Infinite K] (n : ℤ) :
    (PivDer (linAN (K := K) n) (techoN n)).Infinite :=
  Set.infinite_of_injective_forall_mem (rTN_inj n) (rTN_mem n)

/-- **Orden fuerte en `Lin ℚ` sobre fondos de todo nivel `n`**: rayo estricto con Ax4 (a), (b) y
sin mínimo. -/
theorem linN_orden_fuerte (n : ℤ) :
    let S := PivDer (linAN (K := ℚ) n) (techoN n)
    v (pisoN (K := ℚ) n) = n ∧
    ∃ r, EsRayo S r ∧ (∀ X ∈ S, ∀ Y ∈ S, r X = r Y → X = Y) ∧ Ax4a S r ∧ Ax4b S r ∧
      (∀ X ∈ S, ∃ Y ∈ S, Menor r Y X) := by
  intro S
  refine ⟨v_pisoN n, ?_⟩
  obtain ⟨r, hr, hinj, ha, hmax, hmin⟩ := existe_rayo_estricto S (linN_pivote_infinito n)
  refine ⟨r, hr, hinj, ha, ?_, hmin⟩
  intro B _ C hC _
  obtain ⟨Y, hY, hCY⟩ := hmax C hC
  exact ⟨Y, (hr.mem_iff hC hY).2 hCY.1, fun e => menor_irrefl r C (e ▸ hCY)⟩

end Orden
