import Incidencia.Capas
import Incidencia.ErrorIE
import NoEuclidiana.Omega

/-!
# La inclusión-exclusión también puede quedarse corta: cuatro rectas de un plano

Con tres objetos el error `IE − δ` es `D ≥ 0`. Con cuatro ya no tiene signo:
* cuatro puntos en posición general (`Resto.cuatro_puntos_lineal`): `IE = n + 4`, nivel `n + 3`;
* cuatro rectas de un plano, sin tres por un mismo punto: `IE = n + 2`, nivel `n + 3`.
En `Lin K`, para todo cuerpo y todo `n` entero.
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false
set_option linter.deprecated false

namespace Resto
namespace ErrorIE

open Valuado

section General

variable {α : Type*} [Lattice α] [Valuado α]

theorem par_rectas {A x y T : α} (vx : v x = v A + 2) (vy : v y = v A + 2) (hxT : x ≤ T)
    (hyT : y ≤ T) (vT : v T = v A + 3) (hxy : x ≠ y) :
    v (x ⊔ y) = v A + 3 ∧ v (x ⊓ y) = v A + 1 := by
  have hlt : x < x ⊔ y := lt_of_le_of_ne le_sup_left fun h =>
    hxy (eq_of_le_v (h ▸ le_sup_right : y ≤ x) (by rw [vx, vy])).symm
  have h1 := v_lt hlt
  have h2 := v_mono (sup_le hxT hyT)
  have h3 := v_mod x y
  exact ⟨by omega, by omega⟩

theorem punto_recta {A p z : α} (hp : A ≤ p) (hz : A ≤ z) (vp : v p = v A + 1) (h : ¬ p ≤ z) :
    p ⊓ z = A := by
  have hlt : p ⊓ z < p := lt_of_le_of_ne inf_le_left fun e => h (e ▸ inf_le_right)
  have h1 := v_lt hlt
  have h2 := v_mono (le_inf hp hz)
  exact (eq_of_le_v (le_inf hp hz) (by omega)).symm

open Classical in
/-- **Cuatro rectas** de un plano `T` sobre `A`, distintas y sin tres por un mismo punto. -/
theorem cuatro_rectas {A a b c d T : α} (ha : A ≤ a) (hb : A ≤ b) (hc : A ≤ c) (hd : A ≤ d)
    (va : v a = v A + 2) (vb : v b = v A + 2) (vc : v c = v A + 2) (vd : v d = v A + 2)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (n1 : ¬ a ⊓ b ≤ c) (n2 : ¬ a ⊓ b ≤ d) (n3 : ¬ a ⊓ c ≤ d) (n4 : ¬ b ⊓ c ≤ d)
    (haT : a ≤ T) (hbT : b ≤ T) (hcT : c ≤ T) (hdT : d ≤ T) (vT : v T = v A + 3) :
    v (a ⊔ b ⊔ c ⊔ d) = v A + 3 ∧ IE id ({a, b, c, d} : Finset α) = v A + 2 := by
  obtain ⟨sab, iab⟩ := par_rectas va vb haT hbT vT hab
  have iac := (par_rectas va vc haT hcT vT hac).2
  have iad := (par_rectas va vd haT hdT vT had).2
  have ibc := (par_rectas vb vc hbT hcT vT hbc).2
  have ibd := (par_rectas vb vd hbT hdT vT hbd).2
  have icd := (par_rectas vc vd hcT hdT vT hcd).2
  have t1 := punto_recta (le_inf ha hb) hc iab n1
  have t2 := punto_recta (le_inf ha hb) hd iab n2
  have t3 := punto_recta (le_inf ha hc) hd iac n3
  have t4 := punto_recta (le_inf hb hc) hd ibc n4
  constructor
  · have h1 := v_mono (le_sup_left.trans le_sup_left : a ⊔ b ≤ a ⊔ b ⊔ c ⊔ d)
    have h2 := v_mono (sup_le (sup_le (sup_le haT hbT) hcT) hdT)
    omega
  · have hnot : a ∉ ({b, c, d} : Finset α) := by simp [hab, hac, had]
    rw [IE_insert id hnot, IE_tres id hbc hbd hcd, IE_tres _ hbc hbd hcd]
    have q : A ⊓ (a ⊓ d) = A := inf_eq_left.2 (le_inf ha hd)
    unfold IE3
    simp only [id, inf_inf_self, t1, t2, t3, t4, q]
    omega

end General

section Lineal

open Dimz Dimz.Sato Finsupp

variable {K : Type*} [Field K]

/-- Las ecuaciones de las cuatro rectas en las coordenadas `n, n+1, n+2`. -/
noncomputable def ec4 (n : ℤ) : Fin 4 → (ℤ →₀ K) →ₗ[K] K
  | 0 => Finsupp.lapply n
  | 1 => Finsupp.lapply (n + 1)
  | 2 => Finsupp.lapply (n + 2)
  | 3 => Finsupp.lapply n + Finsupp.lapply (n + 1) + Finsupp.lapply (n + 2)

theorem ec4_cola (n : ℤ) (i : Fin 4) {x : ℤ →₀ K} (hx : x ∈ S K n) : ec4 n i x = 0 := by
  have h : ∀ j, n ≤ j → x j = 0 := fun j hj => apply_eq_zero_of_mem_S hx hj
  fin_cases i <;>
    simp [ec4, Finsupp.lapply_apply, h n le_rfl, h (n + 1) (by omega), h (n + 2) (by omega)]

/-- La recta `i`: el núcleo de su ecuación en `S (n + 3)`. -/
noncomputable def recta4 (n : ℤ) (i : Fin 4) : Lin K :=
  ⟨S K (n + 3) ⊓ LinearMap.ker (ec4 n i), n, n + 3, by omega,
    le_inf (S_mono (by omega)) fun _ hx => LinearMap.mem_ker.2 (ec4_cola n i hx), inf_le_left⟩

/-- Los tres vectores básicos. -/
noncomputable def b3 (n : ℤ) (k : Fin 3) : ℤ →₀ K := single (n + k) 1

theorem b3_mem (n : ℤ) (k : Fin 3) : b3 (K := K) n k ∈ Wd K n (n + 3) :=
  Finsupp.single_mem_supported K _ ⟨by have := k.2; omega, by have := k.2; omega⟩

theorem ec4_b3 (n : ℤ) (k : Fin 3) (i : Fin 4) :
    ec4 (K := K) n i (b3 n k) = if i = 3 ∨ (i : ℕ) = k then 1 else 0 := by
  fin_cases k <;> fin_cases i <;> simp [ec4, b3, Finsupp.lapply_apply]

theorem b3_en (n : ℤ) (k : Fin 3) (i : Fin 4) (h3 : i ≠ 3) (h : (i : ℕ) ≠ k) :
    b3 (K := K) n k ∈ (recta4 (K := K) n i).1 :=
  ⟨Wd_le_S _ _ (b3_mem n k), by
    show ec4 (K := K) n i (b3 n k) = 0
    rw [ec4_b3]; simp [h3, h]⟩

theorem b3_no (n : ℤ) (k : Fin 3) (i : Fin 4) (h : i = 3 ∨ (i : ℕ) = k) :
    b3 (K := K) n k ∉ (recta4 (K := K) n i).1 := fun hm => by
  have : ec4 (K := K) n i (b3 n k) = 0 := hm.2
  rw [ec4_b3, if_pos h] at this
  exact one_ne_zero this

theorem recta4_nivel (n : ℤ) (i : Fin 4) : v (recta4 (K := K) n i) = n + 2 := by
  obtain ⟨k, hk⟩ : ∃ k : Fin 3, i = 3 ∨ (i : ℕ) = k := by revert i; decide
  have hv : Ventana (recta4 (K := K) n i).1 n (n + 3) :=
    ⟨by omega, le_inf (S_mono (by omega)) fun _ hx => LinearMap.mem_ker.2 (ec4_cola n i hx),
      inf_le_left⟩
  have hp := (Dimz.Sato.paso hv (b3_mem (K := K) n k) (b3_no n k i hk)).2
  have hT : (recta4 (K := K) n i).1 ⊔ K ∙ b3 n k = S K (n + 3) := by
    refine le_antisymm (sup_le inf_le_left
      ((Submodule.span_singleton_le_iff_mem _ _).2 (Wd_le_S _ _ (b3_mem n k)))) fun x hx => ?_
    refine Submodule.mem_sup.2 ⟨x - ec4 n i x • b3 n k, ⟨Submodule.sub_mem _ hx
      (Submodule.smul_mem _ _ (Wd_le_S _ _ (b3_mem n k))), ?_⟩, ec4 n i x • b3 n k,
      Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _), by abel⟩
    show ec4 n i _ = 0
    rw [map_sub, map_smul, ec4_b3, if_pos hk, smul_eq_mul, mul_one, sub_self]
  rw [hT, dimRel_S] at hp
  show dimRel (recta4 (K := K) n i).1 = n + 2
  omega

open Classical in
/-- **Cuatro rectas en `Lin K`, sobre la cola `S n`, con `n` entero cualquiera**: el supremo tiene
nivel `n + 3` y la inclusión-exclusión da `n + 2`. -/
theorem cuatro_rectas_lineal (n : ℤ) :
    let a := recta4 (K := K) n 0; let b := recta4 (K := K) n 1
    let c := recta4 (K := K) n 2; let d := recta4 (K := K) n 3
    v (a ⊔ b ⊔ c ⊔ d) = n + 3 ∧ IE id ({a, b, c, d} : Finset (Lin K)) = n + 2 := by
  intro a b c d
  have vA : v (piso3 (K := K) n) = n := dimRel_S n
  have vT : v (techo3 (K := K) n) = n + 3 := dimRel_S (n + 3)
  have vR : ∀ i, v (recta4 (K := K) n i) = v (piso3 (K := K) n) + 2 := fun i => by
    rw [recta4_nivel, vA]
  have hA : ∀ i, piso3 (K := K) n ≤ recta4 n i := fun i =>
    show S K n ≤ _ from le_inf (S_mono (by omega)) fun _ hx => LinearMap.mem_ker.2 (ec4_cola n i hx)
  have hT : ∀ i, recta4 (K := K) n i ≤ techo3 n := fun i =>
    show S K (n + 3) ⊓ _ ≤ S K (n + 3) from inf_le_left
  have hne : ∀ (k : Fin 3) (i j : Fin 4), i ≠ 3 → (i : ℕ) ≠ k → (j = 3 ∨ (j : ℕ) = k) →
      recta4 (K := K) n i ≠ recta4 n j := fun k i j h3 h hj he =>
    b3_no n k j hj (he ▸ b3_en n k i h3 h)
  have hinf : ∀ (k : Fin 3) (i i' j : Fin 4), i ≠ 3 → (i : ℕ) ≠ k → i' ≠ 3 → (i' : ℕ) ≠ k →
      (j = 3 ∨ (j : ℕ) = k) → ¬ recta4 (K := K) n i ⊓ recta4 n i' ≤ recta4 n j :=
    fun k i i' j h3 h h3' h' hj he =>
      b3_no n k j hj (he (⟨b3_en n k i h3 h, b3_en n k i' h3' h'⟩ :
        b3 (K := K) n k ∈ (recta4 (K := K) n i).1 ⊓ (recta4 n i').1))
  have r := cuatro_rectas (hA 0) (hA 1) (hA 2) (hA 3) (vR 0) (vR 1) (vR 2) (vR 3)
    (hne 1 0 1 (by decide) (by decide) (by decide)) (hne 2 0 2 (by decide) (by decide) (by decide))
    (hne 1 0 3 (by decide) (by decide) (by decide)) (hne 2 1 2 (by decide) (by decide) (by decide))
    (hne 0 1 3 (by decide) (by decide) (by decide)) (hne 0 2 3 (by decide) (by decide) (by decide))
    (hinf 2 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide))
    (hinf 2 0 1 3 (by decide) (by decide) (by decide) (by decide) (by decide))
    (hinf 1 0 2 3 (by decide) (by decide) (by decide) (by decide) (by decide))
    (hinf 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide))
    (hT 0) (hT 1) (hT 2) (hT 3) (by rw [vT, vA])
  rw [vA] at r
  exact r

end Lineal

end ErrorIE
end Resto
