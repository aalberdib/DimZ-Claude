import Orden.Contraejemplos
import Resto.Rombo

/-!
# `Lin K`: pivotes infinitos y rayos estrictos densos sin extremos

`Lin K` (subespacios conmensurables de `ℤ →₀ K`) es un modelo del sistema completo de la opción 1
y un retículo con valuación (`Resto.instValuadoRed`). No es distributivo.

* `lin_parPivotal`: `A = S0 + ⟨e₂⟩`, `R = S2` es un par 1-pivotal con fondo `S0`.
* `lin_pivote_infinito`: si `K` es infinito, el 1-pivote derecho es infinito: contiene las rectas
  `S0 + ⟨e₀ + t e₁⟩`, `t ∈ K` (la recta proyectiva sobre `K`).
* `existe_rayo_estricto`: todo conjunto infinito admite un C-rayo **estricto** (sin clases `~`
  no triviales), denso y sin extremos (`S ≃ S × ℚ` con el orden lexicográfico).
* `lin_orden_fuerte`: en ese pivote de `Lin ℚ` hay un rayo estricto que cumple Ax4 (a), (b) y
  además no tiene mínimo.
-/

set_option linter.unusedSectionVars false

namespace Orden

open Resto Resto.Valuado Dimz Dimz.Sato Finsupp

/-! ## Rayos estrictos densos sin extremos en conjuntos infinitos -/

/-- Todo conjunto infinito admite un C-rayo estricto, denso, sin máximo ni mínimo. -/
theorem existe_rayo_estricto {β : Type*} (S : Set β) (hS : S.Infinite) :
    ∃ r, EsRayo S r ∧ (∀ X ∈ S, ∀ Y ∈ S, r X = r Y → X = Y) ∧ Ax4a S r ∧
      (∀ X ∈ S, ∃ Y ∈ S, Menor r X Y) ∧ (∀ X ∈ S, ∃ Y ∈ S, Menor r Y X) := by
  classical
  letI : LinearOrder S := IsWellOrder.linearOrder WellOrderingRel
  have hinf : Infinite S := hS.to_subtype
  have hc : Cardinal.mk (S × ℚ) = Cardinal.mk S := by
    simp only [Cardinal.mk_prod, Cardinal.lift_uzero, Cardinal.mkRat, Cardinal.lift_aleph0]
    exact Cardinal.mul_eq_left (Cardinal.infinite_iff.1 hinf) (Cardinal.infinite_iff.1 hinf)
      Cardinal.aleph0_ne_zero
  obtain ⟨e₀⟩ := Cardinal.eq.1 hc
  let e : S ×ₗ ℚ ≃ S := (toLex (α := S × ℚ)).symm.trans e₀
  -- `g : β → S ×ₗ ℚ`, biyectiva sobre `S`
  let g : β → S ×ₗ ℚ := fun x => if h : x ∈ S then e.symm ⟨x, h⟩ else e.symm (Classical.arbitrary S)
  have hg : ∀ x (h : x ∈ S), g x = e.symm ⟨x, h⟩ := fun x h => by simp [g, h]
  have ginj : ∀ x ∈ S, ∀ y ∈ S, g x = g y → x = y := by
    intro x hx y hy hxy
    rw [hg x hx, hg y hy] at hxy
    exact congrArg Subtype.val (e.symm.injective hxy)
  have gsurj : ∀ z, ∃ x ∈ S, g x = z := fun z =>
    ⟨(e z).1, (e z).2, by rw [hg _ (e z).2]; simp⟩
  let r : β → Set β := fun X => {Y | Y ∈ S ∧ g X ≤ g Y}
  have hr : EsRayo S r :=
    rayo_de_preorden S (fun Y X => g X ≤ g Y) (fun _ => le_rfl)
      (fun _ _ _ h1 h2 => h2.trans h1) (fun x y => le_total (g y) (g x))
  have hmen : ∀ B ∈ S, ∀ C ∈ S, Menor r B C ↔ g B < g C := by
    intro B hB C hC
    constructor
    · rintro ⟨-, h⟩
      by_contra hn
      exact h fun Y ⟨hY, hBY⟩ => ⟨hY, (not_lt.1 hn).trans hBY⟩
    · intro h
      exact ⟨fun Y ⟨hY, hCY⟩ => ⟨hY, h.le.trans hCY⟩,
        fun hs => absurd (hs ⟨hB, le_rfl⟩).2 (not_le.2 h)⟩
  refine ⟨r, hr, ?_, ?_, ?_, ?_⟩
  · intro X hX Y hY hXY
    have h1 : Y ∈ r X := hXY ▸ (hr.mem_self hY)
    have h2 : X ∈ r Y := hXY ▸ (hr.mem_self hX)
    exact ginj X hX Y hY (le_antisymm h1.2 h2.2)
  · intro B hB C hC h
    rw [hmen B hB C hC] at h
    obtain ⟨z, hz1, hz2⟩ := exists_between h
    obtain ⟨D, hD, rfl⟩ := gsurj z
    exact ⟨D, hD, (hmen B hB D hD).2 hz1, (hmen D hD C hC).2 hz2⟩
  · intro X hX
    obtain ⟨z, hz⟩ := exists_gt (g X)
    obtain ⟨D, hD, rfl⟩ := gsurj z
    exact ⟨D, hD, (hmen X hX D hD).2 hz⟩
  · intro X hX
    obtain ⟨z, hz⟩ := exists_lt (g X)
    obtain ⟨D, hD, rfl⟩ := gsurj z
    exact ⟨D, hD, (hmen D hD X hX).2 hz⟩

/-! ## Un pivote infinito en `Lin K` -/

variable {K : Type*} [Field K]

theorem v_lin (A : Lin K) : v A = dimRel A.1 := rfl

theorem eT_mem (t : K) : e (K := K) 0 + t • e 1 ∈ Wd K 0 2 :=
  Submodule.add_mem _ e0_mem (Submodule.smul_mem _ t e1_mem)

theorem eT_nm (t : K) : e (K := K) 0 + t • e 1 ∉ (piso (K := K)).1 :=
  not_mem_S0 (Or.inl (by simp [e]))

/-- La recta `S0 + ⟨e₀ + t e₁⟩`. -/
noncomputable def rT (t : K) : Lin K := (piso (K := K)).mas ventPiso (eT_mem t) (eT_nm t)

theorem rT_inj : Function.Injective (rT (K := K)) := by
  intro t s h
  have hm : e (K := K) 0 + s • e 1 ∈ (rT t).1 := h ▸ Lin.mem_mas _ _ _ _
  obtain ⟨c, h0, h1⟩ := coord hm
  simp [e] at h0 h1
  rw [← h0] at h1
  simpa using h1.symm

theorem ventPiso3 : Ventana (piso (K := K)).1 0 3 := ⟨by norm_num, le_rfl, S_mono (by norm_num)⟩

theorem ventTecho3 : Ventana (techo (K := K)).1 0 3 :=
  show Ventana (S K 2) 0 3 from ⟨by norm_num, S_mono (by norm_num), S_mono (by norm_num)⟩

theorem e2_mem : e (K := K) 2 ∈ Wd K 0 3 := single_mem_supported K _ ⟨by norm_num, by norm_num⟩

theorem e2_nm_piso : e (K := K) 2 ∉ (piso (K := K)).1 := fun h => by
  have := apply_eq_zero_of_mem_S h (by norm_num : (0 : ℤ) ≤ 2)
  simp [e] at this

theorem e2_nm_techo : e (K := K) 2 ∉ (techo (K := K)).1 := single_not_mem_S 2

/-- `A = S0 + ⟨e₂⟩`. -/
noncomputable def linA : Lin K := (piso (K := K)).mas ventPiso3 e2_mem e2_nm_piso

theorem v_piso : v (piso (K := K)) = 0 := dimRel_S 0
theorem v_techo : v (techo (K := K)) = 2 := dimRel_S 2

theorem v_linA : v (linA (K := K)) = 1 := by
  rw [v_lin, linA, Lin.mas_dim]; exact congrArg (· + 1) (dimRel_S 0)

theorem techo_sup_linA :
    techo ⊔ linA (K := K) = (techo (K := K)).mas ventTecho3 e2_mem e2_nm_techo := by
  apply Subtype.ext
  show S K 2 ⊔ (S K 0 ⊔ K ∙ e 2) = S K 2 ⊔ K ∙ e 2
  rw [← sup_assoc, sup_eq_left.2 (S_mono (K := K) (show (0:ℤ) ≤ 2 by norm_num))]

/-- `(S0 + ⟨e₂⟩, S2)` es un par 1-pivotal de `Lin K`. -/
theorem lin_parPivotal : ParPivotal (linA (K := K)) techo := by
  refine ⟨by rw [v_techo, v_linA]; norm_num, ?_⟩
  rw [techo_sup_linA, v_lin, Lin.mas_dim, v_techo]
  exact congrArg (· + 1) (dimRel_S 2)

theorem lin_fondo : linA (K := K) ⊓ techo = piso := by
  have h := v_fondo (lin_parPivotal (K := K))
  rw [v_linA] at h
  have hle : piso ≤ linA (K := K) ⊓ techo := le_inf (Lin.le_mas _ _ _ _) piso_le_techo
  exact (eq_of_le_v hle (by rw [v_piso, h]; norm_num)).symm

theorem rT_mem (t : K) : rT t ∈ PivDer (linA (K := K)) techo := by
  rw [mem_pivDer_iff lin_parPivotal, lin_fondo]
  refine ⟨Lin.le_mas _ _ _ _, Lin.mas_le _ _ _ _ _ piso_le_techo (in_techo (eT_mem t)), ?_⟩
  rw [v_linA, v_lin, rT, Lin.mas_dim]
  exact congrArg (· + 1) (dimRel_S 0)

/-- **Si `K` es infinito, el 1-pivote derecho de `(S0 + ⟨e₂⟩, S2)` es infinito.** -/
theorem lin_pivote_infinito [Infinite K] : (PivDer (linA (K := K)) techo).Infinite :=
  Set.infinite_of_injective_forall_mem rT_inj rT_mem

/-- **Orden fuerte en `Lin ℚ`**: en ese pivote hay un C-rayo estricto con Ax4 (a), (b) y sin
mínimo (versión simétrica de Ax4 (b)). -/
theorem lin_orden_fuerte :
    let S := PivDer (linA (K := ℚ)) techo
    ∃ r, EsRayo S r ∧ (∀ X ∈ S, ∀ Y ∈ S, r X = r Y → X = Y) ∧ Ax4a S r ∧ Ax4b S r ∧
      (∀ X ∈ S, ∃ Y ∈ S, Menor r Y X) := by
  intro S
  obtain ⟨r, hr, hinj, ha, hmax, hmin⟩ := existe_rayo_estricto S lin_pivote_infinito
  refine ⟨r, hr, hinj, ha, ?_, hmin⟩
  intro B _ C hC _
  obtain ⟨Y, hY, hCY⟩ := hmax C hC
  refine ⟨Y, (hr.mem_iff hC hY).2 hCY.1, fun e => menor_irrefl r C (e ▸ hCY)⟩

end Orden
