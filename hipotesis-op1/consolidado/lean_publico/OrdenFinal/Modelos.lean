import OrdenFinal.Cuadrados
import OrdenFinal.ModeloLinK
import DistribMin.LibreP
import Hilbert.Exponentes

/-!
# El orden en los modelos del sistema: quién admite AxO1 y AxO2

* `rec_infinita`: en `Lin K` con `K` infinito, **toda** recta sobre **todo** fondo tiene infinitos
  puntos; por eso hay una relación que cumple AxO1 (`linK_AxO1`).
* `linK_finito_sin_AxO1`: con `K` finito, la recta `S (n+2)` sobre `S n` es finita con al menos
  tres puntos, en todo nivel `n`: ninguna relación cumple AxO1.
* `AxO2_no_se_deduce`: en `Lin ℂ` hay relaciones que cumplen AxO1, y ninguna de ellas cumple
  AxO2. **AxO2 no se deduce del sistema más AxO1.**
* `AxO1_no_se_deduce_de_AxO2`: la relación vacía cumple AxO2 en todo modelo y no cumple AxO1 en
  `Lin K` (en ningún nivel). **AxO1 no se deduce del sistema más AxO2.**
* `linOrd_AxO1_AxO2`: en `Lin K` con `K` cuerpo ordenado (`ℚ`, `ℝ`, …) la separación por el signo
  de la razón doble cumple AxO1 y AxO2 sobre todo fondo.
* `libreP_orden_trivial`, `exponentes_orden_trivial`: en `LibreP` (con pares sin `m`) y en el
  modelo de exponentes `ℚ₊ ≅ ℕ →₀ ℤ`, sobre toda cota de todo nivel: la separación vacía es
  compatible, toda separación compatible es vacía y cada carta tiene a lo sumo un punto afín.
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace OrdenFinal

open Orden Resto Resto.Valuado Dimz Dimz.Sato Finsupp

section Lin

variable {K : Type*} [Field K]

/-- Dos vectores independientes en una recta de `Lin K` (cualquier cuerpo). -/
theorem base_K {o ℓ : Lin K} (hℓ : Rec o ℓ) : ∃ e f, Indep o.1 e f ∧ e ∈ ℓ.1 ∧ f ∈ ℓ.1 := by
  have hoℓ : o ≠ ℓ := by intro h; have := hℓ.2; rw [h] at this; omega
  obtain ⟨e, he, heo⟩ := exists_mem_notMem_of_lt
    (lt_of_le_of_ne (lin_le.1 hℓ.1) (fun h => hoℓ (Subtype.ext h)))
  obtain ⟨E, hE, hEℓ, heE⟩ := pto_of_vec hℓ.1 he heo
  have hEne : E ≠ ℓ := by intro h; have := hE.2; rw [h, hℓ.2] at this; omega
  obtain ⟨f, hf, hfE⟩ := exists_mem_notMem_of_lt
    (lt_of_le_of_ne (lin_le.1 hEℓ) (fun h => hEne (Subtype.ext h)))
  have hfo : f ∉ o.1 := fun h => hfE (lin_le.1 hE.1 h)
  obtain ⟨F, hF, hFℓ, hfF⟩ := pto_of_vec hℓ.1 hf hfo
  have hEF : E ≠ F := fun h => hfE (h ▸ hfF)
  exact ⟨e, f, indep_of_ne hE hF hEF heE heo hfF hfo, he, hf⟩

/-- **Con `K` infinito, toda recta de `Lin K` sobre todo fondo tiene infinitos puntos.** -/
theorem rec_infinita [Infinite K] {o ℓ : Lin K} (hℓ : Rec o ℓ) : (Ptos o ℓ).Infinite := by
  obtain ⟨e, f, hi, he, hf⟩ := base_K hℓ
  have hm : ∀ t : K, e + t • f ∈ ℓ.1 := fun t => ℓ.1.add_mem he (ℓ.1.smul_mem t hf)
  have hnm : ∀ t : K, e + t • f ∉ o.1 := fun t h => by
    have := (hi 1 t (by rwa [one_smul])).1; exact one_ne_zero this
  let φ : K → Lin K := fun t => spanL o ℓ hℓ.1 (e + t • f) (hm t)
  have hφ : ∀ t, φ t ∈ Ptos o ℓ := fun t => ⟨spanL_pto hℓ.1 (hm t) (hnm t), spanL_le _ _ _ _ _⟩
  refine Set.infinite_of_injective_forall_mem (f := φ) ?_ hφ
  intro s t hst
  have hx : e + s • f ∈ (φ t).1 := hst ▸ mem_spanL o ℓ hℓ.1 (e + s • f) (hm s)
  obtain ⟨c, hc⟩ := prop_rep (hφ t).1 (mem_spanL o ℓ hℓ.1 _ (hm t)) (hnm t) hx
  have e1 : e + s • f - c • (e + t • f) = (1 - c) • e + (s - c * t) • f := by
    simp only [smul_add, smul_smul, sub_smul, one_smul]; abel
  rw [e1] at hc
  obtain ⟨h1, h2⟩ := hi _ _ hc
  have hc1 : c = 1 := by linear_combination -h1
  rw [hc1, one_mul] at h2
  exact sub_eq_zero.1 h2

/-- **Con `K` infinito hay una relación que cumple AxO1 en `Lin K`.** -/
theorem linK_AxO1 [Infinite K] : ∃ S : Lin K → Lin K → Lin K → Lin K → Prop, AxO1 S :=
  existe_AxO1_iff.2 fun _ _ hℓ => Or.inl (rec_infinita hℓ)

/-- **Con `K` finito no hay AxO1**, sobre el fondo `S n` de cualquier nivel `n`. -/
theorem linK_finito_sin_AxO1 [Finite K] (n : ℤ) (S : Lin K → Lin K → Lin K → Lin K → Prop) :
    ¬ Sep (Ptos (pisoN n) (techoN n)) (SepEn S (pisoN n) (techoN n)) := by
  intro h
  have hfin : (Ptos (pisoN (K := K) n) (techoN n)).Finite := by
    refine (Set.finite_range (fun x : Option K => x.elim (P3 n 0 1 0) (fun t => P3 n 1 t 0))).subset ?_
    intro D hD
    rcases punto_de_recta hD with rfl | ⟨t, rfl⟩
    · exact ⟨none, rfl⟩
    · exact ⟨some t, rfl⟩
  exact sep_finito hfin h (X_mem 0) (X_mem 1) Q_mem (fun e => zero_ne_one (X_inj e)) (X_ne_Q 0)
    (X_ne_Q 1)

theorem linK_finito_sin_AxO1' [Finite K] :
    ¬ ∃ S : Lin K → Lin K → Lin K → Lin K → Prop, AxO1 S :=
  fun ⟨S, hS⟩ => linK_finito_sin_AxO1 0 S (hS _ _ (rec_techoN 0))

/-- La relación vacía cumple AxO2 en todo retículo con valuación. -/
theorem AxO2_vacia {α : Type*} [Lattice α] [Valuado α] :
    AxO2 (α := α) (fun _ _ _ _ => False) := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h; exact h.1.elim

/-- La relación vacía no cumple AxO1 en `Lin K`, en ningún nivel. -/
theorem vacia_no_AxO1 (n : ℤ) :
    ¬ Sep (Ptos (pisoN (K := K) n) (techoN n)) (SepEn (fun _ _ _ _ => False) (pisoN n) (techoN n)) :=
  fun h => by
    obtain ⟨d, hd⟩ := h.ext (X_mem (n := n) 0) Q_mem (X_mem 1) (X_ne_Q 0)
      (fun e => zero_ne_one (X_inj e)) (Ne.symm (X_ne_Q 1))
    exact hd.1

/-- **AxO1 no se deduce del sistema y AxO2**: en `Lin K` (cualquier cuerpo, por ejemplo `ℚ`) la
relación vacía cumple AxO2 y no AxO1. -/
theorem AxO1_no_se_deduce_de_AxO2 :
    AxO2 (α := Lin K) (fun _ _ _ _ => False) ∧ ¬ AxO1 (α := Lin K) (fun _ _ _ _ => False) :=
  ⟨AxO2_vacia, fun h => vacia_no_AxO1 0 (h _ _ (rec_techoN 0))⟩

end Lin

/-- **AxO2 no se deduce del sistema y AxO1**: `Lin ℂ` (modelo del sistema) tiene relaciones que
cumplen AxO1, y ninguna de ellas cumple AxO2; la contradicción aparece sobre el fondo `S n` de
cualquier nivel `n`. -/
theorem AxO2_no_se_deduce :
    (∃ S : Lin ℂ → Lin ℂ → Lin ℂ → Lin ℂ → Prop, AxO1 S) ∧
    ∀ S : Lin ℂ → Lin ℂ → Lin ℂ → Lin ℂ → Prop, AxO1 S → ¬ AxO2 S :=
  ⟨linK_AxO1, fun S h1 h2 => linC_sin_orden 0 S (h1 _ _ (rec_techoN 0)) h2⟩

/-- **En `Lin K` con `K` cuerpo ordenado** (`ℚ`, `ℝ`, `ℚ(√2)`, …) la separación por la razón
doble cumple AxO1 y AxO2 sobre todo fondo. -/
theorem linOrd_AxO1_AxO2 (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    AxO1 (OK.linSep (K := K)) ∧ AxO2 (OK.linSep (K := K)) :=
  ⟨OK.lin_AxO1, OK.lin_AxO2⟩

theorem linR_AxO1_AxO2 : AxO1 (OK.linSep (K := ℝ)) ∧ AxO2 (OK.linSep (K := ℝ)) :=
  linOrd_AxO1_AxO2 ℝ

/-! ## Modelos con `D ≡ 0` sobre toda cota -/

section LibreP

open Dimz.LibreP Dimz.EstructuraConglomerado Hilbert Hilbert.Puente

attribute [local instance] EstructuraConglomerado.congSetoid

/-- **`LibreP`** (modelo del sistema con pares sin `m`): sobre toda cota de todo nivel, la
separación vacía es compatible, toda separación compatible es vacía en las rectas y cada carta
tiene a lo sumo un punto afín. -/
theorem libreP_orden_trivial :
    AxO1S (P := ClaseO LibreP) (fun _ _ _ _ => False) ∧
    AxO2S (P := ClaseO LibreP) (fun _ _ _ _ => False) ∧
    (∀ S : ClaseO LibreP → ClaseO LibreP → ClaseO LibreP → ClaseO LibreP → Prop, AxO1S S →
      ∀ (L : ClaseO LibreP) (o ℓ a b c d : Arriba L), Rec o ℓ → ¬ SepEn (enArr S) o ℓ a b c d) ∧
    (∀ (L : ClaseO LibreP) (o Q h A C : Arriba L), Pla o Q → Rec o h → h ≤ Q → Afin o Q h A →
      Afin o Q h C → A = C) :=
  sistema_distrib_orden_trivial (P := ClaseO LibreP) (fun _ a b c => Resto.LibrePDist.D_libreP a b c)

end LibreP

section Exponentes

open Hilbert Hilbert.Exponentes

theorem E_coe_inf {L : E} (x y : Arriba L) : (x ⊓ y).1 = x.1 ⊓ y.1 :=
  Arriba.coe_inf_eq isGLB_pair

/-- En el modelo de exponentes (`ℚ₊`) el defecto es nulo sobre toda cota. -/
theorem D_E {L : E} (a b c : Arriba L) : D a b c = 0 := by
  rw [← dist_inf_iff]
  apply Subtype.ext
  rw [E_coe_inf, Arriba.coe_sup, Arriba.coe_sup, E_coe_inf, E_coe_inf]
  ext i
  simp only [inf_app, sup_app]
  exact min_max_distrib_left _ _ _

/-- **`ℚ₊` (exponentes)**: sobre toda cota de todo nivel la separación vacía es compatible, toda
separación compatible es vacía en las rectas y cada carta tiene a lo sumo un punto afín. -/
theorem exponentes_orden_trivial :
    AxO1S (P := E) (fun _ _ _ _ => False) ∧ AxO2S (P := E) (fun _ _ _ _ => False) ∧
    (∀ S : E → E → E → E → Prop, AxO1S S →
      ∀ (L : E) (o ℓ a b c d : Arriba L), Rec o ℓ → ¬ SepEn (enArr S) o ℓ a b c d) ∧
    (∀ (L : E) (o Q h A C : Arriba L), Pla o Q → Rec o h → h ≤ Q → Afin o Q h A →
      Afin o Q h C → A = C) :=
  sistema_distrib_orden_trivial (fun _ a b c => D_E a b c)

end Exponentes

end OrdenFinal
