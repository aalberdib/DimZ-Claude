import Morfismos.Lineal
import Morfismos.Reticulo
import AnillosFondos.ProductoLin

/-!
# Las demás pruebas escritas de la sección

* `criterio_ax3`: condición sobre `φ` para que la meta cumpla Ax3.
* `proyJ_reticular`: quedarse con los exponentes de un conjunto infinito de primos.
* `lin_no_en_Qpos`: no hay incrustación de `Lin K` en `ℚ₊`.
* `ext_encaja`: la extensión de cuerpos `W ↦ L·W`, de `Lin K` en `Lin L`.
* `producto_incluye`, `producto_proyecta`: el producto de dos modelos reticulados.
* `mas_recta`: `W ↦ W + ⟨v⟩` conserva `u` y `⇧`, y no `⇩`, en todo nivel.
-/

set_option linter.style.show false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace Dimz.Morfismos

open Conglomerado EstructuraConglomerado Sato Finsupp

section Criterio
variable {𝒞 𝒜 : Type*} [EstructuraConglomerado 𝒞] [EstructuraConglomerado 𝒜]

/-- **Un criterio para el Ax3 en la meta.** -/
theorem criterio_ax3 {φ : 𝒞 → 𝒜} (hm : Mono φ) {s : ℤ} (hs : Traslada φ s) (hsob : CSobre φ)
    (h1 : ∀ A B, ∃ C, δ C = δ B - 1 ∧ C ≤ᵤ B ∧ ¬ φ A ≤ᵤ φ C)
    (h2 : ∀ A B, ∃ D, δ D = δ A + 1 ∧ A ≤ᵤ D ∧ ¬ φ D ≤ᵤ φ B) : Ax3aPred 𝒜 ∧ Ax3bSuc 𝒜 := by
  constructor
  · intro X Y
    obtain ⟨A, hA⟩ := hsob X
    obtain ⟨B, hB⟩ := hsob Y
    obtain ⟨C, c1, c2, c3⟩ := h1 A B
    refine ⟨φ C, ?_, prop14b (hm _ _ c2) hB, fun q => c3 (prop15c (prop13b hA) q)⟩
    have := hB.1; rw [hs] at this ⊢; omega
  · intro X Y
    obtain ⟨A, hA⟩ := hsob X
    obtain ⟨B, hB⟩ := hsob Y
    obtain ⟨D, c1, c2, c3⟩ := h2 A B
    refine ⟨φ D, ?_, prop15c (prop13b hA.symm) (hm _ _ c2), fun q => c3 (prop14b q hB.symm)⟩
    have := hA.1; rw [hs] at this ⊢; omega

end Criterio

/-! ## Quedarse con algunos primos -/

section ProyJ
variable (J : Set ℕ)

/-- Los exponentes de los primos de `J`. -/
noncomputable def proyJ (A : Qpos) : Libre J Unit :=
  ⟨A.v.comapDomain Subtype.val Subtype.val_injective.injOn, ()⟩

theorem proyJ_ap (A : Qpos) (j : J) : (proyJ J A).v j = A.v j := rfl

/-- **Con `J` infinito la proyección es reticular y sobreyectiva, y la meta es un modelo.** -/
theorem proyJ_reticular [Infinite J] : Reticular (proyJ J) ∧ Function.Surjective (proyJ J) := by
  refine ⟨⟨fun {A B E} h => ?_, fun {A B E} h => ?_⟩, fun p => ?_⟩
  · have e := sup_Qpos h
    have hj : ∀ j : J, (proyJ J E).v j = max ((proyJ J A).v j) ((proyJ J B).v j) := fun j => by
      rw [proyJ_ap, proyJ_ap, proyJ_ap, e]; rfl
    refine ⟨(Libre.u_iff _ _).2 (Finsupp.le_def.2 fun j => ?_),
      (Libre.u_iff _ _).2 (Finsupp.le_def.2 fun j => ?_), fun X h1 h2 =>
      (Libre.u_iff _ _).2 (Finsupp.le_def.2 fun j => ?_)⟩
    · rw [hj]; exact le_max_left _ _
    · rw [hj]; exact le_max_right _ _
    · rw [hj]; exact max_le (Finsupp.le_def.1 ((Libre.u_iff _ _).1 h1) j)
        (Finsupp.le_def.1 ((Libre.u_iff _ _).1 h2) j)
  · have e := inf_Qpos' h
    have hj : ∀ j : J, (proyJ J E).v j = min ((proyJ J A).v j) ((proyJ J B).v j) := fun j => by
      rw [proyJ_ap, proyJ_ap, proyJ_ap, e]; rfl
    refine ⟨(Libre.u_iff _ _).2 (Finsupp.le_def.2 fun j => ?_),
      (Libre.u_iff _ _).2 (Finsupp.le_def.2 fun j => ?_), fun X h1 h2 =>
      (Libre.u_iff _ _).2 (Finsupp.le_def.2 fun j => ?_)⟩
    · rw [hj]; exact min_le_left _ _
    · rw [hj]; exact min_le_right _ _
    · rw [hj]; exact le_min (Finsupp.le_def.1 ((Libre.u_iff _ _).1 h1) j)
        (Finsupp.le_def.1 ((Libre.u_iff _ _).1 h2) j)
  · refine ⟨⟨p.v.embDomain (Function.Embedding.subtype _), ()⟩, Libre.ext (Finsupp.ext fun j => ?_) rfl⟩
    rw [proyJ_ap]
    exact Finsupp.embDomain_apply_self (Function.Embedding.subtype (· ∈ J)) p.v j

end ProyJ

/-! ## `Lin K` no cabe en `ℚ₊` -/

/-- En `ℚ₊` no hay tres objetos no congruentes entre `O` y `E` cuando `E` está dos niveles sobre `O`. -/
theorem Qpos_sin_rombo {O A B C E : Qpos} (a1 : t O A) (a2 : t A E) (b1 : t O B) (b2 : t B E)
    (c1 : t O C) (c2 : t C E) (hab : ¬ A ≅ₜ B) (hac : ¬ A ≅ₜ C) (hbc : ¬ B ≅ₜ C) : False := by
  classical
  obtain ⟨i, hi⟩ := (Libre.t_iff _ _).1 a1
  obtain ⟨j, hj⟩ := (Libre.t_iff _ _).1 b1
  obtain ⟨k, hk⟩ := (Libre.t_iff _ _).1 c1
  obtain ⟨x, hx⟩ := (Libre.t_iff _ _).1 a2
  have hij : i ≠ j := fun e => hab (Libre.cong_iff.2 (by rw [hi, hj, e]))
  have hik : i ≠ k := fun e => hac (Libre.cong_iff.2 (by rw [hi, hk, e]))
  have hjk : j ≠ k := fun e => hbc (Libre.cong_iff.2 (by rw [hj, hk, e]))
  have lb : B.v ≤ E.v := (Libre.u_iff _ _).1 (prop13a b2)
  have lc : C.v ≤ E.v := (Libre.u_iff _ _).1 (prop13a c2)
  have rj := Finsupp.le_def.1 lb j
  have rk := Finsupp.le_def.1 lc k
  rw [hx, hi, hj] at rj
  rw [hx, hi, hk] at rk
  simp only [Finsupp.add_apply, Finsupp.single_apply, if_true] at rj rk
  split_ifs at rj rk <;> omega

variable {K : Type*} [Field K]

/-- **No hay incrustación de `Lin K` en `ℚ₊`**: tres rectas de un plano no caben. -/
theorem lin_no_en_Qpos : ¬ ∃ φ : Lin K → Qpos, Incrustacion φ := by
  rintro ⟨φ, h⟩
  let O : Lin K := ⟨S K 0, 0, 0, le_rfl, le_rfl, le_rfl⟩
  have m0 : ∀ x : ℤ →₀ K, x ∈ S K 0 → x 0 = 0 ∧ x 1 = 0 := fun x hx => by
    have hx' : ∀ n, x n ≠ 0 → n < 0 := fun n hn =>
      (mem_supported K x).1 hx (Finsupp.mem_support_iff.2 hn)
    exact ⟨by by_contra k; exact absurd (hx' 0 k) (by omega),
      by by_contra k; exact absurd (hx' 1 k) (by omega)⟩
  -- el subespacio `S₀ + ⟨x⟩`
  have mk : ∀ (W : Submodule K (ℤ →₀ K)) (hW : Conm W) (x : ℤ →₀ K), x ∉ W →
      ∃ A : Lin K, A.1 = W ⊔ Submodule.span K {x} := fun W hW x hx => by
    obtain ⟨a, b, hA⟩ := hW
    obtain ⟨c, hc⟩ := x.support.bddAbove
    have hc' : x ∈ S K (max b (c + 1)) := (mem_supported K x).2 fun n hn => by
      have := hc hn; show n < max b (c + 1); omega
    exact ⟨⟨W ⊔ Submodule.span K {x}, a, max b (c + 1), by have := hA.1; omega,
      hA.2.1.trans le_sup_left, sup_le (hA.2.2.trans (S_mono (le_max_left _ _)))
        ((Submodule.span_singleton_le_iff_mem _ _).2 hc')⟩, rfl⟩
  have hker : ∀ (f : (ℤ →₀ K) →ₗ[K] K) (x : ℤ →₀ K) (W : Submodule K (ℤ →₀ K)), (∀ w ∈ S K 0, f w = 0) →
      f x = 0 → W = S K 0 ⊔ Submodule.span K {x} → ∀ w ∈ W, f w = 0 := fun f x W h1 h2 e => by
    have : W ≤ LinearMap.ker f := by
      rw [e]; exact sup_le h1 ((Submodule.span_singleton_le_iff_mem _ _).2 h2)
    exact this
  let p0 : (ℤ →₀ K) →ₗ[K] K := Finsupp.lapply 0
  let p1 : (ℤ →₀ K) →ₗ[K] K := Finsupp.lapply 1
  let u : ℤ →₀ K := single 0 1
  let w : ℤ →₀ K := single 1 1
  have pu : p0 u = 1 ∧ p1 u = 0 := by
    constructor <;> (show u _ = _; simp [u])
  have pw : p0 w = 0 ∧ p1 w = 1 := by
    constructor <;> (show w _ = _; simp [w])
  have nu : u ∉ S K 0 := fun q => one_ne_zero (pu.1.symm.trans (m0 u q).1)
  have nw : w ∉ S K 0 := fun q => one_ne_zero (pw.2.symm.trans (m0 w q).2)
  have nuw : u + w ∉ S K 0 := fun q => one_ne_zero (α := K) (by
    have := (m0 _ q).1; rwa [show (u + w) 0 = p0 u + p0 w from rfl, pu.1, pw.1, add_zero] at this)
  obtain ⟨A, hA⟩ := mk _ O.2 u nu
  obtain ⟨B, hB⟩ := mk _ O.2 w nw
  obtain ⟨C, hC⟩ := mk _ O.2 (u + w) nuw
  have fA : ∀ z ∈ A.1, p1 z = 0 := hker p1 u _ (fun z hz => (m0 z hz).2) pu.2 hA
  have fB : ∀ z ∈ B.1, p0 z = 0 := hker p0 w _ (fun z hz => (m0 z hz).1) pw.1 hB
  have fC : ∀ z ∈ C.1, (p0 - p1) z = 0 := hker (p0 - p1) (u + w) _
    (fun z hz => by rw [LinearMap.sub_apply]; rw [show p0 z = z 0 from rfl, show p1 z = z 1 from rfl,
      (m0 z hz).1, (m0 z hz).2, sub_self])
    (by rw [LinearMap.sub_apply, map_add, map_add, pu.1, pu.2, pw.1, pw.2]; ring) hC
  have iA : u ∈ A.1 := by rw [hA]; exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self u)
  have iB : w ∈ B.1 := by rw [hB]; exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self w)
  have iC : u + w ∈ C.1 := by rw [hC]; exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  have wA : w ∉ A.1 := fun q => one_ne_zero (pw.2.symm.trans (fA w q))
  have uB : u ∉ B.1 := fun q => one_ne_zero (pu.1.symm.trans (fB u q))
  have uC : u ∉ C.1 := fun q => one_ne_zero (α := K) (by
    have := fC u q; rwa [LinearMap.sub_apply, pu.1, pu.2, sub_zero] at this)
  obtain ⟨E, hE⟩ := mk _ A.2 w wA
  have s1 : ∀ {W : Submodule K (ℤ →₀ K)} {x : ℤ →₀ K}, Submodule.span K {x} ≤ W ↔ x ∈ W :=
    Submodule.span_singleton_le_iff_mem _ _
  have hO : S K 0 ≤ A.1 := by rw [hA]; exact le_sup_left
  have eB : E.1 = B.1 ⊔ Submodule.span K {u} := by
    rw [hE, hA, hB, sup_assoc, sup_assoc, sup_comm (Submodule.span K {u})]
  have eC : E.1 = C.1 ⊔ Submodule.span K {u} := by
    refine le_antisymm ?_ ?_
    · rw [hE, hA, hC]
      refine sup_le (sup_le (le_sup_left.trans le_sup_left) le_sup_right) (s1.2 ?_)
      have a1 : u + w ∈ (S K 0 ⊔ Submodule.span K {u + w}) ⊔ Submodule.span K {u} :=
        Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
      have a2 : u ∈ (S K 0 ⊔ Submodule.span K {u + w}) ⊔ Submodule.span K {u} :=
        Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
      have := Submodule.sub_mem _ a1 a2
      rwa [add_sub_cancel_left] at this
    · have b1 : u ∈ E.1 := by rw [hE]; exact Submodule.mem_sup_left iA
      have b2 : w ∈ E.1 := by
        rw [hE]; exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
      rw [hC]
      exact sup_le (sup_le (hO.trans (by rw [hE]; exact le_sup_left)) (s1.2 (add_mem b1 b2))) (s1.2 b1)
  have T := h.esT
  have ne : ∀ {X Y : Lin K} (x : ℤ →₀ K), x ∈ X.1 → x ∉ Y.1 → ¬ φ X ≅ₜ φ Y := fun x h1 h2 e =>
    h2 (RedModular.cong_iff.1 (h.cIny _ _ e) ▸ h1)
  exact Qpos_sin_rombo (T _ _ ((lin_t_iff O A).2 ⟨u, nu, hA⟩)) (T _ _ ((lin_t_iff A E).2 ⟨w, wA, hE⟩))
    (T _ _ ((lin_t_iff O B).2 ⟨w, nw, hB⟩)) (T _ _ ((lin_t_iff B E).2 ⟨u, uB, eB⟩))
    (T _ _ ((lin_t_iff O C).2 ⟨u + w, nuw, hC⟩)) (T _ _ ((lin_t_iff C E).2 ⟨u, uC, eC⟩))
    (ne u iA uB) (ne u iA uC) fun e => by
      have := RedModular.cong_iff.1 (h.cIny _ _ e)
      have q : (p0 - p1) w = 0 := fC w (this ▸ iB)
      rw [LinearMap.sub_apply, pw.1, pw.2, zero_sub, neg_eq_zero] at q
      exact one_ne_zero q

/-! ## Producto de dos modelos reticulados -/

section Prod
variable {P Q : Type*} [Lattice P] [RedModular P] [Lattice Q] [RedModular Q]

/-- `W ↦ (W, x₀)` es una incrustación de traslación `δ x₀`. -/
theorem producto_incluye (x₀ : Q) : Incrustacion (fun p : P => ((p, x₀) : P × Q)) ∧
    Traslada (fun p : P => ((p, x₀) : P × Q)) (RedModular.δr x₀) := by
  refine ⟨⟨fun A B e => ?_, fun A B e => ?_, fun A B e => ?_⟩, fun A => rfl⟩
  · obtain ⟨h1, h2⟩ := (RedModular.t_iff A B).1 e
    refine (RedModular.t_iff (P := P × Q) _ _).2 ⟨⟨h1, le_rfl⟩, ?_⟩
    show RedModular.δr B + RedModular.δr x₀ = RedModular.δr A + RedModular.δr x₀ + 1
    omega
  · rw [RedModular.cong_iff.1 e]; exact cong_refl _
  · exact RedModular.cong_iff.2 (congrArg Prod.fst (RedModular.cong_iff.1 e))

/-- La proyección es reticular y sobreyectiva. -/
theorem producto_proyecta [Nonempty Q] : Reticular (Prod.fst : P × Q → P) ∧
    Function.Surjective (Prod.fst : P × Q → P) := by
  refine ⟨⟨fun {A B E} h => ?_, fun {A B E} h => ?_⟩, Prod.fst_surjective⟩
  · have h1 := RedModular.u_iff.1 h.1
    have h2 := RedModular.u_iff.1 h.2.1
    have h3 := RedModular.u_iff.1 (h.2.2 (A ⊔ B) (RedModular.u_iff.2 le_sup_left)
      (RedModular.u_iff.2 le_sup_right))
    exact ⟨RedModular.u_iff.2 h1.1, RedModular.u_iff.2 h2.1, fun X a b => RedModular.u_iff.2
      (h3.1.trans (sup_le (RedModular.u_iff.1 a) (RedModular.u_iff.1 b)))⟩
  · have h1 := RedModular.u_iff.1 h.1
    have h2 := RedModular.u_iff.1 h.2.1
    have h3 := RedModular.u_iff.1 (h.2.2 (A ⊓ B) (RedModular.u_iff.2 inf_le_left)
      (RedModular.u_iff.2 inf_le_right))
    exact ⟨RedModular.u_iff.2 h1.1, RedModular.u_iff.2 h2.1, fun X a b => RedModular.u_iff.2
      ((le_inf (RedModular.u_iff.1 a) (RedModular.u_iff.1 b)).trans h3.1)⟩

end Prod

/-! ## Extensión de cuerpos -/

section Ext
variable (L : Type*) [Field L] [Algebra K L]

/-- `(ℤ →₀ K) → (ℤ →₀ L)`. -/
noncomputable def iotaL : (ℤ →₀ K) →ₗ[K] (ℤ →₀ L) := Finsupp.mapRange.linearMap (Algebra.linearMap K L)

theorem iotaL_ap (x : ℤ →₀ K) (n : ℤ) : iotaL L x n = algebraMap K L (x n) := rfl

/-- `L·W`. -/
noncomputable def extS (W : Submodule K (ℤ →₀ K)) : Submodule L (ℤ →₀ L) := Submodule.span L (iotaL L '' (W : Set (ℤ →₀ K)))

theorem extS_mono {W W' : Submodule K (ℤ →₀ K)} (h : W ≤ W') : extS L W ≤ extS L W' :=
  Submodule.span_mono (Set.image_mono h)

theorem mem_extS {W : Submodule K (ℤ →₀ K)} {w : ℤ →₀ K} (h : w ∈ W) : iotaL L w ∈ extS L W :=
  Submodule.subset_span ⟨w, h, rfl⟩

/-- **`W = L·W ∩ V`.** -/
theorem extS_baja {W : Submodule K (ℤ →₀ K)} {w : ℤ →₀ K} (h : iotaL L w ∈ extS L W) : w ∈ W := by
  by_contra hn
  obtain ⟨f, hf, hfW⟩ := Submodule.exists_le_ker_of_notMem hn
  let F : (ℤ →₀ L) →ₗ[L] L := Finsupp.linearCombination L fun i => algebraMap K L (f (single i 1))
  have hF : ∀ v : ℤ →₀ K, F (iotaL L v) = algebraMap K L (f v) := by
    intro v
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
    | single i a =>
      have e : iotaL L (single i a) = single i (algebraMap K L a) := by
        simp [iotaL, Finsupp.mapRange_single]
      rw [e, Finsupp.linearCombination_single, smul_eq_mul, ← map_mul]
      congr 1
      rw [← smul_eq_mul, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
  have : extS L W ≤ LinearMap.ker F := Submodule.span_le.2 (by
    rintro _ ⟨v, hv, rfl⟩
    show F (iotaL L v) = 0
    rw [hF, hfW hv, map_zero])
  have k : F (iotaL L w) = 0 := this h
  rw [hF] at k
  exact hf ((map_eq_zero _).1 k)

theorem extS_S (n : ℤ) : extS L (S K n) = S L n := by
  refine le_antisymm (Submodule.span_le.2 ?_) fun x hx => ?_
  · rintro _ ⟨v, hv, rfl⟩
    refine (mem_supported L _).2 fun i hi => (mem_supported K v).1 hv (Finsupp.mem_support_iff.2 ?_)
    intro q
    exact Finsupp.mem_support_iff.1 hi (by rw [iotaL_ap, q, map_zero])
  · rw [← Finsupp.sum_single x]
    refine Submodule.sum_mem _ fun i hi => ?_
    have e : single i (x i) = x i • iotaL L (single i (1 : K)) := by
      simp [iotaL, Finsupp.mapRange_single]
    show single i (x i) ∈ _
    rw [e]
    exact Submodule.smul_mem _ _ (mem_extS L (single_mem_supported K _ ((mem_supported L x).1 hx hi)))

theorem extS_mas (W : Submodule K (ℤ →₀ K)) (x : ℤ →₀ K) :
    extS L (W ⊔ Submodule.span K {x}) = extS L W ⊔ Submodule.span L {iotaL L x} := by
  refine le_antisymm (Submodule.span_le.2 ?_) (sup_le (extS_mono L le_sup_left)
    ((Submodule.span_singleton_le_iff_mem _ _).2 (mem_extS L
      (Submodule.mem_sup_right (Submodule.mem_span_singleton_self x)))))
  rintro _ ⟨v, hv, rfl⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hv
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hb
  rw [map_add, map_smul, ← algebraMap_smul L c]
  exact Submodule.add_mem_sup (mem_extS L ha)
    (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))

/-- La extensión de cuerpos como función `Lin K → Lin L`. -/
noncomputable def ext (W : Lin K) : Lin L := ⟨extS L W.1, by
  obtain ⟨a, b, h, h1, h2⟩ := W.2
  exact ⟨a, b, h, by rw [← extS_S (K := K)]; exact extS_mono L h1, by
    rw [← extS_S (K := K)]; exact extS_mono L h2⟩⟩

/-- **`W ↦ L·W` es una incrustación p-dim de `Lin K` en `Lin L`.** (Es fuerte: en `Lin K` todo par
tiene `m`.) -/
theorem ext_encaja : Incrustacion (ext (K := K) L) ∧ EsPdim (ext (K := K) L) := by
  have h : Incrustacion (ext (K := K) L) := by
    refine lin_incrusta (fun A B e => Subtype.ext ?_) fun A B x hx hB => ⟨iotaL L x, fun q => hx
      (extS_baja L q), ?_⟩
    · have e' : extS L A.1 = extS L B.1 := congrArg (fun z : Lin L => z.1) e
      ext w
      exact ⟨fun k => extS_baja L (e' ▸ mem_extS L k), fun k => extS_baja L (e' ▸ mem_extS L k)⟩
    · show extS L B.1 = extS L A.1 ⊔ _
      rw [hB, extS_mas]
  refine ⟨h, ?_⟩
  obtain ⟨s, hs⟩ := h.esT.traslada Ax2O.cota
  have e : dimRel (extS L (S K 0)) = dimRel (S K 0) + s := hs ⟨S K 0, 0, 0, le_rfl, le_rfl, le_rfl⟩
  rw [extS_S, dimRel_S, dimRel_S] at e
  intro A
  have := hs A
  omega

end Ext

/-! ## Sumar una recta vectorial -/

/-- `W ↦ W + ⟨v⟩`. -/
noncomputable def masRecta (v : ℤ →₀ K) (W : Lin K) : Lin K := ⟨W.1 ⊔ Submodule.span K {v}, by
  obtain ⟨a, b, h, h1, h2⟩ := W.2
  obtain ⟨c, hc⟩ := v.support.bddAbove
  have hc' : v ∈ S K (max b (c + 1)) := (mem_supported K v).2 fun n hn => by
    have := hc hn; show n < max b (c + 1); omega
  exact ⟨a, max b (c + 1), by omega, h1.trans le_sup_left,
    sup_le (h2.trans (S_mono (le_max_left _ _))) ((Submodule.span_singleton_le_iff_mem _ _).2 hc')⟩⟩

/-- **Conserva `u` y `⇧` y no conserva `⇩`**, con ejemplo en todo nivel `n`. -/
theorem mas_recta : (∀ v : ℤ →₀ K, Mono (masRecta v) ∧
      ∀ A B : Lin K, masRecta v (A ⊔ B) = masRecta v A ⊔ masRecta v B) ∧
    ∀ n : ℤ, ∃ (v : ℤ →₀ K) (A B : Lin K), δ A = n + 1 ∧ δ B = n + 1 ∧
      masRecta v (A ⊓ B) ≠ masRecta v A ⊓ masRecta v B := by
  refine ⟨fun v => ⟨fun A B e => RedModular.u_iff.2 ?_, fun A B => Subtype.ext ?_⟩, fun n => ?_⟩
  · have := RedModular.u_iff.1 e
    exact sup_le_sup_right (show A.1 ≤ B.1 from this) _
  · show A.1 ⊔ B.1 ⊔ _ = (A.1 ⊔ _) ⊔ (B.1 ⊔ _)
    exact sup_sup_distrib_right _ _ _
  · let O : Lin K := ⟨S K n, n, n, le_rfl, le_rfl, le_rfl⟩
    let u : ℤ →₀ K := single n 1
    let w : ℤ →₀ K := single (n + 1) 1
    have m0 : ∀ x ∈ S K n, x n = 0 ∧ x (n + 1) = 0 := fun x hx => by
      have hx' : ∀ i, x i ≠ 0 → i < n := fun i hi =>
        (mem_supported K x).1 hx (Finsupp.mem_support_iff.2 hi)
      exact ⟨by by_contra k; exact absurd (hx' _ k) (by omega),
        by by_contra k; exact absurd (hx' _ k) (by omega)⟩
    have pu : u n = 1 ∧ u (n + 1) = 0 := by simp [u]
    have pw : w n = 0 ∧ w (n + 1) = 1 := by simp [w]
    have nu : u ∉ S K n := fun q => one_ne_zero (pu.1.symm.trans (m0 u q).1)
    have nw : w ∉ S K n := fun q => one_ne_zero (pw.2.symm.trans (m0 w q).2)
    have s1 : ∀ {W : Submodule K (ℤ →₀ K)} {x : ℤ →₀ K}, Submodule.span K {x} ≤ W ↔ x ∈ W :=
      Submodule.span_singleton_le_iff_mem _ _
    have me : ∀ x : ℤ →₀ K, x ∈ Submodule.span K {x} := Submodule.mem_span_singleton_self
    have dA : dimRel (masRecta u O).1 = n + 1 := by
      show dimRel (S K n ⊔ _) = _
      rw [paso_libre O.2 nu, dimRel_S]
    have dB : dimRel (masRecta w O).1 = n + 1 := by
      show dimRel (S K n ⊔ _) = _
      rw [paso_libre O.2 nw, dimRel_S]
    refine ⟨u + w, masRecta u O, masRecta w O, dA, dB, fun e => ?_⟩
    -- `u` está en las dos imágenes
    have h1 : u ∈ (masRecta (u + w) (masRecta u O) ⊓ masRecta (u + w) (masRecta w O)).1 := by
      refine Submodule.mem_inf.2 ⟨Submodule.mem_sup_left (Submodule.mem_sup_right (me u)), ?_⟩
      have a1 : u + w ∈ (S K n ⊔ Submodule.span K {w}) ⊔ Submodule.span K {u + w} :=
        Submodule.mem_sup_right (me _)
      have a2 : w ∈ (S K n ⊔ Submodule.span K {w}) ⊔ Submodule.span K {u + w} :=
        Submodule.mem_sup_left (Submodule.mem_sup_right (me w))
      have := Submodule.sub_mem _ a1 a2
      rwa [add_sub_cancel_right] at this
    rw [← e] at h1
    -- pero `A ⊓ B` tiene las coordenadas `n`, `n+1` nulas
    have hz : ∀ x ∈ (masRecta u O ⊓ masRecta w O).1, x n = 0 ∧ x (n + 1) = 0 := fun x hx => by
      obtain ⟨x1, x2⟩ := Submodule.mem_inf.1 hx
      constructor
      · have : S K n ⊔ Submodule.span K {w} ≤ LinearMap.ker (Finsupp.lapply (R := K) (M := K) n) :=
          sup_le (fun y hy => (m0 y hy).1) (s1.2 pw.1)
        exact this x2
      · have : S K n ⊔ Submodule.span K {u} ≤
            LinearMap.ker (Finsupp.lapply (R := K) (M := K) (n + 1)) :=
          sup_le (fun y hy => (m0 y hy).2) (s1.2 pu.2)
        exact this x1
    have : (masRecta (u + w) (masRecta u O ⊓ masRecta w O)).1 ≤ LinearMap.ker
        (Finsupp.lapply (R := K) (M := K) n - Finsupp.lapply (n + 1)) := by
      refine sup_le (fun y hy => ?_) (s1.2 ?_)
      · show y n - y (n + 1) = 0
        rw [(hz y hy).1, (hz y hy).2, sub_zero]
      · show u n + w n - (u (n + 1) + w (n + 1)) = 0
        rw [pu.1, pu.2, pw.1, pw.2]; ring
    have k : u n - u (n + 1) = 0 := this h1
    rw [pu.1, pu.2, sub_zero] at k
    exact one_ne_zero k

end Dimz.Morfismos
