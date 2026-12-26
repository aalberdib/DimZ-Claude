import CongruenciaGlobal.Dual
import AnillosFondos.PegaModelo

/-!
# Sin tres puntos por recta la familia puede no existir

`contraejemplo`: para todo cuerpo pitagórico `K` y todo nivel `m` hay un modelo del sistema mínimo con dos
ventanas `[o₁, Ω₁]` y `[o₂, Ω₂]`, las dos `K³`, `o₁ ≤ o₂ ≤ Ω₁ ≤ Ω₂`, cada una con perpendicularidades
euclídeas, pero ninguna de `[o₁, Ω₁]` y ninguna de `[o₂, Ω₂]` inducen la misma en la parte común
`[o₂, Ω₁]`, que tiene altura 2. La parte común se pega con una permutación de sus puntos que mueve solo
tres, en ciclo.
-/

set_option linter.unusedSectionVars false

namespace CongruenciaGlobal

open Module Congruencia Resto Resto.Valuado HilbertIIIV Orden AnillosFondos Dimz Dimz.Producto Dimz.LibreN

universe u

/-! ## El pegado, con sus coordenadas -/

theorem pega_cartas {D : Type u} [DivisionRing D] {V₁ V₂ : Type u} [AddCommGroup V₁] [Module D V₁]
    [FiniteDimensional D V₁] [AddCommGroup V₂] [Module D V₂] [FiniteDimensional D V₂]
    (X : Submodule D V₁) (L : Submodule D V₂) (φ : Set.Ici X ≃o Set.Iic L) (hT : ¬ ⊤ ≤ L) (m : ℤ) :
    ∃ (P : Type u) (_ : PartialOrder P) (_ : EstructuraConglomerado P),
      EstructuraConglomerado.SistemaMinimo P ∧
      (∀ A B : P, EstructuraConglomerado.U A B ↔ A ≤ B) ∧
      ∃ (o₁ o₂ Ω₁ Ω₂ : P) (h1 : o₁ ≤ o₂) (h2 : o₂ ≤ Ω₁) (h3 : Ω₁ ≤ Ω₂),
        Conglomerado.δ o₁ = m ∧ Conglomerado.δ o₂ = m + finrank D X ∧
        Conglomerado.δ Ω₁ = m + finrank D V₁ ∧
        ∃ (c₁ : Set.Icc o₁ Ω₁ ≃o Submodule D V₁) (c₂ : Set.Icc o₂ Ω₂ ≃o Submodule D V₂),
          c₁ ⟨o₂, h1, h2⟩ = X ∧
          ∀ x (a : o₂ ≤ x) (b : x ≤ Ω₁), ∃ hx : X ≤ c₁ ⟨x, h1.trans a, b⟩,
            c₂ ⟨x, a, b.trans h3⟩ = (φ ⟨c₁ ⟨x, h1.trans a, b⟩, hx⟩).1 := by
  have pA := subPasos (D := D) (V := V₁)
  have pB := subPasos (D := D) (V := V₂)
  let _ : QGrad (Pega φ) := ⟨Pega.r, ⟨.inl ⊥⟩, Pega.r_mono pA pB, Pega.r_pasos pA pB⟩
  have hψ : Pega.ψ φ X = ⊥ := by
    have h1 : φ ⟨X, Set.mem_Ici.2 le_rfl⟩ ≤ ⟨⊥, Set.mem_Iic.2 bot_le⟩ := by
      rw [← φ.le_symm_apply]; exact (φ.symm _).2
    have h2 : Pega.ψ φ X = (φ ⟨X, Set.mem_Ici.2 le_rfl⟩).1 := by
      unfold Pega.ψ; congr 2; exact Subtype.ext (sup_idem X)
    rw [h2]; exact le_bot_iff.1 h1
  obtain ⟨z, hz⟩ := hay_deg m
  have hr1 : QGrad.rq (Pega.inl ⊥ : Pega φ) = 0 := by
    show v (⊥ : Submodule D V₁) = 0
    rw [v_sub, finrank_bot]; rfl
  have hr2 : QGrad.rq (Pega.inl ⊤ : Pega φ) = finrank D V₁ := by
    show v (⊤ : Submodule D V₁) = _
    rw [v_sub, finrank_top]
  have hr3 : QGrad.rq (Pega.inl X : Pega φ) = finrank D X := rfl
  refine ⟨Pega φ × (ℕ →₀ ℤ), inferInstance, inferInstance, modelo_de_orden (Pega.pareja pA pB),
    fun _ _ => OrdenGrad.u_iff _ _, (.inl ⊥, z), (.inl X, z), (.inl ⊤, z), (.inr ⊤ hT, z),
    ⟨(bot_le : ⊥ ≤ X), le_rfl⟩, ⟨(le_top : X ≤ ⊤), le_rfl⟩, ⟨(le_top : Pega.ψ φ ⊤ ≤ ⊤), le_rfl⟩,
    ?_, ?_, ?_, ((isoIzq _ _ z).trans (Pega.isoA φ)).trans
      ((Set.orderIsoOfEq _ _ Set.Icc_bot_top).trans OrderIso.Set.univ),
    ((isoIzq _ _ z).trans (Pega.isoB φ hT)).trans
      ((Set.orderIsoOfEq _ _ (by rw [hψ, Set.Icc_bot_top])).trans OrderIso.Set.univ), rfl, ?_⟩
  · rw [delta_eqP, hz, hr1]; ring
  · rw [delta_eqP, hz, hr3]; ring
  · rw [delta_eqP, hz, hr2]; ring
  · rintro ⟨a | ⟨b, hb⟩, w⟩ a1 a2
    · have hx : X ≤ a := a1.1
      refine ⟨hx, ?_⟩
      show Pega.ψ φ a = _
      unfold Pega.ψ
      congr 2
      exact Subtype.ext (sup_eq_left.2 hx)
    · exact absurd a2.1 id

/-! ## Las dos formas inducidas -/

section Formas

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {V W : Type*} [AddCommGroup V]
  [Module K V] [FiniteDimensional K V] [AddCommGroup W] [Module K W]

theorem Escalar.sub {B : LinearMap.BilinForm K V} (hB : Escalar B) (g : W →ₗ[K] V)
    (hg : Function.Injective g) : Escalar (B.compl₁₂ g g) ∧
      ∀ Z, (ortoB B (Z.map g)).comap g = ortoB (B.compl₁₂ g g) Z := by
  refine ⟨⟨fun u w => hB.sim _ _, fun w hw => hB.pos _ fun e => hw (hg (e.trans (map_zero g).symm))⟩,
    fun Z => ?_⟩
  ext w
  rw [Submodule.mem_comap, mem_ortoB, mem_ortoB]
  exact ⟨fun h n hn => h _ (Submodule.mem_map_of_mem hn), by
    rintro h _ ⟨n, hn, rfl⟩; exact h n hn⟩

theorem Escalar.cociente {B : LinearMap.BilinForm K V} (hB : Escalar B) (f : V →ₗ[K] W)
    (hf : Function.Surjective f) : ∃ b : LinearMap.BilinForm K W, Escalar b ∧
      ∀ Z, (ortoB B (Z.comap f)).map f = ortoB b Z := by
  let V' := ortoB B (LinearMap.ker f)
  have hs : LinearMap.ker f ⊔ V' = ⊤ := hB.ortoB_sup _
  have hi : LinearMap.ker f ⊓ V' = ⊥ := hB.ortoB_inf _
  have bij : Function.Bijective (f.domRestrict V') := by
    constructor
    · rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      rintro ⟨x, hx⟩ h
      have : x ∈ LinearMap.ker f ⊓ V' := ⟨h, hx⟩
      rw [hi, Submodule.mem_bot] at this
      exact Subtype.ext this
    · intro w
      obtain ⟨x, rfl⟩ := hf w
      obtain ⟨k, hk, y, hy, rfl⟩ := Submodule.mem_sup.1 (hs ▸ Submodule.mem_top : x ∈ LinearMap.ker f ⊔ V')
      refine ⟨⟨y, hy⟩, ?_⟩
      show f y = f (k + y)
      rw [map_add, LinearMap.mem_ker.1 hk, zero_add]
  let e := LinearEquiv.ofBijective _ bij
  let s : W →ₗ[K] V := V'.subtype ∘ₗ e.symm.toLinearMap
  have fs : ∀ w, f (s w) = w := fun w => e.apply_symm_apply w
  have sV : ∀ w, s w ∈ V' := fun w => (e.symm w).2
  have sf : ∀ x ∈ V', s (f x) = x := fun x hx => congrArg Subtype.val (e.symm_apply_apply ⟨x, hx⟩)
  have sinj : Function.Injective s := fun a b h => by rw [← fs a, ← fs b, h]
  refine ⟨B.compl₁₂ s s, (Escalar.sub hB s sinj).1, fun Z => ?_⟩
  ext z
  rw [mem_ortoB]
  constructor
  · rintro ⟨w, hw, rfl⟩ n hn
    have hw' : w ∈ V' := fun k hk => hw k (by
      rw [Submodule.mem_comap, LinearMap.mem_ker.1 hk]; exact Z.zero_mem)
    show B (s n) (s (f w)) = 0
    rw [sf w hw']
    exact hw _ (by rw [Submodule.mem_comap, fs]; exact hn)
  · intro h
    refine ⟨s z, fun u hu => ?_, fs z⟩
    have h1 : u - s (f u) ∈ LinearMap.ker f := by rw [LinearMap.mem_ker, map_sub, fs, sub_self]
    have h2 : B (u - s (f u)) (s z) = 0 := sV z _ h1
    have h3 : B (s (f u)) (s z) = 0 := h _ hu
    rw [map_sub, LinearMap.sub_apply, h3, sub_zero] at h2
    exact h2

end Formas

/-! ## Dimensión 2 -/

section Dos

variable {K : Type*} [Field K]

/-- La recta de `K²` que genera `(x, y)`. -/
def lin (x y : K) : Submodule K (Fin 2 → K) := K ∙ ![x, y]

theorem lin_eq {x y x' y' : K} (h : x ≠ 0 ∨ y ≠ 0) (h' : x' ≠ 0 ∨ y' ≠ 0) :
    lin x y = lin x' y' ↔ x * y' = y * x' := by
  constructor
  · intro e
    have : ![x, y] ∈ lin x' y' := e ▸ Submodule.mem_span_singleton_self _
    obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.1 this
    have a := congrFun hk 0
    have b := congrFun hk 1
    simp at a b
    rw [← a, ← b]; ring
  · have aux : ∀ {x y x' y' : K}, (x' ≠ 0 ∨ y' ≠ 0) → x * y' = y * x' → lin x y ≤ lin x' y' := by
      intro x y x' y' h' e
      refine (Submodule.span_singleton_le_iff_mem _ _).2 (Submodule.mem_span_singleton.2 ?_)
      by_cases hx : x' = 0
      · have hy := h'.resolve_left (not_not.2 hx)
        refine ⟨y / y', ?_⟩
        have : x = 0 := by
          rw [hx, mul_zero] at e; exact (mul_eq_zero.1 e).resolve_right hy
        ext i; fin_cases i
        · simp [hx, this]
        · simp [hy]
      · refine ⟨x / x', ?_⟩
        ext i; fin_cases i
        · simp [hx]
        · simp; field_simp; linear_combination e
    exact fun e => le_antisymm (aux h' e) (aux h (by linear_combination -e))

theorem lin_ne_bot {x y : K} (h : x ≠ 0 ∨ y ≠ 0) : lin x y ≠ ⊥ := by
  intro e
  have := (Submodule.span_singleton_eq_bot).1 e
  have a := congrFun this 0
  have b := congrFun this 1
  simp at a b
  exact h.elim (fun h => h a) (fun h => h b)

theorem lin_ne_top (x y : K) : lin x y ≠ ⊤ := by
  intro e
  have h1 : finrank K (lin x y) ≤ 1 := by
    by_cases h : ![x, y] = 0
    · rw [lin, h, Submodule.span_singleton_eq_bot.2 rfl, finrank_bot]; omega
    · rw [lin, finrank_span_singleton h]
  rw [e, finrank_top, finrank_fin_fun] at h1
  omega

theorem le_dos {U W : Submodule K (Fin 2 → K)} : U ≤ W ↔ U = ⊥ ∨ W = ⊤ ∨ U = W := by
  constructor
  · intro h
    by_contra hn
    push Not at hn
    have h1 := Submodule.finrank_lt_finrank_of_lt (bot_lt_iff_ne_bot.2 hn.1)
    have h2 := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.2 hn.2.1)
    have h3 := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne h hn.2.2)
    rw [finrank_bot] at h1
    rw [finrank_top, finrank_fin_fun] at h2
    omega
  · rintro (rfl | rfl | rfl)
    exacts [bot_le, le_top, le_rfl]

open Classical in
/-- El ciclo de tres puntos `(1,0) → (0,1) → (1,1) → (1,0)`, que deja fijos los demás. -/
noncomputable def ciclo (K : Type*) [Field K] : Submodule K (Fin 2 → K) ≃o Submodule K (Fin 2 → K) where
  toEquiv := (Equiv.swap (lin 0 1) (lin 1 1)).trans (Equiv.swap (lin 1 0) (lin 0 1))
  map_rel_iff' {U W} := by
    set s := (Equiv.swap (lin (0 : K) 1) (lin 1 1)).trans (Equiv.swap (lin 1 0) (lin 0 1)) with hs
    have fijo : ∀ Z : Submodule K (Fin 2 → K), Z ≠ lin 1 0 → Z ≠ lin 0 1 → Z ≠ lin 1 1 → s Z = Z := by
      intro Z h1 h2 h3
      rw [hs, Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne h2 h3, Equiv.swap_apply_of_ne_of_ne h1 h2]
    have b := fijo ⊥ (lin_ne_bot (by simp)).symm (lin_ne_bot (by simp)).symm (lin_ne_bot (by simp)).symm
    have t := fijo ⊤ (lin_ne_top _ _).symm (lin_ne_top _ _).symm (lin_ne_top _ _).symm
    have eb : s U = ⊥ ↔ U = ⊥ := ⟨fun h => s.injective (h.trans b.symm), fun h => h ▸ b⟩
    have et : s W = ⊤ ↔ W = ⊤ := ⟨fun h => s.injective (h.trans t.symm), fun h => h ▸ t⟩
    rw [le_dos, le_dos, s.injective.eq_iff, eb, et]

theorem lin_dist : lin (1 : K) 0 ≠ lin 0 1 ∧ lin (1 : K) 0 ≠ lin 1 1 ∧ lin (0 : K) 1 ≠ lin 1 1 := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
    · rw [lin_eq (by simp) (by simp)] at h; simp at h

theorem ciclo_P : ciclo K (lin 1 0) = lin 0 1 := by
  show Equiv.swap _ _ (Equiv.swap _ _ _) = _
  rw [Equiv.swap_apply_of_ne_of_ne lin_dist.1 lin_dist.2.1, Equiv.swap_apply_left]
theorem ciclo_Q : ciclo K (lin 0 1) = lin 1 1 := by
  show Equiv.swap _ _ (Equiv.swap _ _ _) = _
  rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne lin_dist.2.1.symm lin_dist.2.2.symm]
theorem ciclo_R : ciclo K (lin 1 1) = lin 1 0 := by
  show Equiv.swap _ _ (Equiv.swap _ _ _) = _
  rw [Equiv.swap_apply_right, Equiv.swap_apply_right]
theorem ciclo_otro {Z : Submodule K (Fin 2 → K)} (h1 : Z ≠ lin 1 0) (h2 : Z ≠ lin 0 1) (h3 : Z ≠ lin 1 1) :
    ciclo K Z = Z := by
  show Equiv.swap _ _ (Equiv.swap _ _ _) = _
  rw [Equiv.swap_apply_of_ne_of_ne h2 h3, Equiv.swap_apply_of_ne_of_ne h1 h2]

variable [LinearOrder K] [IsStrictOrderedRing K]

/-- Los coeficientes de una forma definida positiva de `K²` y la perpendicular de una recta. -/
theorem orto_lin {b : LinearMap.BilinForm K (Fin 2 → K)} (hb : Escalar b) : ∃ a h c : K, 0 < a ∧ 0 < c ∧
    h * h < a * c ∧ ∀ x y : K, (x ≠ 0 ∨ y ≠ 0) → (-(h * x + c * y) ≠ 0 ∨ a * x + h * y ≠ 0) ∧
      ortoB b (lin x y) = lin (-(h * x + c * y)) (a * x + h * y) := by
  let e₀ : Fin 2 → K := ![1, 0]
  let e₁ : Fin 2 → K := ![0, 1]
  have d : ∀ v : Fin 2 → K, v = v 0 • e₀ + v 1 • e₁ := fun v => by
    ext i; fin_cases i <;> simp [e₀, e₁]
  have ev : ∀ v w : Fin 2 → K, b v w = v 0 * w 0 * b e₀ e₀ + (v 0 * w 1 + v 1 * w 0) * b e₀ e₁ +
      v 1 * w 1 * b e₁ e₁ := fun v w => by
    conv_lhs => rw [d v, d w]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [hb.sim e₁ e₀]; ring
  have p0 : 0 < b e₀ e₀ := hb.pos _ fun h => by have := congrFun h 0; simp [e₀] at this
  have p1 : 0 < b e₁ e₁ := hb.pos _ fun h => by have := congrFun h 1; simp [e₁] at this
  generalize b e₀ e₀ = a at *
  generalize b e₀ e₁ = h at *
  generalize b e₁ e₁ = c at *
  have q : ∀ x y : K, (x ≠ 0 ∨ y ≠ 0) → 0 < x * (a * x + h * y) + y * (h * x + c * y) := by
    intro x y hxy
    have := hb.pos ![x, y] fun e => by
      have a := congrFun e 0
      have b := congrFun e 1
      simp at a b
      exact hxy.elim (fun h => h a) (fun h => h b)
    rw [ev] at this
    simp at this
    linarith
  have hd : h * h < a * c := by
    have := q (-h) a (Or.inr p0.ne')
    have e : -h * (a * -h + h * a) + a * (h * -h + c * a) = a * (a * c - h * h) := by ring
    rw [e] at this
    linarith [(mul_pos_iff_of_pos_left p0).1 this]
  refine ⟨a, h, c, p0, p1, hd, fun x y hxy => ?_⟩
  have qq := q x y hxy
  have nz : -(h * x + c * y) ≠ 0 ∨ a * x + h * y ≠ 0 := by
    by_contra hn
    push Not at hn
    rw [hn.2, neg_eq_zero.1 hn.1] at qq
    simp at qq
  refine ⟨nz, ?_⟩
  ext m
  rw [mem_ortoB]
  have e1 : (∀ n ∈ lin x y, b n m = 0) ↔ m 0 * (a * x + h * y) + m 1 * (h * x + c * y) = 0 := by
    constructor
    · intro H
      have := H _ (Submodule.mem_span_singleton_self _)
      rw [ev] at this
      simp at this
      linear_combination this
    · intro H n hn
      obtain ⟨k, rfl⟩ := Submodule.mem_span_singleton.1 hn
      rw [ev]
      simp
      linear_combination k * H
  rw [e1]
  unfold lin
  rw [Submodule.mem_span_singleton]
  constructor
  · intro H
    by_cases hA : a * x + h * y = 0
    · have hB := nz.resolve_right (not_not.2 hA)
      have hB' : h * x + c * y ≠ 0 := fun e => hB (by rw [e, neg_zero])
      have m1 : m 1 = 0 := by
        rw [hA, mul_zero, zero_add] at H; exact (mul_eq_zero.1 H).resolve_right hB'
      refine ⟨-(m 0 / (h * x + c * y)), ?_⟩
      ext i; fin_cases i
      · simp only [Fin.zero_eta, Pi.smul_apply, Matrix.cons_val_zero, smul_eq_mul]
        field_simp
      · simp [hA, m1]
    · refine ⟨m 1 / (a * x + h * y), ?_⟩
      ext i; fin_cases i
      · simp only [Fin.zero_eta, Pi.smul_apply, Matrix.cons_val_zero, smul_eq_mul]
        rw [div_mul_eq_mul_div, div_eq_iff hA]
        linear_combination -H
      · simp only [Fin.mk_one, Pi.smul_apply, Matrix.cons_val_one, smul_eq_mul]
        exact div_mul_cancel₀ _ hA
  · rintro ⟨k, rfl⟩
    simp
    ring

/-- `u + w t = 0` tiene a lo sumo una solución. -/
theorem raiz {u w : K} (h : u ≠ 0 ∨ w ≠ 0) : {t : K | u + w * t = 0}.Finite := by
  refine Set.Subsingleton.finite fun t ht s hs => ?_
  simp only [Set.mem_ofPred_eq] at ht hs
  have : w * (t - s) = 0 := by linear_combination ht - hs
  rcases mul_eq_zero.1 this with e | e
  · rw [e, zero_mul, add_zero] at ht; exact absurd e (h.resolve_left (not_not.2 ht))
  · exact sub_eq_zero.1 e

/-- **El ciclo no conjuga dos perpendicularidades euclídeas de `K²`.** -/
theorem ciclo_no {b₁ b₂ : LinearMap.BilinForm K (Fin 2 → K)} (h₁ : Escalar b₁) (h₂ : Escalar b₂)
    (H : ∀ Z, ciclo K (ortoB b₁ Z) = ortoB b₂ (ciclo K Z)) : False := by
  obtain ⟨a, h, c, a0, c0, d0, F⟩ := orto_lin h₁
  obtain ⟨a', h', c', a0', c0', d0', F'⟩ := orto_lin h₂
  -- los puntos que el ciclo no toca
  have fin : ({t : K | 0 + 1 * t = 0} ∪ {t | -1 + 1 * t = 0} ∪ {t | a + h * t = 0} ∪ {t | h + c * t = 0} ∪
      {t | (a + h) + (h + c) * t = 0}).Finite := by
    refine ((((raiz (Or.inr one_ne_zero)).union (raiz (Or.inr one_ne_zero))).union
      (raiz (Or.inl a0.ne'))).union (raiz (Or.inr c0.ne'))).union (raiz ?_)
    by_contra hn
    push Not at hn
    have e1 : a = -h := by linear_combination hn.1
    have e2 : c = -h := by linear_combination hn.2
    rw [e1, e2] at d0
    linarith [d0, neg_mul_neg h h]
  have bueno : ∀ t : K, t ∉ ({t : K | 0 + 1 * t = 0} ∪ {t | -1 + 1 * t = 0} ∪ {t | a + h * t = 0} ∪
      {t | h + c * t = 0} ∪ {t | (a + h) + (h + c) * t = 0} : Set K) →
      (h + c * t) * (a' + h' * t) = (a + h * t) * (h' + c' * t) := by
    intro t ht
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or] at ht
    obtain ⟨⟨⟨⟨t1, t2⟩, t3⟩, t4⟩, t5⟩ := ht
    have z : (1 : K) ≠ 0 ∨ t ≠ 0 := Or.inl one_ne_zero
    have H1 := H (lin 1 t)
    rw [ciclo_otro (Z := lin 1 t), (F 1 t z).2, (F' 1 t z).2, ciclo_otro,
      lin_eq (F 1 t z).1 (F' 1 t z).1] at H1
    · linear_combination -H1
    · rw [Ne, lin_eq (F 1 t z).1 (by simp)]; intro e; exact t3 (by linear_combination -e)
    · rw [Ne, lin_eq (F 1 t z).1 (by simp)]; intro e; exact t4 (by linear_combination -e)
    · rw [Ne, lin_eq (F 1 t z).1 (by simp)]; intro e; exact t5 (by linear_combination -e)
    · rw [Ne, lin_eq z (by simp)]; intro e; exact t1 (by linear_combination -e)
    · rw [Ne, lin_eq z (by simp)]; intro e; simp at e
    · rw [Ne, lin_eq z (by simp)]; intro e; exact t2 (by linear_combination -e)
  obtain ⟨s, hs, hc⟩ := (fin.infinite_compl).exists_subset_card_eq 3
  obtain ⟨x, y, z, xy, xz, yz, rfl⟩ := Finset.card_eq_three.1 hc
  have bx := bueno x (hs (by simp))
  have by' := bueno y (hs (by simp))
  have bz := bueno z (hs (by simp))
  -- los tres coeficientes se anulan
  have k2 : c * h' - h * c' = 0 := by
    have : (x - y) * (x - z) * (y - z) * (c * h' - h * c') = 0 := by
      linear_combination (y - z) * bx - (x - z) * by' + (x - y) * bz
    simpa [sub_eq_zero, xy, xz, yz] using this
  have k1 : c * a' - a * c' = 0 := by
    have : (x - y) * (c * a' - a * c') = 0 := by
      linear_combination bx - by' - (x ^ 2 - y ^ 2) * k2
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 xy)
  have k0 : h * a' - a * h' = 0 := by linear_combination bx - x * k1 - x ^ 2 * k2
  have ig : ∀ x y : K, (x ≠ 0 ∨ y ≠ 0) → ortoB b₂ (lin x y) = ortoB b₁ (lin x y) := by
    intro x y hxy
    rw [(F x y hxy).2, (F' x y hxy).2, lin_eq (F' x y hxy).1 (F x y hxy).1]
    linear_combination x ^ 2 * k0 + x * y * k1 + y ^ 2 * k2
  -- la perpendicular de `(1,0)`
  have u : (1 : K) ≠ 0 ∨ (0 : K) ≠ 0 := by simp
  have w : (0 : K) ≠ 0 ∨ (1 : K) ≠ 0 := by simp
  have r : (1 : K) ≠ 0 ∨ (1 : K) ≠ 0 := by simp
  have hP := H (lin 1 0)
  rw [ciclo_P, ig 0 1 w, (F 1 0 u).2, (F 0 1 w).2] at hP
  have nP := (F 1 0 u).1
  have nQ := (F 0 1 w).1
  by_cases c1 : lin (-(h * 1 + c * 0)) (a * 1 + h * 0) = lin (1 : K) 0
  · rw [lin_eq nP u] at c1
    exact a0.ne' (by linear_combination -c1)
  by_cases c2 : lin (-(h * 1 + c * 0)) (a * 1 + h * 0) = lin (0 : K) 1
  · rw [c2, ciclo_Q, lin_eq r nQ] at hP
    rw [lin_eq nP w] at c2
    exact c0.ne' (by linear_combination hP + c2)
  by_cases c3 : lin (-(h * 1 + c * 0)) (a * 1 + h * 0) = lin (1 : K) 1
  · rw [c3, ciclo_R, lin_eq u nQ] at hP
    rw [lin_eq nP r] at c3
    exact a0.ne' (by linear_combination -c3 - hP)
  · rw [ciclo_otro c1 c2 c3, lin_eq nP nQ] at hP
    exact d0.ne (by linear_combination -hP)

end Dos

/-! ## El contraejemplo -/

/-- `τ` es una perpendicularidad euclídea de la ventana `[o, I]`, de altura `≥ 3`: en unas coordenadas es
la ortogonalidad de una forma definida positiva cuyos valores `B v v` son cuadrados. -/
def PerpEu {P : Type u} [PartialOrder P] (K : Type u) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {o I : P} (τ : Set.Icc o I → Set.Icc o I) : Prop :=
  ∃ (E : Type u) (_ : AddCommGroup E) (_ : Module K E) (_ : FiniteDimensional K E)
    (c : Set.Icc o I ≃o Submodule K E) (B : LinearMap.BilinForm K E), 3 ≤ finrank K E ∧ Buena B ∧
      ∀ d, c (τ d) = ortoB B (c d)

section Final

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

theorem PerpEu.en {P : Type u} [PartialOrder P] {o I : P} {τ : Set.Icc o I → Set.Icc o I} (h : PerpEu K τ)
    {E : Type u} [AddCommGroup E] [Module K E] (c : Set.Icc o I ≃o Submodule K E) :
    ∃ B : LinearMap.BilinForm K E, Buena B ∧ ∀ d, c (τ d) = ortoB B (c d) := by
  obtain ⟨E', _, _, _, c', B', h3, hB', h'⟩ := h
  obtain ⟨B, hB, e⟩ := cambio h3 (c'.symm.trans c) hB'
  refine ⟨B, hB, fun d => ?_⟩
  have := e (c' d)
  rw [← h' d] at this
  simpa using this

theorem carta_sup {P L : Type*} [PartialOrder P] [Lattice L] {o I : P} (c : Set.Icc o I ≃o L)
    {a b p : Set.Icc o I} (h : IsLUB {a.1, b.1} p.1) : c p = c a ⊔ c b := by
  have ha : a ≤ p := h.1 (Or.inl rfl)
  have hb : b ≤ p := h.1 (Or.inr rfl)
  refine le_antisymm ?_ (sup_le (c.monotone ha) (c.monotone hb))
  rw [← c.le_symm_apply]
  refine h.2 ?_
  rintro x (rfl | rfl)
  · exact (c.le_symm_apply.2 le_sup_left : a ≤ _)
  · exact (c.le_symm_apply.2 le_sup_right : b ≤ _)

theorem carta_inf {P L : Type*} [PartialOrder P] [Lattice L] {o I : P} (c : Set.Icc o I ≃o L)
    {a b p : Set.Icc o I} (h : IsGLB {a.1, b.1} p.1) : c p = c a ⊓ c b := by
  have ha : p ≤ a := h.1 (Or.inl rfl)
  have hb : p ≤ b := h.1 (Or.inr rfl)
  refine le_antisymm (le_inf (c.monotone ha) (c.monotone hb)) ?_
  rw [← c.symm_apply_le]
  refine h.2 ?_
  rintro x (rfl | rfl)
  · exact (c.symm_apply_le.2 inf_le_left : _ ≤ a)
  · exact (c.symm_apply_le.2 inf_le_right : _ ≤ b)

/-- **Contraejemplo, en todo nivel.** Para todo cuerpo pitagórico `K` y todo `m ∈ ℤ` hay un modelo del
sistema mínimo con dos ventanas `[o₁, Ω₁]` y `[o₂, Ω₂]`, `o₁ ≤ o₂ ≤ Ω₁ ≤ Ω₂`, con `o₁` de nivel `m`, las dos
con perpendicularidades euclídeas, tales que ninguna de la primera y ninguna de la segunda inducen la misma
en `[o₂, Ω₁]`. Allí la primera induce `d ↦ τ₁ d ↑ o₂` y la segunda `d ↦ τ₂ d ↓ Ω₁`. -/
theorem contraejemplo (hp : Pitagorico K) (m : ℤ) :
    ∃ (P : Type u) (_ : PartialOrder P) (_ : EstructuraConglomerado P),
      EstructuraConglomerado.SistemaMinimo P ∧
      (∀ A B : P, EstructuraConglomerado.U A B ↔ A ≤ B) ∧
      ∃ (o₁ o₂ Ω₁ Ω₂ : P) (h1 : o₁ ≤ o₂) (_ : o₂ ≤ Ω₁) (h3 : Ω₁ ≤ Ω₂),
        Conglomerado.δ o₁ = m ∧ Conglomerado.δ o₂ = m + 1 ∧ Conglomerado.δ Ω₁ = m + 3 ∧
        (∃ τ : Set.Icc o₁ Ω₁ → Set.Icc o₁ Ω₁, PerpEu K τ) ∧
        (∃ τ : Set.Icc o₂ Ω₂ → Set.Icc o₂ Ω₂, PerpEu K τ) ∧
        ∀ (τ₁ : Set.Icc o₁ Ω₁ → Set.Icc o₁ Ω₁) (τ₂ : Set.Icc o₂ Ω₂ → Set.Icc o₂ Ω₂),
          PerpEu K τ₁ → PerpEu K τ₂ →
          ¬ ∀ d (a : o₂ ≤ d) (b : d ≤ Ω₁), ∃ p, IsLUB {(τ₁ ⟨d, h1.trans a, b⟩).1, o₂} p ∧
              IsGLB {(τ₂ ⟨d, a, b.trans h3⟩).1, Ω₁} p := by
  classical
  let f : (Fin 3 → K) →ₗ[K] (Fin 2 → K) := LinearMap.funLeft K K Fin.succ
  have hf : Function.Surjective f := LinearMap.funLeft_surjective_of_injective _ _ _ (Fin.succ_injective 2)
  obtain ⟨g, hg⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hf)
  have hfg : ∀ w, f (g w) = w := fun w => LinearMap.congr_fun hg w
  have gi : Function.Injective g := fun a b h => by rw [← hfg a, ← hfg b, h]
  let eX : Set.Ici (LinearMap.ker f) ≃o Submodule K (Fin 2 → K) :=
    { toFun := fun S => S.1.map f
      invFun := fun T => ⟨T.comap f, fun x hx => by
        rw [Submodule.mem_comap, LinearMap.mem_ker.1 hx]; exact T.zero_mem⟩
      left_inv := fun S => Subtype.ext (Submodule.comap_map_eq_self S.2)
      right_inv := fun T => Submodule.map_comap_eq_of_surjective hf T
      map_rel_iff' := fun {S S'} => by
        show S.1.map f ≤ S'.1.map f ↔ S.1 ≤ S'.1
        rw [Submodule.map_le_iff_le_comap, Submodule.comap_map_eq_self S'.2] }
  let eL : Set.Iic (LinearMap.range g) ≃o Submodule K (Fin 2 → K) :=
    { toFun := fun S => S.1.comap g
      invFun := fun T => ⟨T.map g, LinearMap.map_le_range⟩
      left_inv := fun S => Subtype.ext (Submodule.map_comap_eq_self S.2)
      right_inv := fun T => Submodule.comap_map_eq_of_injective gi T
      map_rel_iff' := fun {S S'} => by
        show S.1.comap g ≤ S'.1.comap g ↔ S.1 ≤ S'.1
        rw [← Submodule.map_le_iff_le_comap, Submodule.map_comap_eq_self S.2] }
  let φ := (eX.trans (ciclo K)).trans eL.symm
  have rX : finrank K (LinearMap.ker f) = 1 := by
    have := LinearMap.finrank_range_add_finrank_ker f
    rw [LinearMap.range_eq_top.2 hf, finrank_top, finrank_fin_fun, finrank_fin_fun] at this
    omega
  have hT : ¬ (⊤ : Submodule K (Fin 3 → K)) ≤ LinearMap.range g := fun h => by
    have := Submodule.finrank_mono h
    rw [finrank_top, finrank_fin_fun, LinearMap.finrank_range_of_inj gi, finrank_fin_fun] at this
    omega
  obtain ⟨P, i1, i2, sm, hu, o₁, o₂, Ω₁, Ω₂, h1, h2, h3, l1, l2, l3, c₁, c₂, hX, hφ⟩ :=
    pega_cartas (LinearMap.ker f) (LinearMap.range g) φ hT m
  rw [rX] at l2
  rw [finrank_fin_fun] at l3
  obtain ⟨B, hB⟩ := hay_buena hp 3
  refine ⟨P, i1, i2, sm, hu, o₁, o₂, Ω₁, Ω₂, h1, h2, h3, l1, l2, l3,
    ⟨fun d => c₁.symm (ortoB B (c₁ d)), _, _, _, inferInstance, c₁, B, by rw [finrank_fin_fun], hB,
      fun d => c₁.apply_symm_apply _⟩,
    ⟨fun d => c₂.symm (ortoB B (c₂ d)), _, _, _, inferInstance, c₂, B, by rw [finrank_fin_fun], hB,
      fun d => c₂.apply_symm_apply _⟩, fun τ₁ τ₂ t1 t2 H => ?_⟩
  obtain ⟨B₁, b1, e1⟩ := t1.en c₁
  obtain ⟨B₂, b2, e2⟩ := t2.en c₂
  obtain ⟨q₁, hq₁, k1⟩ := Escalar.cociente b1.toEscalar f hf
  obtain ⟨hq₂, k2⟩ := Escalar.sub b2.toEscalar g gi
  -- el valor de `c₂` en la parte común
  have link : ∀ x (a : o₂ ≤ x) (b : x ≤ Ω₁),
      c₂ ⟨x, a, b.trans h3⟩ = (ciclo K ((c₁ ⟨x, h1.trans a, b⟩).map f)).map g := fun x a b => by
    obtain ⟨hx, e⟩ := hφ x a b; exact e
  have top₁ : c₁ ⟨Ω₁, h1.trans h2, le_rfl⟩ = ⊤ :=
    top_le_iff.1 (c₁.symm_apply_le.1 (c₁.symm ⊤).2.2)
  have top₂ : c₂ ⟨Ω₁, h2, h3⟩ = LinearMap.range g := by
    rw [link Ω₁ h2 le_rfl, top₁, Submodule.map_top, LinearMap.range_eq_top.2 hf, map_top,
      Submodule.map_top]
  refine ciclo_no hq₁ hq₂ fun Z => ?_
  let d := c₁.symm (Z.comap f)
  have hd : o₂ ≤ d.1 := by
    have : (⟨o₂, h1, h2⟩ : Set.Icc o₁ Ω₁) ≤ d := by
      rw [c₁.le_symm_apply, hX]
      intro x hx
      rw [Submodule.mem_comap, LinearMap.mem_ker.1 hx]; exact Z.zero_mem
    exact this
  have cd : c₁ ⟨d.1, h1.trans hd, d.2.2⟩ = Z.comap f := c₁.apply_symm_apply _
  obtain ⟨p, s1, s2⟩ := H d.1 hd d.2.2
  have p1 : o₂ ≤ p := s1.1 (Or.inr rfl)
  have p2 : p ≤ Ω₁ := s2.1 (Or.inr rfl)
  have r1 : c₁ ⟨p, h1.trans p1, p2⟩ = _ :=
    carta_sup c₁ (a := τ₁ ⟨d.1, h1.trans hd, d.2.2⟩) (b := ⟨o₂, h1, h2⟩) (p := ⟨p, h1.trans p1, p2⟩) s1
  have r2 : c₂ ⟨p, p1, p2.trans h3⟩ = _ :=
    carta_inf c₂ (a := τ₂ ⟨d.1, hd, d.2.2.trans h3⟩) (b := ⟨Ω₁, h2, h3⟩) (p := ⟨p, p1, p2.trans h3⟩) s2
  have ker0 : (LinearMap.ker f).map f = ⊥ := by
    rw [eq_bot_iff, Submodule.map_le_iff_le_comap]; exact le_rfl
  rw [e1, hX, cd] at r1
  rw [link p p1 p2, r1, Submodule.map_sup, ker0, sup_bot_eq, k1, e2, top₂, link d.1 hd d.2.2, cd,
    Submodule.map_comap_eq_of_surjective hf] at r2
  have r3 := congrArg (Submodule.comap g) r2
  rw [Submodule.comap_map_eq_of_injective gi, Submodule.comap_inf, k2] at r3
  rw [r3]
  refine inf_eq_left.2 fun x _ => ?_
  exact LinearMap.mem_range_self g x

end Final

end CongruenciaGlobal
