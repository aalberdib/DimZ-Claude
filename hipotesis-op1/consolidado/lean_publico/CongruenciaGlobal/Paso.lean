import CongruenciaGlobal.Marco

/-!
# Agregar una dirección

Situación: `o ≤ o₀ < b₀ ≤ b`, `ℓ` un punto sobre `o` que no está en `b`, `b' = ℓ ⊔ b`, `c₀ = b₀ ⊔ ℓ`.
Dadas una perpendicularidad euclídea `τ` en `[o, b]` y otra `τ₀` en `[o₀, c₀]` que coinciden en
`[o₀, b₀]`, y tales que la dirección nueva es perpendicular a lo anterior, hay una y solo una en
`[o, b']` que induce las dos y en la que `ℓ` es el ortogonal de `b` (`paso_existe`, `paso_unico`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CongruenciaGlobal

open Module Congruencia

universe u

variable {α : Type*} [Lattice α] [IsModularLattice α]
  {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Los datos de orden del paso. -/
structure Situa (o o₀ b₀ b b' ℓ : α) : Prop where
  h1 : o ≤ o₀
  alt : ∃ x y, o₀ < x ∧ x < y ∧ y < b₀
  h3 : b₀ ≤ b
  pt : o ⋖ ℓ
  inf : ℓ ⊓ b = o
  sup : ℓ ⊔ b = b'

namespace Situa
variable {o o₀ b₀ b b' ℓ : α} (S : Situa o o₀ b₀ b b' ℓ)
include S

theorem h2 : o₀ < b₀ := by obtain ⟨x, y, a, b, c⟩ := S.alt; exact a.trans (b.trans c)
theorem ob : o ≤ b := S.h1.trans (S.h2.le.trans S.h3)
theorem bb' : b ≤ b' := S.sup ▸ le_sup_right
theorem lb' : ℓ ≤ b' := S.sup ▸ le_sup_left
theorem cb' : b₀ ⊔ ℓ ≤ b' := sup_le (S.h3.trans S.bb') S.lb'
theorem corta : (b₀ ⊔ ℓ) ⊓ b = b₀ := by
  rw [sup_inf_assoc_of_le ℓ S.h3, S.inf, sup_eq_left.2 (S.h1.trans S.h2.le)]

end Situa

/-- Lo que se usa de las coordenadas de `[o, b']`: un hiperplano `H = f b` y la recta `f ℓ = ⟨u⟩`. -/
theorem base_paso {o o₀ b₀ b b' ℓ : α} (S : Situa o o₀ b₀ b b' ℓ) {E : Type*} [AddCommGroup E]
    [Module K E] (C : Marco K o b' E) : ∃ u : E, u ≠ 0 ∧ C.f ℓ = K ∙ u ∧ u ∉ C.f b ∧
      C.f b ⊔ (K ∙ u) = ⊤ ∧ ∀ w : E, ∃ h ∈ C.f b, ∃ r : K, w = h + r • u := by
  obtain ⟨u, u0, hu⟩ := C.punto S.pt S.lb'
  have e1 : C.f b ⊔ (K ∙ u) = ⊤ := by
    rw [← hu, sup_comm, ← C.f_sup S.pt.le S.lb' S.ob S.bb', S.sup, C.f_I]
  have e2 : (K ∙ u) ⊓ C.f b = ⊥ := by
    rw [← hu, ← C.f_inf S.pt.le S.lb' S.ob S.bb', S.inf, C.f_o]
  refine ⟨u, u0, hu, fun h => u0 ?_, e1, fun w => ?_⟩
  · have : u ∈ (K ∙ u) ⊓ C.f b := ⟨Submodule.mem_span_singleton_self u, h⟩
    rwa [e2, Submodule.mem_bot] at this
  · obtain ⟨h, hh, y, hy, e⟩ := Submodule.mem_sup.1 (e1 ▸ Submodule.mem_top : w ∈ C.f b ⊔ (K ∙ u))
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hy
    exact ⟨h, hh, r, e.symm⟩

section
variable {o o₀ b₀ b b' ℓ : α} (S : Situa o o₀ b₀ b b' ℓ) {E : Type*} [AddCommGroup E] [Module K E]
  [FiniteDimensional K E] {C : Marco K o b' E} {B : LinearMap.BilinForm K E}
include S

/-- El complemento de `f o₀` en `f c₀`, ortogonal para `B`. -/
def WW (C : Marco K o b' E) (B : LinearMap.BilinForm K E) (o₀ c₀ : α) : Submodule K E :=
  C.f c₀ ⊓ ortoB B (C.f o₀)

theorem WW_inf (hB : Buena B) : C.f o₀ ⊓ WW C B o₀ (b₀ ⊔ ℓ) = ⊥ := by
  rw [eq_bot_iff, ← hB.ortoB_inf (C.f o₀)]
  exact inf_le_inf le_rfl inf_le_right

theorem WW_sup (hB : Buena B) : C.f o₀ ⊔ WW C B o₀ (b₀ ⊔ ℓ) = C.f (b₀ ⊔ ℓ) := by
  have h0 : o₀ ≤ b₀ ⊔ ℓ := S.h2.le.trans le_sup_left
  have h : C.f o₀ ≤ C.f (b₀ ⊔ ℓ) :=
    (C.le S.h1 (h0.trans S.cb') (S.h1.trans h0) S.cb').2 h0
  unfold WW
  rw [inf_comm, ← sup_inf_assoc_of_le _ h, hB.ortoB_sup, top_inf_eq]

/-- Restricción a `[o, b]`, con coordenadas en `H = f b`. -/
theorem da_H {τ : α → α} (h : C.Da B τ) (hB : Buena B) :
    (C.sub le_rfl S.ob S.bb' (C.f b) (by rw [C.f_o, bot_inf_eq]) (by rw [C.f_o, bot_sup_eq])).Da
      (B.restrict (C.f b)) (fun d => τ d ⊓ b) := by
  refine (h.sub hB le_rfl S.ob S.bb' (by rw [C.f_o, bot_inf_eq]) (by rw [C.f_o, bot_sup_eq])
    fun x hx w _ => ?_).congr fun d a c => ?_
  · rw [C.f_o, Submodule.mem_bot] at hx; rw [hx, map_zero, LinearMap.zero_apply]
  · rw [sup_eq_left.2 (h.lo a (c.trans S.bb'))]

/-- Toda forma que extiende a la de `[o, b]` induce `τ` en `[o, b]`. -/
theorem paso_P2 {BH : LinearMap.BilinForm K (C.f b)} {τ : α → α}
    (dH : (C.sub le_rfl S.ob S.bb' (C.f b) (by rw [C.f_o, bot_inf_eq]) (by rw [C.f_o, bot_sup_eq])).Da BH τ)
    (hB : Buena B) (hBH : ∀ x y : C.f b, B x.1 y.1 = BH x y) {t : α → α} (ht : C.Da B t) :
    ∀ d, o ≤ d → d ≤ b → t d ⊓ b = τ d := by
  refine (da_H S ht hB).eq_of_orto dH fun T => ?_
  ext m; simp only [mem_ortoB]
  exact ⟨fun h k hk => by rw [← hBH]; exact h k hk, fun h k hk => (hBH k m).trans (h k hk)⟩

/-- Si `u ⟂ H`, el ortogonal de `b` es `ℓ`. -/
theorem paso_P1 {u : E} (hu : C.f ℓ = K ∙ u) (dec : ∀ w : E, ∃ h ∈ C.f b, ∃ r : K, w = h + r • u)
    (hB : Buena B) (hBu : ∀ x : C.f b, B x.1 u = 0) {t : α → α} (ht : C.Da B t) : t b = ℓ := by
  rw [ht b S.ob S.bb', ← C.gf S.pt.le S.lb', hu]
  congr 1
  ext w
  rw [mem_ortoB, Submodule.mem_span_singleton]
  constructor
  · intro h
    obtain ⟨k, hk, r, rfl⟩ := dec w
    have h1 := h k hk
    rw [map_add, map_smul, hBu ⟨k, hk⟩, smul_zero, add_zero] at h1
    have : k = 0 := by by_contra k0; exact (hB.pos k k0).ne' h1
    exact ⟨r, by rw [this, zero_add]⟩
  · rintro ⟨r, rfl⟩ k hk
    rw [map_smul, hBu ⟨k, hk⟩, smul_zero]

end

/-- **Primer paso**: agregar la dirección `ℓ` a una sola ventana. -/
theorem paso_base (hp : Pitagorico K) {o o₀ b₀ b b' ℓ : α} (S : Situa o o₀ b₀ b b' ℓ)
    {n : ℕ} (C : Marco K o b' (Fin n → K)) {τ : α → α} (T : Euclid K o b τ) :
    ∃ τ' : α → α, Euclid K o b' τ' ∧ τ' b = ℓ ∧ ∀ d, o ≤ d → d ≤ b → τ' d ⊓ b = τ d := by
  obtain ⟨x, y, a1, a2, a3⟩ := S.alt
  obtain ⟨u, u0, hu, uH, Hu, dec⟩ := base_paso S C
  obtain ⟨E1, i1, i2, i3, C1, B1, b1, d1⟩ := T
  obtain ⟨BH, bH, dH⟩ := d1.cambia (C1.alto S.h1 a1 a2 a3 S.h3) b1
    (C.sub le_rfl S.ob S.bb' (C.f b) (by rw [C.f_o, bot_inf_eq]) (by rw [C.f_o, bot_sup_eq]))
  obtain ⟨B, hB, B1H, B1u, -⟩ := suma hp uH Hu bH one_ne_zero
  have ht : C.Da B (fun d => C.g (ortoB B (C.f d))) := fun d _ _ => rfl
  exact ⟨_, ⟨Fin n → K, inferInstance, inferInstance, inferInstance, C, B, hB, ht⟩, paso_P1 S hu dec hB B1u ht,
    paso_P2 S dH hB B1H ht⟩

/-- **Existencia.** -/
theorem paso_existe (hp : Pitagorico K) {o o₀ b₀ b b' ℓ : α} (S : Situa o o₀ b₀ b b' ℓ)
    {n : ℕ} (C : Marco K o b' (Fin n → K)) {τ τ₀ : α → α} (T : Euclid K o b τ)
    (T0 : Euclid K o₀ (b₀ ⊔ ℓ) τ₀) (h0 : τ₀ b₀ = ℓ ⊔ o₀)
    (hc : ∀ d, o₀ ≤ d → d ≤ b₀ → τ₀ d ⊓ b₀ = (τ d ⊔ o₀) ⊓ b₀) :
    ∃ τ' : α → α, Euclid K o b' τ' ∧ τ' b = ℓ ∧ (∀ d, o ≤ d → d ≤ b → τ' d ⊓ b = τ d) ∧
      ∀ d, o₀ ≤ d → d ≤ b₀ ⊔ ℓ → (τ' d ⊔ o₀) ⊓ (b₀ ⊔ ℓ) = τ₀ d := by
  obtain ⟨x, y, a1, a2, a3⟩ := S.alt
  obtain ⟨u, u0, hu, uH, Hu, dec⟩ := base_paso S C
  set H := C.f b with hH
  -- la forma en `H`
  obtain ⟨E1, i1, i2, i3, C1, B1, b1, d1⟩ := T
  obtain ⟨BH, bH, dH⟩ := d1.cambia (C1.alto S.h1 a1 a2 a3 S.h3) b1
    (C.sub le_rfl S.ob S.bb' H (by rw [C.f_o, bot_inf_eq]) (by rw [C.f_o, bot_sup_eq]))
  have P2 : ∀ {B : LinearMap.BilinForm K (Fin n → K)}, Buena B → (∀ x y : H, B x.1 y.1 = BH x y) →
      ∀ {t : α → α}, C.Da B t → ∀ d, o ≤ d → d ≤ b → t d ⊓ b = τ d := fun hB h _ ht => paso_P2 S dH hB h ht
  have P1 : ∀ {B : LinearMap.BilinForm K (Fin n → K)}, Buena B → (∀ x : H, B x.1 u = 0) →
      ∀ {t : α → α}, C.Da B t → t b = ℓ := fun hB h _ ht => paso_P1 S hu dec hB h ht
  obtain ⟨B, hB, B1H, B1u, B1uu⟩ := suma hp uH Hu bH one_ne_zero
  let t1 : α → α := fun d => C.g (ortoB B (C.f d))
  have ht1 : C.Da B t1 := fun d _ _ => rfl
  have g0 : o₀ ≤ b₀ ⊔ ℓ := S.h2.le.trans le_sup_left
  have w1 := WW_inf S (C := C) hB
  have w2 := WW_sup S (C := C) hB
  set W := WW C B o₀ (b₀ ⊔ ℓ) with hWd
  have oH : C.f o₀ ≤ H :=
    (C.le S.h1 (g0.trans S.cb') S.ob S.bb').2 (S.h2.le.trans S.h3)
  have uW : u ∈ W := by
    refine ⟨?_, fun k hk => B1u ⟨k, oH hk⟩⟩
    have : C.f ℓ ≤ C.f (b₀ ⊔ ℓ) :=
      (C.le S.pt.le S.lb' (S.h1.trans g0) S.cb').2 le_sup_right
    exact this (hu ▸ Submodule.mem_span_singleton_self u)
  let Cw := C.sub S.h1 g0 S.cb' W w1 w2
  have hD1 : Cw.Da (B.restrict W) (fun d => (t1 d ⊔ o₀) ⊓ (b₀ ⊔ ℓ)) :=
    ht1.sub hB S.h1 g0 S.cb' w1 w2 fun x hx w hw => hw.2 x hx
  obtain ⟨E2, j1, j2, j3, C2, B2, b2, d2⟩ := T0
  obtain ⟨B0, b0, hD0⟩ := d2.cambia (C2.alto le_rfl a1 a2 a3 le_sup_left) b2 Cw
  have bc : b₀ ≤ b₀ ⊔ ℓ := le_sup_left
  -- `W₂`: la parte de `W` en `f b₀`
  set W2 := Cw.f b₀ with hW2
  have mW2 : ∀ w : W, w ∈ W2 ↔ w.1 ∈ C.f b₀ := fun w => Iff.rfl
  have z1 : Cw.f o₀ ⊓ W2 = ⊥ := by rw [Cw.f_o, bot_inf_eq]
  have z2 : Cw.f o₀ ⊔ W2 = Cw.f b₀ := by rw [Cw.f_o, bot_sup_eq]
  have z3 : ∀ {B' : LinearMap.BilinForm K W}, ∀ x ∈ Cw.f o₀, ∀ w ∈ W2, B' x w = 0 := by
    intro B' x hx w _
    rw [Cw.f_o, Submodule.mem_bot] at hx; rw [hx, map_zero, LinearMap.zero_apply]
  have k0 := hD0.sub b0 le_rfl S.h2.le bc z1 z2 z3
  have k1 := hD1.sub (hB.restrict W) le_rfl S.h2.le bc z1 z2 z3
  obtain ⟨k, kpos, hk⟩ := ((hB.restrict W).restrict W2).factor (b0.restrict W2) (k1.eq k0 fun d g g' => by
    have ge : o ≤ d := S.h1.trans g
    have gb : d ≤ b := g'.trans S.h3
    have e1 := P2 hB B1H ht1 d ge gb
    have l1 : o₀ ≤ τ₀ d := hD0.lo g (g'.trans bc)
    show ((t1 d ⊔ o₀) ⊓ (b₀ ⊔ ℓ) ⊔ o₀) ⊓ b₀ = (τ₀ d ⊔ o₀) ⊓ b₀
    rw [sup_eq_left.2 l1, hc d g g', ← e1, sup_eq_left.2 (le_inf le_sup_right g0), inf_assoc,
      inf_eq_right.2 bc, sup_comm (t1 d ⊓ b), ← sup_inf_assoc_of_le _ (S.h2.le.trans S.h3), inf_assoc,
      inf_eq_right.2 S.h3, sup_comm])
  have hk' : ∀ x y : W, x ∈ W2 → y ∈ W2 → B0 x y = k * B x.1 y.1 := fun x y hx hy => hk ⟨x, hx⟩ ⟨y, hy⟩
  let uw : W := ⟨u, uW⟩
  have B0u : ∀ x ∈ W2, B0 x uw = 0 := by
    have e1 := hD0.f S.h2.le bc
    rw [h0] at e1
    have : uw ∈ Cw.f (ℓ ⊔ o₀) := by
      show u ∈ C.f (ℓ ⊔ o₀)
      have : C.f ℓ ≤ C.f (ℓ ⊔ o₀) := (C.le S.pt.le S.lb' (S.pt.le.trans le_sup_left)
        (sup_le S.lb' (g0.trans S.cb'))).2 le_sup_left
      exact this (hu ▸ Submodule.mem_span_singleton_self u)
    rw [e1] at this
    exact this
  -- la escala
  obtain ⟨e, e2, e0⟩ : ∃ e ∈ W2, e ≠ 0 := by
    refine (Submodule.ne_bot_iff _).1 fun h => S.h2.ne ?_
    exact Cw.f_inj le_rfl g0 S.h2.le bc (by rw [Cw.f_o]; exact h.symm)
  obtain ⟨s, hs⟩ := b0.cuad uw
  obtain ⟨p, hp'⟩ := b0.cuad e
  obtain ⟨q, hq⟩ := hB.cuad e.1
  have uw0 : uw ≠ 0 := fun h => u0 (congrArg Subtype.val h)
  have s0 : s ≠ 0 := by rintro rfl; exact (b0.pos uw uw0).ne' (by rw [hs, zero_mul])
  have p0 : p ≠ 0 := by rintro rfl; exact (b0.pos e e0).ne' (by rw [hp', zero_mul])
  have q0 : q ≠ 0 := by
    rintro rfl
    exact (hB.pos e.1 fun h => e0 (Subtype.ext h)).ne' (by rw [hq, zero_mul])
  have hpq : p * p = k * (q * q) := by rw [← hp', ← hq]; exact hk' e e e2 e2
  obtain ⟨Bc, hBc, BcH, Bcu, Bcuu⟩ := suma hp uH Hu bH (c := s * q / p)
    (div_ne_zero (mul_ne_zero s0 q0) p0)
  let t : α → α := fun d => C.g (ortoB Bc (C.f d))
  have ht : C.Da Bc t := fun d _ _ => rfl
  have kc : k * Bc u u = B0 uw uw := by
    rw [Bcuu, hs]; field_simp; linear_combination -hpq
  have hBcB : ∀ x ∈ H, ∀ w, Bc x w = B x w := by
    intro x hx w
    obtain ⟨h, hh, r, rfl⟩ := dec w
    rw [map_add, map_add, map_smul, map_smul, Bcu ⟨x, hx⟩, B1u ⟨x, hx⟩, BcH ⟨x, hx⟩ ⟨h, hh⟩,
      B1H ⟨x, hx⟩ ⟨h, hh⟩]
  refine ⟨t, ⟨Fin n → K, inferInstance, inferInstance, inferInstance, C, Bc, hBc, ht⟩, P1 hBc Bcu ht,
    P2 hBc BcH ht, ?_⟩
  have hDc : Cw.Da (Bc.restrict W) (fun d => (t d ⊔ o₀) ⊓ (b₀ ⊔ ℓ)) :=
    ht.sub hBc S.h1 g0 S.cb' w1 w2 fun x hx w hw => (hBcB x (oH hx) w).trans (hw.2 x hx)
  refine hDc.eq_of_orto hD0 fun T => (ortoB_eq_of kpos.ne' (fun w w' => ?_) T).symm
  -- `B0 = k Bc` en `W`
  have dW : ∀ w : W, ∃ h ∈ W2, ∃ r : K, w = h + r • uw := by
    intro w
    obtain ⟨h, hh, r, e⟩ := dec w.1
    have h1 : h ∈ W := by
      have : h = w.1 - r • u := by rw [e, add_sub_cancel_right]
      rw [this]; exact W.sub_mem w.2 (W.smul_mem r uW)
    refine ⟨⟨h, h1⟩, ?_, r, Subtype.ext e⟩
    rw [mW2]
    have := S.corta
    rw [← this, C.f_inf (S.h1.trans g0) S.cb' S.ob S.bb']
    exact ⟨h1.1, hh⟩
  have W2H : ∀ h ∈ W2, h.1 ∈ H := fun h hh =>
    (C.le (S.h1.trans S.h2.le) (S.h3.trans S.bb') S.ob S.bb').2 S.h3 hh
  obtain ⟨h, hh, r, rfl⟩ := dW w
  obtain ⟨h', hh', r', rfl⟩ := dW w'
  show B0 _ _ = k * Bc (h.1 + r • u) (h'.1 + r' • u)
  have c1 := B0u h hh
  have c2 := B0u h' hh'
  have c3 := Bcu ⟨h.1, W2H h hh⟩
  have c4 := Bcu ⟨h'.1, W2H h' hh'⟩
  have c5 := hBcB h.1 (W2H h hh) h'.1
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, c1, c3, c5,
    hk' h h' hh hh', b0.sim uw h', hBc.sim u h'.1, c2, c4, ← kc]
  ring

/-- **Unicidad.** -/
theorem paso_unico {o o₀ b₀ b b' ℓ : α} (S : Situa o o₀ b₀ b b' ℓ) {t t' : α → α}
    (T : Euclid K o b' t) (T' : Euclid K o b' t') (h1 : t b = ℓ) (h1' : t' b = ℓ)
    (h2 : ∀ d, o ≤ d → d ≤ b → t d ⊓ b = t' d ⊓ b)
    (h3 : ∀ d, o₀ ≤ d → d ≤ b₀ ⊔ ℓ → (t d ⊔ o₀) ⊓ (b₀ ⊔ ℓ) = (t' d ⊔ o₀) ⊓ (b₀ ⊔ ℓ)) :
    ∀ d, o ≤ d → d ≤ b' → t d = t' d := by
  obtain ⟨x, y, a1, a2, a3⟩ := S.alt
  obtain ⟨E, i1, i2, i3, C, B, hB, hD⟩ := T
  obtain ⟨E', j1, j2, j3, C', B0, hB0, hD0⟩ := T'
  obtain ⟨B', hB', hD'⟩ := hD0.cambia (C'.alto S.h1 a1 a2 a3 (S.h3.trans S.bb')) hB0 C
  obtain ⟨u, u0, hu, uH, Hu, dec⟩ := base_paso S C
  set H := C.f b with hH
  have perp : ∀ {B : LinearMap.BilinForm K E} {t : α → α}, C.Da B t → t b = ℓ → ∀ x ∈ H, B x u = 0 := by
    intro B t h e
    have := h.f S.ob S.bb'
    rw [e, hu] at this
    exact (this ▸ Submodule.mem_span_singleton_self u : u ∈ ortoB B H)
  have pu := perp hD h1
  have pu' := perp hD' h1'
  obtain ⟨k, kpos, hk⟩ := (hB.restrict H).factor (hB'.restrict H)
    ((da_H S hD hB).eq (da_H S hD' hB') h2)
  have hk' : ∀ x ∈ H, ∀ w, B' x w = k * B x w := by
    intro x hx w
    obtain ⟨h, hh, r, rfl⟩ := dec w
    rw [map_add, map_add, map_smul, map_smul, pu x hx, pu' x hx, smul_zero, add_zero, add_zero]
    exact hk ⟨x, hx⟩ ⟨h, hh⟩
  have g0 : o₀ ≤ b₀ ⊔ ℓ := S.h2.le.trans le_sup_left
  have w1 := WW_inf S (C := C) hB
  have w2 := WW_sup S (C := C) hB
  set W := WW C B o₀ (b₀ ⊔ ℓ) with hWd
  have oH : C.f o₀ ≤ H :=
    (C.le S.h1 (g0.trans S.cb') S.ob S.bb').2 (S.h2.le.trans S.h3)
  have uW : u ∈ W := by
    refine ⟨?_, fun k hk => pu k (oH hk)⟩
    have : C.f ℓ ≤ C.f (b₀ ⊔ ℓ) :=
      (C.le S.pt.le S.lb' (S.h1.trans g0) S.cb').2 le_sup_right
    exact this (hu ▸ Submodule.mem_span_singleton_self u)
  obtain ⟨k2, -, hk2⟩ := (hB.restrict W).factor (hB'.restrict W)
    ((hD.sub hB S.h1 g0 S.cb' w1 w2 fun x hx w hw => hw.2 x hx).eq
      (hD'.sub hB' S.h1 g0 S.cb' w1 w2 fun x hx w hw => by
        rw [hk' x (oH hx), hw.2 x hx, mul_zero]) h3)
  -- un vector común de `W` y `H`
  let Cw := C.sub S.h1 g0 S.cb' W w1 w2
  obtain ⟨e, e2, e0⟩ : ∃ e ∈ Cw.f b₀, e ≠ 0 := by
    refine (Submodule.ne_bot_iff _).1 fun h => S.h2.ne ?_
    exact Cw.f_inj le_rfl g0 S.h2.le le_sup_left (by rw [Cw.f_o]; exact h.symm)
  have eH : e.1 ∈ H := (C.le (S.h1.trans S.h2.le) (S.h3.trans S.bb') S.ob S.bb').2 S.h3 e2
  have kk : k2 = k := by
    have a := hk2 e e
    have b : B' e.1 e.1 = k * B e.1 e.1 := hk' e.1 eH e.1
    have c : B' e.1 e.1 = k2 * B e.1 e.1 := a
    exact mul_right_cancel₀ (hB.pos e.1 fun h => e0 (Subtype.ext h)).ne' (c.symm.trans b)
  have kuu : B' u u = k * B u u := by rw [← kk]; exact hk2 ⟨u, uW⟩ ⟨u, uW⟩
  refine hD.eq_of_orto hD' fun T => (ortoB_eq_of kpos.ne' (fun w w' => ?_) T).symm
  obtain ⟨h, hh, r, rfl⟩ := dec w
  rw [map_add, LinearMap.add_apply, map_add, LinearMap.add_apply, hk' h hh, mul_add]
  congr 1
  obtain ⟨h', hh', r', rfl⟩ := dec w'
  have c1 := pu h' hh'
  have c2 := pu' h' hh'
  simp only [map_add, map_smul, LinearMap.smul_apply, smul_eq_mul, hB.sim u h', hB'.sim u h', c1, c2, kuu]
  ring

end CongruenciaGlobal
