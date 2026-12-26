import CongruenciaGlobal.Paso
import CongruenciaGlobal.Punto

/-!
# Sistemas de perpendicularidades compatibles

`Sis K o₀ b₀`: fondos `D` por debajo de `o₀`, techos `U` por encima de `b₀` y una perpendicularidad
euclídea en cada `[o, b]`, `o ∈ D`, `b ∈ U`, de modo que la de una ventana induce la de toda ventana más
chica. `sube`: todo sistema se extiende a uno cuyos techos pasan por encima de cualquier objeto, sin
cambiar los fondos.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CongruenciaGlobal

open Module Congruencia Resto Resto.Valuado

universe u

section
variable {α : Type*} [Lattice α] [IsModularLattice α]

/-- Recortar dos veces es recortar a la ventana chica. -/
theorem recorta {a o' o₀ c b' : α} (h : o' ≤ o₀) (h2 : o₀ ≤ c) (h1 : c ≤ b') :
    ((a ⊔ o') ⊓ b' ⊔ o₀) ⊓ c = (a ⊔ o₀) ⊓ c := by
  rw [sup_comm _ o₀, ← sup_inf_assoc_of_le _ (h2.trans h1), inf_assoc, inf_eq_right.2 h1, sup_comm o₀,
    sup_assoc, sup_eq_right.2 h]

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {o I : α} {τ : α → α}

/-- Una perpendicularidad euclídea induce otra en cada subventana. -/
theorem Euclid.sub (h : Euclid K o I τ) {a b : α} (ha : o ≤ a) (hab : a ≤ b) (hb : b ≤ I) :
    Euclid K a b (fun d => (τ d ⊔ a) ⊓ b) := by
  obtain ⟨E, i1, i2, i3, C, B, hB, hD⟩ := h
  have hf : C.f a ≤ C.f b := (C.le ha (hab.trans hb) (ha.trans hab) hb).2 hab
  let W := C.f b ⊓ ortoB B (C.f a)
  have w1 : C.f a ⊓ W = ⊥ := by
    rw [eq_bot_iff, ← hB.ortoB_inf (C.f a)]; exact inf_le_inf le_rfl inf_le_right
  have w2 : C.f a ⊔ W = C.f b := by
    show C.f a ⊔ C.f b ⊓ ortoB B (C.f a) = _
    rw [inf_comm, ← sup_inf_assoc_of_le _ hf, hB.ortoB_sup, top_inf_eq]
  exact ⟨W, inferInstance, inferInstance, inferInstance, C.sub ha hab hb W w1 w2, B.restrict W,
    hB.restrict W, hD.sub hB ha hab hb w1 w2 fun x hx w hw => hw.2 x hx⟩

theorem Euclid.congr {τ' : α → α} (h : Euclid K o I τ) (e : ∀ d, o ≤ d → d ≤ I → τ' d = τ d) :
    Euclid K o I τ' := by
  obtain ⟨E, i1, i2, i3, C, B, hB, hD⟩ := h
  exact ⟨E, i1, i2, i3, C, B, hB, hD.congr e⟩

theorem Euclid.lo (h : Euclid K o I τ) {d : α} (a : o ≤ d) (b : d ≤ I) : o ≤ τ d := by
  obtain ⟨E, i1, i2, i3, C, B, hB, hD⟩ := h; exact hD.lo a b

theorem Euclid.hi (h : Euclid K o I τ) {d : α} (a : o ≤ d) (b : d ≤ I) : τ d ≤ I := by
  obtain ⟨E, i1, i2, i3, C, B, hB, hD⟩ := h; exact hD.hi a b

theorem Euclid.anti (h : Euclid K o I τ) {d d' : α} (a : o ≤ d) (b : d ≤ d') (c : d' ≤ I) :
    τ d' ≤ τ d := by
  obtain ⟨E, i1, i2, i3, C, B, hB, hD⟩ := h
  rw [hD d a (b.trans c), hD d' (a.trans b) c, C.g_le]
  exact ortoB_anti ((C.le a (b.trans c) (a.trans b) c).2 b)

theorem Euclid.inv (h : Euclid K o I τ) {d : α} (a : o ≤ d) (b : d ≤ I) : τ (τ d) = d := by
  obtain ⟨E, i1, i2, i3, C, B, hB, hD⟩ := h
  rw [hD _ (hD.lo a b) (hD.hi a b), hD.f a b, hB.ortoB_doble, C.gf a b]

theorem Euclid.inf (h : Euclid K o I τ) {d : α} (a : o ≤ d) (b : d ≤ I) : d ⊓ τ d = o := by
  obtain ⟨E, i1, i2, i3, C, B, hB, hD⟩ := h
  refine C.f_inj (le_inf a (hD.lo a b)) (inf_le_left.trans b) le_rfl C.oI ?_
  rw [C.f_inf a b (hD.lo a b) (hD.hi a b), hD.f a b, hB.ortoB_inf, C.f_o]

theorem Euclid.sup (h : Euclid K o I τ) {d : α} (a : o ≤ d) (b : d ≤ I) : d ⊔ τ d = I := by
  obtain ⟨E, i1, i2, i3, C, B, hB, hD⟩ := h
  refine C.f_inj (a.trans le_sup_left) (sup_le b (hD.hi a b)) C.oI le_rfl ?_
  rw [C.f_sup a b (hD.lo a b) (hD.hi a b), hD.f a b, hB.ortoB_sup, C.f_I]

/-- Toda ventana `[o, I]` es el retículo de subespacios de algún `Kⁿ`. -/
def Loc (K : Type*) [Field K] (α : Type*) [Lattice α] : Prop :=
  ∀ o I : α, o ≤ I → ∃ n : ℕ, Nonempty (Marco K o I (Fin n → K))

theorem Loc.comp (L : Loc K α) (o m y : α) (h : o ≤ m) (h' : m ≤ y) :
    ∃ z, o ≤ z ∧ z ≤ y ∧ m ⊓ z = o ∧ m ⊔ z = y := by
  obtain ⟨n, ⟨C⟩⟩ := L o y (h.trans h')
  obtain ⟨Z, hZ⟩ := Submodule.exists_isCompl (C.f m)
  refine ⟨C.g Z, C.lo _, C.hi _, ?_, ?_⟩
  · refine C.f_inj (le_inf h (C.lo _)) (inf_le_left.trans h') le_rfl C.oI ?_
    rw [C.f_inf h h' (C.lo _) (C.hi _), C.fg, hZ.inf_eq_bot, C.f_o]
  · refine C.f_inj (h.trans le_sup_left) (sup_le h' (C.hi _)) C.oI le_rfl ?_
    rw [C.f_sup h h' (C.lo _) (C.hi _), C.fg, hZ.sup_eq_top, C.f_I]

/-- Entre `j < x` hay un objeto que cubre a `j`. -/
theorem Loc.cubre (L : Loc K α) {j x : α} (h : j < x) : ∃ p, j ⋖ p ∧ p ≤ x := by
  obtain ⟨n, ⟨C⟩⟩ := L j x h.le
  have h0 : C.f x ≠ ⊥ := fun e => h.ne (C.f_inj le_rfl C.oI C.oI le_rfl (by rw [e, C.f_o]))
  obtain ⟨u, -, hu⟩ := (Submodule.ne_bot_iff _).1 h0
  have hat := nonzero_span_atom (K := K) u hu
  refine ⟨C.g (K ∙ u), ⟨lt_of_le_of_ne (C.lo _) fun e => hat.1 ?_, fun c h1 h2 => ?_⟩, C.hi _⟩
  · rw [← C.fg (K ∙ u), ← e, C.f_o]
  · have cx := h2.le.trans (C.hi _)
    have h3 : C.f c < K ∙ u := lt_of_le_of_ne ((C.f_le h1.le cx).2 h2.le) fun e => h2.ne (by
      rw [← e, C.gf h1.le cx])
    exact h1.ne (C.f_inj le_rfl C.oI h1.le cx (by rw [hat.2 _ h3, C.f_o]))

/-- Sistema compatible sobre los fondos de `D` y los techos de `U`. -/
structure Sis (K : Type u) [Field K] [LinearOrder K] [IsStrictOrderedRing K] (o₀ b₀ : α) where
  D : Set α
  U : Set α
  T : α → α → α → α
  oD : o₀ ∈ D
  bU : b₀ ∈ U
  leD : ∀ o ∈ D, o ≤ o₀
  leU : ∀ b ∈ U, b₀ ≤ b
  infD : ∀ o ∈ D, ∀ o' ∈ D, o ⊓ o' ∈ D
  supU : ∀ b ∈ U, ∀ b' ∈ U, b ⊔ b' ∈ U
  eu : ∀ o ∈ D, ∀ b ∈ U, Euclid K o b (T o b)
  co : ∀ o ∈ D, ∀ o' ∈ D, ∀ b ∈ U, ∀ b' ∈ U, o ≤ o' → b' ≤ b → ∀ d, o' ≤ d → d ≤ b' →
    T o' b' d = (T o b d ⊔ o') ⊓ b'

/-- `t` extiende a `s`. -/
def Ext {o₀ b₀ : α} (s t : Sis K o₀ b₀) : Prop :=
  s.D ⊆ t.D ∧ s.U ⊆ t.U ∧ ∀ o ∈ s.D, ∀ b ∈ s.U, ∀ d, o ≤ d → d ≤ b → t.T o b d = s.T o b d

theorem Ext.refl {o₀ b₀ : α} (s : Sis K o₀ b₀) : Ext s s := ⟨le_rfl, le_rfl, fun _ _ _ _ _ _ _ => rfl⟩

theorem Ext.trans {o₀ b₀ : α} {s t r : Sis K o₀ b₀} (h : Ext s t) (h' : Ext t r) : Ext s r :=
  ⟨h.1.trans h'.1, h.2.1.trans h'.2.1, fun o ho b hb d a c =>
    (h'.2.2 o (h.1 ho) b (h.2.1 hb) d a c).trans (h.2.2 o ho b hb d a c)⟩
end

section
variable {α : Type*} [Lattice α] [Valuado α] {K : Type u} [Field K] [LinearOrder K]
  [IsStrictOrderedRing K] {o₀ b₀ : α}

/-- **Un paso hacia arriba.** Si `x` no está bajo ningún techo de `s`, hay una extensión con un techo nuevo. -/
theorem un_paso (hp : Pitagorico K) (L : Loc K α) (alt : ∃ x y, o₀ < x ∧ x < y ∧ y < b₀)
    (s : Sis K o₀ b₀) {x : α} (hx : b₀ ≤ x) (hn : ∀ b ∈ s.U, ¬ x ≤ b) :
    ∃ t : Sis K o₀ b₀, Ext s t ∧ t.D = s.D ∧ ¬ t.U ⊆ s.U := by
  classical
  -- `B` con `B ⊓ x` máximo
  obtain ⟨B, hB, hm⟩ := (measure fun b : α => (v x - v (b ⊓ x)).toNat).wf.has_min s.U ⟨_, s.bU⟩
  set j := B ⊓ x with hj
  have jmax : ∀ b ∈ s.U, b ⊓ x ≤ j := by
    intro b hb
    have h1 : ¬ (v x - v ((B ⊔ b) ⊓ x)).toNat < (v x - v (B ⊓ x)).toNat := hm _ (s.supU _ hB _ hb)
    have h2 : B ⊓ x ≤ (B ⊔ b) ⊓ x := inf_le_inf_right x le_sup_left
    have h3 := v_mono h2
    have h4 : v ((B ⊔ b) ⊓ x) ≤ v x := v_mono inf_le_right
    rw [hj, eq_of_le_v h2 (by omega)]
    exact inf_le_inf_right x le_sup_right
  have jx : j < x := lt_of_le_of_ne inf_le_right fun e => hn B hB (inf_eq_right.1 e)
  obtain ⟨p, hjp, px⟩ := L.cubre jx
  obtain ⟨ℓ, hℓ, ℓs⟩ := punto_ideal L.comp hjp
  have b0j : b₀ ≤ j := le_inf (s.leU B hB) hx
  have o0b : o₀ ≤ b₀ := by obtain ⟨x, y, a, b, c⟩ := alt; exact (a.trans (b.trans c)).le
  have o0j : o₀ ≤ j := o0b.trans b0j
  -- techos por encima de `B`
  let U1 : Set α := {b | b ∈ s.U ∧ B ≤ b}
  have bp : ∀ b ∈ U1, b ⊓ p = j := fun b hb =>
    le_antisymm ((inf_le_inf_left b px).trans (jmax b hb.1)) (le_inf (inf_le_left.trans hb.2) hjp.le)
  have npU : ∀ b ∈ s.U, ¬ p ≤ b := fun b hb h => hjp.lt.not_ge ((le_inf h px).trans (jmax b hb))
  have U1s : ∀ b ∈ U1, ∀ c ∈ s.U, b ⊔ c ∈ U1 := fun b hb c hc =>
    ⟨s.supU _ hb.1 _ hc, hb.2.trans le_sup_left⟩
  have cov : ∀ b ∈ U1, b ⋖ b ⊔ p := fun b hb => by
    have h : p ⊓ b ⋖ p := by rw [inf_comm, bp b hb]; exact hjp
    have := IsUpperModularLattice.covBy_sup_of_inf_covBy h
    rwa [sup_comm] at this
  -- un techo viejo bajo `b ⊔ p` está bajo `b`
  have viejo : ∀ b ∈ U1, ∀ c ∈ s.U, c ≤ b ⊔ p → c ≤ b := by
    intro b hb c hc h
    have h1 := U1s b hb c hc
    by_contra h2
    have h3 : b < b ⊔ c := lt_of_le_of_ne le_sup_left fun e => h2 (e ▸ le_sup_right)
    have h4 : b ⊔ c = b ⊔ p := by
      by_contra h5
      exact (cov b hb).2 h3 (lt_of_le_of_ne (sup_le le_sup_left h) h5)
    exact npU _ h1.1 (h4 ▸ le_sup_right)
  have oj : ∀ o ∈ s.D, o ≤ j := fun o ho => (s.leD o ho).trans o0j
  have situa : ∀ o ∈ s.D, ∀ b ∈ U1, Situa o o₀ B b (b ⊔ p) (ℓ o) := by
    intro o ho b hb
    obtain ⟨h1, h2, h3, h4⟩ := hℓ o (oj o ho)
    refine ⟨s.leD o ho, ?_, hb.2, h1, ?_, ?_⟩
    · obtain ⟨x, y, a, c, d⟩ := alt; exact ⟨x, y, a, c, d.trans_le (s.leU B hB)⟩
    · have : ℓ o ⊓ b = ℓ o ⊓ j := by rw [← bp b hb, inf_comm b, ← inf_assoc, inf_eq_left.2 h2]
      rw [this, h3]
    · refine le_antisymm (sup_le (h2.trans le_sup_right) le_sup_left) (sup_le le_sup_right ?_)
      rw [← h4]; exact sup_le_sup_left ((inf_le_left.trans hb.2 : j ≤ b)) _
  have B1 : B ∈ U1 := ⟨hB, le_rfl⟩
  have Bℓ : ∀ o ∈ s.D, B ⊔ ℓ o = B ⊔ p := fun o ho => by rw [sup_comm]; exact (situa o ho B B1).sup
  -- la ventana de base
  obtain ⟨n, ⟨C0⟩⟩ := L o₀ (B ⊔ p) (o0b.trans ((s.leU B hB).trans le_sup_left))
  obtain ⟨τ0, e0, e1, e2⟩ := paso_base hp (situa o₀ s.oD B B1) C0 (s.eu o₀ s.oD B hB)
  have oB : o₀ ≤ B := o0b.trans (s.leU B hB)
  -- las ventanas nuevas
  have nueva : ∀ o ∈ s.D, ∀ b ∈ U1, ∃ τ' : α → α, Euclid K o (b ⊔ p) τ' ∧ τ' b = ℓ o ∧
      (∀ d, o ≤ d → d ≤ b → τ' d ⊓ b = s.T o b d) ∧
      ∀ d, o₀ ≤ d → d ≤ B ⊔ p → (τ' d ⊔ o₀) ⊓ (B ⊔ p) = τ0 d := by
    intro o ho b hb
    have S := situa o ho b hb
    obtain ⟨m, ⟨C⟩⟩ := L o (b ⊔ p) (S.ob.trans le_sup_left)
    have := paso_existe hp S C (s.eu o ho b hb.1) (τ₀ := τ0) (by rw [Bℓ o ho]; exact e0)
      (by rw [e1]; exact ℓs o o₀ (s.leD o ho) o0j)
      (fun d a c => by rw [e2 d a c, s.co o ho o₀ s.oD b hb.1 B hB (s.leD o ho) hb.2 d a c])
    rwa [Bℓ o ho] at this
  choose! N n1 n2 n3 n4 using nueva
  have o0c : o₀ ≤ B ⊔ p := oB.trans le_sup_left
  -- las ventanas nuevas son compatibles entre sí
  have comp : ∀ o ∈ s.D, ∀ o' ∈ s.D, ∀ b ∈ U1, ∀ b' ∈ U1, o ≤ o' → b' ≤ b → ∀ d, o' ≤ d →
      d ≤ b' ⊔ p → N o' b' d = (N o b d ⊔ o') ⊓ (b' ⊔ p) := by
    intro o ho o' ho' b hb b' hb' hoo hbb
    have S := situa o ho b hb
    have S' := situa o' ho' b' hb'
    have E := n1 o ho b hb
    have g1 : o' ≤ b' ⊔ p := S'.ob.trans le_sup_left
    have g2 : b' ⊔ p ≤ b ⊔ p := sup_le_sup_right hbb p
    have E' := E.sub hoo g1 g2
    refine paso_unico S' (n1 o' ho' b' hb') E' (n2 o' ho' b' hb') ?_ ?_ ?_
    · -- el ortogonal de `b'` es `ℓ o'`
      have a1 : ℓ o' ≤ (N o b b' ⊔ o') ⊓ (b' ⊔ p) := by
        refine le_inf ?_ S'.lb'
        rw [ℓs o o' hoo (oj o' ho'), ← n2 o ho b hb]
        exact sup_le_sup_right (E.anti (hoo.trans S'.ob) hbb le_sup_left) o'
      have a2 := E'.inf S'.ob le_sup_left
      have a3 : (N o b b' ⊔ o') ⊓ (b' ⊔ p) ≤ ℓ o' ⊔ b' := by rw [S'.sup]; exact inf_le_right
      calc (N o b b' ⊔ o') ⊓ (b' ⊔ p) = (ℓ o' ⊔ b') ⊓ ((N o b b' ⊔ o') ⊓ (b' ⊔ p)) :=
            (inf_eq_right.2 a3).symm
        _ = ℓ o' ⊔ b' ⊓ ((N o b b' ⊔ o') ⊓ (b' ⊔ p)) := sup_inf_assoc_of_le _ a1
        _ = ℓ o' := by rw [a2]; exact sup_eq_left.2 S'.pt.le
    · intro d a c
      rw [n3 o' ho' b' hb' d a c, s.co o ho o' ho' b hb.1 b' hb'.1 hoo hbb d a c,
        ← n3 o ho b hb d (hoo.trans a) (c.trans hbb), inf_assoc, inf_eq_right.2 (le_sup_left : b' ≤ b' ⊔ p),
        sup_comm _ o', ← sup_inf_assoc_of_le _ (S'.ob.trans hbb), inf_assoc, inf_eq_right.2 hbb, sup_comm]
    · intro d a c
      rw [Bℓ o' ho'] at c ⊢
      rw [n4 o' ho' b' hb' d a c, recorta (s.leD o' ho') o0c (sup_le_sup_right hb'.2 p), n4 o ho b hb d a c]
  -- el sistema nuevo
  have inj : ∀ b ∈ U1, ∀ c ∈ U1, b ⊔ p = c ⊔ p → b = c := fun b hb c hc h =>
    le_antisymm (viejo c hc b hb.1 (h ▸ le_sup_left)) (viejo b hb c hc.1 (h ▸ le_sup_left))
  let β : α → α := fun y => if h : ∃ b ∈ U1, b ⊔ p = y then h.choose else y
  have hβ : ∀ b ∈ U1, β (b ⊔ p) = b := by
    intro b hb
    have h : ∃ c ∈ U1, c ⊔ p = b ⊔ p := ⟨b, hb, rfl⟩
    have : β (b ⊔ p) = h.choose := dite_eq_left h
    rw [this]; exact inj _ h.choose_spec.1 _ hb h.choose_spec.2
  let T' : α → α → α → α := fun o y => if y ∈ s.U then s.T o y else N o (β y)
  have T1 : ∀ o, ∀ b ∈ s.U, T' o b = s.T o b := fun o b hb => ite_eq_left hb
  have T2 : ∀ o, ∀ b ∈ U1, T' o (b ⊔ p) = N o b := fun o b hb => by
    show (if _ then _ else _) = _
    rw [ite_eq_right fun h => npU _ h le_sup_right, hβ b hb]
  let U' : Set α := s.U ∪ {y | ∃ b ∈ U1, y = b ⊔ p}
  refine ⟨⟨s.D, U', T', s.oD, Or.inl s.bU, s.leD, ?_, s.infD, ?_, ?_, ?_⟩, ⟨le_rfl, fun b hb => Or.inl hb,
    fun o _ b hb d _ _ => by show T' o b d = _; rw [T1 o b hb]⟩, rfl, fun h => ?_⟩
  · rintro y (hy | ⟨b, hb, rfl⟩)
    · exact s.leU y hy
    · exact (s.leU b hb.1).trans le_sup_left
  · rintro y (hy | ⟨b, hb, rfl⟩) z (hz | ⟨c, hc, rfl⟩)
    · exact Or.inl (s.supU _ hy _ hz)
    · exact Or.inr ⟨c ⊔ y, U1s c hc y hy, by rw [sup_right_comm, sup_comm (c ⊔ p)]⟩
    · exact Or.inr ⟨b ⊔ z, U1s b hb z hz, by rw [sup_right_comm]⟩
    · exact Or.inr ⟨b ⊔ c, U1s b hb c hc.1, (sup_sup_distrib_right b c p).symm⟩
  · rintro o ho y (hy | ⟨b, hb, rfl⟩)
    · rw [T1 o y hy]; exact s.eu o ho y hy
    · rw [T2 o b hb]; exact n1 o ho b hb
  · rintro o ho o' ho' y (hy | ⟨b, hb, rfl⟩) z (hz | ⟨c, hc, rfl⟩) hoo hzy d a e
    · rw [T1 o y hy, T1 o' z hz]; exact s.co o ho o' ho' y hy z hz hoo hzy d a e
    · exact absurd (le_sup_right.trans hzy) (npU y hy)
    · have h1 := viejo b hb z hz hzy
      rw [T1 o' z hz, T2 o b hb, s.co o ho o' ho' b hb.1 z hz hoo h1 d a e,
        ← n3 o ho b hb d (hoo.trans a) (e.trans h1), sup_comm _ o', ← sup_inf_assoc_of_le _ ((a.trans e).trans h1),
        inf_assoc, inf_eq_right.2 h1, sup_comm]
    · have h1 := viejo b hb c hc.1 (le_sup_left.trans hzy)
      rw [T2 o b hb, T2 o' c hc]; exact comp o ho o' ho' b hb c hc hoo h1 d a e
  · exact npU _ (h (Or.inr ⟨B, B1, rfl⟩ : B ⊔ p ∈ U')) le_sup_right

/-- **Techos cofinales.** -/
theorem sube (hp : Pitagorico K) (L : Loc K α) (alt : ∃ x y, o₀ < x ∧ x < y ∧ y < b₀)
    (s : Sis K o₀ b₀) : ∃ t : Sis K o₀ b₀, Ext s t ∧ t.D = s.D ∧ ∀ x, b₀ ≤ x → ∃ b ∈ t.U, x ≤ b := by
  classical
  let P := {t : Sis K o₀ b₀ // Ext s t ∧ t.D = s.D}
  let r : P → P → Prop := fun a b => Ext a.1 b.1
  obtain ⟨m, hm⟩ := exists_maximal_of_chains_bounded (r := r) (fun c hc => by
    by_cases hne : c.Nonempty
    swap
    · exact ⟨⟨s, Ext.refl s, rfl⟩, fun a ha => absurd ⟨a, ha⟩ hne⟩
    have dir : ∀ a ∈ c, ∀ b ∈ c, ∃ d ∈ c, r a d ∧ r b d := fun a ha b hb => by
      by_cases h : a = b
      · subst h; exact ⟨a, ha, Ext.refl _, Ext.refl _⟩
      · rcases hc ha hb h with h | h
        · exact ⟨b, hb, h, Ext.refl _⟩
        · exact ⟨a, ha, Ext.refl _, h⟩
    let U : Set α := {b | ∃ a ∈ c, b ∈ a.1.U}
    let T : α → α → α → α := fun o b => if h : ∃ a ∈ c, b ∈ a.1.U then h.choose.1.T o b else fun d => d
    have hT : ∀ a ∈ c, ∀ o ∈ s.D, ∀ b ∈ a.1.U, ∀ d, o ≤ d → d ≤ b → T o b d = a.1.T o b d := by
      intro a ha o ho b hb d g g'
      have h : ∃ a ∈ c, b ∈ a.1.U := ⟨a, ha, hb⟩
      have e : T o b = h.choose.1.T o b := dite_eq_left h
      obtain ⟨z, hz, h1, h2⟩ := dir _ h.choose_spec.1 _ ha
      rw [e, ← h1.2.2 o (by rw [h.choose.2.2]; exact ho) b h.choose_spec.2 d g g',
        h2.2.2 o (by rw [a.2.2]; exact ho) b hb d g g']
    obtain ⟨a0, ha0⟩ := hne
    let t : Sis K o₀ b₀ :=
      { D := s.D
        U := U
        T := T
        oD := s.oD
        bU := ⟨a0, ha0, a0.1.bU⟩
        leD := s.leD
        leU := by rintro b ⟨a, _, hb⟩; exact a.1.leU b hb
        infD := s.infD
        supU := by
          rintro b ⟨a, ha, hb⟩ b' ⟨a', ha', hb'⟩
          obtain ⟨z, hz, h1, h2⟩ := dir a ha a' ha'
          exact ⟨z, hz, z.1.supU _ (h1.2.1 hb) _ (h2.2.1 hb')⟩
        eu := by
          rintro o ho b ⟨a, ha, hb⟩
          exact (a.1.eu o (by rw [a.2.2]; exact ho) b hb).congr (hT a ha o ho b hb)
        co := by
          rintro o ho o' ho' b ⟨a, ha, hb⟩ b' ⟨a', ha', hb'⟩ hoo hbb d g g'
          obtain ⟨z, hz, h1, h2⟩ := dir a ha a' ha'
          have k : ∀ o ∈ s.D, o ∈ z.1.D := fun o ho => by rw [z.2.2]; exact ho
          rw [hT z hz o' ho' b' (h2.2.1 hb') d g g', hT z hz o ho b (h1.2.1 hb) d (hoo.trans g) (g'.trans hbb)]
          exact z.1.co o (k o ho) o' (k o' ho') b (h1.2.1 hb) b' (h2.2.1 hb') hoo hbb d g g' }
    have hat : ∀ a ∈ c, Ext a.1 t := fun a ha => ⟨a.2.2.le, fun b hb => ⟨a, ha, hb⟩, fun o ho b hb d g g' =>
      hT a ha o (by rw [a.2.2] at ho; exact ho) b hb d g g'⟩
    exact ⟨⟨t, a0.2.1.trans (hat a0 ha0), rfl⟩, hat⟩) (fun h h' => Ext.trans h h')
  refine ⟨m.1, m.2.1, m.2.2, fun x hx => ?_⟩
  by_contra hn
  push Not at hn
  obtain ⟨t, h1, h2, h3⟩ := un_paso hp L alt m.1 hx hn
  exact h3 (hm ⟨t, m.2.1.trans h1, h2.trans m.2.2⟩ h1).2.1

end

end CongruenciaGlobal
