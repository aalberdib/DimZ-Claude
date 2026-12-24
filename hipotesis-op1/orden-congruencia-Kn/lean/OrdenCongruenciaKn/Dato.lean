import OrdenCongruenciaKn.Espacio

/-!
# El dato de la congruencia: una ortocomplementación del hiperplano impropio

En el plano, el dato que determina la igualdad métrica es una involución sin puntos fijos de la recta
impropia. En la ventana `[o, Ω]` con hiperplano impropio `I` es una **ortocomplementación** `τ` de
`[o, I]`: invierte el orden, `τ τ d = d`, `d ⊓ τ d = o`, `d ⊔ τ d = I`; por Ax4 su nivel es
`v (τ d) = v o + v I − v d`. Todo en cualquier nivel.

* `ortocomplemento_de_III`: toda congruencia del espacio da `τ`, con «`PA ⟂ PD` si y solo si la dirección
  de `PD` está en `τ` de la dirección de `PA`».
* `ortocomplemento_determina`: dos congruencias con las mismas perpendiculares coinciden.
* `Ortocompl.sube`, `Ortocompl.baja`: `τ` pasa a `[o', I]` y a `[o, y]`.
-/

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false

namespace HilbertIIIV

open Resto Resto.Valuado Orden Congruencia Module

variable {α : Type*} [Lattice α] [Valuado α]
variable {R : α → α → α → α → Prop} {o Ω I O E : α}

/-- **Ortocomplementación** de `[o, I]`. -/
structure Ortocompl (o I : α) (τ : α → α) : Prop where
  lo : ∀ d, o ≤ d → d ≤ I → o ≤ τ d
  hi : ∀ d, o ≤ d → d ≤ I → τ d ≤ I
  inv : ∀ d, o ≤ d → d ≤ I → τ (τ d) = d
  anti : ∀ d d', o ≤ d → d ≤ d' → d' ≤ I → τ d' ≤ τ d
  inf : ∀ d, o ≤ d → d ≤ I → d ⊓ τ d = o
  sup : ∀ d, o ≤ d → d ≤ I → d ⊔ τ d = I

namespace Ortocompl

variable {τ : α → α}

/-- El nivel de `τ d`: `v d + v (τ d) = v o + v I`. -/
theorem nivel (T : Ortocompl o I τ) {d : α} (h : o ≤ d) (h' : d ≤ I) :
    v d + v (τ d) = v o + v I := by
  have := Valuado.v_mod d (τ d)
  rw [T.inf d h h', T.sup d h h'] at this
  omega

theorem le_iff (T : Ortocompl o I τ) {d e : α} (h : o ≤ d) (h' : d ≤ I) (g : o ≤ e) (g' : e ≤ I) :
    e ≤ τ d ↔ d ≤ τ e :=
  ⟨fun k => by have := T.anti _ _ g k (T.hi d h h'); rwa [T.inv d h h'] at this,
    fun k => by have := T.anti _ _ h k (T.hi e g g'); rwa [T.inv e g g'] at this⟩

/-- `τ (d ⊔ e) = τ d ⊓ τ e`. -/
theorem de_sup (T : Ortocompl o I τ) {d e : α} (h : o ≤ d) (h' : d ≤ I) (g : o ≤ e) (g' : e ≤ I) :
    τ (d ⊔ e) = τ d ⊓ τ e := by
  have j := h.trans (le_sup_left (b := e))
  have j' := sup_le h' g'
  apply le_antisymm (le_inf (T.anti _ _ h le_sup_left j') (T.anti _ _ g le_sup_right j'))
  have k : o ≤ τ d ⊓ τ e := le_inf (T.lo d h h') (T.lo e g g')
  have k' : τ d ⊓ τ e ≤ I := inf_le_left.trans (T.hi d h h')
  exact (T.le_iff j j' k k').2 (sup_le ((T.le_iff h h' k k').1 inf_le_left)
    ((T.le_iff g g' k k').1 inf_le_right))

/-- **La ortocomplementación pasa a los fondos más altos**: si `o ≤ o' ≤ I`, `d ↦ τ d ⊔ o'` es una
ortocomplementación de `[o', I]`. -/
theorem sube (T : Ortocompl o I τ) {o' : α} (h : o ≤ o') (h' : o' ≤ I) :
    Ortocompl o' I (fun d => τ d ⊔ o') := by
  have lo := T.lo o' h h'
  have hi := T.hi o' h h'
  refine ⟨fun d _ _ => le_sup_right, fun d g g' => sup_le (T.hi d (h.trans g) g') h', ?_, ?_, ?_, ?_⟩
  · intro d g g'
    have a := h.trans g
    show τ (τ d ⊔ o') ⊔ o' = d
    rw [T.de_sup (T.lo d a g') (T.hi d a g') h h', T.inv d a g', inf_comm, sup_comm]
    have := modular (τ o') g
    rw [T.sup o' h h', inf_eq_right.2 g'] at this
    exact this.symm
  · intro d d' g k k'; exact sup_le_sup (T.anti _ _ (h.trans g) k k') le_rfl
  · intro d g g'
    have a := h.trans g
    show d ⊓ (τ d ⊔ o') = o'
    have := modular (τ d) g
    rw [sup_comm (τ d), inf_comm, this, inf_comm, T.inf d a g', sup_eq_left.2 h]
  · intro d g g'
    have a := h.trans g
    show d ⊔ (τ d ⊔ o') = I
    rw [← sup_assoc, T.sup d a g', sup_eq_left.2 h']

/-- La ortocomplementación pasa a los objetos `y` de `[o, I]`: `d ↦ τ d ⊓ y`. -/
theorem baja (T : Ortocompl o I τ) {y : α} (h : o ≤ y) (h' : y ≤ I) :
    Ortocompl o y (fun d => τ d ⊓ y) := by
  refine ⟨fun d g g' => le_inf (T.lo d g (g'.trans h')) h, fun d _ _ => inf_le_right, ?_, ?_, ?_, ?_⟩
  · intro d g g'
    have a := g'.trans h'
    show τ (τ d ⊓ y) ⊓ y = d
    have e : τ d ⊓ y = τ (d ⊔ τ y) := by
      rw [T.de_sup g a (T.lo y h h') (T.hi y h h'), T.inv y h h']
    rw [e, T.inv _ (g.trans le_sup_left) (sup_le a (T.hi y h h')), modular (τ y) g', inf_comm,
      T.inf y h h', sup_eq_left.2 g]
  · intro d d' g k k'; exact inf_le_inf (T.anti _ _ g k (k'.trans h')) le_rfl
  · intro d g g'
    show d ⊓ (τ d ⊓ y) = o
    rw [← inf_assoc, T.inf d g (g'.trans h'), inf_eq_left.2 h]
  · intro d g g'
    show d ⊔ τ d ⊓ y = y
    rw [← modular (τ d) g', T.sup d g (g'.trans h'), inf_eq_right.2 h']

end Ortocompl

/-- `PA ⟂ PD`: el ángulo `APD` es igual a su suplementario `A'PD`, con `P` entre `A` y `A'`. -/
def PerpP (R : α → α → α → α → Prop) (o Ω I : α)
    (ang : Carta.Pts o Ω I → Carta.Pts o Ω I → Carta.Pts o Ω I → Carta.Pts o Ω I → Carta.Pts o Ω I →
      Carta.Pts o Ω I → Prop) (A P D : Carta.Pts o Ω I) : Prop :=
  P ≠ A ∧ ¬ D.1 ≤ P.1 ⊔ A.1 ∧ ∃ A', EntreP R o Ω I A P A' ∧ ang A P D A' P D

namespace EspAf

variable (S : EspAf o Ω I) (C : Carta.Coord o Ω I O E)

/-- Las definiciones de la ventana, en coordenadas. -/
theorem en_coord (h1 : AxO1 R) (h2 : AxO2 R)
    {seg : Vc S C → Vc S C → Vc S C → Vc S C → Prop}
    {ang : Vc S C → Vc S C → Vc S C → Vc S C → Vc S C → Vc S C → Prop}
    (M : HilbertIIIE (EntreP R o Ω I) (PlP o Ω I) seg ang) :
    ∃ (_ : LinearOrder (Kc S C)) (_ : IsStrictOrderedRing (Kc S C)),
      HilbertIIIE (Ent (Kc S C)) (PlK (Kc S C)) seg ang ∧
      (∀ A B D : Vc S C, EntreP R o Ω I A B D ↔ Ent (Kc S C) A B D) ∧
      (∀ A P D : Vc S C, PerpP R o Ω I ang A P D ↔
        PerpE (V := Vc S C) (Kc S C) ang P (@HSub.hSub (Vc S C) (Vc S C) (Vc S C) _ A P)
          (@HSub.hSub (Vc S C) (Vc S C) (Vc S C) _ D P)) ∧
      ∀ A B D : Vc S C, A ≠ B → (D.1 ≤ A.1 ⊔ B.1 ↔ Col (Ent (Kc S C)) A B D) := by
  obtain ⟨lo, hs, hp, he⟩ := orden_espacio S C h1 h2
  have e : (EntreP R o Ω I : Vc S C → Vc S C → Vc S C → Prop) = Ent (V := Vc S C) (Kc S C) := by
    funext A B D; exact propext (he A B D)
  have M' : HilbertIIIE (Ent (Kc S C)) (PlK (Kc S C)) seg ang := by
    rw [← plP_eq S C, ← e]; exact M
  have hc : ∀ A B D : Vc S C, A ≠ B → (D.1 ≤ A.1 ⊔ B.1 ↔ Col (Ent (Kc S C)) A B D) :=
    fun A B D h => (rectasE h).trans (col_iff h).symm
  refine ⟨lo, hs, M', he, fun A P D => ?_, hc⟩
  rw [← perpE_puntos M' A P D]
  unfold PerpP
  refine and_congr_right fun h => and_congr (not_congr (hc P A D h)) ?_
  exact exists_congr fun A' => and_congr (he A P A') Iff.rfl

/-- Un vector `m ≠ 0` está en las direcciones de `d ≤ I` si y solo si su dirección está en `d`. -/
theorem mem_direc' {d : α} (hd : o ≤ d) (hdI : d ≤ I) {m : Vc S C} (hm : m ≠ 0) :
    m ∈ S.direc C d ↔ (O ⊔ m.1) ⊓ I ≤ d := by
  have hO := C.hO
  have hne : O ≠ m.1 := fun e => hm (Subtype.ext e.symm)
  rw [mem_direc]
  constructor
  · intro h
    have := inf_le_inf (sup_le (le_sup_left : O ≤ O ⊔ d) h) (le_refl I)
    rwa [S.inf_I hO hd hdI] at this
  · intro h
    exact le_sup_right.trans ((S.linea_dir hO m.2 hne).ge.trans (sup_le_sup le_rfl h))

/-- **Toda congruencia del espacio da una ortocomplementación `τ` del hiperplano impropio**, y sus
perpendiculares son las de `τ`. En cualquier nivel. -/
theorem ortocomplemento_de_III (h1 : AxO1 R) (h2 : AxO2 R)
    {seg : Vc S C → Vc S C → Vc S C → Vc S C → Prop}
    {ang : Vc S C → Vc S C → Vc S C → Vc S C → Vc S C → Vc S C → Prop}
    (M : HilbertIIIE (EntreP R o Ω I) (PlP o Ω I) seg ang) :
    ∃ τ : α → α, Ortocompl o I τ ∧ ∀ A P D : Vc S C, P ≠ A → P ≠ D →
      (PerpP R o Ω I ang A P D ↔ (P.1 ⊔ D.1) ⊓ I ≤ τ ((P.1 ⊔ A.1) ⊓ I)) := by
  classical
  obtain ⟨n, hn, -, hf, ⟨b⟩⟩ := S.hay_base C
  obtain ⟨lo, hs, M', -, hperp, -⟩ := S.en_coord C h1 h2 M
  obtain ⟨τ, t1, t2, t3, t4, t5⟩ := orto_lineal M' (dim2_de_finrank hn b)
  let f := isoDirec S C
  let σ : α → α := fun d =>
    if h : o ≤ d ∧ d ≤ I then (f.symm (τ (f ⟨d, h⟩))).1 else d
  have hσ : ∀ d (h : o ≤ d ∧ d ≤ I), σ d = (f.symm (τ (f ⟨d, h⟩))).1 := fun d h => dite_eq_left h
  have hσ' : ∀ d (h : o ≤ d ∧ d ≤ I) (h' : o ≤ σ d ∧ σ d ≤ I), f ⟨σ d, h'⟩ = τ (f ⟨d, h⟩) := by
    intro d h h'
    have : (⟨σ d, h'⟩ : ObjI o I) = f.symm (τ (f ⟨d, h⟩)) := Subtype.ext (hσ d h)
    rw [this, OrderIso.apply_symm_apply]
  have cota : ∀ d (h : o ≤ d ∧ d ≤ I), o ≤ σ d ∧ σ d ≤ I := fun d h => by
    rw [hσ d h]; exact (f.symm (τ (f ⟨d, h⟩))).2
  have fle : ∀ {d e : α} (h : o ≤ d ∧ d ≤ I) (g : o ≤ e ∧ e ≤ I), d ≤ e ↔ f ⟨d, h⟩ ≤ f ⟨e, g⟩ :=
    fun h g => (f.le_iff_le (x := ⟨_, h⟩) (y := ⟨_, g⟩)).symm
  refine ⟨σ, ⟨fun d h h' => (cota d ⟨h, h'⟩).1, fun d h h' => (cota d ⟨h, h'⟩).2, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro d h h'
    have c := cota d ⟨h, h'⟩
    rw [hσ _ c, hσ' d ⟨h, h'⟩ c, t1, OrderIso.symm_apply_apply]
  · intro d d' h k h'
    have a : o ≤ d ∧ d ≤ I := ⟨h, k.trans h'⟩
    have a' : o ≤ d' ∧ d' ≤ I := ⟨h.trans k, h'⟩
    rw [fle (cota d' a') (cota d a), hσ' d' a', hσ' d a]
    exact t2 _ _ ((fle a a').1 k)
  · intro d h h'
    have a : o ≤ d ∧ d ≤ I := ⟨h, h'⟩
    have c := cota d a
    have g : o ≤ d ⊓ σ d ∧ d ⊓ σ d ≤ I := ⟨le_inf h c.1, inf_le_left.trans h'⟩
    refine le_antisymm ?_ g.1
    have k1 := (fle g a).1 inf_le_left
    have k2 := (fle g c).1 inf_le_right
    rw [hσ' d a c] at k2
    have k3 := (le_inf k1 k2).trans (t3 _).le
    exact (fle g ⟨le_rfl, S.oI⟩).2 (k3.trans bot_le)
  · intro d h h'
    have a : o ≤ d ∧ d ≤ I := ⟨h, h'⟩
    have c := cota d a
    have g : o ≤ d ⊔ σ d ∧ d ⊔ σ d ≤ I := ⟨h.trans le_sup_left, sup_le h' c.2⟩
    refine le_antisymm g.2 ?_
    have k1 := (fle a g).1 le_sup_left
    have k2 := (fle c g).1 le_sup_right
    rw [hσ' d a c] at k2
    exact (fle ⟨S.oI, le_rfl⟩ g).2 (le_top.trans ((t4 _).ge.trans (sup_le k1 k2)))
  · intro A P D hA hD
    have nA : A - P ≠ 0 := sub_ne_zero.2 hA.symm
    have nD : D - P ≠ 0 := sub_ne_zero.2 hD.symm
    rw [hperp, t5 P _ _ nA nD]
    have dA := (dir_resta hA).2
    have dD := (dir_resta hD).2
    have a : o ≤ (P.1 ⊔ A.1) ⊓ I ∧ (P.1 ⊔ A.1) ⊓ I ≤ I :=
      ⟨le_inf (P.2.1.1.trans le_sup_left) S.oI, inf_le_right⟩
    have c := cota _ a
    have e : f ⟨(P.1 ⊔ A.1) ⊓ I, a⟩ = Submodule.span (Kc S C) {A - P} := by
      show S.direc C ((P.1 ⊔ A.1) ⊓ I) = _
      ext m
      rw [mem_direc, Submodule.mem_span_singleton, ← linea_OE nA, ← dA,
        S.linea_dir C.hO (A - P).2 (fun e => nA (Subtype.ext e.symm))]
    rw [← dD, ← S.mem_direc' C c.1 c.2 nD, ← e, ← hσ' _ a c]
    exact Iff.rfl

/-- **Las perpendiculares determinan la congruencia del espacio.** -/
theorem ortocomplemento_determina (h1 : AxO1 R) (h2 : AxO2 R)
    {seg seg' : Vc S C → Vc S C → Vc S C → Vc S C → Prop}
    {ang ang' : Vc S C → Vc S C → Vc S C → Vc S C → Vc S C → Vc S C → Prop}
    (M : HilbertIIIE (EntreP R o Ω I) (PlP o Ω I) seg ang)
    (M' : HilbertIIIE (EntreP R o Ω I) (PlP o Ω I) seg' ang')
    (h : ∀ A P D : Vc S C, PerpP R o Ω I ang A P D → PerpP R o Ω I ang' A P D) :
    (∀ {A B D F : Vc S C}, A ≠ B → D ≠ F → (seg A B D F ↔ seg' A B D F)) ∧
    ∀ {A P D A' P' D' : Vc S C}, P ≠ A → ¬ D.1 ≤ P.1 ⊔ A.1 → P' ≠ A' → ¬ D'.1 ≤ P'.1 ⊔ A'.1 →
      (ang A P D A' P' D' ↔ ang' A P D A' P' D') := by
  obtain ⟨n, hn, -, hf, ⟨b⟩⟩ := S.hay_base C
  obtain ⟨lo, hs, hp, he⟩ := orden_espacio S C h1 h2
  have e : (EntreP R o Ω I : Vc S C → Vc S C → Vc S C → Prop) = Ent (V := Vc S C) (Kc S C) := by
    funext A B D; exact propext (he A B D)
  have M1 : HilbertIIIE (Ent (Kc S C)) (PlK (Kc S C)) seg ang := by
    rw [← plP_eq S C, ← e]; exact M
  have M2 : HilbertIIIE (Ent (Kc S C)) (PlK (Kc S C)) seg' ang' := by
    rw [← plP_eq S C, ← e]; exact M'
  have hc : ∀ A B D : Vc S C, A ≠ B → (D.1 ≤ A.1 ⊔ B.1 ↔ Col (Ent (Kc S C)) A B D) :=
    fun A B D h => (rectasE h).trans (col_iff h).symm
  have pp : ∀ {seg : Vc S C → Vc S C → Vc S C → Vc S C → Prop}
      {ang : Vc S C → Vc S C → Vc S C → Vc S C → Vc S C → Vc S C → Prop},
      HilbertIIIE (Ent (Kc S C)) (PlK (Kc S C)) seg ang → ∀ A P D : Vc S C,
      (PerpP R o Ω I ang A P D ↔ PerpE (Kc S C) ang P (A - P) (D - P)) := by
    intro seg ang M A P D
    rw [← perpE_puntos M A P D]
    unfold PerpP
    refine and_congr_right fun h => and_congr (not_congr (hc P A D h)) ?_
    exact exists_congr fun A' => and_congr (he A P A') Iff.rfl
  obtain ⟨a1, a2⟩ := orto_determina M1 M2 (dim2_de_finrank hn b) (fun n m k => by
    have := (pp M2 n 0 m).1 (h n 0 m ((pp M1 n 0 m).2 (by rwa [sub_zero, sub_zero])))
    rwa [sub_zero, sub_zero] at this)
  exact ⟨a1, fun h h' g g' => a2 h (fun k => h' ((hc _ _ _ h).2 k)) g
    (fun k => g' ((hc _ _ _ g).2 k))⟩

end EspAf

end HilbertIIIV
