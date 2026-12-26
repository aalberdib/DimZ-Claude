import CongruenciaGlobal.Forma
import AnillosFondos.Ventana

/-!
# Coordenadas de un intervalo y perpendicularidades euclídeas

`Marco K o I E`: el intervalo `[o, I]` del retículo es el de los subespacios de `E`. `Da B τ`: en esas
coordenadas `τ` es el ortogonal de la forma `B`. `Euclid K o I τ`: `τ` es el ortogonal de una forma buena
en algunas coordenadas. Todo es relativo a un intervalo, así que vale en cualquier nivel.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CongruenciaGlobal

open Module Congruencia Resto Resto.Valuado

universe u

variable {α : Type*} [Lattice α]

/-- Coordenadas del intervalo `[o, I]` en `E`, con funciones definidas en todo el retículo. -/
structure Marco (K : Type*) [Field K] (o I : α) (E : Type*) [AddCommGroup E] [Module K E] where
  f : α → Submodule K E
  g : Submodule K E → α
  lo : ∀ S, o ≤ g S
  hi : ∀ S, g S ≤ I
  gf : ∀ {d}, o ≤ d → d ≤ I → g (f d) = d
  fg : ∀ S, f (g S) = S
  le : ∀ {d d'}, o ≤ d → d ≤ I → o ≤ d' → d' ≤ I → (f d ≤ f d' ↔ d ≤ d')

namespace Marco

section
variable {K : Type*} [Field K] {E E' : Type*} [AddCommGroup E] [Module K E] [AddCommGroup E'] [Module K E']
  {o I : α} (C : Marco K o I E)

include C in
theorem oI : o ≤ I := (C.lo ⊥).trans (C.hi ⊥)

theorem g_le {S T : Submodule K E} : C.g S ≤ C.g T ↔ S ≤ T := by
  rw [← C.le (C.lo _) (C.hi _) (C.lo _) (C.hi _), C.fg, C.fg]

theorem f_le {d : α} (h : o ≤ d) (h' : d ≤ I) {S : Submodule K E} : C.f d ≤ S ↔ d ≤ C.g S := by
  rw [← C.g_le, C.gf h h']

theorem le_f {d : α} (h : o ≤ d) (h' : d ≤ I) {S : Submodule K E} : S ≤ C.f d ↔ C.g S ≤ d := by
  rw [← C.g_le, C.gf h h']

theorem f_o : C.f o = ⊥ := le_bot_iff.1 ((C.f_le le_rfl C.oI).2 (C.lo _))
theorem f_I : C.f I = ⊤ := top_le_iff.1 ((C.le_f C.oI le_rfl).2 (C.hi _))

theorem f_inf {d d' : α} (h : o ≤ d) (h' : d ≤ I) (g : o ≤ d') (g' : d' ≤ I) :
    C.f (d ⊓ d') = C.f d ⊓ C.f d' := by
  have a := le_inf h g
  have b : d ⊓ d' ≤ I := inf_le_left.trans h'
  refine le_antisymm (le_inf ((C.le a b h h').2 inf_le_left) ((C.le a b g g').2 inf_le_right)) ?_
  rw [C.le_f a b]
  exact le_inf ((C.le_f h h').1 inf_le_left) ((C.le_f g g').1 inf_le_right)

theorem f_sup {d d' : α} (h : o ≤ d) (h' : d ≤ I) (g : o ≤ d') (g' : d' ≤ I) :
    C.f (d ⊔ d') = C.f d ⊔ C.f d' := by
  have a : o ≤ d ⊔ d' := h.trans le_sup_left
  have b := sup_le h' g'
  refine le_antisymm ?_ (sup_le ((C.le h h' a b).2 le_sup_left) ((C.le g g' a b).2 le_sup_right))
  rw [C.f_le a b]
  exact sup_le ((C.f_le h h').1 le_sup_left) ((C.f_le g g').1 le_sup_right)

theorem f_inj {d d' : α} (h : o ≤ d) (h' : d ≤ I) (g : o ≤ d') (g' : d' ≤ I) (e : C.f d = C.f d') :
    d = d' := by rw [← C.gf h h', e, C.gf g g']

include C in
/-- Una cadena de tres pasos obliga a dimensión al menos 3. -/
theorem alto [FiniteDimensional K E] {a x y b : α} (ha : o ≤ a) (h1 : a < x) (h2 : x < y) (h3 : y < b)
    (hb : b ≤ I) : 3 ≤ finrank K E := by
  have st : ∀ {d d'}, o ≤ d → d < d' → d' ≤ I → finrank K (C.f d) < finrank K (C.f d') := by
    intro d d' g h g'
    refine Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne
      ((C.le g (h.le.trans g') (g.trans h.le) g').2 h.le) fun e => h.ne ?_)
    exact C.f_inj g (h.le.trans g') (g.trans h.le) g' e
  have b1 := (h3.le.trans hb)
  have e1 := st ha h1 (h2.le.trans b1)
  have e2 := st (ha.trans h1.le) h2 b1
  have e3 := st (ha.trans (h1.le.trans h2.le)) h3 hb
  have e4 := Submodule.finrank_le (C.f b)
  omega

/-- Un punto sobre `o` tiene por coordenadas una recta vectorial. -/
theorem punto {p : α} (h : o ⋖ p) (h' : p ≤ I) : ∃ u : E, u ≠ 0 ∧ C.f p = K ∙ u := by
  have hat : IsAtom (C.f p) := by
    refine ⟨fun e => h.lt.ne ?_, fun S hS => ?_⟩
    · exact C.f_inj le_rfl C.oI h.le h' (by rw [e, C.f_o])
    · have h1 : C.g S ≤ p := (C.le_f h.le h').1 hS.le
      have h2 : C.g S ≠ p := fun e => hS.ne (by rw [← e, C.fg])
      have h3 : C.g S = o := by
        by_contra h3
        exact h.2 (lt_of_le_of_ne (C.lo S) (Ne.symm h3)) (lt_of_le_of_ne h1 h2)
      rw [← C.fg S, h3, C.f_o]
  obtain ⟨u, hu, e⟩ := (atom_iff_nonzero_span _).1 hat
  exact ⟨u, hu, e⟩

/-- Desde un isomorfismo de orden. -/
def ofIso (e : Set.Icc o I ≃o Submodule K E) (h : o ≤ I) : Marco K o I E where
  f d := e ⟨(d ⊓ I) ⊔ o, le_sup_right, sup_le inf_le_right h⟩
  g S := (e.symm S).1
  lo S := (e.symm S).2.1
  hi S := (e.symm S).2.2
  gf {d} a b := by
    rw [e.symm_apply_apply]; show d ⊓ I ⊔ o = d
    rw [inf_eq_left.2 b, sup_eq_left.2 a]
  fg S := by
    have : (⟨((e.symm S).1 ⊓ I) ⊔ o, le_sup_right, sup_le inf_le_right h⟩ : Set.Icc o I) = e.symm S :=
      Subtype.ext (by
        show (e.symm S).1 ⊓ I ⊔ o = _
        rw [inf_eq_left.2 (e.symm S).2.2, sup_eq_left.2 (e.symm S).2.1])
    rw [this, e.apply_symm_apply]
  le {d d'} a b a' b' := by
    rw [e.le_iff_le]; show d ⊓ I ⊔ o ≤ d' ⊓ I ⊔ o ↔ _
    rw [inf_eq_left.2 b, sup_eq_left.2 a, inf_eq_left.2 b', sup_eq_left.2 a']

/-- Dos coordenadas del mismo intervalo. -/
def iso {K' : Type*} [Field K'] {E' : Type*} [AddCommGroup E'] [Module K' E'] (C : Marco K o I E)
    (C' : Marco K' o I E') : Submodule K E ≃o Submodule K' E' where
  toFun S := C'.f (C.g S)
  invFun S := C.f (C'.g S)
  left_inv S := by
    show C.f (C'.g (C'.f (C.g S))) = S
    rw [C'.gf (C.lo _) (C.hi _), C.fg]
  right_inv S := by
    show C'.f (C.g (C.f (C'.g S))) = S
    rw [C.gf (C'.lo _) (C'.hi _), C'.fg]
  map_rel_iff' {S T} := by
    show C'.f (C.g S) ≤ C'.f (C.g T) ↔ _
    rw [C'.le (C.lo _) (C.hi _) (C.lo _) (C.hi _), C.g_le]

theorem iso_f {K' : Type*} [Field K'] {E' : Type*} [AddCommGroup E'] [Module K' E'] (C : Marco K o I E)
    (C' : Marco K' o I E') {d : α} (h : o ≤ d) (h' : d ≤ I) :
    C.iso C' (C.f d) = C'.f d := by
  show C'.f (C.g (C.f d)) = _
  rw [C.gf h h']

variable [IsModularLattice α]

/-- Subintervalo `[a, b]`, con coordenadas en un complemento `W` de `f a` en `f b`. -/
def sub {a b : α} (ha : o ≤ a) (hab : a ≤ b) (hb : b ≤ I) (W : Submodule K E) (h1 : C.f a ⊓ W = ⊥)
    (h2 : C.f a ⊔ W = C.f b) : Marco K a b W where
  f d := (C.f d).comap W.subtype
  g S := C.g (C.f a ⊔ S.map W.subtype)
  lo S := (C.f_le ha (hab.trans hb)).1 le_sup_left
  hi S := (C.le_f (ha.trans hab) hb).1 (by
    rw [← h2]; exact sup_le_sup le_rfl (Submodule.map_subtype_le W S))
  gf {d} g g' := by
    have hd := ha.trans g
    have hd' := g'.trans hb
    have e1 : C.f a ≤ C.f d := (C.le ha (hab.trans hb) hd hd').2 g
    have e2 : C.f d ≤ C.f b := (C.le hd hd' (ha.trans hab) hb).2 g'
    rw [Submodule.map_comap_subtype, inf_comm, ← C.gf hd hd']
    congr 1
    rw [C.gf hd hd', inf_comm, sup_inf_assoc_of_le W e1 |>.symm, h2, inf_eq_right.2 e2]
  fg S := by
    rw [C.fg]
    ext x
    rw [Submodule.mem_comap]
    constructor
    · intro hx
      obtain ⟨y, hy, z, hz, e⟩ := Submodule.mem_sup.1 hx
      obtain ⟨s, hs, rfl⟩ := Submodule.mem_map.1 hz
      have : y ∈ C.f a ⊓ W := ⟨hy, by
        have : y = x.1 - s.1 := by rw [eq_sub_iff_add_eq]; exact e
        rw [this]; exact W.sub_mem x.2 s.2⟩
      rw [h1, Submodule.mem_bot] at this
      rw [this, zero_add] at e
      rwa [← (Subtype.ext e : s = x)]
    · exact fun hx => Submodule.mem_sup_right (Submodule.mem_map_of_mem hx)
  le {d d'} g g' k k' := by
    have hd := ha.trans g
    have hd' := g'.trans hb
    have hk := ha.trans k
    have hk' := k'.trans hb
    have aux : ∀ {d}, a ≤ d → d ≤ b → C.f a ⊔ ((C.f d).comap W.subtype).map W.subtype = C.f d := by
      intro d g g'
      have e1 : C.f a ≤ C.f d := (C.le ha (hab.trans hb) (ha.trans g) (g'.trans hb)).2 g
      have e2 : C.f d ≤ C.f b := (C.le (ha.trans g) (g'.trans hb) (ha.trans hab) hb).2 g'
      rw [Submodule.map_comap_subtype, ← sup_inf_assoc_of_le W e1, h2, inf_eq_right.2 e2]
    constructor
    · intro h
      rw [← C.le hd hd' hk hk', ← aux g g', ← aux k k']
      exact sup_le_sup le_rfl (Submodule.map_mono h)
    · intro h
      exact Submodule.comap_mono ((C.le hd hd' hk hk').2 h)
end

section
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {E E' : Type*} [AddCommGroup E]
  [Module K E] [AddCommGroup E'] [Module K E'] {o I : α} (C : Marco K o I E)

/-- En las coordenadas `C`, `τ` es el ortogonal de `B`. -/
def Da (B : LinearMap.BilinForm K E) (τ : α → α) : Prop :=
  ∀ d, o ≤ d → d ≤ I → τ d = C.g (ortoB B (C.f d))

variable {C} {B B' : LinearMap.BilinForm K E} {τ τ' : α → α}

theorem Da.f (h : C.Da B τ) {d : α} (a : o ≤ d) (b : d ≤ I) : C.f (τ d) = ortoB B (C.f d) := by
  rw [h d a b, C.fg]

theorem Da.lo (h : C.Da B τ) {d : α} (a : o ≤ d) (b : d ≤ I) : o ≤ τ d := by rw [h d a b]; exact C.lo _
theorem Da.hi (h : C.Da B τ) {d : α} (a : o ≤ d) (b : d ≤ I) : τ d ≤ I := by rw [h d a b]; exact C.hi _

theorem Da.congr (h : C.Da B τ) (e : ∀ d, o ≤ d → d ≤ I → τ' d = τ d) : C.Da B τ' :=
  fun d a b => (e d a b).trans (h d a b)

/-- Si dos formas dan la misma `τ`, sus ortogonales coinciden. -/
theorem Da.eq (h : C.Da B τ) (h' : C.Da B' τ') (e : ∀ d, o ≤ d → d ≤ I → τ d = τ' d)
    (S : Submodule K E) : ortoB B S = ortoB B' S := by
  have h1 := h.f (C.lo S) (C.hi S)
  have h2 := h'.f (C.lo S) (C.hi S)
  rw [C.fg] at h1 h2
  rw [← h1, ← h2, e _ (C.lo _) (C.hi _)]

theorem Da.eq_of_orto (h : C.Da B τ) (h' : C.Da B' τ') (e : ∀ S, ortoB B S = ortoB B' S) :
    ∀ d, o ≤ d → d ≤ I → τ d = τ' d := fun d a b => by rw [h d a b, h' d a b, e]

/-- Cambio de coordenadas. -/
theorem Da.cambia {K' : Type*} [Field K'] [LinearOrder K'] [IsStrictOrderedRing K'] {E' : Type*}
    [AddCommGroup E'] [Module K' E'] [FiniteDimensional K E] (h3 : 3 ≤ finrank K E) (hB : Buena B)
    (h : C.Da B τ) (C' : Marco K' o I E') : ∃ B' : LinearMap.BilinForm K' E', Buena B' ∧ C'.Da B' τ := by
  obtain ⟨B', b', e⟩ := cambio h3 (C.iso C') hB
  refine ⟨B', b', fun d a b => C'.f_inj (h.lo a b) (h.hi a b) (C'.lo _) (C'.hi _) ?_⟩
  rw [C'.fg, ← C.iso_f C' a b, ← e, ← h.f a b, C.iso_f C' (h.lo a b) (h.hi a b)]

variable [IsModularLattice α]

/-- **Restricción a un subintervalo** `[a, b]`: la perpendicularidad es `d ↦ (τ d ⊔ a) ⊓ b`. -/
theorem Da.sub (h : C.Da B τ) (hB : Buena B) {a b : α} (ha : o ≤ a) (hab : a ≤ b) (hb : b ≤ I)
    {W : Submodule K E} (h1 : C.f a ⊓ W = ⊥) (h2 : C.f a ⊔ W = C.f b)
    (hW : ∀ x ∈ C.f a, ∀ w ∈ W, B x w = 0) :
    (C.sub ha hab hb W h1 h2).Da (B.restrict W) (fun d => (τ d ⊔ a) ⊓ b) := by
  intro d g g'
  have hd := ha.trans g
  have hd' := g'.trans hb
  have hτ := h.lo hd hd'
  have hτ' := h.hi hd hd'
  have ha' := hab.trans hb
  have e1 : C.f a ≤ C.f d := (C.le ha ha' hd hd').2 g
  have e2 : C.f d ≤ C.f b := (C.le hd hd' (ha.trans hab) hb).2 g'
  have k1 : o ≤ τ d ⊔ a := hτ.trans le_sup_left
  have k2 : τ d ⊔ a ≤ I := sup_le hτ' ha'
  refine (C.sub ha hab hb W h1 h2).f_inj (le_inf le_sup_right hab) inf_le_right
    ((C.sub ha hab hb W h1 h2).lo _) ((C.sub ha hab hb W h1 h2).hi _) ?_
  rw [Marco.fg]
  show (C.f ((τ d ⊔ a) ⊓ b)).comap W.subtype = ortoB (B.restrict W) ((C.f d).comap W.subtype)
  rw [C.f_inf k1 k2 (ha.trans hab) hb, C.f_sup hτ hτ' ha ha', h.f hd hd']
  ext w
  have wb : w.1 ∈ C.f b := h2 ▸ Submodule.mem_sup_right w.2
  rw [Submodule.mem_comap, mem_ortoB]
  constructor
  · rintro ⟨h3, -⟩ n hn
    obtain ⟨y, hy, z, hz, e⟩ := Submodule.mem_sup.1 h3
    show B n.1 w.1 = 0
    have hnd : n.1 ∈ C.f d := hn
    -- `z ∈ f a` es ortogonal a `y` y a `w`, luego es `0`
    have z0 : z = 0 := by
      by_contra z0
      have h4 : B z w.1 = 0 := hW z hz w.1 w.2
      have h5 : w.1 = y + z := e.symm
      rw [h5, map_add, hy z (e1 hz), zero_add] at h4
      exact (hB.pos z z0).ne' h4
    have h5 : w.1 = y := by rw [z0, add_zero] at e; exact e.symm
    rw [h5]; exact hy _ hnd
  · intro h3
    refine ⟨Submodule.mem_sup_left fun n hn => ?_, wb⟩
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 (h2.ge (e2 hn))
    have hz' : z ∈ C.f d := by
      have := (C.f d).sub_mem hn (e1 hy)
      rwa [add_sub_cancel_left] at this
    rw [map_add, LinearMap.add_apply]
    show B y w.1 + B z w.1 = 0
    rw [hW y hy w.1 w.2, zero_add]
    exact h3 ⟨z, hz⟩ hz'

end

end Marco

/-- `τ` es, en `[o, I]`, la perpendicularidad de una forma buena. -/
def Euclid (K : Type u) [Field K] [LinearOrder K] [IsStrictOrderedRing K] (o I : α) (τ : α → α) : Prop :=
  ∃ (E : Type u) (_ : AddCommGroup E) (_ : Module K E) (_ : FiniteDimensional K E) (C : Marco K o I E)
    (B : LinearMap.BilinForm K E), Buena B ∧ C.Da B τ

end CongruenciaGlobal
