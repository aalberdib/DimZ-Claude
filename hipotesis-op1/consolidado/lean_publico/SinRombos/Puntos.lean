import DistribMin.Dedekind

/-!
# Subretículos sin rombos: puntos independientes y subretículos coordenados

Todo en un retículo con valuación entera `v` (el `Arriba L` de un modelo de la opción 1), sin
ninguna restricción de signo sobre los niveles.

* `Punto b p`: `p` está sobre `b` un nivel más arriba (`b ≤ p`, `v p = v b + 1`).
* `J b s = b ⊔ ⋁ s`: el supremo de una familia finita sobre la base `b`.
* `Indep b P`: `P` es un conjunto finito de puntos sobre `b` con `v (J b P) = v b + |P|`
  (puntos independientes).
* **Subretículo coordenado** `coord b P`: los `J b S` con `S ⊆ P`. Es un subretículo
  (`J b S ⊓ J b T = J b (S ∩ T)`, `inf_J`), cumple `D = 0` (`distribEn_coord`), no tiene rombos
  (`sin_rombo_coord`) y es **maximal** entre los subretículos sin rombos del intervalo
  `[b, J b P]` (`maximal_coord`).
-/

set_option linter.unusedSectionVars false

namespace Resto.SinRombos

open Valuado Classical

variable {α : Type*} [Lattice α] [Valuado α]

/-! ## Supremo sobre una base -/

/-- `J b s = b ⊔ ⋁ s`. -/
noncomputable def J (b : α) (s : Finset α) : α := s.fold (· ⊔ ·) b id

@[simp] theorem J_empty (b : α) : J b ∅ = b := Finset.fold_empty

theorem J_insert (b : α) {s : Finset α} {a : α} (h : a ∉ s) : J b (insert a s) = a ⊔ J b s :=
  Finset.fold_insert h

theorem base_le_J (b : α) (s : Finset α) : b ≤ J b s := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [J_insert b ha]; exact ih.trans le_sup_right

theorem le_J (b : α) {s : Finset α} {a : α} (h : a ∈ s) : a ≤ J b s := by
  induction s using Finset.induction_on with
  | empty => simp at h
  | insert c s hc ih =>
    rw [J_insert b hc]
    rcases Finset.mem_insert.1 h with rfl | h
    · exact le_sup_left
    · exact (ih h).trans le_sup_right

theorem J_le {b x : α} {s : Finset α} (hb : b ≤ x) (hs : ∀ a ∈ s, a ≤ x) : J b s ≤ x := by
  induction s using Finset.induction_on with
  | empty => simpa using hb
  | insert c s hc ih =>
    rw [J_insert b hc]
    exact sup_le (hs c (Finset.mem_insert_self _ _))
      (ih fun a ha => hs a (Finset.mem_insert_of_mem ha))

theorem J_le_iff {b x : α} {s : Finset α} : J b s ≤ x ↔ b ≤ x ∧ ∀ a ∈ s, a ≤ x :=
  ⟨fun h => ⟨(base_le_J b s).trans h, fun _ ha => (le_J b ha).trans h⟩,
    fun h => J_le h.1 h.2⟩

theorem J_union (b : α) (s t : Finset α) : J b (s ∪ t) = J b s ⊔ J b t := by
  apply le_antisymm
  · refine J_le ((base_le_J b s).trans le_sup_left) fun a ha => ?_
    rcases Finset.mem_union.1 ha with h | h
    · exact (le_J b h).trans le_sup_left
    · exact (le_J b h).trans le_sup_right
  · exact sup_le (J_le (base_le_J _ _) fun a ha => le_J b (Finset.mem_union_left _ ha))
      (J_le (base_le_J _ _) fun a ha => le_J b (Finset.mem_union_right _ ha))

theorem J_mono (b : α) {s t : Finset α} (h : s ⊆ t) : J b s ≤ J b t :=
  J_le (base_le_J b t) fun _ ha => le_J b (h ha)

theorem J_singleton {b p : α} (h : b ≤ p) : J b {p} = p := by
  have e : ({p} : Finset α) = insert p ∅ := by simp
  rw [e, J_insert b (Finset.notMem_empty p), J_empty, sup_eq_left.2 h]

/-- Cambiar la base por una base más alta. -/
theorem sup_J (b c : α) (s : Finset α) (hbc : b ≤ c) : c ⊔ J b s = J c s := by
  apply le_antisymm
  · exact sup_le (base_le_J c s) (J_le (hbc.trans (base_le_J c s)) fun a ha => le_J c ha)
  · exact J_le le_sup_left fun a ha => (le_J b ha).trans le_sup_right

/-! ## Puntos -/

/-- `p` es un **punto sobre `b`**: un nivel más arriba que `b` y por encima de `b`. -/
def Punto (b p : α) : Prop := b ≤ p ∧ v p = v b + 1

theorem v_sup_punto {b x p : α} (hp : Punto b p) (hx : b ≤ x) : v (x ⊔ p) ≤ v x + 1 := by
  have h1 := v_mod x p
  have h2 := v_mono (le_inf hx hp.1)
  have := hp.2
  linarith

/-- Un punto que no está debajo de `y` (con `b ≤ y`) sube a `y` exactamente un nivel. -/
theorem v_sup_punto_fuera {b y p : α} (hp : Punto b p) (hy : b ≤ y) (hn : ¬ p ≤ y) :
    v (y ⊔ p) = v y + 1 := by
  have hne : p ⊓ y ≠ p := fun h => hn (h ▸ inf_le_right)
  have hlt := v_lt_of_lt_of_le inf_le_left hne
  have hge := v_mono (le_inf hp.1 hy)
  have h1 := v_mod y p
  rw [inf_comm] at h1
  have := hp.2
  linarith

/-- Debajo de un punto `p` sobre `b`, todo lo que está sobre `b` es `b` o `p`. -/
theorem eq_or_eq_of_punto {b p x : α} (hp : Punto b p) (hbx : b ≤ x) (hxp : x ≤ p) :
    x = b ∨ x = p := by
  by_cases h : x = p
  · exact Or.inr h
  · left
    have hlt := v_lt_of_lt_of_le hxp h
    have hge := v_mono hbx
    have := hp.2
    exact (eq_of_le_v hbx (by linarith)).symm

theorem v_sup_J_le {b x : α} {T : Finset α} (hx : b ≤ x) (hT : ∀ p ∈ T, Punto b p) :
    v (x ⊔ J b T) ≤ v x + T.card := by
  induction T using Finset.induction_on with
  | empty => simp [sup_eq_left.2 hx]
  | insert p T hp ih =>
    rw [J_insert b hp, Finset.card_insert_of_notMem hp, ← sup_assoc, sup_comm x p, sup_assoc,
      sup_comm p]
    have h1 := v_sup_punto (hT p (Finset.mem_insert_self _ _))
      (hx.trans (le_sup_left : x ≤ x ⊔ J b T))
    have h2 := ih fun q hq => hT q (Finset.mem_insert_of_mem hq)
    push_cast
    linarith

theorem v_J_le {b : α} {T : Finset α} (hT : ∀ p ∈ T, Punto b p) : v (J b T) ≤ v b + T.card := by
  have := v_sup_J_le (le_refl b) hT
  rwa [sup_eq_right.2 (base_le_J b T)] at this

/-! ## Independencia -/

/-- `P` es un conjunto **independiente** de puntos sobre `b`. -/
def Indep (b : α) (P : Finset α) : Prop := (∀ p ∈ P, Punto b p) ∧ v (J b P) = v b + P.card

theorem Indep.v_sub {b : α} {P S : Finset α} (hP : Indep b P) (hS : S ⊆ P) :
    v (J b S) = v b + S.card := by
  have hpts : ∀ p ∈ S, Punto b p := fun p hp => hP.1 p (hS hp)
  have hu : J b P = J b S ⊔ J b (P \ S) := by rw [← J_union, Finset.union_sdiff_of_subset hS]
  have h1 := v_sup_J_le (base_le_J b S) (T := P \ S) fun p hp => hP.1 p (Finset.sdiff_subset hp)
  rw [← hu, hP.2] at h1
  have h2 := v_J_le hpts
  have h3 := Finset.card_sdiff_add_card_eq_card hS
  have : (P.card : ℤ) = (P \ S).card + S.card := by exact_mod_cast h3.symm
  linarith

theorem Indep.sub {b : α} {P S : Finset α} (hP : Indep b P) (hS : S ⊆ P) : Indep b S :=
  ⟨fun p hp => hP.1 p (hS hp), hP.v_sub hS⟩

/-- **Ínfimo de dos coordenados**: `J b S ⊓ J b T = J b (S ∩ T)`. -/
theorem inf_J {b : α} {P S T : Finset α} (hP : Indep b P) (hS : S ⊆ P) (hT : T ⊆ P) :
    J b S ⊓ J b T = J b (S ∩ T) := by
  have hle : J b (S ∩ T) ≤ J b S ⊓ J b T :=
    le_inf (J_mono b Finset.inter_subset_left) (J_mono b Finset.inter_subset_right)
  have h1 := v_mod (J b S) (J b T)
  rw [← J_union] at h1
  have e1 := hP.v_sub hS
  have e2 := hP.v_sub hT
  have e3 := hP.v_sub (Finset.union_subset hS hT)
  have e4 := hP.v_sub (Finset.inter_subset_left.trans hS : S ∩ T ⊆ P)
  have e5 := Finset.card_union_add_card_inter S T
  have : ((S ∪ T).card : ℤ) + (S ∩ T).card = S.card + T.card := by exact_mod_cast e5
  exact (eq_of_le_v hle (by linarith)).symm

/-! ## El subretículo coordenado -/

/-- **Subretículo coordenado** de un conjunto independiente `P` de puntos sobre `b`. -/
def coord (b : α) (P : Finset α) (hP : Indep b P) : Sublattice α where
  carrier := {x | ∃ S ⊆ P, x = J b S}
  supClosed' := by
    rintro _ ⟨S, hS, rfl⟩ _ ⟨T, hT, rfl⟩
    exact ⟨S ∪ T, Finset.union_subset hS hT, (J_union b S T).symm⟩
  infClosed' := by
    rintro _ ⟨S, hS, rfl⟩ _ ⟨T, hT, rfl⟩
    exact ⟨S ∩ T, Finset.inter_subset_left.trans hS, inf_J hP hS hT⟩

theorem mem_coord {b : α} {P : Finset α} {hP : Indep b P} {x : α} :
    x ∈ coord b P hP ↔ ∃ S ⊆ P, x = J b S := Iff.rfl

theorem punto_mem_coord {b : α} {P : Finset α} (hP : Indep b P) {p : α} (hp : p ∈ P) :
    p ∈ coord b P hP :=
  ⟨{p}, Finset.singleton_subset_iff.2 hp, (J_singleton (hP.1 p hp).1).symm⟩

/-- **El subretículo coordenado cumple `D = 0`.** -/
theorem distribEn_coord (b : α) (P : Finset α) (hP : Indep b P) : DistribEn (coord b P hP) := by
  rintro _ ⟨S, hS, rfl⟩ _ ⟨T, hT, rfl⟩ _ ⟨U, hU, rfl⟩
  rw [← dist_inf_iff, ← J_union, inf_J hP hS (Finset.union_subset hT hU), inf_J hP hS hT,
    inf_J hP hS hU, ← J_union, Finset.inter_union_distrib_left]

/-- **El subretículo coordenado no tiene rombos.** -/
theorem sin_rombo_coord (b : α) (P : Finset α) (hP : Indep b P) :
    ¬ TieneRombo (coord b P hP) :=
  (distribEn_iff_sin_rombo _).1 (distribEn_coord b P hP)

/-- Dentro de un subretículo con `D = 0` que contiene a los puntos de `P`, cortar con `x`
selecciona los puntos de `P` que están debajo de `x`. -/
theorem inf_J_filter {G : Sublattice α} (hG : DistribEn G) {b x : α} {P : Finset α}
    (hP : Indep b P) (hPG : ∀ S ⊆ P, J b S ∈ G) (hx : x ∈ G) (hbx : b ≤ x) :
    ∀ S ⊆ P, x ⊓ J b S = J b (S.filter (· ≤ x)) := by
  intro S
  induction S using Finset.induction_on with
  | empty => intro _; simp [inf_eq_right.2 hbx]
  | insert p S hp ih =>
    intro hS
    have hSP : S ⊆ P := (Finset.subset_insert p S).trans hS
    have hpP : p ∈ P := hS (Finset.mem_insert_self p S)
    have hpt := hP.1 p hpP
    have hpG : p ∈ G := by
      have := hPG {p} (Finset.singleton_subset_iff.2 hpP)
      rwa [J_singleton hpt.1] at this
    rw [J_insert b hp, (dist_inf_iff x p (J b S)).2 (hG x hx p hpG _ (hPG S hSP)), ih hSP,
      Finset.filter_insert]
    split_ifs with hpx
    · rw [inf_eq_right.2 hpx, J_insert b (fun h => hp (Finset.mem_filter.1 h).1)]
    · rcases eq_or_eq_of_punto hpt (le_inf hbx hpt.1) inf_le_right with h | h
      · rw [h, sup_eq_right.2 (base_le_J b _)]
      · exact absurd (h ▸ inf_le_left) hpx

/-- **Maximalidad**: un subretículo con `D = 0` que contiene al coordenado de `P` no tiene, en el
intervalo `[b, J b P]`, más objetos que los coordenados. -/
theorem maximal_coord {G : Sublattice α} (hG : DistribEn G) {b : α} {P : Finset α}
    (hP : Indep b P) (hsub : (coord b P hP : Set α) ⊆ G) {x : α} (hx : x ∈ G) (hbx : b ≤ x)
    (hxP : x ≤ J b P) : x ∈ coord b P hP := by
  have h := inf_J_filter hG hP (fun S hS => hsub ⟨S, hS, rfl⟩) hx hbx P le_rfl
  rw [inf_eq_left.2 hxP] at h
  exact ⟨_, Finset.filter_subset _ _, h⟩

end Resto.SinRombos
