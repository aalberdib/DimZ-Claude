import OrdenFondos.Local

/-!
# Coherencia entre niveles

Sea `Z` un punto de un plano `P` sobre `o`, y `ℓ` una recta de `P` que no pasa por `Z`. `Z` es
también un fondo (un nivel más arriba), `P` es una recta sobre `Z`, y sus puntos son las rectas
`Z ⊔ X` con `X` en `ℓ`. `Coherente S` pide que `X ↦ Z ⊔ X` lleve la separación de `ℓ` (fondo `o`)
a la de `P` (fondo `Z`).

* `coherente_iff_en`: con (O1), la condición vale en los dos sentidos.
* `AxO2_de_coherente`: **(O1) y coherencia implican (O2)**.
* `inducida_indep`: con (O2), lo que `o` induce sobre `Z` no depende de la recta `ℓ`.
* `coherente_niveles`: la coherencia de un nivel al siguiente da la coherencia entre `o` y
  cualquier fondo `o' ≥ o`.
* `Amplio`, `coherente_unica`: en un modelo amplio, una separación coherente queda determinada por
  lo que hace sobre **un solo** fondo, de cualquier nivel.
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace OrdenFondos

open Orden OrdenFinal Resto Resto.Valuado

variable {α : Type*} [Lattice α] [Valuado α]

/-! ## Subir de `o` a un punto `Z` y volver -/

section Subir

variable {o P ℓ Z : α}

/-- El plano `P` sobre `o` es una recta sobre el fondo `Z`. -/
theorem rec_subir (hP : Pla o P) (hZ : Pto o Z) (hZP : Z ≤ P) : Rec Z P :=
  ⟨hZP, by rw [hP.2, hZ.2]; ring⟩

theorem ne_subir (hZℓ : ¬ Z ≤ ℓ) {X : α} (hX : X ∈ Ptos o ℓ) : Z ≠ X := fun e => hZℓ (e ▸ hX.2)

/-- `X ↦ Z ⊔ X` lleva puntos de `ℓ` a puntos de `P` sobre `Z`. -/
theorem pto_subir (hℓP : ℓ ≤ P) (hZ : Pto o Z) (hZP : Z ≤ P)
    (hZℓ : ¬ Z ≤ ℓ) {X : α} (hX : X ∈ Ptos o ℓ) : Z ⊔ X ∈ Ptos Z P := by
  have h := (pto_inf hZ hX.1 (ne_subir hZℓ hX)).2
  exact ⟨⟨le_sup_left, by rw [h.2, hZ.2]; ring⟩, sup_le hZP (hX.2.trans hℓP)⟩

theorem subir_bajar (hP : Pla o P) (hℓ : Rec o ℓ) (hℓP : ℓ ≤ P) (hZ : Pto o Z) (hZP : Z ≤ P)
    (hZℓ : ¬ Z ≤ ℓ) {X : α} (hX : X ∈ Ptos o ℓ) : (Z ⊔ X) ⊓ ℓ = X :=
  proy_fija hP hℓ hℓP hZ hZP hZℓ hX.1 hX.2

theorem subir_inj (hP : Pla o P) (hℓ : Rec o ℓ) (hℓP : ℓ ≤ P) (hZ : Pto o Z) (hZP : Z ≤ P)
    (hZℓ : ¬ Z ≤ ℓ) {X Y : α} (hX : X ∈ Ptos o ℓ) (hY : Y ∈ Ptos o ℓ) (h : Z ⊔ X = Z ⊔ Y) :
    X = Y := by
  rw [← subir_bajar hP hℓ hℓP hZ hZP hZℓ hX, h, subir_bajar hP hℓ hℓP hZ hZP hZℓ hY]

/-- Todo punto `Y` de `P` sobre `Z` baja a un punto `Y ⊓ ℓ` de `ℓ`, y `Z ⊔ (Y ⊓ ℓ) = Y`. -/
theorem bajar (hP : Pla o P) (hℓ : Rec o ℓ) (hℓP : ℓ ≤ P) (hZ : Pto o Z)
    (hZℓ : ¬ Z ≤ ℓ) {Y : α} (hY : Y ∈ Ptos Z P) : Y ⊓ ℓ ∈ Ptos o ℓ ∧ Z ⊔ (Y ⊓ ℓ) = Y := by
  have hYr : Rec o Y := ⟨hZ.1.trans hY.1.1, by rw [hY.1.2, hZ.2]; ring⟩
  have hne : Y ≠ ℓ := fun e => hZℓ (e ▸ hY.1.1)
  have hp : Y ⊓ ℓ ∈ Ptos o ℓ := ⟨corte hP hYr hℓ hY.2 hℓP hne, inf_le_right⟩
  exact ⟨hp, sup_eq_rec hYr hZ hp.1 hY.1.1 inf_le_left (ne_subir hZℓ hp)⟩

end Subir

/-- Una aplicación inyectiva que conserva la separación también la refleja. -/
theorem refleja {A B : Type*} {L : Set A} {M : Set B} {S : A → A → A → A → Prop}
    {T : B → B → B → B → Prop} (hS : Sep L S) (hT : Sep M T) (f : A → B)
    (hf : ∀ {a b c d}, S a b c d → T (f a) (f b) (f c) (f d)) {a b c d : A} (ha : a ∈ L)
    (hb : b ∈ L) (hc : c ∈ L) (hd : d ∈ L) (h : T (f a) (f b) (f c) (f d)) : S a b c d := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hT.dist h
  have n {x y : A} (h : f x ≠ f y) : x ≠ y := fun e => h (congrArg f e)
  rcases hS.tot ha hb hc hd (n h1) (n h2) (n h3) (n h4) (n h5) (n h6) with h' | h' | h'
  · exact h'
  · exact absurd (hf h') (hT.excl h)
  · exact absurd (hf h') (hT.excl' h)

/-! ## La definición -/

/-- **Separación coherente entre niveles**: `X ↦ Z ⊔ X` lleva la separación de `ℓ` sobre `o` a la
separación de `P` sobre el fondo `Z`. -/
def Coherente (S : α → α → α → α → Prop) : Prop :=
  ∀ o P ℓ Z : α, Pla o P → Rec o ℓ → ℓ ≤ P → Pto o Z → Z ≤ P → ¬ Z ≤ ℓ →
    ∀ a b c d, SepEn S o ℓ a b c d → SepEn S Z P (Z ⊔ a) (Z ⊔ b) (Z ⊔ c) (Z ⊔ d)

section

variable {S : α → α → α → α → Prop} {o P ℓ m Z : α}

theorem coherente_iff_en (h1 : AxO1 S) (hc : Coherente S) (hP : Pla o P) (hℓ : Rec o ℓ)
    (hℓP : ℓ ≤ P) (hZ : Pto o Z) (hZP : Z ≤ P) (hZℓ : ¬ Z ≤ ℓ) {a b c d : α} (ha : a ∈ Ptos o ℓ)
    (hb : b ∈ Ptos o ℓ) (hc' : c ∈ Ptos o ℓ) (hd : d ∈ Ptos o ℓ) :
    SepEn S o ℓ a b c d ↔ SepEn S Z P (Z ⊔ a) (Z ⊔ b) (Z ⊔ c) (Z ⊔ d) :=
  ⟨hc o P ℓ Z hP hℓ hℓP hZ hZP hZℓ a b c d,
    refleja (h1 o ℓ hℓ) (h1 Z P (rec_subir hP hZ hZP)) (fun X => Z ⊔ X)
      (fun h => hc o P ℓ Z hP hℓ hℓP hZ hZP hZℓ _ _ _ _ h) ha hb hc' hd⟩

/-- **(O1) y la coherencia implican (O2)**: la perspectividad de centro `Z` se factoriza por el
fondo `Z`. -/
theorem AxO2_de_coherente (h1 : AxO1 S) (hc : Coherente S) : AxO2 S := by
  intro o P ℓ m Z hP hℓ hm hℓP hmP hZ hZP hZℓ hZm a b c d hs
  obtain ⟨-, ha, hb, hc', hd⟩ := id hs
  have p := fun {X} (hX : X ∈ Ptos o ℓ) =>
    bajar hP hm hmP hZ hZm (pto_subir hℓP hZ hZP hZℓ hX)
  rw [coherente_iff_en h1 hc hP hm hmP hZ hZP hZm (p ha).1 (p hb).1 (p hc').1 (p hd).1,
    (p ha).2, (p hb).2, (p hc').2, (p hd).2]
  exact hc o P ℓ Z hP hℓ hℓP hZ hZP hZℓ a b c d hs

/-- **Con (O2), la relación que `o` induce sobre `Z` está bien definida**: no depende de la recta
`ℓ` con la que se corta. -/
theorem inducida_indep (h2 : AxO2 S) (hP : Pla o P) (hℓ : Rec o ℓ) (hm : Rec o m) (hℓP : ℓ ≤ P)
    (hmP : m ≤ P) (hZ : Pto o Z) (hZP : Z ≤ P) (hZℓ : ¬ Z ≤ ℓ) (hZm : ¬ Z ≤ m) {a b c d : α}
    (ha : a ∈ Ptos Z P) (hb : b ∈ Ptos Z P) (hc : c ∈ Ptos Z P) (hd : d ∈ Ptos Z P) :
    SepEn S o ℓ (a ⊓ ℓ) (b ⊓ ℓ) (c ⊓ ℓ) (d ⊓ ℓ) ↔ SepEn S o m (a ⊓ m) (b ⊓ m) (c ⊓ m) (d ⊓ m) := by
  have p := fun {X} (hX : X ∈ Ptos Z P) => bajar hP hℓ hℓP hZ hZℓ hX
  rw [persp_iff h2 hP hℓ hm hℓP hmP hZ hZP hZℓ hZm (p ha).1 (p hb).1 (p hc).1 (p hd).1,
    (p ha).2, (p hb).2, (p hc).2, (p hd).2]

end

/-! ## De un nivel al siguiente a dos niveles cualesquiera -/

/-- Entre un fondo y un objeto mayor hay un punto sobre el fondo. -/
def Escalonado (α : Type*) [Lattice α] [Valuado α] : Prop :=
  ∀ o o' : α, o < o' → ∃ Z, Pto o Z ∧ Z ≤ o'

/-- **Coherencia entre `o` y cualquier fondo `o' ≥ o`**: si `ℓ ⊓ o' = o`, la aplicación
`X ↦ o' ⊔ X` conserva y refleja la separación entre `ℓ` sobre `o` y `o' ⊔ ℓ` sobre `o'`. -/
theorem coherente_niveles (he : Escalonado α) {S : α → α → α → α → Prop} (h1 : AxO1 S)
    (hc : Coherente S) (n : ℕ) : ∀ o o' ℓ : α, o ≤ o' → v o' = v o + n → Rec o ℓ → ℓ ⊓ o' = o →
    Rec o' (o' ⊔ ℓ) ∧ ∀ a ∈ Ptos o ℓ, ∀ b ∈ Ptos o ℓ, ∀ c ∈ Ptos o ℓ, ∀ d ∈ Ptos o ℓ,
      (SepEn S o ℓ a b c d ↔ SepEn S o' (o' ⊔ ℓ) (o' ⊔ a) (o' ⊔ b) (o' ⊔ c) (o' ⊔ d)) := by
  induction n with
  | zero =>
    intro o o' ℓ hle hv hℓ _
    have : o = o' := eq_of_le_v hle (by simp [hv])
    subst this
    rw [sup_eq_right.2 hℓ.1]
    refine ⟨hℓ, fun a ha b hb c hc' d hd => ?_⟩
    rw [sup_eq_right.2 ha.1.1, sup_eq_right.2 hb.1.1, sup_eq_right.2 hc'.1.1,
      sup_eq_right.2 hd.1.1]
  | succ n ih =>
    intro o o' ℓ hle hv hℓ hinf
    have hlt : o < o' := lt_of_le_of_ne hle (fun e => by rw [e] at hv; push_cast at hv; omega)
    obtain ⟨Z, hZ, hZo'⟩ := he o o' hlt
    have hZℓ : ¬ Z ≤ ℓ := fun h => by
      have h' : Z ≤ o := hinf ▸ le_inf h hZo'
      have := v_mono h'; rw [hZ.2] at this; omega
    have hZi : Z ⊓ ℓ = o := by
      refine le_antisymm ?_ (le_inf hZ.1 hℓ.1)
      calc Z ⊓ ℓ ≤ ℓ ⊓ o' := le_inf inf_le_right (inf_le_left.trans hZo')
        _ = o := hinf
    have hP : Pla o (Z ⊔ ℓ) := by
      refine ⟨hZ.1.trans le_sup_left, ?_⟩
      have := Valuado.v_mod Z ℓ
      rw [hZi, hZ.2, hℓ.2] at this; omega
    have hr := rec_subir hP hZ le_sup_left
    have hinf' : (Z ⊔ ℓ) ⊓ o' = Z := by
      rw [Valuado.modular ℓ hZo', hinf]; exact sup_eq_left.2 hZ.1
    obtain ⟨g1, g2⟩ := ih Z o' (Z ⊔ ℓ) hZo' (by rw [hv, hZ.2]; push_cast; ring) hr hinf'
    have e0 : ∀ X : α, o' ⊔ (Z ⊔ X) = o' ⊔ X := fun X => by
      rw [← sup_assoc, sup_eq_left.2 hZo']
    rw [e0] at g1 g2
    refine ⟨g1, fun a ha b hb c hc' d hd => ?_⟩
    have p := fun {X} (hX : X ∈ Ptos o ℓ) => pto_subir le_sup_right hZ le_sup_left hZℓ hX
    rw [coherente_iff_en h1 hc hP hℓ le_sup_right hZ le_sup_left hZℓ ha hb hc' hd,
      g2 _ (p ha) _ (p hb) _ (p hc') _ (p hd), e0, e0, e0, e0]

/-! ## Un solo fondo determina toda la separación coherente -/

/-- Lo que se usa del modelo para pasar de un fondo a otro: hay puntos intermedios, rectas de un
plano que evitan un punto, y toda recta por `Z` es perspectiva con una que evita `Z`. -/
structure Amplio (α : Type*) [Lattice α] [Valuado α] : Prop where
  escalonado : Escalonado α
  evita : ∀ o P Z : α, Pla o P → Pto o Z → Z ≤ P → ∃ ℓ, Rec o ℓ ∧ ℓ ≤ P ∧ ¬ Z ≤ ℓ
  fuera : ∀ o ℓ Z : α, Rec o ℓ → Pto o Z → ¬ Z ≤ ℓ → ∃ P, Pla o P ∧ ℓ ≤ P ∧ Z ≤ P
  mueve : ∀ o ℓ Z : α, Rec o ℓ → Pto o Z → Z ≤ ℓ → ∃ P m W, Pla o P ∧ Rec o m ∧ ℓ ≤ P ∧ m ≤ P ∧
    Pto o W ∧ W ≤ P ∧ ¬ W ≤ ℓ ∧ ¬ W ≤ m ∧ ¬ Z ≤ m

/-- Dos relaciones coinciden sobre el fondo `o`. -/
def IgualEn (S T : α → α → α → α → Prop) (o : α) : Prop :=
  ∀ ℓ, Rec o ℓ → ∀ a b c d, SepEn S o ℓ a b c d ↔ SepEn T o ℓ a b c d

section Unica

variable {S T : α → α → α → α → Prop}

theorem igual_sube (hα : Amplio α) (hS1 : AxO1 S) (hS : Coherente S) (hT1 : AxO1 T)
    (hT : Coherente T) {o Z : α} (hZ : Pto o Z) (h : IgualEn S T o) : IgualEn S T Z := by
  intro P hPZ a b c d
  have hP : Pla o P := ⟨hZ.1.trans hPZ.1, by rw [hPZ.2, hZ.2]; ring⟩
  obtain ⟨ℓ, hℓ, hℓP, hZℓ⟩ := hα.evita o P Z hP hZ hPZ.1
  have key : ∀ {U : α → α → α → α → Prop}, AxO1 U → Coherente U → ∀ {a b c d : α},
      a ∈ Ptos Z P → b ∈ Ptos Z P → c ∈ Ptos Z P → d ∈ Ptos Z P →
      (SepEn U Z P a b c d ↔ SepEn U o ℓ (a ⊓ ℓ) (b ⊓ ℓ) (c ⊓ ℓ) (d ⊓ ℓ)) := by
    intro U hU1 hU a b c d ha hb hc hd
    have p := fun {X} (hX : X ∈ Ptos Z P) => bajar hP hℓ hℓP hZ hZℓ hX
    rw [coherente_iff_en hU1 hU hP hℓ hℓP hZ hPZ.1 hZℓ (p ha).1 (p hb).1 (p hc).1 (p hd).1,
      (p ha).2, (p hb).2, (p hc).2, (p hd).2]
  constructor
  · intro hs
    obtain ⟨-, ha, hb, hc, hd⟩ := id hs
    exact (key hT1 hT ha hb hc hd).2 ((h ℓ hℓ _ _ _ _).1 ((key hS1 hS ha hb hc hd).1 hs))
  · intro hs
    obtain ⟨-, ha, hb, hc, hd⟩ := id hs
    exact (key hS1 hS ha hb hc hd).2 ((h ℓ hℓ _ _ _ _).2 ((key hT1 hT ha hb hc hd).1 hs))

theorem igual_baja (hα : Amplio α) (hS1 : AxO1 S) (hS : Coherente S) (hT1 : AxO1 T)
    (hT : Coherente T) {o Z : α} (hZ : Pto o Z) (h : IgualEn S T Z) : IgualEn S T o := by
  -- rectas que no pasan por `Z`
  have h0 : ∀ ℓ, Rec o ℓ → ¬ Z ≤ ℓ → ∀ a ∈ Ptos o ℓ, ∀ b ∈ Ptos o ℓ, ∀ c ∈ Ptos o ℓ,
      ∀ d ∈ Ptos o ℓ, (SepEn S o ℓ a b c d ↔ SepEn T o ℓ a b c d) := by
    intro ℓ hℓ hZℓ a ha b hb c hc d hd
    obtain ⟨P, hP, hℓP, hZP⟩ := hα.fuera o ℓ Z hℓ hZ hZℓ
    rw [coherente_iff_en hS1 hS hP hℓ hℓP hZ hZP hZℓ ha hb hc hd,
      coherente_iff_en hT1 hT hP hℓ hℓP hZ hZP hZℓ ha hb hc hd]
    exact h P (rec_subir hP hZ hZP) _ _ _ _
  intro ℓ hℓ a b c d
  suffices H : a ∈ Ptos o ℓ → b ∈ Ptos o ℓ → c ∈ Ptos o ℓ → d ∈ Ptos o ℓ →
      (SepEn S o ℓ a b c d ↔ SepEn T o ℓ a b c d) from
    ⟨fun hs => (H hs.2.1 hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2).1 hs,
      fun hs => (H hs.2.1 hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2).2 hs⟩
  intro ha hb hc hd
  by_cases hZℓ : Z ≤ ℓ
  · obtain ⟨P, m, W, hP, hm, hℓP, hmP, hW, hWP, hWℓ, hWm, hZm⟩ := hα.mueve o ℓ Z hℓ hZ hZℓ
    have p := fun {X} (hX : X ∈ Ptos o ℓ) => proy_pto hP hℓ hm hℓP hmP hW hWP hWℓ hWm hX
    rw [persp_iff (AxO2_de_coherente hS1 hS) hP hℓ hm hℓP hmP hW hWP hWℓ hWm ha hb hc hd,
      persp_iff (AxO2_de_coherente hT1 hT) hP hℓ hm hℓP hmP hW hWP hWℓ hWm ha hb hc hd]
    exact h0 m hm hZm _ (p ha) _ (p hb) _ (p hc) _ (p hd)
  · exact h0 ℓ hℓ hZℓ a ha b hb c hc d hd

theorem igual_cadena (hα : Amplio α) (hS1 : AxO1 S) (hS : Coherente S) (hT1 : AxO1 T)
    (hT : Coherente T) (n : ℕ) : ∀ o o' : α, o ≤ o' → v o' = v o + n →
    (IgualEn S T o ↔ IgualEn S T o') := by
  induction n with
  | zero =>
    intro o o' hle hv
    rw [eq_of_le_v hle (by simp [hv])]
  | succ n ih =>
    intro o o' hle hv
    have hlt : o < o' := lt_of_le_of_ne hle (fun e => by rw [e] at hv; push_cast at hv; omega)
    obtain ⟨Z, hZ, hZo'⟩ := hα.escalonado o o' hlt
    rw [← ih Z o' hZo' (by rw [hv, hZ.2]; push_cast; ring)]
    exact ⟨igual_sube hα hS1 hS hT1 hT hZ, igual_baja hα hS1 hS hT1 hT hZ⟩

/-- **Una separación coherente queda determinada por un solo fondo**, de cualquier nivel. -/
theorem coherente_unica (hα : Amplio α) (hS1 : AxO1 S) (hS : Coherente S) (hT1 : AxO1 T)
    (hT : Coherente T) {o : α} (h : IgualEn S T o) (o' : α) : IgualEn S T o' := by
  have a1 := v_mono (le_sup_left : o ≤ o ⊔ o')
  have a2 := v_mono (le_sup_right : o' ≤ o ⊔ o')
  rw [igual_cadena hα hS1 hS hT1 hT (v (o ⊔ o') - v o).toNat o (o ⊔ o') le_sup_left (by omega)] at h
  exact (igual_cadena hα hS1 hS hT1 hT (v (o ⊔ o') - v o').toNat o' (o ⊔ o') le_sup_right (by omega)).2 h

end Unica

end OrdenFondos
