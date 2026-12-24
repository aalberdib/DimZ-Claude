import AnillosFondos.Ventana
import Dimz.Indep.Producto

/-!
# El pegado de Hall–Dilworth, en forma de orden graduado

`A` y `B` son retículos valuados, `x : A`, `l : B` y `φ` un isomorfismo de orden entre los objetos de
`A` sobre `x` y los de `B` bajo `l`. `Pega φ` es `A` con `B` encima, identificando cada `f ≥ x` con
`φ f ≤ l`. Es un orden graduado, toda pareja tiene supremo e ínfimo y vale la fórmula modular
(`pareja`); `A` y `B` son ventanas suyas (`isoA`, `isoB`) que comparten `[x, ⊤_A]`.
-/

set_option linter.unusedSectionVars false

namespace AnillosFondos

open Resto Resto.Valuado Dimz

/-- Los niveles suben de a uno. -/
def Pasos (A : Type*) [Lattice A] [Valuado A] : Prop :=
  ∀ a b : A, a < b → ∃ c, a ≤ c ∧ v c = v a + 1 ∧ c ≤ b

variable {A B : Type*} [Lattice A] [Valuado A] [Lattice B] [Valuado B] {x : A} {l : B}

/-- `A` y, encima, los objetos de `B` que no están bajo `l`. -/
inductive Pega (φ : Set.Ici x ≃o Set.Iic l)
  | inl (a : A) : Pega φ
  | inr (b : B) (h : ¬ b ≤ l) : Pega φ

namespace Pega

variable (φ : Set.Ici x ≃o Set.Iic l)

/-- De `A` a `B`: `a ↦ φ (a ⊔ x)`. -/
def ψ (a : A) : B := (φ ⟨a ⊔ x, le_sup_right⟩).1

/-- De `B` a `A`: `b ↦ φ⁻¹ (b ⊓ l)`. -/
def χ (b : B) : A := (φ.symm ⟨b ⊓ l, inf_le_right⟩).1

theorem ψ_le (a : A) : ψ φ a ≤ l := (φ _).2

theorem le_χ (b : B) : x ≤ χ φ b := (φ.symm _).2

theorem gal {a : A} {b : B} : ψ φ a ≤ b ↔ a ≤ χ φ b := by
  have h : ψ φ a ≤ b ↔ φ ⟨a ⊔ x, le_sup_right⟩ ≤ ⟨b ⊓ l, inf_le_right⟩ :=
    ⟨fun h => le_inf h (ψ_le φ a), fun h => (show ψ φ a ≤ b ⊓ l from h).trans inf_le_left⟩
  rw [h, ← φ.le_symm_apply]
  exact ⟨fun h => le_sup_left.trans h, fun h => sup_le h (le_χ φ b)⟩

theorem ψ_mono {a a' : A} (h : a ≤ a') : ψ φ a ≤ ψ φ a' :=
  φ.monotone (sup_le_sup_right h x : (⟨a ⊔ x, _⟩ : Set.Ici x) ≤ ⟨a' ⊔ x, le_sup_right⟩)

theorem ψχ {b : B} (h : b ≤ l) : ψ φ (χ φ b) = b := by
  have e : (⟨χ φ b ⊔ x, le_sup_right⟩ : Set.Ici x) = φ.symm ⟨b ⊓ l, inf_le_right⟩ :=
    Subtype.ext (sup_eq_left.2 (le_χ φ b))
  unfold ψ
  rw [e, φ.apply_symm_apply]
  exact inf_eq_left.2 h

theorem χψ {a : A} (h : x ≤ a) : χ φ (ψ φ a) = a := by
  have e : (⟨ψ φ a ⊓ l, inf_le_right⟩ : Set.Iic l) = φ ⟨a ⊔ x, le_sup_right⟩ :=
    Subtype.ext (inf_eq_left.2 (ψ_le φ a))
  unfold χ
  rw [e, φ.symm_apply_apply]
  exact sup_eq_left.2 h

/-- `ψ a ⊓ b = ψ (a ⊓ χ b)`: aquí se usa que `A` es modular. -/
theorem ψ_inf (a : A) (b : B) : ψ φ a ⊓ b = ψ φ (a ⊓ χ φ b) := by
  refine le_antisymm ?_ (le_inf (ψ_mono φ inf_le_left) ((gal φ).2 inf_le_right))
  have h : ψ φ a ⊓ b ≤ l := inf_le_left.trans (ψ_le φ a)
  rw [← ψχ φ h]
  have h1 : χ φ (ψ φ a ⊓ b) ≤ (a ⊔ x) ⊓ χ φ b := by
    refine le_inf ?_ ((gal φ).1 (by rw [ψχ φ h]; exact inf_le_right))
    have h2 : ψ φ (a ⊔ x) = ψ φ a := by
      unfold ψ; congr 2; exact Subtype.ext (by simp)
    have h3 := (gal φ).1 (show ψ φ (χ φ (ψ φ a ⊓ b)) ≤ ψ φ (a ⊔ x) by
      rw [ψχ φ h, h2]; exact inf_le_left)
    rwa [χψ φ le_sup_right] at h3
  have h4 : (a ⊔ x) ⊓ χ φ b = x ⊔ a ⊓ χ φ b := by
    rw [sup_comm a x]; exact Valuado.modular a (le_χ φ b)
  have h5 : ψ φ (x ⊔ a ⊓ χ φ b) = ψ φ (a ⊓ χ φ b) := by
    unfold ψ; congr 2; exact Subtype.ext (by simp [sup_comm])
  rw [← h5, ← h4]
  exact ψ_mono φ h1

/-! ## Los niveles se corresponden -/

theorem nivel_sube (hA : Pasos A) : ∀ (n : ℕ) (a f : A), x ≤ a → a ≤ f → v f = v a + n →
    v (ψ φ a) + n ≤ v (ψ φ f) := by
  intro n
  induction n with
  | zero => intro a f _ h _; simpa using v_mono (ψ_mono φ h)
  | succ n ih =>
    intro a f hx h e
    push_cast at e
    obtain ⟨c, h1, h2, h3⟩ := hA a f (lt_of_le_of_ne h (by rintro rfl; omega))
    have := ih c f (hx.trans h1) h3 (by omega)
    have hlt : v (ψ φ a) < v (ψ φ c) := v_lt_of_lt_of_le (ψ_mono φ h1) fun E => by
      have := congrArg (χ φ) E
      rw [χψ φ hx, χψ φ (hx.trans h1)] at this
      rw [this] at h2; omega
    push_cast; omega

theorem nivel_baja (hB : Pasos B) : ∀ (n : ℕ) (b f : B), f ≤ l → b ≤ f → v f = v b + n →
    v (χ φ b) + n ≤ v (χ φ f) := by
  have mono {b b' : B} (h : b ≤ b') (hb : b ≤ l) : χ φ b ≤ χ φ b' :=
    (gal φ).1 (by rw [ψχ φ hb]; exact h)
  intro n
  induction n with
  | zero => intro b f hf h _; simpa using v_mono (mono h (h.trans hf))
  | succ n ih =>
    intro b f hf h e
    push_cast at e
    obtain ⟨c, h1, h2, h3⟩ := hB b f (lt_of_le_of_ne h (by rintro rfl; omega))
    have := ih c f hf h3 (by omega)
    have hlt : v (χ φ b) < v (χ φ c) :=
      v_lt_of_lt_of_le (mono h1 (h.trans hf)) fun E => by
        have := congrArg (ψ φ) E
        rw [ψχ φ (h.trans hf), ψχ φ (h3.trans hf)] at this
        rw [this] at h2; omega
    push_cast; omega

/-- La diferencia de niveles entre `B` y `A` en la parte pegada. -/
def k : ℤ := v (ψ φ x) - v x

theorem nivel_ψ (hA : Pasos A) (hB : Pasos B) (a : A) : v (ψ φ a) = v (a ⊔ x) + k φ := by
  have e : ψ φ (a ⊔ x) = ψ φ a := by unfold ψ; congr 2; exact Subtype.ext (by simp)
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 (v_mono (le_sup_right : x ≤ a ⊔ x)))
  have h1 := nivel_sube φ hA n x (a ⊔ x) le_rfl le_sup_right (by omega)
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le
    (sub_nonneg.2 (v_mono (ψ_mono φ (le_sup_right : x ≤ a ⊔ x))))
  have h2 := nivel_baja φ hB m (ψ φ x) (ψ φ (a ⊔ x)) (ψ_le φ _) (ψ_mono φ le_sup_right) (by omega)
  rw [χψ φ le_rfl, χψ φ le_sup_right] at h2
  rw [e] at h1 hm
  unfold k
  omega

theorem nivel_χ (hA : Pasos A) (hB : Pasos B) {b : B} (h : b ≤ l) : v (χ φ b) = v b - k φ := by
  have := nivel_ψ φ hA hB (χ φ b)
  rw [ψχ φ h, sup_eq_left.2 (le_χ φ b)] at this
  omega

/-! ## El orden -/

variable {φ}

/-- El orden del pegado. -/
protected def le : Pega φ → Pega φ → Prop
  | inl a, inl a' => a ≤ a'
  | inl a, inr b _ => ψ φ a ≤ b
  | inr _ _, inl _ => False
  | inr b _, inr b' _ => b ≤ b'

instance : PartialOrder (Pega φ) where
  le := Pega.le
  le_refl p := by cases p <;> exact le_refl _
  le_trans p q r h1 h2 := by
    cases p <;> cases q <;> cases r <;> first
      | exact absurd h1 id
      | exact absurd h2 id
      | exact le_trans (α := A) h1 h2
      | exact le_trans (α := B) h1 h2
      | exact le_trans (ψ_mono φ h1) h2
  le_antisymm p q h1 h2 := by
    cases p <;> cases q <;> first
      | exact absurd h1 id
      | exact absurd h2 id
      | exact congrArg _ (le_antisymm (α := A) h1 h2)
      | (congr 1; exact le_antisymm (α := B) h1 h2)

theorem inl_le {a a' : A} : (inl a : Pega φ) ≤ inl a' ↔ a ≤ a' := Iff.rfl
theorem inl_le_inr {a : A} {b : B} {h : ¬ b ≤ l} : (inl a : Pega φ) ≤ inr b h ↔ ψ φ a ≤ b := Iff.rfl
theorem inr_le {b b' : B} {h : ¬ b ≤ l} {h' : ¬ b' ≤ l} :
    (inr b h : Pega φ) ≤ inr b' h' ↔ b ≤ b' := Iff.rfl
theorem not_inr_le {a : A} {b : B} {h : ¬ b ≤ l} : ¬ (inr b h : Pega φ) ≤ inl a := id

/-- El nivel del pegado. -/
def r : Pega φ → ℤ
  | inl a => v a
  | inr b _ => v b - k φ

theorem r_mono (hA : Pasos A) (hB : Pasos B) (p q : Pega φ) (h : p < q) : r p < r q := by
  have hle := h.le
  have hne := h.ne
  cases p with
  | inl a =>
    cases q with
    | inl a' => exact v_lt_of_lt_of_le hle fun e => hne (congrArg _ e)
    | inr b hb =>
      have h1 := nivel_ψ φ hA hB a
      have h2 := v_mono (le_sup_left : a ≤ a ⊔ x)
      have h3 : v (ψ φ a) < v b := v_lt_of_lt_of_le hle fun e => hb (e ▸ ψ_le φ a)
      show v a < v b - k φ
      omega
  | inr b hb =>
    cases q with
    | inl a' => exact absurd hle id
    | inr b' hb' =>
      have : v b < v b' := v_lt_of_lt_of_le hle fun e => hne (by subst e; rfl)
      show v b - k φ < v b' - k φ
      omega

theorem r_pasos (hA : Pasos A) (hB : Pasos B) (p q : Pega φ) (h : p < q) :
    ∃ c, p ≤ c ∧ r c = r p + 1 ∧ c ≤ q := by
  have hle := h.le
  have hne := h.ne
  cases p with
  | inl a =>
    cases q with
    | inl a' =>
      obtain ⟨c, h1, h2, h3⟩ := hA a a' (lt_of_le_of_ne hle fun e => hne (congrArg _ e))
      exact ⟨inl c, h1, h2, h3⟩
    | inr b hb =>
      have hle : ψ φ a ≤ b := hle
      by_cases hx : x ≤ a
      · obtain ⟨c, h1, h2, h3⟩ := hB (ψ φ a) b (lt_of_le_of_ne hle fun e => hb (e ▸ ψ_le φ a))
        have h4 := nivel_ψ φ hA hB a
        rw [sup_eq_left.2 hx] at h4
        by_cases hc : c ≤ l
        · refine ⟨inl (χ φ c), (gal φ).1 h1, ?_, ?_⟩
          · have := nivel_χ φ hA hB hc
            show v (χ φ c) = v a + 1
            omega
          · show ψ φ (χ φ c) ≤ b
            rw [ψχ φ hc]; exact h3
        · exact ⟨inr c hc, h1, by show v c - k φ = v a + 1; omega, h3⟩
      · obtain ⟨c, h1, h2, h3⟩ := hA a (a ⊔ x) (lt_of_le_of_ne le_sup_left fun e => hx (e ▸ le_sup_right))
        refine ⟨inl c, h1, h2, ?_⟩
        have e : ψ φ (a ⊔ x) = ψ φ a := by unfold ψ; congr 2; exact Subtype.ext (by simp)
        exact ((ψ_mono φ h3).trans e.le).trans hle
  | inr b hb =>
    cases q with
    | inl a' => exact absurd hle id
    | inr b' hb' =>
      obtain ⟨c, h1, h2, h3⟩ := hB b b' (lt_of_le_of_ne hle fun e => hne (by subst e; rfl))
      exact ⟨inr c fun h => hb (h1.trans h), h1, by show v c - k φ = v b - k φ + 1; omega, h3⟩

/-- **Supremo, ínfimo y fórmula modular** de toda pareja del pegado. -/
theorem pareja (hA : Pasos A) (hB : Pasos B) (p q : Pega φ) :
    ∃ e i, p ≤ e ∧ q ≤ e ∧ (∀ z, p ≤ z → q ≤ z → e ≤ z) ∧ i ≤ p ∧ i ≤ q ∧
      (∀ z, z ≤ p → z ≤ q → z ≤ i) ∧ r e + r i = r p + r q := by
  -- caso mixto
  have mix (a : A) (b : B) (hb : ¬ b ≤ l) : ∃ e i : Pega φ, inl a ≤ e ∧ inr b hb ≤ e ∧
      (∀ z, inl a ≤ z → inr b hb ≤ z → e ≤ z) ∧ i ≤ inl a ∧ i ≤ inr b hb ∧
      (∀ z, z ≤ inl a → z ≤ inr b hb → z ≤ i) ∧ r e + r i = v a + (v b - k φ) := by
    refine ⟨inr (ψ φ a ⊔ b) fun h => hb (le_sup_right.trans h), inl (a ⊓ χ φ b),
      (le_sup_left : ψ φ a ≤ _), (le_sup_right : b ≤ _), ?_, (inf_le_left : _ ≤ a),
      (gal φ).2 inf_le_right, ?_, ?_⟩
    · intro z h1 h2
      cases z with
      | inl c => exact absurd h2 id
      | inr c hc => exact sup_le (α := B) h1 h2
    · intro z h1 h2
      cases z with
      | inl c => exact le_inf (α := A) h1 ((gal φ).1 h2)
      | inr c hc => exact absurd h1 id
    · show v (ψ φ a ⊔ b) - k φ + v (a ⊓ χ φ b) = v a + (v b - k φ)
      have m1 := Valuado.v_mod (ψ φ a) b
      rw [ψ_inf φ a b, nivel_ψ φ hA hB, nivel_ψ φ hA hB] at m1
      have m2 := Valuado.v_mod a x
      have m3 := Valuado.v_mod (a ⊓ χ φ b) x
      have e : a ⊓ χ φ b ⊓ x = a ⊓ x := by
        rw [inf_assoc, inf_eq_right.2 (le_χ φ b)]
      rw [e] at m3
      omega
  cases p with
  | inl a =>
    cases q with
    | inl a' =>
      refine ⟨inl (a ⊔ a'), inl (a ⊓ a'), (le_sup_left : a ≤ _), (le_sup_right : a' ≤ _), ?_,
        (inf_le_left : _ ≤ a), (inf_le_right : _ ≤ a'), ?_, Valuado.v_mod a a'⟩
      · intro z h1 h2
        cases z with
        | inl c => exact sup_le (α := A) h1 h2
        | inr c hc => exact (gal φ).2 (sup_le ((gal φ).1 h1) ((gal φ).1 h2))
      · intro z h1 h2
        cases z with
        | inl c => exact le_inf (α := A) h1 h2
        | inr c hc => exact absurd h1 id
    | inr b hb => exact mix a b hb
  | inr b hb =>
    cases q with
    | inl a =>
      obtain ⟨e, i, h1, h2, h3, h4, h5, h6, h7⟩ := mix a b hb
      exact ⟨e, i, h2, h1, fun z a b => h3 z b a, h5, h4, fun z a b => h6 z b a,
        by rw [h7]; exact add_comm _ _⟩
    | inr b' hb' =>
      have m := Valuado.v_mod b b'
      have hs : ∀ z : Pega φ, inr b hb ≤ z → inr b' hb' ≤ z →
          inr (b ⊔ b') (fun h => hb (le_sup_left.trans h)) ≤ z := by
        intro z h1 h2
        cases z with
        | inl c => exact absurd h1 id
        | inr c hc => exact sup_le (α := B) h1 h2
      by_cases hi : b ⊓ b' ≤ l
      · refine ⟨inr (b ⊔ b') fun h => hb (le_sup_left.trans h), inl (χ φ (b ⊓ b')),
          (le_sup_left : b ≤ _), (le_sup_right : b' ≤ _), hs, ?_, ?_, ?_, ?_⟩
        · show ψ φ (χ φ (b ⊓ b')) ≤ b
          rw [ψχ φ hi]; exact inf_le_left
        · show ψ φ (χ φ (b ⊓ b')) ≤ b'
          rw [ψχ φ hi]; exact inf_le_right
        · intro z h1 h2
          cases z with
          | inl c => exact (gal φ).1 (le_inf (α := B) h1 h2)
          | inr c hc => exact absurd ((le_inf (α := B) h1 h2).trans hi) hc
        · show v (b ⊔ b') - k φ + v (χ φ (b ⊓ b')) = v b - k φ + (v b' - k φ)
          rw [nivel_χ φ hA hB hi]; omega
      · refine ⟨inr (b ⊔ b') fun h => hb (le_sup_left.trans h), inr (b ⊓ b') hi,
          (le_sup_left : b ≤ _), (le_sup_right : b' ≤ _), hs, (inf_le_left : _ ≤ b),
          (inf_le_right : _ ≤ b'), ?_, ?_⟩
        · intro z h1 h2
          cases z with
          | inl c => exact le_inf (α := B) h1 h2
          | inr c hc => exact le_inf (α := B) h1 h2
        · show v (b ⊔ b') - k φ + (v (b ⊓ b') - k φ) = v b - k φ + (v b' - k φ)
          omega

/-! ## Las dos ventanas -/

variable (φ)

/-- `A` es la ventana de abajo. -/
def isoA {o Ω : A} : Set.Icc (inl o : Pega φ) (inl Ω) ≃o Set.Icc o Ω where
  toFun p := match p with
    | ⟨inl a, h⟩ => ⟨a, h⟩
    | ⟨inr _ _, h⟩ => absurd h.2 id
  invFun a := ⟨inl a.1, a.2⟩
  left_inv p := by
    rcases p with ⟨a | ⟨b, hb⟩, h⟩
    · rfl
    · exact absurd h.2 id
  right_inv _ := rfl
  map_rel_iff' {p q} := by
    rcases p with ⟨a | ⟨b, hb⟩, h⟩
    · rcases q with ⟨a' | ⟨b', hb'⟩, h'⟩
      · exact Iff.rfl
      · exact absurd h'.2 id
    · exact absurd h.2 id

/-- El objeto de `B` que corresponde a un objeto del pegado. -/
def aB : Pega φ → B
  | inl a => ψ φ a
  | inr b _ => b

/-- `B` (con techo `Ω ≰ l`) es la ventana de arriba, sobre el fondo `x`. -/
noncomputable def isoB {Ω : B} (hΩ : ¬ Ω ≤ l) :
    Set.Icc (inl x : Pega φ) (inr Ω hΩ) ≃o Set.Icc (ψ φ x) Ω := by
  refine RelIso.ofSurjective (RelEmbedding.ofMapRelIff
    (fun p => (⟨aB φ p.1, ?_⟩ : Set.Icc (ψ φ x) Ω)) ?_) ?_
  · rcases p with ⟨a | ⟨b, hb⟩, h1, h2⟩
    · exact ⟨ψ_mono φ h1, h2⟩
    · exact ⟨h1, h2⟩
  · rintro ⟨a | ⟨b, hb⟩, h1, h2⟩ ⟨a' | ⟨b', hb'⟩, h1', h2'⟩
    · show ψ φ a ≤ ψ φ a' ↔ a ≤ a'
      rw [gal, χψ φ h1']
    · exact Iff.rfl
    · exact ⟨fun h => absurd ((show b ≤ ψ φ a' from h).trans (ψ_le φ a')) hb, fun h => absurd h id⟩
    · exact Iff.rfl
  · rintro ⟨b, h1, h2⟩
    by_cases hb : b ≤ l
    · refine ⟨⟨inl (χ φ b), le_χ φ b, ?_⟩, Subtype.ext (ψχ φ hb)⟩
      show ψ φ (χ φ b) ≤ Ω
      rw [ψχ φ hb]; exact h2
    · exact ⟨⟨inr b hb, h1, h2⟩, rfl⟩

end Pega

end AnillosFondos
