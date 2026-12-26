import AnillosFondos.Pega

/-!
# Pegar dos retículos por arriba

`A` y `B` son retículos valuados con mínimo, `x : A` e `y : B` son átomos (un nivel sobre el mínimo) y `φ`
es un isomorfismo de orden entre los objetos de `A` sobre `x` y los de `B` sobre `y`. `PegaT φ` es la
unión de `A` y `B` con esas dos partes identificadas. Es un orden graduado sin huecos en el que toda pareja tiene
supremo (`sup_ex`), toda pareja con cota inferior tiene ínfimo y cumple la fórmula modular (`inf_ex`), y toda
pareja sin cota inferior tiene debajo los dos mínimos, cuyo supremo está un nivel más arriba (`par_ex`): es el
Ax5. `A` y `B` son las ventanas entre cada mínimo y el máximo (`isoA`, `isoB`).
-/

set_option linter.unusedSectionVars false

namespace AnillosFondos

open Resto Resto.Valuado Dimz

variable {A B : Type*} [Lattice A] [Valuado A] [Lattice B] [Valuado B] {x : A} {y : B}

/-- Un isomorfismo de orden entre dos filtros sin huecos conserva las diferencias de nivel. -/
theorem nivel_filtro (hA : Pasos A) (φ : Set.Ici x ≃o Set.Ici y) : ∀ (n : ℕ) (a f : Set.Ici x),
    a ≤ f → v f.1 = v a.1 + n → v (φ a).1 + n ≤ v (φ f).1 := by
  intro n
  induction n with
  | zero => intro a f h _; simpa using v_mono (show (φ a).1 ≤ (φ f).1 from φ.monotone h)
  | succ n ih =>
    intro a f h e
    push_cast at e
    obtain ⟨c, h1, h2, h3⟩ := hA a.1 f.1 (lt_of_le_of_ne h (fun E => by rw [E] at e; omega))
    let c' : Set.Ici x := ⟨c, (show x ≤ a.1 from a.2).trans h1⟩
    have := ih c' f h3 (by show v f.1 = v c + n; omega)
    have hlt : a < c' := lt_of_le_of_ne h1 fun E => by
      have E' : a.1 = c := congrArg Subtype.val E
      rw [← E'] at h2; omega
    have := v_lt (show (φ a).1 < (φ c').1 from φ.strictMono hlt)
    push_cast; omega

/-- `A` y los objetos de `B` que no están sobre `y`. -/
inductive PegaT (φ : Set.Ici x ≃o Set.Ici y)
  | inl (a : A) : PegaT φ
  | inr (b : B) (h : ¬ y ≤ b) : PegaT φ

namespace PegaT

variable (φ : Set.Ici x ≃o Set.Ici y)

/-- De `A` a `B`: `a ↦ φ (a ⊔ x)`. -/
def ψ (a : A) : B := (φ ⟨a ⊔ x, le_sup_right⟩).1

/-- De `B` a `A`: `b ↦ φ⁻¹ (b ⊔ y)`. -/
def χ (b : B) : A := (φ.symm ⟨b ⊔ y, le_sup_right⟩).1

theorem le_ψ (a : A) : y ≤ ψ φ a := (φ _).2

theorem le_χ (b : B) : x ≤ χ φ b := (φ.symm _).2

/-- Para `a ≥ x`: `χ b ≤ a ↔ b ≤ ψ a`. -/
theorem gal {a : A} {b : B} (h : x ≤ a) : χ φ b ≤ a ↔ b ≤ ψ φ a := by
  have e : (⟨a ⊔ x, le_sup_right⟩ : Set.Ici x) = ⟨a, h⟩ := Subtype.ext (sup_eq_left.2 h)
  have h1 : χ φ b ≤ a ↔ φ.symm ⟨b ⊔ y, le_sup_right⟩ ≤ ⟨a, h⟩ := Iff.rfl
  have h2 : b ≤ ψ φ a ↔ ⟨b ⊔ y, le_sup_right⟩ ≤ φ ⟨a ⊔ x, le_sup_right⟩ :=
    ⟨fun k => sup_le k (le_ψ φ a), fun k => le_sup_left.trans (show b ⊔ y ≤ ψ φ a from k)⟩
  rw [h1, h2, e, φ.symm_apply_le]

theorem χ_mono {b b' : B} (h : b ≤ b') : χ φ b ≤ χ φ b' :=
  φ.symm.monotone (sup_le_sup_right h y : (⟨b ⊔ y, _⟩ : Set.Ici y) ≤ ⟨b' ⊔ y, le_sup_right⟩)

theorem ψ_mono {a a' : A} (h : a ≤ a') : ψ φ a ≤ ψ φ a' :=
  φ.monotone (sup_le_sup_right h x : (⟨a ⊔ x, _⟩ : Set.Ici x) ≤ ⟨a' ⊔ x, le_sup_right⟩)

theorem ψχ (b : B) : ψ φ (χ φ b) = b ⊔ y := by
  have e : (⟨χ φ b ⊔ x, le_sup_right⟩ : Set.Ici x) = φ.symm ⟨b ⊔ y, le_sup_right⟩ :=
    Subtype.ext (sup_eq_left.2 (le_χ φ b))
  unfold ψ
  rw [e, φ.apply_symm_apply]

theorem χψ {a : A} (h : x ≤ a) : χ φ (ψ φ a) = a := by
  have e : (⟨ψ φ a ⊔ y, le_sup_right⟩ : Set.Ici y) = φ ⟨a ⊔ x, le_sup_right⟩ :=
    Subtype.ext (sup_eq_left.2 (le_ψ φ a))
  unfold χ
  rw [e, φ.symm_apply_apply]
  exact sup_eq_left.2 h

/-- La diferencia de niveles entre `B` y `A` en la parte pegada. -/
def k (_ : Set.Ici x ≃o Set.Ici y) : ℤ := v y - v x

theorem ψx : ψ φ x = y := by
  refine le_antisymm ?_ (le_ψ φ x)
  have h1 : (φ ⟨x, Set.mem_Ici.2 le_rfl⟩) ≤ ⟨y, Set.mem_Ici.2 le_rfl⟩ := by
    rw [← φ.le_symm_apply]; exact (φ.symm _).2
  have h2 : ψ φ x = (φ ⟨x, Set.mem_Ici.2 le_rfl⟩).1 := by
    unfold ψ; congr 2; exact Subtype.ext (sup_idem x)
  rw [h2]; exact h1

theorem nivel_ψ (hA : Pasos A) (hB : Pasos B) {a : A} (h : x ≤ a) : v (ψ φ a) = v a + k φ := by
  have e : (⟨a ⊔ x, le_sup_right⟩ : Set.Ici x) = ⟨a, h⟩ := Subtype.ext (sup_eq_left.2 h)
  have ex : (⟨x ⊔ x, le_sup_right⟩ : Set.Ici x) = ⟨x, le_rfl⟩ := Subtype.ext (sup_idem x)
  have hx := ψx φ
  unfold ψ at hx ⊢
  rw [e]
  rw [ex] at hx
  let X : Set.Ici x := ⟨x, Set.mem_Ici.2 le_rfl⟩
  let F : Set.Ici x := ⟨a, h⟩
  have hXF : X ≤ F := h
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 (v_mono h))
  have h1 := nivel_filtro hA φ n X F hXF (by show v a = v x + n; omega)
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le
    (sub_nonneg.2 (v_mono (show (φ X).1 ≤ (φ F).1 from φ.monotone hXF)))
  have h2 := nivel_filtro hB φ.symm m (φ X) (φ F) (φ.monotone hXF) (by omega)
  rw [φ.symm_apply_apply, φ.symm_apply_apply] at h2
  have h2 : v x + m ≤ v a := h2
  have hx : (φ X).1 = y := hx
  rw [hx] at h1 hm
  show v (φ F).1 = v a + (v y - v x)
  omega

theorem nivel_χ (hA : Pasos A) (hB : Pasos B) (b : B) : v (χ φ b) = v (b ⊔ y) - k φ := by
  have := nivel_ψ φ hA hB (le_χ φ b)
  rw [ψχ] at this
  omega

/-! ## El orden -/

variable {φ}

/-- El orden del pegado. -/
protected def le : PegaT φ → PegaT φ → Prop
  | inl a, inl a' => a ≤ a'
  | inl _, inr _ _ => False
  | inr b _, inl a => χ φ b ≤ a
  | inr b _, inr b' _ => b ≤ b'

instance : PartialOrder (PegaT φ) where
  le := PegaT.le
  le_refl p := by cases p <;> exact le_refl _
  le_trans p q r h1 h2 := by
    cases p <;> cases q <;> cases r <;> first
      | exact absurd h1 id
      | exact absurd h2 id
      | exact le_trans (α := A) h1 h2
      | exact le_trans (α := B) h1 h2
      | exact le_trans (χ_mono φ h1) h2
  le_antisymm p q h1 h2 := by
    cases p <;> cases q <;> first
      | exact absurd h1 id
      | exact absurd h2 id
      | exact congrArg _ (le_antisymm (α := A) h1 h2)
      | (congr 1; exact le_antisymm (α := B) h1 h2)

/-- El nivel del pegado. -/
def r : PegaT φ → ℤ
  | inl a => v a
  | inr b _ => v b - k φ

theorem r_mono (hA : Pasos A) (hB : Pasos B) (p q : PegaT φ) (h : p < q) : r p < r q := by
  have hle := h.le
  have hne := h.ne
  cases p with
  | inl a =>
    cases q with
    | inl a' => exact v_lt_of_lt_of_le hle fun e => hne (congrArg _ e)
    | inr b hb => exact absurd hle id
  | inr b hb =>
    cases q with
    | inl a =>
      have h1 := nivel_χ φ hA hB b
      have h2 := v_mono (show χ φ b ≤ a from hle)
      have h3 : v b < v (b ⊔ y) := v_lt_of_lt_of_le le_sup_left fun e => hb (e ▸ le_sup_right)
      show v b - k φ < v a
      omega
    | inr b' hb' =>
      have : v b < v b' := v_lt_of_lt_of_le hle fun e => hne (by subst e; rfl)
      show v b - k φ < v b' - k φ
      omega

variable [OrderBot A] [OrderBot B]

/-- `b ⊔ y` está un nivel sobre `b`, si `y` es un átomo y `b` no está sobre `y`. -/
theorem nivel_sup (hy : v y = v (⊥ : B) + 1) {b : B} (hb : ¬ y ≤ b) : v (b ⊔ y) = v b + 1 := by
  have m := Valuado.v_mod b y
  have h1 := v_mono (bot_le : ⊥ ≤ b ⊓ y)
  have h2 : v (b ⊓ y) < v y := v_lt_of_lt_of_le inf_le_right fun e => hb (e ▸ inf_le_left)
  omega

theorem r_pasos (hA : Pasos A) (hB : Pasos B) (hy : v y = v (⊥ : B) + 1) (p q : PegaT φ)
    (h : p < q) : ∃ c, p ≤ c ∧ r c = r p + 1 ∧ c ≤ q := by
  have hle := h.le
  have hne := h.ne
  cases p with
  | inl a =>
    cases q with
    | inl a' =>
      obtain ⟨c, h1, h2, h3⟩ := hA a a' (lt_of_le_of_ne hle fun e => hne (congrArg _ e))
      exact ⟨inl c, h1, h2, h3⟩
    | inr b hb => exact absurd hle id
  | inr b hb =>
    cases q with
    | inl a =>
      refine ⟨inl (χ φ b), (le_rfl : χ φ b ≤ χ φ b), ?_, hle⟩
      show v (χ φ b) = v b - k φ + 1
      rw [nivel_χ φ hA hB, nivel_sup hy hb]; ring
    | inr b' hb' =>
      obtain ⟨c, h1, h2, h3⟩ := hB b b' (lt_of_le_of_ne hle fun e => hne (by subst e; rfl))
      exact ⟨inr c fun h => hb' (h.trans h3), h1, by show v c - k φ = v b - k φ + 1; omega, h3⟩

/-- El orden graduado del pegado. -/
@[instance_reducible]
def grad (hA : Pasos A) (hB : Pasos B) (hy : v y = v (⊥ : B) + 1) : QGrad (PegaT φ) :=
  ⟨r, ⟨inl ⊥⟩, r_mono hA hB, r_pasos hA hB hy⟩

/-- Toda pareja tiene supremo. -/
theorem sup_ex (p q : PegaT φ) : ∃ e, p ≤ e ∧ q ≤ e ∧ ∀ z, p ≤ z → q ≤ z → e ≤ z := by
  have mix (a : A) (b : B) (hb : ¬ y ≤ b) : ∃ e : PegaT φ, inl a ≤ e ∧ inr b hb ≤ e ∧
      ∀ z, inl a ≤ z → inr b hb ≤ z → e ≤ z := by
    refine ⟨inl (a ⊔ χ φ b), (le_sup_left : a ≤ _), (le_sup_right : χ φ b ≤ _), fun z h1 h2 => ?_⟩
    cases z with
    | inl c => exact sup_le (α := A) h1 h2
    | inr c hc => exact absurd h1 id
  cases p with
  | inl a =>
    cases q with
    | inl a' =>
      refine ⟨inl (a ⊔ a'), (le_sup_left : a ≤ _), (le_sup_right : a' ≤ _), fun z h1 h2 => ?_⟩
      cases z with
      | inl c => exact sup_le (α := A) h1 h2
      | inr c hc => exact absurd h1 id
    | inr b hb => exact mix a b hb
  | inr b hb =>
    cases q with
    | inl a =>
      obtain ⟨e, h1, h2, h3⟩ := mix a b hb
      exact ⟨e, h2, h1, fun z a b => h3 z b a⟩
    | inr b' hb' =>
      by_cases hs : y ≤ b ⊔ b'
      · refine ⟨inl (χ φ (b ⊔ b')), χ_mono φ le_sup_left, χ_mono φ le_sup_right, fun z h1 h2 => ?_⟩
        cases z with
        | inl c =>
          have hx : x ≤ c := (le_χ φ b).trans h1
          exact (gal φ hx).2 (sup_le ((gal φ hx).1 h1) ((gal φ hx).1 h2))
        | inr c hc => exact absurd (hs.trans (sup_le (α := B) h1 h2)) hc
      · refine ⟨inr (b ⊔ b') hs, (le_sup_left : b ≤ _), (le_sup_right : b' ≤ _), fun z h1 h2 => ?_⟩
        cases z with
        | inl c =>
          have hx : x ≤ c := (le_χ φ b).trans h1
          exact (gal φ hx).2 (sup_le ((gal φ hx).1 h1) ((gal φ hx).1 h2))
        | inr c hc => exact sup_le (α := B) h1 h2

/-- Toda pareja con cota inferior tiene ínfimo y cumple la fórmula modular. -/
theorem inf_ex (hA : Pasos A) (hB : Pasos B) (p q : PegaT φ) (h : ∃ c, c ≤ p ∧ c ≤ q) :
    ∃ e i, p ≤ e ∧ q ≤ e ∧ (∀ z, p ≤ z → q ≤ z → e ≤ z) ∧ i ≤ p ∧ i ≤ q ∧
      (∀ z, z ≤ p → z ≤ q → z ≤ i) ∧ r e + r i = r p + r q := by
  have mix (a : A) (b : B) (hb : ¬ y ≤ b) (h : ∃ c : PegaT φ, c ≤ inl a ∧ c ≤ inr b hb) :
      ∃ e i : PegaT φ, inl a ≤ e ∧ inr b hb ≤ e ∧
      (∀ z, inl a ≤ z → inr b hb ≤ z → e ≤ z) ∧ i ≤ inl a ∧ i ≤ inr b hb ∧
      (∀ z, z ≤ inl a → z ≤ inr b hb → z ≤ i) ∧ r e + r i = v a + (v b - k φ) := by
    have hx : x ≤ a := by
      obtain ⟨c | ⟨c, hc⟩, h1, h2⟩ := h
      · exact absurd h2 id
      · exact (le_χ φ c).trans h1
    refine ⟨inl (a ⊔ χ φ b), inr (ψ φ a ⊓ b) fun h => hb (h.trans inf_le_right),
      (le_sup_left : a ≤ _), (le_sup_right : χ φ b ≤ _), fun z h1 h2 => ?_, (gal φ hx).2 inf_le_left,
      (inf_le_right : _ ≤ b), fun z h1 h2 => ?_, ?_⟩
    · cases z with
      | inl c => exact sup_le (α := A) h1 h2
      | inr c hc => exact absurd h1 id
    · cases z with
      | inl c => exact absurd h2 id
      | inr c hc => exact le_inf (α := B) ((gal φ hx).1 h1) h2
    · show v (a ⊔ χ φ b) + (v (ψ φ a ⊓ b) - k φ) = v a + (v b - k φ)
      have m := Valuado.v_mod (ψ φ a) b
      have n1 := nivel_ψ φ hA hB hx
      have n2 := nivel_ψ φ hA hB (hx.trans (le_sup_left : a ≤ a ⊔ χ φ b))
      have e : ψ φ (a ⊔ χ φ b) = ψ φ a ⊔ b := by
        refine le_antisymm ?_ (sup_le (ψ_mono φ le_sup_left)
          ((gal φ (hx.trans le_sup_left)).1 le_sup_right))
        have hy' : y ≤ ψ φ a ⊔ b := (le_ψ φ a).trans le_sup_left
        have e1 : ψ φ (χ φ (ψ φ a ⊔ b)) = ψ φ a ⊔ b := by rw [ψχ, sup_eq_left.2 hy']
        rw [← e1]
        refine ψ_mono φ (sup_le ?_ (χ_mono φ le_sup_right))
        have := χ_mono φ (le_sup_left : ψ φ a ≤ ψ φ a ⊔ b)
        rwa [χψ φ hx] at this
      rw [e] at n2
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
        | inr c hc => exact absurd h1 id
      · intro z h1 h2
        cases z with
        | inl c => exact le_inf (α := A) h1 h2
        | inr c hc => exact le_inf (α := A) h1 h2
    | inr b hb => exact mix a b hb h
  | inr b hb =>
    cases q with
    | inl a =>
      obtain ⟨e, i, h1, h2, h3, h4, h5, h6, h7⟩ := mix a b hb (h.imp fun _ h => ⟨h.2, h.1⟩)
      exact ⟨e, i, h2, h1, fun z a b => h3 z b a, h5, h4, fun z a b => h6 z b a,
        by rw [h7]; exact add_comm _ _⟩
    | inr b' hb' =>
      have m := Valuado.v_mod b b'
      obtain ⟨e, h1, h2, h3⟩ := sup_ex (inr b hb : PegaT φ) (inr b' hb')
      have he : r e = v (b ⊔ b') - k φ := by
        by_cases hs : y ≤ b ⊔ b'
        · have : e = inl (χ φ (b ⊔ b')) := by
            refine le_antisymm (h3 _ (χ_mono φ le_sup_left) (χ_mono φ le_sup_right)) ?_
            cases e with
            | inl c =>
              have hx : x ≤ c := (le_χ φ b).trans h1
              exact (gal φ hx).2 (sup_le ((gal φ hx).1 h1) ((gal φ hx).1 h2))
            | inr c hc => exact absurd (hs.trans (sup_le (α := B) h1 h2)) hc
          rw [this]
          show v (χ φ (b ⊔ b')) = _
          rw [nivel_χ φ hA hB, sup_eq_left.2 hs]
        · have : e = inr (b ⊔ b') hs := by
            refine le_antisymm (h3 _ (le_sup_left : b ≤ _) (le_sup_right : b' ≤ _)) ?_
            cases e with
            | inl c =>
              have hx : x ≤ c := (le_χ φ b).trans h1
              exact (gal φ hx).2 (sup_le ((gal φ hx).1 h1) ((gal φ hx).1 h2))
            | inr c hc => exact sup_le (α := B) h1 h2
          rw [this]; rfl
      refine ⟨e, inr (b ⊓ b') fun h => hb (h.trans inf_le_left), h1, h2, h3, (inf_le_left : _ ≤ b),
        (inf_le_right : _ ≤ b'), fun z h1 h2 => ?_, ?_⟩
      · cases z with
        | inl c => exact absurd h1 id
        | inr c hc => exact le_inf (α := B) h1 h2
      · rw [he]
        show v (b ⊔ b') - k φ + (v (b ⊓ b') - k φ) = v b - k φ + (v b' - k φ)
        omega

theorem not_y_bot (hy : v y = v (⊥ : B) + 1) : ¬ y ≤ (⊥ : B) := fun h => by
  have := v_mono h; omega

/-- Los dos mínimos no tienen cota inferior común. -/
theorem sin_cota (hx : v x = v (⊥ : A) + 1) (hy : v y = v (⊥ : B) + 1) :
    ¬ ∃ z : PegaT φ, z ≤ inl ⊥ ∧ z ≤ inr ⊥ (not_y_bot hy) := by
  rintro ⟨c | ⟨c, hc⟩, h1, h2⟩
  · exact h2
  · have := v_mono ((le_χ φ c).trans (show χ φ c ≤ ⊥ from h1)); omega

theorem χ_bot : χ φ ⊥ = x := by
  have e : (⟨⊥ ⊔ y, le_sup_right⟩ : Set.Ici y) = φ ⟨x, Set.mem_Ici.2 le_rfl⟩ := by
    refine Subtype.ext ?_
    have h := ψx φ
    have ex : (⟨x ⊔ x, le_sup_right⟩ : Set.Ici x) = ⟨x, le_rfl⟩ := Subtype.ext (sup_idem x)
    unfold ψ at h
    rw [ex] at h
    show ⊥ ⊔ y = _
    rw [bot_sup_eq, h]
  unfold χ
  rw [e, φ.symm_apply_apply]

/-- **Ax5**: toda pareja sin cota inferior tiene debajo los dos mínimos, con supremo `x`. -/
theorem par_ex (hx : v x = v (⊥ : A) + 1) (hy : v y = v (⊥ : B) + 1) (p q : PegaT φ)
    (h : ¬ ∃ c, c ≤ p ∧ c ≤ q) : ∃ c d e, c ≤ p ∧ d ≤ q ∧ r c = r d ∧ (¬ ∃ z, z ≤ c ∧ z ≤ d) ∧
      c ≤ e ∧ d ≤ e ∧ r e = r c + 1 := by
  have hr : r (inr ⊥ (not_y_bot hy) : PegaT φ) = r (inl ⊥ : PegaT φ) := by
    show v (⊥ : B) - (v y - v x) = v (⊥ : A); omega
  have hs := sin_cota (φ := φ) hx hy
  have e1 : (inl ⊥ : PegaT φ) ≤ inl x := (bot_le : ⊥ ≤ x)
  have e2 : (inr ⊥ (not_y_bot hy) : PegaT φ) ≤ inl x := (χ_bot (φ := φ)).le
  cases p with
  | inl a =>
    cases q with
    | inl a' => exact absurd ⟨inl ⊥, (bot_le : ⊥ ≤ a), (bot_le : ⊥ ≤ a')⟩ h
    | inr b hb =>
      exact ⟨inl ⊥, inr ⊥ (not_y_bot hy), inl x, (bot_le : ⊥ ≤ a), (bot_le : ⊥ ≤ b), hr.symm, hs,
        e1, e2, hx⟩
  | inr b hb =>
    cases q with
    | inl a =>
      exact ⟨inr ⊥ (not_y_bot hy), inl ⊥, inl x, (bot_le : ⊥ ≤ b), (bot_le : ⊥ ≤ a), hr,
        fun h => hs (h.imp fun _ h => ⟨h.2, h.1⟩), e2, e1, by rw [hr]; exact hx⟩
    | inr b' hb' =>
      exact absurd ⟨inr ⊥ (not_y_bot hy), (bot_le : ⊥ ≤ b), (bot_le : ⊥ ≤ b')⟩ h

/-! ## Las dos ventanas -/

variable (φ)

/-- `A` es la ventana sobre su mínimo. -/
def isoA {Ω : A} : Set.Icc (inl ⊥ : PegaT φ) (inl Ω) ≃o Set.Icc ⊥ Ω where
  toFun p := match p with
    | ⟨inl a, h⟩ => ⟨a, h⟩
    | ⟨inr _ _, h⟩ => absurd h.1 id
  invFun a := ⟨inl a.1, a.2⟩
  left_inv p := by
    rcases p with ⟨a | ⟨b, hb⟩, h⟩
    · rfl
    · exact absurd h.1 id
  right_inv _ := rfl
  map_rel_iff' {p q} := by
    rcases p with ⟨a | ⟨b, hb⟩, h⟩
    · rcases q with ⟨a' | ⟨b', hb'⟩, h'⟩
      · exact Iff.rfl
      · exact absurd h'.1 id
    · exact absurd h.1 id

/-- El objeto de `B` que corresponde a un objeto del pegado. -/
def aB : PegaT φ → B
  | inl a => ψ φ a
  | inr b _ => b

/-- `B` es la ventana entre su mínimo y el techo `Ω ≥ x`. -/
noncomputable def isoB (hy : v y = v (⊥ : B) + 1) {Ω : A} (hΩ : x ≤ Ω) :
    Set.Icc (inr ⊥ (not_y_bot hy) : PegaT φ) (inl Ω) ≃o Set.Icc ⊥ (ψ φ Ω) := by
  have hx {a : A} (h : (inr ⊥ (not_y_bot hy) : PegaT φ) ≤ inl a) : x ≤ a := (le_χ φ ⊥).trans h
  refine RelIso.ofSurjective (RelEmbedding.ofMapRelIff
    (fun p => (⟨aB φ p.1, bot_le, ?_⟩ : Set.Icc ⊥ (ψ φ Ω))) ?_) ?_
  · rcases p with ⟨a | ⟨b, hb⟩, h1, h2⟩
    · exact ψ_mono φ h2
    · exact (gal φ hΩ).1 h2
  · rintro ⟨a | ⟨b, hb⟩, h1, h2⟩ ⟨a' | ⟨b', hb'⟩, h1', h2'⟩
    · show ψ φ a ≤ ψ φ a' ↔ a ≤ a'
      rw [← gal φ (hx h1'), χψ φ (hx h1)]
    · exact ⟨fun h => absurd ((le_ψ φ a).trans (show ψ φ a ≤ b' from h)) hb', fun h => absurd h id⟩
    · exact (gal φ (hx h1')).symm
    · exact Iff.rfl
  · rintro ⟨b, -, h2⟩
    by_cases hb : y ≤ b
    · refine ⟨⟨inl (χ φ b), χ_mono φ bot_le, (gal φ hΩ).2 h2⟩, Subtype.ext ?_⟩
      show ψ φ (χ φ b) = b
      rw [ψχ, sup_eq_left.2 hb]
    · exact ⟨⟨inr b hb, (bot_le : ⊥ ≤ b), (gal φ hΩ).2 h2⟩, rfl⟩

end PegaT

end AnillosFondos
