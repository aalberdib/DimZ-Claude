import AnillosFondos.Ventana

/-!
# Dos ventanas sobre el mismo fondo (o bajo el mismo techo)

Sobre un fondo `o` de cualquier nivel, dos puntos están **enlazados** si son iguales o si la recta
que los une tiene un tercer punto (`Enl`). Por el axioma modular (Ax4) es una relación transitiva
(`Enl.trans`), y si las ventanas `[o, Ω₁]` y `[o, Ω₂]`, generadas y con tres puntos por recta, tienen
puntos enlazados, la ventana `[o, Ω₁ ⊔ Ω₂]` también es generada y con tres puntos por recta
(`union`). De ahí:

* `mismo_fondo`: si comparten un punto, o hay un punto de cada una enlazados, sus anillos son
  isomorfos.
* `mismo_fondo_distintos`: si los anillos no son isomorfos, `Ω₁ ⊓ Ω₂ = o` y toda recta que une un punto
  de una con uno de la otra tiene solo esos dos puntos.
* `criterio`: fondos distintos `o₁, o₂`, comparados sobre un `j` por encima de los dos.
* `mismo_techo`: el enunciado dual, para fondos con cota inferior común.
-/

namespace AnillosFondos

open Module Resto Resto.Valuado HilbertIIIV Orden

universe u

variable {α : Type u} [Lattice α] [Valuado α] {o : α}

/-- Puntos enlazados sobre `o`: iguales, o con un tercer punto en la recta que los une. -/
def Enl (o A B : α) : Prop := A = B ∨ ∃ C, Pto o C ∧ C ≤ A ⊔ B ∧ C ≠ A ∧ C ≠ B

theorem Enl.symm {A B : α} (h : Enl o A B) : Enl o B A := by
  rcases h with h | ⟨C, h1, h2, h3, h4⟩
  · exact .inl h.symm
  · exact .inr ⟨C, h1, sup_comm A B ▸ h2, h4, h3⟩

/-- **El enlace es transitivo** (solo usa Ax4). -/
theorem Enl.trans {A P B : α} (hA : Pto o A) (hP : Pto o P) (hB : Pto o B) (h1 : Enl o A P)
    (h2 : Enl o P B) : Enl o A B := by
  by_cases hAB : A = B
  · exact .inl hAB
  rcases h1 with rfl | ⟨X, hX, hXl, hXA, hXP⟩
  · exact h2
  rcases h2 with rfl | ⟨Y, hY, hYl, hYP, hYB⟩
  · exact .inr ⟨X, hX, hXl, hXA, hXP⟩
  by_cases hAP : A = P
  · subst hAP; exact .inr ⟨Y, hY, hYl, hYP, hYB⟩
  by_cases hPB : P = B
  · subst hPB; exact .inr ⟨X, hX, hXl, hXA, hXP⟩
  have rAB := (pto_inf hA hB hAB).2
  have rAP := (pto_inf hA hP hAP).2
  have rPB := (pto_inf hP hB hPB).2
  by_cases hc : P ≤ A ⊔ B
  · exact .inr ⟨P, hP, hc, Ne.symm hAP, hPB⟩
  -- plano `A ⊔ B ⊔ P`
  have hπ : Pla o (A ⊔ B ⊔ P) := by
    obtain ⟨e, -⟩ := sube_uno rAB.1 hP hc
    exact ⟨rAB.1.trans le_sup_left, by rw [e, rAB.2]; ring⟩
  have lA : A ≤ A ⊔ B ⊔ P := le_sup_left.trans le_sup_left
  have lB : B ≤ A ⊔ B ⊔ P := le_sup_right.trans le_sup_left
  have lP : P ≤ A ⊔ B ⊔ P := le_sup_right
  have hne : A ⊔ P ≠ P ⊔ B := by
    intro e
    have h : A ⊔ B ≤ P ⊔ B := sup_le (e ▸ le_sup_left) le_sup_right
    exact hc ((rec_eq rAB rPB h).symm ▸ le_sup_left)
  -- lo único común a las rectas `AP` y `PB` es `P`
  have com {Z : α} (hZ : Pto o Z) (z1 : Z ≤ A ⊔ P) (z2 : Z ≤ P ⊔ B) : Z = P := by
    have h := corte_eq hπ rAP rPB (sup_le lA lP) (sup_le lP lB) hne hP le_sup_right le_sup_left
    exact pto_eq hZ hP (h ▸ le_inf z1 z2)
  have hXY : X ≠ Y := fun e => hXP (com hX hXl (e ▸ hYl))
  have rXY := (pto_inf hX hY hXY).2
  have lXY : X ⊔ Y ≤ A ⊔ B ⊔ P := sup_le (hXl.trans (sup_le lA lP)) (hYl.trans (sup_le lP lB))
  have nA : ¬ A ≤ X ⊔ Y := by
    intro h
    have e1 : A ⊔ X = X ⊔ Y := sup_eq_rec rXY hA hX h le_sup_left (Ne.symm hXA)
    have e2 : A ⊔ X = A ⊔ P := sup_eq_rec rAP hA hX le_sup_left hXl (Ne.symm hXA)
    exact hYP (com hY (e2 ▸ e1 ▸ le_sup_right) hYl)
  have nB : ¬ B ≤ X ⊔ Y := by
    intro h
    have e1 : B ⊔ Y = X ⊔ Y := sup_eq_rec rXY hB hY h le_sup_right (Ne.symm hYB)
    have e2 : B ⊔ Y = P ⊔ B := sup_eq_rec rPB hB hY le_sup_right hYl (Ne.symm hYB)
    exact hXP (com hX hXl (e2 ▸ e1 ▸ le_sup_left))
  have hC := corte hπ rAB rXY le_sup_left lXY (fun e => nA (e ▸ le_sup_left))
  exact .inr ⟨_, hC, inf_le_left, fun e => nA (e ▸ inf_le_right), fun e => nB (e ▸ inf_le_right)⟩

theorem tres_iff {Ω : α} : TresPuntos o Ω ↔
    ∀ A B, Pto o A → Pto o B → A ≤ Ω → B ≤ Ω → Enl o A B :=
  ⟨fun h A B hA hB a b => or_iff_not_imp_left.2 (h A B hA hB a b),
    fun h A B hA hB a b hne => (h A B hA hB a b).resolve_left hne⟩

/-- El supremo de dos ventanas generadas sobre el mismo fondo es una ventana generada. -/
theorem generada_sup {Ω₁ Ω₂ : α} (o₁ : o ≤ Ω₁) (o₂ : o ≤ Ω₂) (g₁ : Generada o Ω₁)
    (g₂ : Generada o Ω₂) : Generada o (Ω₁ ⊔ Ω₂) := by
  have aux {Ω y : α} (ho : o ≤ Ω) (g : Generada o Ω) (hoy : o ≤ y) (h : ¬ Ω ≤ y) :
      ∃ q, Pto o q ∧ q ≤ Ω ∧ ¬ q ≤ y := by
    obtain ⟨q, hq, hqΩ, hqy⟩ := g (y ⊓ Ω) (le_inf hoy ho) inf_le_right
      fun e => h (e ▸ inf_le_left)
    exact ⟨q, hq, hqΩ, fun h => hqy (le_inf h hqΩ)⟩
  intro y hoy hy hne
  by_cases h1 : Ω₁ ≤ y
  · obtain ⟨q, h, h', h''⟩ := aux o₂ g₂ hoy fun h2 => hne (le_antisymm hy (sup_le h1 h2))
    exact ⟨q, h, h'.trans le_sup_right, h''⟩
  · obtain ⟨q, h, h', h''⟩ := aux o₁ g₁ hoy h1
    exact ⟨q, h, h'.trans le_sup_left, h''⟩

/-- **Unión de ventanas enlazadas.** Si `[o, Ω₁]` y `[o, Ω₂]` son generadas y con tres puntos por
recta, y un punto de una está enlazado con un punto de la otra, `[o, Ω₁ ⊔ Ω₂]` también lo es. -/
theorem union {Ω₁ Ω₂ p₁ p₂ : α} (o₁ : o ≤ Ω₁) (o₂ : o ≤ Ω₂) (g₁ : Generada o Ω₁)
    (g₂ : Generada o Ω₂) (t₁ : TresPuntos o Ω₁) (t₂ : TresPuntos o Ω₂) (h₁ : Pto o p₁)
    (h₂ : Pto o p₂) (l₁ : p₁ ≤ Ω₁) (l₂ : p₂ ≤ Ω₂) (h : Enl o p₁ p₂) :
    Generada o (Ω₁ ⊔ Ω₂) ∧ TresPuntos o (Ω₁ ⊔ Ω₂) := by
  refine ⟨generada_sup o₁ o₂ g₁ g₂, ?_⟩
  rw [tres_iff] at *
  have e1 {A : α} (hA : Pto o A) (l : A ≤ Ω₁) : Enl o A p₁ := t₁ A p₁ hA h₁ l l₁
  have e2 {A : α} (hA : Pto o A) (l : A ≤ Ω₂) : Enl o A p₁ :=
    (t₂ A p₂ hA h₂ l l₂).trans hA h₂ h₁ h.symm
  have key {Q : α} (hQ : Pto o Q) (l : Q ≤ Ω₁ ⊔ Ω₂) : Enl o Q p₁ := by
    by_cases q1 : Q ≤ Ω₁
    · exact e1 hQ q1
    by_cases q2 : Q ≤ Ω₂
    · exact e2 hQ q2
    obtain ⟨u1, -⟩ := sube_uno o₁ hQ q1
    have u2 : Ω₁ ⊔ Q ⊔ Ω₂ = Ω₁ ⊔ Ω₂ := le_antisymm (sup_le (sup_le le_sup_left l) le_sup_right)
      (sup_le (le_sup_left.trans le_sup_left) le_sup_right)
    have m1 := Valuado.v_mod (Ω₁ ⊔ Q) Ω₂
    have m2 := Valuado.v_mod Ω₁ Ω₂
    rw [u2] at m1
    have hne : Ω₁ ⊓ Ω₂ ≠ (Ω₁ ⊔ Q) ⊓ Ω₂ := fun e => by rw [← e] at m1; omega
    obtain ⟨B, hB, lB, nB⟩ := generada_sub g₂ (le_inf (o₁.trans le_sup_left) o₂) inf_le_right
      (Ω₁ ⊓ Ω₂) (le_inf o₁ o₂) (inf_le_inf_right _ le_sup_left) hne
    have B2 : B ≤ Ω₂ := lB.trans inf_le_right
    have B1 : ¬ B ≤ Ω₁ := fun h => nB (le_inf h B2)
    have hQB : Q ≠ B := fun e => q2 (e ▸ B2)
    have r := (pto_inf hQ hB hQB).2
    have u3 : (Q ⊔ B) ⊔ Ω₁ = Ω₁ ⊔ Q := le_antisymm
      (sup_le (sup_le le_sup_right (lB.trans inf_le_left)) le_sup_left)
      (sup_le le_sup_right (le_sup_left.trans le_sup_left))
    have m3 := Valuado.v_mod (Q ⊔ B) Ω₁
    rw [u3] at m3
    have hA : Pto o ((Q ⊔ B) ⊓ Ω₁) := ⟨le_inf r.1 o₁, by have := r.2; omega⟩
    have nAQ : (Q ⊔ B) ⊓ Ω₁ ≠ Q := fun e => q1 (e ▸ inf_le_right)
    have nAB : (Q ⊔ B) ⊓ Ω₁ ≠ B := fun e => B1 (e ▸ inf_le_right)
    have s : Q ⊔ (Q ⊔ B) ⊓ Ω₁ = Q ⊔ B := sup_eq_rec r hQ hA le_sup_left inf_le_left nAQ.symm
    have hE : Enl o Q ((Q ⊔ B) ⊓ Ω₁) := 
      .inr ⟨B, hB, le_sup_right.trans s.ge, hQB.symm, nAB.symm⟩
    exact hE.trans hQ hA h₁ (e1 hA inf_le_right)
  exact fun A B hA hB a b => (key hA a).trans hA h₁ hB (key hB b).symm

section Anillos

variable {D₁ D₂ : Type u} [DivisionRing D₁] [DivisionRing D₂]

/-- **Mismo fondo.** Dos ventanas de altura ≥ 3 sobre el fondo `o`, coordenadas por `D₁` y `D₂`, con
un punto de cada una enlazados (por ejemplo, un punto común): `D₁ ≅ D₂`. -/
theorem mismo_fondo {Ω₁ Ω₂ p₁ p₂ : α} {N₁ N₂ : ℕ} (c₁ : Coord D₁ N₁ o Ω₁) (c₂ : Coord D₂ N₂ o Ω₂)
    (k₁ : 3 ≤ N₁) (k₂ : 3 ≤ N₂) (a₁ : v Ω₁ = v o + N₁) (a₂ : v Ω₂ = v o + N₂) (h₁ : Pto o p₁)
    (h₂ : Pto o p₂) (l₁ : p₁ ≤ Ω₁) (l₂ : p₂ ≤ Ω₂) (h : Enl o p₁ p₂) : Nonempty (D₁ ≃+* D₂) := by
  have o₁ := h₁.1.trans l₁
  have o₂ := h₂.1.trans l₂
  obtain ⟨g₁, t₁⟩ := c₁.generada a₁
  obtain ⟨g₂, t₂⟩ := c₂.generada a₂
  obtain ⟨g, t⟩ := union o₁ o₂ g₁ g₂ t₁ t₂ h₁ h₂ l₁ l₂ h
  have m₁ := v_mono (le_sup_left : Ω₁ ≤ Ω₁ ⊔ Ω₂)
  have m₂ := v_mono (le_sup_right : Ω₂ ≤ Ω₁ ⊔ Ω₂)
  by_cases h4 : v o + 4 ≤ v (Ω₁ ⊔ Ω₂)
  · obtain ⟨N, hN⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ v (Ω₁ ⊔ Ω₂) - v o by omega)
    have hN' : v (Ω₁ ⊔ Ω₂) = v o + N := by omega
    obtain ⟨K, _, hK⟩ := coord_de_ventana (o₁.trans le_sup_left) (by omega) hN' g t
    obtain ⟨M₁, q₁⟩ := hK.sub le_rfl o₁ le_sup_left
    obtain ⟨M₂, q₂⟩ := hK.sub le_rfl o₂ le_sup_right
    obtain ⟨f₁⟩ := c₁.unico q₁ k₁
    obtain ⟨f₂⟩ := c₂.unico q₂ k₂
    exact ⟨f₁.trans f₂.symm⟩
  · -- las dos son el mismo plano
    have e₁ : Ω₁ = Ω₁ ⊔ Ω₂ := eq_of_le_v le_sup_left (by omega)
    have e₂ : Ω₂ = Ω₁ ⊔ Ω₂ := eq_of_le_v le_sup_right (by omega)
    rw [← e₂] at e₁
    subst e₁
    exact c₁.unico c₂ k₁

/-- Si los anillos de dos ventanas sobre el mismo fondo **no** son isomorfos, las ventanas solo
comparten el fondo, y toda recta que une un punto de una con uno de la otra tiene exactamente esos
dos puntos. -/
theorem mismo_fondo_distintos {Ω₁ Ω₂ : α} {N₁ N₂ : ℕ} (c₁ : Coord D₁ N₁ o Ω₁)
    (c₂ : Coord D₂ N₂ o Ω₂) (k₁ : 3 ≤ N₁) (k₂ : 3 ≤ N₂) (a₁ : v Ω₁ = v o + N₁)
    (a₂ : v Ω₂ = v o + N₂) (hn : ¬ Nonempty (D₁ ≃+* D₂)) :
    Ω₁ ⊓ Ω₂ = o ∧ ∀ A B, Pto o A → Pto o B → A ≤ Ω₁ → B ≤ Ω₂ →
      A ≠ B ∧ ∀ C, Pto o C → C ≤ A ⊔ B → C = A ∨ C = B := by
  have key A B (hA : Pto o A) (hB : Pto o B) (a : A ≤ Ω₁) (b : B ≤ Ω₂) : ¬ Enl o A B :=
    fun h => hn (mismo_fondo c₁ c₂ k₁ k₂ a₁ a₂ hA hB a b h)
  obtain ⟨g₁, -⟩ := c₁.generada a₁
  have o₁ : o ≤ Ω₁ := by obtain ⟨e⟩ := c₁; exact (e.symm ⊥).2.1.trans (e.symm ⊥).2.2
  have o₂ : o ≤ Ω₂ := by obtain ⟨e⟩ := c₂; exact (e.symm ⊥).2.1.trans (e.symm ⊥).2.2
  refine ⟨?_, fun A B hA hB a b => ⟨fun e => key A B hA hB a b (.inl e), fun C hC l => ?_⟩⟩
  · by_contra hne
    obtain ⟨q, hq, l⟩ := punto_en g₁ (le_inf o₁ o₂) inf_le_left hne
    exact key q q hq hq (l.trans inf_le_left) (l.trans inf_le_right) (.inl rfl)
  · by_contra h
    push Not at h
    exact key A B hA hB a b (.inr ⟨C, hC, l, h.1, h.2⟩)

/-- **Fondos distintos.** Dos ventanas `[o₁, Ω₁]`, `[o₂, Ω₂]` sobre fondos y con alturas
cualesquiera, comparadas sobre un `j ≥ o₁, o₂`. Si a cada una le quedan al menos tres niveles por
encima de `j` (`v (j ⊓ Ωᵢ) + 3 ≤ v Ωᵢ`) y sobre `j` hay un punto de cada una enlazados, `D₁ ≅ D₂`. -/
theorem criterio {o₁ Ω₁ o₂ Ω₂ j p₁ p₂ : α} {N₁ N₂ : ℕ} (c₁ : Coord D₁ N₁ o₁ Ω₁)
    (c₂ : Coord D₂ N₂ o₂ Ω₂) (a₁ : v Ω₁ = v o₁ + N₁) (a₂ : v Ω₂ = v o₂ + N₂) (j₁ : o₁ ≤ j)
    (j₂ : o₂ ≤ j) (k₁ : v (j ⊓ Ω₁) + 3 ≤ v Ω₁) (k₂ : v (j ⊓ Ω₂) + 3 ≤ v Ω₂) (h₁ : Pto j p₁)
    (h₂ : Pto j p₂) (l₁ : p₁ ≤ j ⊔ Ω₁) (l₂ : p₂ ≤ j ⊔ Ω₂) (h : Enl j p₁ p₂) :
    Nonempty (D₁ ≃+* D₂) := by
  have aux {D : Type u} [DivisionRing D] {o Ω : α} {N : ℕ} (c : Coord D N o Ω) (a : v Ω = v o + N)
      (hj : o ≤ j) (k : v (j ⊓ Ω) + 3 ≤ v Ω) :
      ∃ M : ℕ, 3 ≤ M ∧ v (j ⊔ Ω) = v j + M ∧ Coord D M j (j ⊔ Ω) := by
    have hoΩ : o ≤ Ω := by obtain ⟨e⟩ := c; exact (e.symm ⊥).2.1.trans (e.symm ⊥).2.2
    obtain ⟨M, hM, q⟩ := c.altura a (le_inf hj hoΩ) inf_le_right le_rfl
    have m := Valuado.v_mod j Ω
    rw [inf_comm] at q
    have q' := Coord.traslado.1 q
    rw [sup_comm] at q'
    exact ⟨M, by omega, by omega, q'⟩
  obtain ⟨M₁, m₁, b₁, q₁⟩ := aux c₁ a₁ j₁ k₁
  obtain ⟨M₂, m₂, b₂, q₂⟩ := aux c₂ a₂ j₂ k₂
  exact mismo_fondo q₁ q₂ m₁ m₂ b₁ b₂ h₁ h₂ l₁ l₂ h

end Anillos

/-! ## Mismo techo (dual) -/

/-- El retículo dual, con los niveles cambiados de signo, también es un retículo valuado. -/
instance dualValuado : Valuado αᵒᵈ where
  v a := -v (OrderDual.ofDual a)
  v_lt {a b} h := neg_lt_neg (Valuado.v_lt (show OrderDual.ofDual b < OrderDual.ofDual a from h))
  v_mod a b := by
    have := Valuado.v_mod (OrderDual.ofDual a) (OrderDual.ofDual b)
    show -v (OrderDual.ofDual a ⊓ OrderDual.ofDual b) + -v (OrderDual.ofDual a ⊔ OrderDual.ofDual b)
      = _
    omega

open OrderDual

theorem v_dual (a : α) : v (toDual a) = -v a := rfl

/-- La ventana dual de una generada con tres puntos por recta también lo es. -/
theorem dual_ventana {Ω : α} (_ : o ≤ Ω) (g : Generada o Ω) (t : TresPuntos o Ω) :
    Generada (toDual Ω) (toDual o) ∧ TresPuntos (toDual Ω) (toDual o) := by
  constructor
  · intro y' h1 h2 hne
    obtain ⟨y, rfl⟩ : ∃ y, toDual y = y' := ⟨ofDual y', rfl⟩
    have hy : y ≤ Ω := h1
    have hoy : o ≤ y := h2
    obtain ⟨p, hp, hpy⟩ := punto_en g hoy hy (fun e => hne (e ▸ rfl))
    obtain ⟨c, hoc, hc, hs, hi⟩ := existe_complemento g hp.1 (hpy.trans hy)
    have m := Valuado.v_mod p c
    rw [hs, hi] at m
    have := hp.2
    refine ⟨toDual c, ⟨hc, ?_⟩, hoc, fun h => ?_⟩
    · rw [v_dual, v_dual]; omega
    · have hyc : y ≤ c := h
      have e : p ⊓ c = p := inf_eq_left.2 (hpy.trans hyc)
      rw [e] at hi; omega
  · intro A' B' hA hB a b hne
    obtain ⟨A, rfl⟩ : ∃ y, toDual y = A' := ⟨ofDual A', rfl⟩
    obtain ⟨B, rfl⟩ : ∃ y, toDual y = B' := ⟨ofDual B', rfl⟩
    have oA : o ≤ A := a
    have oB : o ≤ B := b
    have hAΩ : A ≤ Ω := hA.1
    have hBΩ : B ≤ Ω := hB.1
    have vA := hA.2
    have vB := hB.2
    rw [v_dual, v_dual] at vA vB
    have nAB : A ≠ B := fun e => hne (e ▸ rfl)
    have sAB : A ⊔ B = Ω := by
      refine eq_of_le_v (sup_le hAΩ hBΩ) ?_
      have h1 : A ≠ A ⊔ B := fun e => nAB (eq_of_le_v (e ▸ le_sup_right : B ≤ A) (by omega)).symm
      have := v_lt_of_lt_of_le le_sup_left h1
      have := v_mono (sup_le hAΩ hBΩ)
      omega
    have mAB := Valuado.v_mod A B
    rw [sAB] at mAB
    -- `m` complemento de `A ⊓ B`: una recta; se toma su tercer punto
    obtain ⟨m, hom, hm, hs, hi⟩ := existe_complemento g (le_inf oA oB) (inf_le_left.trans hAΩ)
    have m1 := Valuado.v_mod (A ⊓ B) m
    rw [hs, hi] at m1
    have corta {X : α} (hKX : A ⊓ B ≤ X) (hX : X ≤ Ω) (vX : v X + 1 = v Ω) :
        Pto o (X ⊓ m) ∧ A ⊓ B ⊔ X ⊓ m = X := by
      have oX : o ≤ X := (le_inf oA oB).trans hKX
      have e : X ⊔ m = Ω := le_antisymm (sup_le hX hm) (hs ▸ sup_le_sup_right hKX m)
      have m2 := Valuado.v_mod X m
      rw [e] at m2
      refine ⟨⟨le_inf oX hom, by omega⟩, ?_⟩
      have := Valuado.modular m hKX
      rw [inf_comm X m, ← this, hs, inf_eq_right.2 hX]
    obtain ⟨pA, eA⟩ := corta inf_le_left hAΩ (by omega)
    obtain ⟨pB, eB⟩ := corta inf_le_right hBΩ (by omega)
    have nP : A ⊓ m ≠ B ⊓ m := fun e => nAB (eA.symm.trans ((congrArg (A ⊓ B ⊔ ·) e).trans eB))
    obtain ⟨C, hC, lC, cA, cB⟩ := t _ _ pA pB (inf_le_right.trans hm) (inf_le_right.trans hm) nP
    have Cm : C ≤ m := lC.trans (sup_le inf_le_right inf_le_right)
    have nCK : ¬ C ≤ A ⊓ B := fun h => by
      have := v_mono (le_inf h Cm); have := hC.2; omega
    obtain ⟨u, -⟩ := sube_uno (le_inf oA oB) hC nCK
    have hne' {X : α} (pX : Pto o (X ⊓ m)) (cX : C ≠ X ⊓ m) : A ⊓ B ⊔ C ≠ X := fun e =>
      cX (pto_eq hC pX (le_inf (e ▸ le_sup_right) Cm))
    refine ⟨toDual (A ⊓ B ⊔ C), ⟨sup_le (inf_le_left.trans hAΩ) (Cm.trans hm), ?_⟩, ?_, ?_, ?_⟩
    · rw [v_dual, v_dual]; omega
    · exact (le_sup_left : A ⊓ B ≤ A ⊓ B ⊔ C)
    · exact fun e => hne' pA cA (congrArg ofDual e)
    · exact fun e => hne' pB cB (congrArg ofDual e)

/-- **Mismo techo.** Dos ventanas `[o₁, Ω]`, `[o₂, Ω]` de altura ≥ 3 con un hiperplano común
`H` (`o₁, o₂ ≤ H`, `v H + 1 = v Ω`) tienen anillos isomorfos. -/
theorem mismo_techo {D₁ D₂ : Type u} [DivisionRing D₁] [DivisionRing D₂] {o₁ o₂ Ω H : α}
    {N₁ N₂ : ℕ} (c₁ : Coord D₁ N₁ o₁ Ω) (c₂ : Coord D₂ N₂ o₂ Ω) (k₁ : 3 ≤ N₁) (k₂ : 3 ≤ N₂)
    (a₁ : v Ω = v o₁ + N₁) (a₂ : v Ω = v o₂ + N₂) (h₁ : o₁ ≤ H) (h₂ : o₂ ≤ H) (hH : H ≤ Ω)
    (vH : v H + 1 = v Ω) : Nonempty (D₁ ≃+* D₂) := by
  have l₁ := h₁.trans hH
  have l₂ := h₂.trans hH
  obtain ⟨g₁, t₁⟩ := c₁.generada a₁
  obtain ⟨g₂, t₂⟩ := c₂.generada a₂
  obtain ⟨g₁, t₁⟩ := dual_ventana l₁ g₁ t₁
  obtain ⟨g₂, t₂⟩ := dual_ventana l₂ g₂ t₂
  have pH : Pto (toDual Ω) (toDual H) := ⟨hH, by rw [v_dual, v_dual]; omega⟩
  obtain ⟨g, t⟩ := union (α := αᵒᵈ) (o := toDual Ω) (Ω₁ := toDual o₁) (Ω₂ := toDual o₂)
    (p₁ := toDual H) (p₂ := toDual H) l₁ l₂ g₁ g₂ t₁ t₂ pH pH h₁ h₂ (.inl rfl)
  -- volver del dual
  have ho : o₁ ⊓ o₂ ≤ Ω := inf_le_left.trans l₁
  obtain ⟨g, t⟩ := dual_ventana (α := αᵒᵈ) (o := toDual Ω) (Ω := toDual (o₁ ⊓ o₂)) ho g t
  have hp {x y : α} : Pto (toDual (toDual x)) (toDual (toDual y)) ↔ Pto x y := by
    unfold Pto; rw [v_dual, v_dual, v_dual, v_dual, neg_neg, neg_neg]; exact Iff.rfl
  have g' : Generada (o₁ ⊓ o₂) Ω := fun y h1 h2 h3 => by
    obtain ⟨q, hq, h⟩ := g (toDual (toDual y)) h1 h2 h3
    exact ⟨ofDual (ofDual q), hp.1 hq, h⟩
  have t' : TresPuntos (o₁ ⊓ o₂) Ω := fun A B hA hB h1 h2 h3 => by
    obtain ⟨q, hq, h⟩ := t (toDual (toDual A)) (toDual (toDual B)) (hp.2 hA) (hp.2 hB) h1 h2 h3
    exact ⟨ofDual (ofDual q), hp.1 hq, h⟩
  have m₁ := v_mono (inf_le_left : o₁ ⊓ o₂ ≤ o₁)
  have m₂ := v_mono (inf_le_right : o₁ ⊓ o₂ ≤ o₂)
  by_cases h4 : v (o₁ ⊓ o₂) + 4 ≤ v Ω
  · obtain ⟨N, hN⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ v Ω - v (o₁ ⊓ o₂) by omega)
    obtain ⟨K, _, hK⟩ := coord_de_ventana ho (N := N) (by omega) (by omega) g' t'
    obtain ⟨M₁, q₁⟩ := hK.sub inf_le_left l₁ le_rfl
    obtain ⟨M₂, q₂⟩ := hK.sub inf_le_right l₂ le_rfl
    obtain ⟨f₁⟩ := c₁.unico q₁ k₁
    obtain ⟨f₂⟩ := c₂.unico q₂ k₂
    exact ⟨f₁.trans f₂.symm⟩
  · have e₁ : o₁ ⊓ o₂ = o₁ := eq_of_le_v inf_le_left (by omega)
    have e₂ : o₁ ⊓ o₂ = o₂ := eq_of_le_v inf_le_right (by omega)
    rw [e₁] at e₂
    subst e₂
    exact c₁.unico c₂ k₁

end AnillosFondos
