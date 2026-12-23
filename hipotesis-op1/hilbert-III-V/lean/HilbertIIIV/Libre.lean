import HilbertIIIV.DesarguesPlano

/-!
# Puntos genéricos en un plano: de «muchos puntos por recta» a la elección libre

La construcción algebraica (traslaciones, homotecias, anillo) elige puntos auxiliares
genéricos: un punto afín del plano `π` que no esté en ninguna de unas pocas rectas dadas.
Aquí se prueba que basta con que **toda recta de `π` tenga al menos `k + 2` puntos** para
esquivar `k` objetos; en particular, si las rectas son infinitas, se esquiva cualquier lista
finita. Todo es relativo al fondo `o`, así que vale en cualquier nivel (también negativo).
-/

namespace HilbertIIIV

open Resto Resto.Valuado Orden

variable {α : Type*} [Lattice α] [Valuado α]

/-- Toda recta del plano `π` (sobre `o`) tiene al menos `n` puntos. -/
def Puntos (o π : α) (n : ℕ) : Prop :=
  ∀ ℓ, Rec o ℓ → ℓ ≤ π → ∃ S : Finset α, n ≤ S.card ∧ ∀ x ∈ S, Pto o x ∧ x ≤ ℓ

theorem Puntos.mono {o π : α} {m n : ℕ} (h : Puntos o π n) (hmn : m ≤ n) : Puntos o π m :=
  fun ℓ hℓ hℓπ => (h ℓ hℓ hℓπ).imp fun _ hS => ⟨hmn.trans hS.1, hS.2⟩

/-- Las rectas de `π` son infinitas. -/
def Infinitas (o π : α) : Prop := ∀ n, Puntos o π n

omit [Lattice α] [Valuado α] in
/-- Palomar: si cada `l` de la lista «toma» a lo sumo un elemento de `S` y la lista es más
corta que `S`, algún elemento de `S` no es tomado por ninguno. -/
theorem palomar {β : Type*} (S : Finset α) (L : List β) (R : α → β → Prop)
    (h1 : ∀ l ∈ L, ∀ a ∈ S, ∀ b ∈ S, R a l → R b l → a = b) (hc : L.length < S.card) :
    ∃ x ∈ S, ∀ l ∈ L, ¬ R x l := by
  classical
  by_contra hno
  push Not at hno
  have hsub : S ⊆ L.toFinset.biUnion (fun l => S.filter (fun x => R x l)) := by
    intro x hx
    obtain ⟨l, hl, hxl⟩ := hno x hx
    simp only [Finset.mem_biUnion, Finset.mem_filter, List.mem_toFinset]
    exact ⟨l, hl, hx, hxl⟩
  have h0 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have h2 : ∑ l ∈ L.toFinset, (S.filter (fun x => R x l)).card ≤ ∑ _l ∈ L.toFinset, 1 :=
    Finset.sum_le_sum (fun l hl => Finset.card_le_one.2 (fun a ha b hb => by
      simp only [Finset.mem_filter] at ha hb
      exact h1 l (List.mem_toFinset.1 hl) a ha.1 b hb.1 ha.2 hb.2))
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at h2
  have h3 := L.toFinset_card_le
  omega

/-- **Elección libre desde el número de puntos.** Si `π` tiene un punto afín y toda recta de
`π` tiene al menos `k + 2` puntos, entonces para cualquier lista de `k` objetos que no
contienen a `π` hay un punto afín fuera de todos ellos. -/
theorem libre_de_puntos {o π h : α} (hπ : Pla o π) (hh : Rec o h) (hhπ : h ≤ π)
    (hA : ∃ P, Afin o π h P) (L : List α) (hN : Puntos o π (L.length + 2))
    (hL : ∀ l ∈ L, ¬ π ≤ l) : ∃ Z, Afin o π h Z ∧ ∀ l ∈ L, ¬ Z ≤ l := by
  classical
  obtain ⟨P, hPp, hPπ, hPh⟩ := hA
  have hπeq : h ⊔ P = π :=
    eq_of_le_v (sup_le hhπ hPπ) (by rw [(plano_recta_punto hh hPp hPh).2, hπ.2])
  obtain ⟨Sh, hSh, hSh'⟩ := hN h hh hhπ
  -- una recta por `P` que no esté contenida en ningún objeto de la lista
  obtain ⟨R, hRS, hRL⟩ := palomar Sh L (fun R l => P ⊔ R ≤ l)
    (fun l hl a ha b hb hal hbl => by
      by_contra hab
      have e := sup_eq_rec hh (hSh' a ha).1 (hSh' b hb).1 (hSh' a ha).2 (hSh' b hb).2 hab
      apply hL l hl
      rw [← hπeq]
      exact sup_le (e ▸ sup_le (le_sup_right.trans hal) (le_sup_right.trans hbl))
        (le_sup_left.trans hal))
    (by omega)
  obtain ⟨hRp, hRh⟩ := hSh' R hRS
  have hPR : P ≠ R := fun e => hPh (e ▸ hRh)
  have rm := (pto_inf hPp hRp hPR).2
  have hmπ : P ⊔ R ≤ π := sup_le hPπ (hRh.trans hhπ)
  have hmh : ¬ P ⊔ R ≤ h := fun e => hPh (le_sup_left.trans e)
  obtain ⟨Sm, hSm, hSm'⟩ := hN (P ⊔ R) rm hmπ
  have hno : ∀ l ∈ h :: L, ¬ P ⊔ R ≤ l := by
    intro l hl
    rcases List.mem_cons.1 hl with e | e
    · exact e ▸ hmh
    · exact hRL l e
  obtain ⟨Z, hZS, hZL⟩ := palomar Sm (h :: L) (fun x l => x ≤ l)
    (fun l hl a ha b hb hal hbl => by
      by_contra hab
      have e := sup_eq_rec rm (hSm' a ha).1 (hSm' b hb).1 (hSm' a ha).2 (hSm' b hb).2 hab
      exact hno l hl (e ▸ sup_le hal hbl))
    (by simp only [List.length_cons]; omega)
  obtain ⟨hZp, hZm⟩ := hSm' Z hZS
  refine ⟨Z, ⟨hZp, hZm.trans hmπ, hZL h (List.mem_cons_self ..)⟩, fun l hl => ?_⟩
  exact hZL l (List.mem_cons_of_mem _ hl)

/-- Con rectas infinitas se esquiva cualquier lista finita: es la hipótesis original
«el plano no es unión de finitas rectas». -/
theorem libre_de_infinitas {o π h : α} (hπ : Pla o π) (hh : Rec o h) (hhπ : h ≤ π)
    (hA : ∃ P, Afin o π h P) (hI : Infinitas o π) (L : List α)
    (hL : ∀ l ∈ L, ¬ π ≤ l) : ∃ Z, Afin o π h Z ∧ ∀ l ∈ L, ¬ Z ≤ l :=
  libre_de_puntos hπ hh hhπ hA L (hI _) hL

end HilbertIIIV
