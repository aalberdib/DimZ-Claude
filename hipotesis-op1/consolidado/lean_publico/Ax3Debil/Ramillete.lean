import Ax3Debil.Equivalencia

/-!
# El Ax3.a entre niveles consecutivos no basta sin Ax4 ni sin Ax5

Modelo `Ram R`. Objetos: pares `(S, y)` con `S ⊆ ℕ` finito no vacío e `y ∈ ℤ^(ℕ)`; si `S` tiene dos
o más elementos se pide además `y ∈ R`. Orden: `S ⊆ S'` e `y ≤ y'`. Nivel: `|S| − 1 + deg y`.
Dos objetos tienen cota inferior común si y solo si `S ∩ S' ≠ ∅`.

* `R = {y ≥ 0}`: cumple Ax1, Ax2, Ax3.a entre niveles consecutivos, Ax3.b completa y Ax4; falla
  Ax3.a completa y, por el teorema principal, falla Ax5.
* `R = {y ≥ 0 o y ≤ 0}`: cumple Ax1, Ax2, Ax3.a entre niveles consecutivos, Ax3.b completa y Ax5;
  falla Ax3.a completa y, por el teorema principal, falla Ax4.

En los dos, el par que falla es `A = ({0}, 0)`, `B = ({0,1,2}, e₀)`: ningún `C` de nivel menor que
`2` cumple `B ≅ A ↑ C`. Todos los niveles enteros están ocupados (coordenadas negativas).
-/

set_option linter.style.show false
set_option linter.style.numericProjections false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace Dimz

open Conglomerado EstructuraConglomerado OrdenGrad LibreN

/-- Lo que se pide al conjunto `R`: contiene a `0`, es cerrado por ínfimos, todo vector tiene un
menor elemento de `R` encima (`cl`) y no tiene huecos. -/
class CondR (R : (ℕ →₀ ℤ) → Prop) where
  cl : (ℕ →₀ ℤ) → (ℕ →₀ ℤ)
  le_cl : ∀ v, v ≤ cl v
  cl_mem : ∀ v, R (cl v)
  cl_le : ∀ v w, R w → v ≤ w → cl v ≤ w
  inf_mem : ∀ v w, R v → R w → R (v ⊓ w)
  paso : ∀ v w, R v → R w → v ≤ w → v ≠ w → ∃ u, R u ∧ v ≤ u ∧ deg u = deg v + 1 ∧ u ≤ w

/-- Objetos de `Ram R`. -/
def Ram (R : (ℕ →₀ ℤ) → Prop) : Type :=
  {p : Finset ℕ × (ℕ →₀ ℤ) // p.1.Nonempty ∧ (2 ≤ p.1.card → R p.2)}

namespace Ram

variable {R : (ℕ →₀ ℤ) → Prop} [CondR R]

instance : PartialOrder (Ram R) :=
  inferInstanceAs (PartialOrder
    {p : Finset ℕ × (ℕ →₀ ℤ) // p.1.Nonempty ∧ (2 ≤ p.1.card → R p.2)})

theorem le_def (x y : Ram R) : x ≤ y ↔ x.1.1 ⊆ y.1.1 ∧ x.1.2 ≤ y.1.2 := Iff.rfl

theorem ext' {x y : Ram R} (h1 : x.1.1 = y.1.1) (h2 : x.1.2 = y.1.2) : x = y :=
  Subtype.ext (Prod.ext h1 h2)

/-- Rango. -/
noncomputable def rk (x : Ram R) : ℤ := (x.1.1.card : ℤ) - 1 + deg x.1.2

/-- El objeto `({i}, v)`. -/
def pt (i : ℕ) (v : ℕ →₀ ℤ) : Ram R :=
  ⟨({i}, v), Finset.singleton_nonempty i, fun h => by simp at h⟩

theorem rk_pt (i : ℕ) (v : ℕ →₀ ℤ) : rk (pt i v : Ram R) = deg v := by simp [rk, pt]

/-- Quitar un elemento de `S` cuando `S` tiene al menos dos. -/
def quita (x : Ram R) (i : ℕ) (h : 2 ≤ x.1.1.card) : Ram R :=
  ⟨(x.1.1.erase i, x.1.2), by
    rw [← Finset.card_pos]; have := Finset.pred_card_le_card_erase (s := x.1.1) (a := i); show 0 < (x.1.1.erase i).card; omega,
    fun _ => x.2.2 h⟩

theorem rk_quita (x : Ram R) {i : ℕ} (h : 2 ≤ x.1.1.card) (hi : i ∈ x.1.1) :
    rk (quita x i h) = rk x - 1 := by
  simp only [rk, quita, Finset.card_erase_of_mem hi]; omega

theorem quita_le (x : Ram R) (i : ℕ) (h : 2 ≤ x.1.1.card) : quita x i h ≤ x :=
  ⟨Finset.erase_subset _ _, le_rfl⟩

/-- Agregar un elemento nuevo a `S`, si `y ∈ R`. -/
def pone (x : Ram R) (j : ℕ) (h : R x.1.2) : Ram R :=
  ⟨(insert j x.1.1, x.1.2), Finset.insert_nonempty _ _, fun _ => h⟩

theorem rk_pone (x : Ram R) {j : ℕ} (h : R x.1.2) (hj : j ∉ x.1.1) :
    rk (pone x j h) = rk x + 1 := by
  simp only [rk, pone, Finset.card_insert_of_notMem hj]; push_cast; ring

theorem le_pone (x : Ram R) (j : ℕ) (h : R x.1.2) : x ≤ pone x j h :=
  ⟨Finset.subset_insert _ _, le_rfl⟩

/-- Cambiar `y` cuando `S` tiene un solo elemento. -/
def pon (x : Ram R) (v : ℕ →₀ ℤ) (h : R v ∨ x.1.1.card < 2) : Ram R :=
  ⟨(x.1.1, v), x.2.1, fun h2 => h.resolve_right (by show ¬ x.1.1.card < 2; have : 2 ≤ x.1.1.card := h2; omega)⟩

theorem rk_pon (x : Ram R) (v : ℕ →₀ ℤ) (h : R v ∨ x.1.1.card < 2) :
    rk (pon x v h) = rk x + (deg v - deg x.1.2) := by simp only [rk, pon]; ring

theorem mono' (a b : Ram R) (h : a < b) : rk a < rk b := by
  obtain ⟨h1, h2⟩ := (le_def _ _).1 h.le
  have c1 := Finset.card_le_card h1
  have c2 := deg_mono h2
  by_contra hc
  simp only [rk] at hc
  exact h.ne (ext' (Finset.eq_of_subset_of_card_le h1 (by omega)) (eq_of_le_of_deg h2 (by omega)))

theorem inter' (a b : Ram R) (h : a < b) : ∃ c : Ram R, a ≤ c ∧ rk c = rk a + 1 ∧ c ≤ b := by
  obtain ⟨h1, h2⟩ := (le_def _ _).1 h.le
  by_cases hy : a.1.2 = b.1.2
  · have hS : ¬ b.1.1 ⊆ a.1.1 := fun h' => h.ne (ext' (Finset.Subset.antisymm h1 h') hy)
    obtain ⟨j, hj, hj'⟩ := Finset.not_subset.1 hS
    have hc : a.1.1.card < b.1.1.card := Finset.card_lt_card ⟨h1, hS⟩
    have ha := Finset.card_pos.2 a.2.1
    have hR : R a.1.2 := by rw [hy]; exact b.2.2 (by omega)
    exact ⟨pone a j hR, le_pone _ _ _, rk_pone _ _ hj',
      Finset.insert_subset hj h1, h2⟩
  · by_cases hc : 2 ≤ a.1.1.card
    · obtain ⟨u, hu, h3, h4, h5⟩ := CondR.paso _ _ (a.2.2 hc)
        (b.2.2 (hc.trans (Finset.card_le_card h1))) h2 hy
      exact ⟨pon a u (Or.inl hu), ⟨subset_rfl, h3⟩, by rw [rk_pon, h4]; ring, h1, h5⟩
    · obtain ⟨i, hi⟩ := exists_lt_of_le_of_ne h2 hy
      exact ⟨pon a (a.1.2 + e i) (Or.inr (by omega)), ⟨subset_rfl, le_add_e _ _⟩,
        by rw [rk_pon, deg_add_e]; ring, h1, le_add_single h2 hi⟩

theorem nuevo (S : Finset ℕ) : ∃ j, j ∉ S := Infinite.exists_notMem_finset S

noncomputable instance : OrdenGrad (Ram R) where
  r := rk
  ne := ⟨pt 0 0⟩
  mono := mono'
  inter := inter'
  arriba a := by
    by_cases hc : 2 ≤ a.1.1.card
    · obtain ⟨j, hj⟩ := nuevo a.1.1
      exact ⟨pone a j (a.2.2 hc), le_pone _ _ _, rk_pone _ _ hj⟩
    · exact ⟨pon a (a.1.2 + e 0) (Or.inr (by omega)), ⟨subset_rfl, le_add_e _ _⟩,
        by rw [rk_pon, deg_add_e]; ring⟩
  abajo a := by
    by_cases hc : 2 ≤ a.1.1.card
    · obtain ⟨i, hi⟩ := a.2.1
      exact ⟨quita a i hc, quita_le _ _ _, rk_quita _ hc hi⟩
    · exact ⟨pon a (a.1.2 - e 0) (Or.inr (by omega)), ⟨subset_rfl, sub_e_le _ _⟩,
        by rw [rk_pon, deg_sub_e]; ring⟩
  noarriba a := by
    obtain ⟨j, hj⟩ := nuevo a.1.1
    refine ⟨pt j (Finsupp.single 0 (rk a + 1)), by rw [rk_pt, deg_single], fun h => ?_⟩
    obtain ⟨i, hi⟩ := a.2.1
    have := h.1 hi
    simp only [pt, Finset.mem_singleton] at this
    exact hj (this ▸ hi)
  noabajo a := by
    obtain ⟨j, hj⟩ := nuevo a.1.1
    refine ⟨pt j (Finsupp.single 0 (rk a - 1)), by rw [rk_pt, deg_single], fun h => ?_⟩
    exact hj (h.1 (by simp [pt]))
  sep a a' _ h := by
    by_cases hc : 2 ≤ a.1.1.card
    · obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.1 (show 1 < a.1.1.card by omega)
      have h1 := h _ (quita_le a i hc) (rk_quita _ hc hi)
      have h2 := h _ (quita_le a j hc) (rk_quita _ hc hj)
      refine ⟨fun k hk => ?_, h1.2⟩
      by_cases hki : k = i
      · subst hki; exact h2.1 (Finset.mem_erase.2 ⟨hij, hk⟩)
      · exact h1.1 (Finset.mem_erase.2 ⟨hki, hk⟩)
    · have h1 := h (pon a (a.1.2 - e 0) (Or.inr (by omega))) ⟨subset_rfl, sub_e_le _ _⟩
        (by rw [rk_pon, deg_sub_e]; ring)
      have h2 := h (pon a (a.1.2 - e 1) (Or.inr (by omega))) ⟨subset_rfl, sub_e_le _ _⟩
        (by rw [rk_pon, deg_sub_e]; ring)
      exact ⟨h1.1, sep01 h1.2 h2.2⟩

theorem delta_rk (x : Ram R) : δ x = rk x := rfl

/-! ### Supremos e ínfimos -/

open Classical in
noncomputable def sup (x y : Ram R) : Ram R :=
  ⟨(x.1.1 ∪ y.1.1, if 2 ≤ (x.1.1 ∪ y.1.1).card then CondR.cl R (x.1.2 ⊔ y.1.2)
      else x.1.2 ⊔ y.1.2), x.2.1.mono Finset.subset_union_left, fun h => by
    have h' : 2 ≤ (x.1.1 ∪ y.1.1).card := h
    simp only [h', if_true]; exact CondR.cl_mem _⟩

theorem sup_spec (x y : Ram R) : EsSupU (sup x y) x y := by
  rw [esSupU_iff]
  have hle : x.1.2 ⊔ y.1.2 ≤ (sup x y).1.2 := by
    simp only [sup]; split_ifs
    · exact CondR.le_cl _
    · exact le_rfl
  refine ⟨⟨Finset.subset_union_left, le_sup_left.trans hle⟩,
    ⟨Finset.subset_union_right, le_sup_right.trans hle⟩, fun X h1 h2 => ?_⟩
  have hs : x.1.1 ∪ y.1.1 ⊆ X.1.1 := Finset.union_subset h1.1 h2.1
  refine ⟨hs, ?_⟩
  simp only [sup]; split_ifs with hc
  · exact CondR.cl_le _ _ (X.2.2 (hc.trans (Finset.card_le_card hs))) (sup_le h1.2 h2.2)
  · exact sup_le h1.2 h2.2

noncomputable def inf (x y : Ram R) (h : (x.1.1 ∩ y.1.1).Nonempty) : Ram R :=
  ⟨(x.1.1 ∩ y.1.1, x.1.2 ⊓ y.1.2), h, fun hc => CondR.inf_mem _ _
    (x.2.2 (hc.trans (Finset.card_le_card Finset.inter_subset_left)))
    (y.2.2 (hc.trans (Finset.card_le_card Finset.inter_subset_right)))⟩

theorem inf_spec (x y : Ram R) (h : (x.1.1 ∩ y.1.1).Nonempty) : EsInfU (inf x y h) x y := by
  rw [esInfU_iff]
  exact ⟨⟨Finset.inter_subset_left, inf_le_left⟩, ⟨Finset.inter_subset_right, inf_le_right⟩,
    fun X h1 h2 => ⟨Finset.subset_inter h1.1 h2.1, le_inf h1.2 h2.2⟩⟩

theorem mEx_iff (x y : Ram R) : mExiste x y ↔ (x.1.1 ∩ y.1.1).Nonempty := by
  constructor
  · intro h
    obtain ⟨z, h1, h2⟩ := (mExiste_iff x y).1 h
    exact z.2.1.mono (Finset.subset_inter h1.1 h2.1)
  · intro h
    have := (esInfU_iff _ _ _).1 (inf_spec x y h)
    exact (mExiste_iff x y).2 ⟨_, this.1, this.2.1⟩

instance : Ax2O (Ram R) :=
  ax2O_of (fun A B => ⟨_, sup_spec A B⟩) (fun A B h => ⟨_, inf_spec A B ((mEx_iff A B).1 h)⟩)

/-! ### Ax3 -/

theorem fresco2 (v w : ℕ →₀ ℤ) : ∃ p, v p = w p := by
  obtain ⟨p, -, h1, h2⟩ := fresco v w; exact ⟨p, by omega⟩

theorem ram_a1 : Ax3aUno (Ram R) := by
  intro A B hlt hAB
  rw [u_iff] at hAB
  by_cases hc : 2 ≤ B.1.1.card
  · obtain ⟨i, hi⟩ := A.2.1
    refine ⟨quita B i hc, rk_quita _ hc (hAB.1 hi), (u_iff _ _).2 (quita_le _ _ _),
      fun X h1 h2 => ?_⟩
    rw [u_iff] at h1 h2 ⊢
    refine ⟨fun k hk => ?_, h2.2⟩
    by_cases hki : k = i
    · subst hki; exact h1.1 hi
    · exact h2.1 (Finset.mem_erase.2 ⟨hki, hk⟩)
  · obtain ⟨p, hp⟩ := fresco2 A.1.2 B.1.2
    refine ⟨pon B (B.1.2 - e p) (Or.inr (by omega)), ?_, (u_iff _ _).2 ⟨subset_rfl, sub_e_le _ _⟩,
      fun X h1 h2 => ?_⟩
    · show rk _ = rk B - 1
      rw [rk_pon, deg_sub_e]; ring
    · rw [u_iff] at h1 h2 ⊢
      refine ⟨h2.1, (le_iff _ _).2 fun j => ?_⟩
      have a1 := (le_iff _ _).1 h1.2 j
      have a2 := (le_iff _ _).1 h2.2 j
      simp only [pon, Finsupp.sub_apply, e, single_ap] at a2
      by_cases hj : j = p
      · subst hj; omega
      · simp only [hj, ite_false] at a2; omega

theorem ram_b : Ax3b (Ram R) := by
  refine ax3b_de_uno fun A B hlt hAB => ?_
  rw [u_iff] at hAB
  by_cases hc : 2 ≤ A.1.1.card
  · obtain ⟨j, hj⟩ := nuevo B.1.1
    refine ⟨pone A j (A.2.2 hc), rk_pone _ _ fun h => hj (hAB.1 h), (u_iff _ _).2 (le_pone _ _ _),
      fun X h1 h2 => ?_⟩
    rw [u_iff] at h1 h2 ⊢
    refine ⟨fun k hk => ?_, h2.2⟩
    rcases Finset.mem_insert.1 (h2.1 hk) with h | h
    · subst h; exact absurd (h1.1 hk) hj
    · exact h
  · obtain ⟨p, hp⟩ := fresco2 A.1.2 B.1.2
    refine ⟨pon A (A.1.2 + e p) (Or.inr (by omega)), ?_, (u_iff _ _).2 ⟨subset_rfl, le_add_e _ _⟩,
      fun X h1 h2 => ?_⟩
    · show rk _ = rk A + 1
      rw [rk_pon, deg_add_e]; ring
    · rw [u_iff] at h1 h2 ⊢
      refine ⟨h2.1, (le_iff _ _).2 fun j => ?_⟩
      have a1 := (le_iff _ _).1 h1.2 j
      have a2 := (le_iff _ _).1 h2.2 j
      simp only [pon, Finsupp.add_apply, e, single_ap] at a2
      by_cases hj : j = p
      · subst hj; omega
      · simp only [hj, ite_false] at a2; omega

/-- El objeto `({0,1,2}, e₀)`. -/
noncomputable def tres (h0 : R (e 0)) : Ram R := ⟨({0, 1, 2}, e 0), by simp, fun _ => h0⟩

/-- El par que falla: `A = ({0}, 0)` y `B = ({0,1,2}, e₀)`, de niveles `0` y `3`. Si la única
`y ∈ R` con `y ≤ e₀ ≤ cl(0 ⊔ y)` es `e₀`, ningún `C` de nivel menor que `2` cumple `B ≅ A ↑ C`. -/
theorem ram_falla (h0 : R (e 0))
    (hR : ∀ y, R y → y ≤ e 0 → e 0 ≤ CondR.cl R (0 ⊔ y) → y = e 0) {z : ℤ} (hz : z < 2) :
    ∃ A B : Ram R, δ A = 0 ∧ δ B = 3 ∧ A ≤ᵤ B ∧
      ¬ ∃ C, δ C = z ∧ C ≤ᵤ B ∧ ∀ X, A ≤ᵤ X → C ≤ᵤ X → B ≤ᵤ X := by
  refine ⟨pt 0 0, tres h0, ?_, ?_, ?_, ?_⟩
  · show rk _ = 0; rw [rk_pt, map_zero]
  · show ((({0, 1, 2} : Finset ℕ).card : ℤ) - 1 + deg (e 0)) = 3
    rw [deg_single]; rfl
  · rw [u_iff]
    refine ⟨by simp [pt, tres], (le_iff _ _).2 fun j => ?_⟩
    simp only [pt, tres, e, single_ap, Finsupp.coe_zero, Pi.zero_apply]; split_ifs <;> omega
  · rintro ⟨C, hC, hCB, hX⟩
    rw [u_iff] at hCB
    have hS := sup_spec (pt 0 0 : Ram R) C
    have hB := (u_iff _ _).1 (hX _ hS.1 hS.2.1)
    have h1 : 1 ∈ C.1.1 := by
      have := hB.1 (show 1 ∈ ({0, 1, 2} : Finset ℕ) by simp)
      simpa [sup, pt] using this
    have h2 : 2 ∈ C.1.1 := by
      have := hB.1 (show 2 ∈ ({0, 1, 2} : Finset ℕ) by simp)
      simpa [sup, pt] using this
    have hc : 2 ≤ C.1.1.card := by
      have := Finset.card_le_card (show ({1, 2} : Finset ℕ) ⊆ C.1.1 by
        intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl <;> assumption)
      simpa using this
    have hc' : 2 ≤ ((pt 0 0 : Ram R).1.1 ∪ C.1.1).card :=
      hc.trans (Finset.card_le_card Finset.subset_union_right)
    have hy := hB.2
    simp only [sup, hc', if_true] at hy
    have hCe := hR C.1.2 (C.2.2 hc) hCB.2 hy
    have hC' : (C.1.1.card : ℤ) - 1 + deg C.1.2 = z := hC
    rw [hCe, deg_single] at hC'
    omega

end Ram

/-! ## Los dos conjuntos `R` -/

/-- `y ≥ 0`. -/
def RPos (y : ℕ →₀ ℤ) : Prop := 0 ≤ y
/-- `y` comparable con `0`. -/
def RComp (y : ℕ →₀ ℤ) : Prop := 0 ≤ y ∨ y ≤ 0

noncomputable instance : CondR RPos where
  cl v := v ⊔ 0
  le_cl _ := le_sup_left
  cl_mem _ := le_sup_right
  cl_le _ _ hw h := sup_le h hw
  inf_mem _ _ h1 h2 := le_inf h1 h2
  paso v w hv _ h hne := by
    obtain ⟨i, hi⟩ := exists_lt_of_le_of_ne h hne
    exact ⟨v + e i, le_trans hv (le_add_e _ _), le_add_e _ _, deg_add_e _ _, le_add_single h hi⟩

open Classical in
noncomputable instance : CondR RComp where
  cl v := if v ≤ 0 then v else v ⊔ 0
  le_cl v := by split_ifs; exacts [le_rfl, le_sup_left]
  cl_mem v := by split_ifs with h; exacts [Or.inr h, Or.inl le_sup_right]
  cl_le v w hw h := by
    split_ifs with hv
    · exact h
    · rcases hw with hw | hw
      · exact sup_le h hw
      · exact absurd (h.trans hw) hv
  inf_mem v w h1 h2 := by
    rcases h1 with h1 | h1
    · rcases h2 with h2 | h2
      · exact Or.inl (le_inf h1 h2)
      · exact Or.inr (inf_le_right.trans h2)
    · exact Or.inr (inf_le_left.trans h1)
  paso v w hv hw h hne := by
    by_cases h0 : 0 ≤ v
    · obtain ⟨i, hi⟩ := exists_lt_of_le_of_ne h hne
      exact ⟨v + e i, Or.inl (le_trans h0 (le_add_e _ _)), le_add_e _ _, deg_add_e _ _,
        le_add_single h hi⟩
    · have hv' := hv.resolve_left h0
      rcases hw with hw | hw
      · obtain ⟨i, hi⟩ := exists_lt_of_le_of_ne hv' fun e' => h0 e'.ge
        exact ⟨v + e i, Or.inr (le_add_single hv' hi), le_add_e _ _, deg_add_e _ _,
          le_add_single h (lt_of_lt_of_le hi ((le_iff _ _).1 hw i))⟩
      · obtain ⟨i, hi⟩ := exists_lt_of_le_of_ne h hne
        exact ⟨v + e i, Or.inr ((le_add_single h hi).trans hw), le_add_e _ _, deg_add_e _ _,
          le_add_single h hi⟩

theorem e0_nonneg : (0 : ℕ →₀ ℤ) ≤ e 0 := by
  rw [le_iff]; intro j; simp only [e, single_ap, Finsupp.coe_zero, Pi.zero_apply]
  split_ifs <;> omega

theorem e0_not_le : ¬ e 0 ≤ (0 : ℕ →₀ ℤ) := fun h => by
  have := (le_iff _ _).1 h 0; simp [e, single_ap] at this

theorem ramPos_falla : ¬ Ax3a (Ram RPos) := by
  intro h
  obtain ⟨A, B, hA, hB, hAB, hno⟩ := Ram.ram_falla (R := RPos) e0_nonneg
    (fun y hy h1 h2 => by
      have hy' : (0 : ℕ →₀ ℤ) ≤ y := hy
      have h2' : e 0 ≤ (0 ⊔ y) ⊔ 0 := h2
      rw [sup_eq_right.2 hy', sup_eq_left.2 hy'] at h2'
      exact le_antisymm h1 h2') (z := 0) (by norm_num)
  exact hno (h A B (by omega) hAB 0 (by omega))

theorem ramComp_falla : ¬ Ax3a (Ram RComp) := by
  classical
  intro h
  obtain ⟨A, B, hA, hB, hAB, hno⟩ := Ram.ram_falla (R := RComp) (Or.inl e0_nonneg)
    (fun y hy h1 h2 => by
      have h2' : e 0 ≤ if 0 ⊔ y ≤ 0 then 0 ⊔ y else (0 ⊔ y) ⊔ 0 := by convert h2
      rcases hy with hy | hy
      · rw [sup_eq_right.2 hy, sup_eq_left.2 hy, ite_self] at h2'
        exact le_antisymm h1 h2'
      · rw [sup_eq_left.2 hy, sup_idem, ite_self] at h2'
        exact absurd h2' e0_not_le) (z := 0) (by norm_num)
  exact hno (h A B (by omega) hAB 0 (by omega))

/-- Ax4 en `Ram RPos`: si `S ∩ S' ≠ ∅` y `S ∪ S'` tiene dos o más elementos, uno de los dos vectores
ya es `≥ 0`, y el supremo es el supremo coordenada a coordenada. -/
instance ramPos_modular : ModularO (Ram RPos) where
  modular A B hm := by
    have hne := (Ram.mEx_iff A B).1 hm
    rw [MValO_of_sup (Ram.sup_spec A B), mVal_of_inf (Ram.inf_spec A B hne)]
    have hy : (Ram.sup A B).1.2 = A.1.2 ⊔ B.1.2 := by
      simp only [Ram.sup]
      split_ifs with hc
      · show (A.1.2 ⊔ B.1.2) ⊔ 0 = A.1.2 ⊔ B.1.2
        rw [sup_eq_left]
        have hcard := Finset.card_union_add_card_inter A.1.1 B.1.1
        by_cases hA : 2 ≤ A.1.1.card
        · exact le_trans (A.2.2 hA) le_sup_left
        by_cases hB : 2 ≤ B.1.1.card
        · exact le_trans (B.2.2 hB) le_sup_right
        have := Finset.card_pos.2 hne
        omega
      · rfl
    have hcard := Finset.card_union_add_card_inter A.1.1 B.1.1
    have hdeg := deg_sup_add_inf A.1.2 B.1.2
    show ((A.1.1 ∪ B.1.1).card : ℤ) - 1 + deg (Ram.sup A B).1.2 =
      ((A.1.1.card : ℤ) - 1 + deg A.1.2) + ((B.1.1.card : ℤ) - 1 + deg B.1.2) -
        (((A.1.1 ∩ B.1.1).card : ℤ) - 1 + deg (A.1.2 ⊓ B.1.2))
    rw [hy]; omega

/-- Ax5 en `Ram RComp`: debajo de un par sin cota inferior común están `({i}, v)` y `({j}, v)` con
`v ≤ 0`, que son no secantes porque `({i,j}, v)` es un objeto. -/
theorem ramComp_ax5 : Ax5i (Ram RComp) := by
  classical
  intro A B hn
  have hdis : ∀ k, k ∈ A.1.1 → k ∈ B.1.1 → False := fun k h1 h2 =>
    hn ((Ram.mEx_iff A B).2 ⟨k, Finset.mem_inter.2 ⟨h1, h2⟩⟩)
  obtain ⟨i, hi⟩ := A.2.1
  obtain ⟨j, hj⟩ := B.2.1
  have hij : i ≠ j := fun h => hdis i hi (h ▸ hj)
  set v : ℕ →₀ ℤ := (A.1.2 ⊓ B.1.2) ⊓ 0 with hv
  have hv0 : v ≤ 0 := inf_le_right
  refine ⟨deg v, Ram.pt i v, Ram.pt j v, (u_iff _ _).2 ⟨by simpa [Ram.pt] using hi,
    inf_le_left.trans inf_le_left⟩, (u_iff _ _).2 ⟨by simpa [Ram.pt] using hj,
    inf_le_left.trans inf_le_right⟩, ⟨?_, Or.inr ⟨?_, ?_⟩⟩, Ram.rk_pt i v⟩
  · show Ram.rk _ = Ram.rk _; rw [Ram.rk_pt, Ram.rk_pt]
  · rw [Ram.mEx_iff]; rintro ⟨k, hk⟩
    simp only [Ram.pt, Finset.mem_inter, Finset.mem_singleton] at hk
    exact hij (hk.1.symm.trans hk.2)
  · rw [MValO_of_sup (Ram.sup_spec _ _)]
    show Ram.rk _ = Ram.rk _ + 1
    rw [Ram.rk_pt]
    have hcard : (({i} : Finset ℕ) ∪ {j}).card = 2 := by
      rw [← Finset.insert_eq, Finset.card_pair hij]
    simp only [Ram.rk, Ram.sup, Ram.pt, hcard, le_refl, if_true, sup_idem]
    have : CondR.cl RComp v = v := by
      show (if v ≤ 0 then v else v ⊔ 0) = v
      rw [if_pos hv0]
    rw [this]; push_cast; ring

/-- **Sin Ax5 no basta.** `Ram RPos` cumple Ax1, Ax2, Ax3.a entre niveles consecutivos, Ax3.b
completa y Ax4; falla Ax3.a completa y falla Ax5. -/
theorem sin_ax5_no_basta : Ax1 (Ram RPos) ∧ Ax2O (Ram RPos) ∧ Ax3aUno (Ram RPos) ∧
    Ax3b (Ram RPos) ∧ ModularO (Ram RPos) ∧ ¬ Ax3a (Ram RPos) ∧ ¬ Ax5i (Ram RPos) :=
  ⟨inferInstance, inferInstance, Ram.ram_a1, Ram.ram_b, inferInstance, ramPos_falla,
    fun h => ramPos_falla (ax3a_de_uno h Ram.ram_a1)⟩

/-- **Sin Ax4 no basta.** `Ram RComp` cumple Ax1, Ax2, Ax3.a entre niveles consecutivos, Ax3.b
completa y Ax5; falla Ax3.a completa y falla Ax4. -/
theorem sin_ax4_no_basta : Ax1 (Ram RComp) ∧ Ax2O (Ram RComp) ∧ Ax3aUno (Ram RComp) ∧
    Ax3b (Ram RComp) ∧ Ax5i (Ram RComp) ∧ ¬ Ax3a (Ram RComp) ∧ ¬ ModularO (Ram RComp) :=
  ⟨inferInstance, inferInstance, Ram.ram_a1, Ram.ram_b, ramComp_ax5, ramComp_falla,
    fun _ => ramComp_falla (ax3a_de_uno ramComp_ax5 Ram.ram_a1)⟩

end Dimz
