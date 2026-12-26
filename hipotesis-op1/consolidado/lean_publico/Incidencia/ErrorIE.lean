import Resto.DistMinima

/-!
# La inclusión-exclusión con su término de error exacto

En todo retículo con valuación, sin distributividad:
`v(⋁ f) = IE f − Err f`, donde `Err` es una suma alternada de defectos `D`. El error puede tener
cualquier signo desde cuatro objetos.
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false
set_option linter.deprecated false

namespace Resto
namespace ErrorIE

open Valuado Finset

variable {α : Type*} [Lattice α] [Valuado α]

/-- `B ⊓ ⋀_J f` (y `B` si `J = ∅`). -/
noncomputable def cor (f : ℕ → α) (B : α) (J : Finset ℕ) : α :=
  if h : J.Nonempty then B ⊓ J.inf' h f else B

theorem cor_empty (f : ℕ → α) (B : α) : cor f B ∅ = B := dif_neg Finset.not_nonempty_empty

theorem cor_insert (f : ℕ → α) (B : α) (J : Finset ℕ) (a : ℕ) :
    cor f B (insert a J) = cor f (B ⊓ f a) J := by
  rw [cor, dif_pos (insert_nonempty a J)]
  rcases J.eq_empty_or_nonempty with rfl | h
  · rw [cor_empty]; simp
  · rw [cor, dif_pos h, inf'_insert (H := h), inf_assoc]

/-- Los índices `i < n` con `i + 1` menor que todo elemento de `J`. -/
def antes (n : ℕ) (J : Finset ℕ) : Finset ℕ := (range n).filter fun i => ∀ k ∈ J, i + 1 < k

/-- Suma de defectos que acompaña a `J` cortado con `B`. -/
noncomputable def sD (f : ℕ → α) (B : α) (n : ℕ) (J : Finset ℕ) : ℤ :=
  ∑ i ∈ antes n J, D (cor f B J) (supHasta f i) (f (i + 1))

/-- Error del corte `B ⊓ (f 0 ⊔ ⋯ ⊔ f n)`. -/
noncomputable def errC (f : ℕ → α) (n : ℕ) (B : α) : ℤ :=
  ∑ J ∈ (range (n + 1)).powerset, (-1) ^ J.card * sD f B n J

theorem antes_insert {n : ℕ} {J : Finset ℕ} (_hJ : J ⊆ range (n + 1)) :
    antes (n + 1) (insert (n + 1) J) = antes n J := by
  ext i
  simp only [antes, mem_filter, mem_range, mem_insert, forall_eq_or_imp]
  constructor
  · rintro ⟨-, h1, h2⟩; exact ⟨by omega, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨by omega, by omega, h2⟩

theorem antes_succ {n : ℕ} {J : Finset ℕ} (hJ : J ⊆ range (n + 2)) (hne : J.Nonempty) :
    antes (n + 1) J = antes n J := by
  obtain ⟨k, hk⟩ := hne
  ext i
  simp only [antes, mem_filter, mem_range]
  constructor
  · rintro ⟨h1, h2⟩
    have := h2 k hk
    have := mem_range.1 (hJ hk)
    exact ⟨by omega, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩

theorem sD_empty (f : ℕ → α) (B : α) (n : ℕ) :
    sD f B n ∅ = ∑ i ∈ range n, D B (supHasta f i) (f (i + 1)) := by
  simp [sD, antes, cor_empty]

theorem errC_succ (f : ℕ → α) (n : ℕ) (B : α) :
    errC f (n + 1) B =
      errC f n B - errC f n (B ⊓ f (n + 1)) + D B (supHasta f n) (f (n + 1)) := by
  unfold errC
  rw [range_add_one, sum_powerset_insert notMem_range_self]
  have h1 : ∑ J ∈ (range (n + 1)).powerset, (-1 : ℤ) ^ J.card * sD f B (n + 1) J =
      ∑ J ∈ (range (n + 1)).powerset, (-1 : ℤ) ^ J.card * sD f B n J +
        D B (supHasta f n) (f (n + 1)) := by
    rw [← add_sum_erase _ _ (empty_mem_powerset (range (n + 1))),
      ← add_sum_erase (range (n + 1)).powerset (fun J => (-1 : ℤ) ^ J.card * sD f B n J)
        (empty_mem_powerset (range (n + 1)))]
    have : ∑ J ∈ (range (n + 1)).powerset.erase ∅, (-1 : ℤ) ^ J.card * sD f B (n + 1) J =
        ∑ J ∈ (range (n + 1)).powerset.erase ∅, (-1 : ℤ) ^ J.card * sD f B n J := by
      refine sum_congr rfl fun J hJ => ?_
      obtain ⟨hne, hJ⟩ := mem_erase.1 hJ
      rw [sD, sD, antes_succ ((mem_powerset.1 hJ).trans (range_subset_range.2 (by omega)))
        (Finset.nonempty_iff_ne_empty.2 hne)]
    rw [this, sD_empty, sD_empty, sum_range_succ]
    simp only [card_empty, pow_zero, one_mul]
    ring
  have h2 : ∑ J ∈ (range (n + 1)).powerset,
      (-1 : ℤ) ^ (insert (n + 1) J).card * sD f B (n + 1) (insert (n + 1) J) =
      - ∑ J ∈ (range (n + 1)).powerset, (-1 : ℤ) ^ J.card * sD f (B ⊓ f (n + 1)) n J := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun J hJ => ?_
    have hJ := mem_powerset.1 hJ
    have : n + 1 ∉ J := fun h => by have := mem_range.1 (hJ h); omega
    rw [card_insert_of_notMem this, sD, sD, antes_insert hJ, cor_insert, pow_succ]
    ring
  rw [h1, h2]
  ring

/-- El corte de un supremo por `B`: inclusión-exclusión más el error. -/
theorem corte (f : ℕ → α) : ∀ (n : ℕ) (B : α),
    v (B ⊓ supHasta f n) = IE (fun i => B ⊓ f i) (range (n + 1)) + errC f n B := by
  intro n
  induction n with
  | zero =>
    intro B
    have : errC f 0 B = 0 := by simp [errC, sD, antes]
    rw [this, show range (0 + 1) = {0} from rfl, IE_singleton]
    simp [supHasta]
  | succ n ih =>
    intro B
    have h1 := v_dist_inf B (supHasta f n) (f (n + 1))
    have h2 := v_mod (B ⊓ supHasta f n) (B ⊓ f (n + 1))
    have h3 : (B ⊓ supHasta f n) ⊓ (B ⊓ f (n + 1)) = (B ⊓ f (n + 1)) ⊓ supHasta f n := by
      rw [inf_inf_self, inf_right_comm]
    have h4 := ih B
    have h5 := ih (B ⊓ f (n + 1))
    have h6 := IE_insert (fun i => B ⊓ f i) (notMem_range_self (n := n + 1))
    have h7 : IE (fun i => (B ⊓ f (n + 1)) ⊓ (B ⊓ f i)) (range (n + 1)) =
        IE (fun i => (B ⊓ f (n + 1)) ⊓ f i) (range (n + 1)) :=
      IE_congr fun i _ => by rw [inf_inf_self, inf_assoc]
    rw [h3] at h2
    rw [errC_succ, range_add_one, h6, h7, show supHasta f (n + 1) = supHasta f n ⊔ f (n + 1) from rfl]
    linarith

/-- **Término de error** de la inclusión-exclusión para `f 0, …, f n`:
`Σ_{∅ ≠ J} (−1)^{|J|+1} Σ_{i + 1 < mín J} D(⋀_J f, f 0 ⊔ ⋯ ⊔ f i, f (i+1))`. -/
noncomputable def err (f : ℕ → α) (n : ℕ) : ℤ :=
  ∑ J ∈ (range (n + 1)).powerset, if h : J.Nonempty then
    (-1) ^ (J.card + 1) * ∑ i ∈ antes n J, D (J.inf' h f) (supHasta f i) (f (i + 1)) else 0

theorem err_succ (f : ℕ → α) (n : ℕ) : err f (n + 1) = err f n + errC f n (f (n + 1)) := by
  unfold err errC
  rw [range_add_one, sum_powerset_insert notMem_range_self]
  congr 1
  · refine sum_congr rfl fun J hJ => ?_
    split_ifs with h
    · rw [antes_succ ((mem_powerset.1 hJ).trans (range_subset_range.2 (by omega))) h]
    · rfl
  · refine sum_congr rfl fun J hJ => ?_
    have hJ := mem_powerset.1 hJ
    have hn : n + 1 ∉ J := fun h => by have := mem_range.1 (hJ h); omega
    rw [dif_pos (insert_nonempty _ _), card_insert_of_notMem hn, antes_insert hJ, sD]
    have : (insert (n + 1) J).inf' (insert_nonempty _ _) f = cor f (f (n + 1)) J := by
      rcases J.eq_empty_or_nonempty with rfl | h
      · rw [cor_empty]; simp
      · rw [cor, dif_pos h, inf'_insert (H := h)]
    rw [this, pow_succ, pow_succ]
    ring

/-- **Inclusión-exclusión exacta**, sin distributividad:
`v(f 0 ⊔ ⋯ ⊔ f n) = IE − err`. -/
theorem ie_exacta (f : ℕ → α) (n : ℕ) : v (supHasta f n) = IE f (range (n + 1)) - err f n := by
  induction n with
  | zero =>
    have : err f 0 = 0 := by simp [err, antes]
    rw [this, show range (0 + 1) = {0} from rfl, IE_singleton]
    simp [supHasta]
  | succ n ih =>
    have h1 := v_mod (supHasta f n) (f (n + 1))
    have h2 := corte f n (f (n + 1))
    rw [inf_comm] at h2
    rw [err_succ, range_add_one, IE_insert f notMem_range_self,
      show supHasta f (n + 1) = supHasta f n ⊔ f (n + 1) from rfl]
    linarith

/-- La inclusión-exclusión da el valor correcto si y solo si su error es `0`. -/
theorem ie_iff (f : ℕ → α) (n : ℕ) : v (supHasta f n) = IE f (range (n + 1)) ↔ err f n = 0 := by
  rw [ie_exacta]; constructor <;> intro h <;> linarith

end ErrorIE
end Resto
