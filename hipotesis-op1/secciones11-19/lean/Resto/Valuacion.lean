import Mathlib

/-!
# Retículo con valuación (Ax4 en el cociente): modularidad y distributividad

Objetivo: «Resto del paper oficial frente a
la opción 1».

En la opción 1 el cociente `𝒞/≅` es un retículo superior; donde dos objetos tienen cota inferior
común también tiene ínfimo (`m`), y Ax4 dice `δ(A ⊔ B) + δ(A ⊓ B) = δA + δB`. Este archivo trabaja
en un **retículo con valuación** (`Valuado`): `v` estrictamente monótona y modular. Es la forma
exacta de Ax4 en un retículo; `Resto/Absorcion.lean` muestra que toda familia con cota inferior
común del cociente vive en uno.

* `modular` (Prop. 99): `a ≤ c → (a ⊔ b) ⊓ c = a ⊔ (b ⊓ c)`, en tres líneas.
* `D a b c` (defecto de distributividad): las dos leyes distributivas valen sii `D = 0`
  (Props. 100–104), y `v(a ⊔ b ⊔ c) = IE₃ − D` (rombo de tres objetos).
* `cadena`: fórmula del rombo para `n + 1` objetos con solo Ax4 (Teorema de Incidencia).
* `IE`, `IE_insert`, `ie_distrib`: inclusión-exclusión completa en retículos distributivos.
-/

namespace Resto

/-- Retículo con valuación: `v` estrictamente monótona y modular (Ax4). -/
class Valuado (α : Type*) [Lattice α] where
  v : α → ℤ
  v_lt : ∀ {a b : α}, a < b → v a < v b
  v_mod : ∀ a b : α, v (a ⊔ b) + v (a ⊓ b) = v a + v b

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Valuado

variable {α : Type*} [Lattice α] [Valuado α]

theorem v_mono {a b : α} (h : a ≤ b) : v a ≤ v b := by
  rcases h.lt_or_eq with h | h
  · exact (v_lt h).le
  · rw [h]

theorem eq_of_le_v {a b : α} (h : a ≤ b) (hv : v a = v b) : a = b := by
  rcases h.lt_or_eq with h | h
  · exact absurd hv (v_lt h).ne
  · exact h

theorem v_lt_of_lt_of_le {a b : α} (h : a ≤ b) (hne : a ≠ b) : v a < v b :=
  v_lt (lt_of_le_of_ne h hne)

/-! ## Prop. 99: modularidad -/

/-- **Prop. 99 (modularidad)**, prueba corta: si `a ≤ c`, `(a ⊔ b) ⊓ c = a ⊔ (b ⊓ c)`. -/
theorem modular {a c : α} (b : α) (h : a ≤ c) : (a ⊔ b) ⊓ c = a ⊔ (b ⊓ c) := by
  have hle : a ⊔ (b ⊓ c) ≤ (a ⊔ b) ⊓ c :=
    le_inf (sup_le le_sup_left (inf_le_left.trans le_sup_right)) (sup_le h inf_le_right)
  have e1 : a ⊔ b ⊔ c = b ⊔ c :=
    le_antisymm (sup_le (sup_le (h.trans le_sup_right) le_sup_left) le_sup_right)
      (sup_le (le_sup_right.trans le_sup_left) le_sup_right)
  have e2 : a ⊓ (b ⊓ c) = a ⊓ b :=
    le_antisymm (le_inf inf_le_left (inf_le_right.trans inf_le_left))
      (le_inf inf_le_left (le_inf inf_le_right (inf_le_left.trans h)))
  have h1 := v_mod (a ⊔ b) c
  have h2 := v_mod a (b ⊓ c)
  have h3 := v_mod a b
  have h4 := v_mod b c
  rw [e1] at h1
  rw [e2] at h2
  exact (eq_of_le_v hle (by linarith)).symm

instance : IsModularLattice α := ⟨fun {_} y {_} h => (modular y h).le⟩

/-! ## Defecto de distributividad -/

/-- **Defecto de distributividad** de tres objetos. -/
def D (a b c : α) : ℤ :=
  v (a ⊔ b) + v (a ⊔ c) + v (b ⊔ c) - v a - v b - v c - v (a ⊔ b ⊔ c) + v (a ⊓ b ⊓ c)

theorem sup_sup_self (a b c : α) : (a ⊔ b) ⊔ (a ⊔ c) = a ⊔ b ⊔ c :=
  le_antisymm (sup_le (sup_le (le_sup_left.trans le_sup_left) (le_sup_right.trans le_sup_left))
      (sup_le (le_sup_left.trans le_sup_left) le_sup_right))
    (sup_le (sup_le (le_sup_left.trans le_sup_left) (le_sup_right.trans le_sup_left))
      (le_sup_right.trans le_sup_right))

theorem inf_inf_self (a b c : α) : (a ⊓ b) ⊓ (a ⊓ c) = a ⊓ b ⊓ c :=
  le_antisymm
    (le_inf (le_inf (inf_le_left.trans inf_le_left) (inf_le_left.trans inf_le_right))
      (inf_le_right.trans inf_le_right))
    (le_inf (le_inf (inf_le_left.trans inf_le_left) (inf_le_left.trans inf_le_right))
      (le_inf (inf_le_left.trans inf_le_left) inf_le_right))

/-- Diferencia de valuaciones en la primera ley distributiva. -/
theorem v_dist_sup (a b c : α) :
    v ((a ⊔ b) ⊓ (a ⊔ c)) - v (a ⊔ (b ⊓ c)) = D a b c := by
  have h1 := v_mod (a ⊔ b) (a ⊔ c)
  have h2 := v_mod a (b ⊓ c)
  have h3 := v_mod b c
  rw [sup_sup_self] at h1
  rw [← inf_assoc] at h2
  unfold D
  linarith

/-- Diferencia de valuaciones en la segunda ley distributiva. -/
theorem v_dist_inf (a b c : α) :
    v (a ⊓ (b ⊔ c)) - v ((a ⊓ b) ⊔ (a ⊓ c)) = D a b c := by
  have h1 := v_mod a (b ⊔ c)
  have h2 := v_mod (a ⊓ b) (a ⊓ c)
  have h3 := v_mod a b
  have h4 := v_mod a c
  rw [← sup_assoc] at h1
  rw [inf_inf_self] at h2
  unfold D
  linarith

theorem le_dist_sup (a b c : α) : a ⊔ (b ⊓ c) ≤ (a ⊔ b) ⊓ (a ⊔ c) :=
  le_inf (sup_le_sup_left inf_le_left a) (sup_le_sup_left inf_le_right a)

theorem le_dist_inf (a b c : α) : (a ⊓ b) ⊔ (a ⊓ c) ≤ a ⊓ (b ⊔ c) :=
  sup_le (inf_le_inf_left a le_sup_left) (inf_le_inf_left a le_sup_right)

/-- **Prop. 100 (semidistributividad)** en forma numérica: `D ≥ 0`. -/
theorem D_nonneg (a b c : α) : 0 ≤ D a b c := by
  have := v_mono (le_dist_sup a b c)
  have := v_dist_sup a b c
  linarith

/-- Primera ley distributiva sii `D = 0`. -/
theorem dist_sup_iff (a b c : α) : (a ⊔ b) ⊓ (a ⊔ c) = a ⊔ (b ⊓ c) ↔ D a b c = 0 := by
  constructor
  · intro h
    have := v_dist_sup a b c
    rw [h, sub_self] at this
    exact this.symm
  · intro h
    have := v_dist_sup a b c
    exact (eq_of_le_v (le_dist_sup a b c) (by linarith)).symm

/-- Segunda ley distributiva sii `D = 0`. -/
theorem dist_inf_iff (a b c : α) : a ⊓ (b ⊔ c) = (a ⊓ b) ⊔ (a ⊓ c) ↔ D a b c = 0 := by
  constructor
  · intro h
    have := v_dist_inf a b c
    rw [h, sub_self] at this
    exact this.symm
  · intro h
    have := v_dist_inf a b c
    exact (eq_of_le_v (le_dist_inf a b c) (by linarith)).symm

/-- **Prop. 101**: las dos leyes distributivas (con el mismo pivote) son equivalentes. -/
theorem prop101 (a b c : α) :
    (a ⊔ b) ⊓ (a ⊔ c) = a ⊔ (b ⊓ c) ↔ a ⊓ (b ⊔ c) = (a ⊓ b) ⊔ (a ⊓ c) :=
  (dist_sup_iff a b c).trans (dist_inf_iff a b c).symm

/-- Suma de inclusión-exclusión de tres objetos. -/
def IE3 (a b c : α) : ℤ :=
  v a + v b + v c - v (a ⊓ b) - v (a ⊓ c) - v (b ⊓ c) + v (a ⊓ b ⊓ c)

/-- **Rombo de tres objetos con solo Ax4**: `v(a ⊔ b ⊔ c) = IE₃ − D`. -/
theorem rombo3 (a b c : α) : v (a ⊔ b ⊔ c) = IE3 a b c - D a b c := by
  have h1 := v_mod a b
  have h2 := v_mod a c
  have h3 := v_mod b c
  unfold IE3 D
  linarith

/-- **Props. 102 y 104 (Lema de distributividad)**: distributividad sii inclusión-exclusión. -/
theorem prop104 (a b c : α) :
    a ⊓ (b ⊔ c) = (a ⊓ b) ⊔ (a ⊓ c) ↔ v (a ⊔ b ⊔ c) = IE3 a b c := by
  rw [dist_inf_iff, rombo3]
  constructor <;> intro h <;> linarith

/-! ### `D` es simétrico (las seis leyes distributivas de una terna son equivalentes) -/

theorem D_swap12 (a b c : α) : D b a c = D a b c := by
  simp only [D, sup_comm b a, inf_comm b a]
  ring

theorem D_swap23 (a b c : α) : D a c b = D a b c := by
  have e1 : a ⊔ c ⊔ b = a ⊔ b ⊔ c := by rw [sup_assoc, sup_comm c b, ← sup_assoc]
  have e2 : a ⊓ c ⊓ b = a ⊓ b ⊓ c := by rw [inf_assoc, inf_comm c b, ← inf_assoc]
  simp only [D, e1, e2, sup_comm c b]
  ring

/-! ## Rombo para `n + 1` objetos: fórmula de cadena (solo Ax4) -/

/-- `supHasta f n = f 0 ⊔ ⋯ ⊔ f n`. -/
def supHasta (f : ℕ → α) : ℕ → α
  | 0 => f 0
  | n + 1 => supHasta f n ⊔ f (n + 1)

/-- **Teorema dimensional para `n + 1` objetos (forma de cadena)**, con solo Ax4:
`v(f 0 ⊔ ⋯ ⊔ f n) = Σ v(f i) − Σ_{k<n} v((f 0 ⊔ ⋯ ⊔ f k) ⊓ f (k+1))`. -/
theorem cadena (f : ℕ → α) (n : ℕ) :
    v (supHasta f n) = ∑ i ∈ Finset.range (n + 1), v (f i)
      - ∑ k ∈ Finset.range n, v (supHasta f k ⊓ f (k + 1)) := by
  induction n with
  | zero => simp [supHasta]
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ (fun k => v (supHasta f k ⊓ f (k + 1)))]
    have h := v_mod (supHasta f n) (f (n + 1))
    simp only [supHasta]
    linarith

/-! ## Inclusión-exclusión general -/

/-- Suma de inclusión-exclusión de la familia `f` sobre `s`:
`Σ_{∅ ≠ J ⊆ s} (−1)^{|J|+1} v(⋀_{j ∈ J} f j)`. -/
noncomputable def IE {ι : Type*} (f : ι → α) (s : Finset ι) : ℤ :=
  ∑ J ∈ s.powerset, if h : J.Nonempty then (-1) ^ (J.card + 1) * v (J.inf' h f) else 0

variable {ι : Type*}

theorem IE_empty (f : ι → α) : IE f ∅ = 0 := by
  simp [IE]

theorem IE_congr {f g : ι → α} {s : Finset ι} (h : ∀ i ∈ s, f i = g i) : IE f s = IE g s := by
  unfold IE
  refine Finset.sum_congr rfl fun J hJ => ?_
  by_cases hne : J.Nonempty
  · rw [dif_pos hne, dif_pos hne,
      Finset.inf'_congr hne rfl fun x hx => h x (Finset.mem_powerset.1 hJ hx)]
  · rw [dif_neg hne, dif_neg hne]

theorem inf'_inf_left {s : Finset ι} (hs : s.Nonempty) (f : ι → α) (x : α) :
    s.inf' hs (fun i => x ⊓ f i) = x ⊓ s.inf' hs f := by
  apply le_antisymm
  · obtain ⟨i, hi⟩ := hs
    exact le_inf ((Finset.inf'_le _ hi).trans inf_le_left)
      (Finset.le_inf' _ _ fun j hj => (Finset.inf'_le _ hj).trans inf_le_right)
  · exact Finset.le_inf' _ _ fun j hj => inf_le_inf_left x (Finset.inf'_le f hj)

/-- **Paso de inducción de la inclusión-exclusión** (vale en cualquier retículo):
`IE f (s ∪ {a}) = IE f s + v(f a) − IE (f a ⊓ f ·) s`. -/
theorem IE_insert [DecidableEq ι] (f : ι → α) {a : ι} {s : Finset ι} (ha : a ∉ s) :
    IE f (insert a s) = IE f s + v (f a) - IE (fun i => f a ⊓ f i) s := by
  unfold IE
  rw [Finset.sum_powerset_insert ha]
  have key : ∀ t ∈ s.powerset,
      (if h : (insert a t).Nonempty then
          (-1 : ℤ) ^ ((insert a t).card + 1) * v ((insert a t).inf' h f) else 0) =
        (if t = ∅ then v (f a) else 0) -
          (if h : t.Nonempty then
            (-1 : ℤ) ^ (t.card + 1) * v (t.inf' h (fun i => f a ⊓ f i)) else 0) := by
    intro t ht
    have hat : a ∉ t := fun h => ha (Finset.mem_powerset.1 ht h)
    rw [dif_pos (Finset.insert_nonempty a t), Finset.card_insert_of_notMem hat]
    rcases t.eq_empty_or_nonempty with rfl | hne
    · simp
    · rw [if_neg hne.ne_empty, dif_pos hne, inf'_inf_left hne,
        ← Finset.inf'_insert (H := hne)]
      ring
  rw [Finset.sum_congr rfl key, Finset.sum_sub_distrib, Finset.sum_ite_eq']
  simp only [Finset.empty_mem_powerset, if_true]
  ring

theorem IE_singleton (f : ι → α) (a : ι) : IE f {a} = v (f a) := by
  classical
  have := IE_insert f (Finset.notMem_empty a)
  rw [IE_empty, IE_empty, insert_empty_eq] at this
  rw [this]
  ring

/-- La inclusión-exclusión de una familia constante no vacía es `v c`. -/
theorem IE_const (c : α) {s : Finset ι} (hs : s.Nonempty) : IE (fun _ => c) s = v c := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert a s ha ih =>
    rw [IE_insert _ ha]
    rcases s.eq_empty_or_nonempty with rfl | hne
    · rw [IE_empty, IE_empty]; ring
    · simp only [inf_idem]
      rw [ih hne]
      ring

/-- Un objeto **por debajo** de todos no cambia la inclusión-exclusión. -/
theorem IE_insert_bot [DecidableEq ι] (f : ι → α) {a : ι} {s : Finset ι} (ha : a ∉ s)
    (hs : s.Nonempty) (hbot : ∀ i ∈ s, f a ≤ f i) : IE f (insert a s) = IE f s := by
  rw [IE_insert f ha, IE_congr (g := fun _ => f a) (fun i hi => inf_eq_left.2 (hbot i hi)),
    IE_const _ hs]
  ring

/-- Un objeto **por encima** de todos hace que la inclusión-exclusión valga su `v`. -/
theorem IE_insert_top [DecidableEq ι] (f : ι → α) {a : ι} {s : Finset ι} (ha : a ∉ s)
    (htop : ∀ i ∈ s, f i ≤ f a) : IE f (insert a s) = v (f a) := by
  rw [IE_insert f ha, IE_congr (g := f) (fun i hi => inf_eq_right.2 (htop i hi))]
  ring

end Valuado

/-! ## Inclusión-exclusión completa en retículos distributivos -/

namespace Valuado

variable {β : Type*} [DistribLattice β] [Valuado β] {ι : Type*}

/-- **Teorema dimensional (rombo) para `n` objetos en un modelo distributivo**:
`v(⋁ f) = Σ_{∅ ≠ J} (−1)^{|J|+1} v(⋀_J f)`. -/
theorem ie_distrib [DecidableEq ι] (s : Finset ι) (hs : s.Nonempty) (f : ι → β) :
    v (s.sup' hs f) = IE f s := by
  induction s using Finset.induction_on generalizing f with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert a s ha ih =>
    rcases s.eq_empty_or_nonempty with rfl | hne
    · simp [IE_singleton]
    · rw [Finset.sup'_insert (H := hne), IE_insert f ha, ← ih hne f,
        ← ih hne (fun i => f a ⊓ f i), ← Finset.sup'_inf_distrib_left]
      have := v_mod (f a) (s.sup' hne f)
      linarith

end Valuado

end Resto
