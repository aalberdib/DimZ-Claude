import Resto.Valuacion

/-!
# Ejes independientes y coordenadas, solo con incidencia

Todo ocurre en un retículo con valuación entera `v` (`Resto.Valuado`: supremo, ínfimo y Ax4), sin
ninguna restricción de signo sobre los niveles. Es lo que hay sobre cualquier cota `o` de un modelo
de la opción 1.

* `J o A s`: el supremo de `o` y de los `A i` con `i ∈ s`.
* `Indep o A s`: `v (J o A s) = v o + Σ (v (A i) - v o)`, los `A i` son *independientes* sobre `o`.
* `indep_insert`, `indep_iff_pasos`, `indep_iff_resto`: formas equivalentes de la independencia.
* `Marco o b U`: origen `b` y direcciones `U i`, independientes sobre `o`.
* `coordenadas`: **los objetos transversales a la dirección total `H` se corresponden uno a uno con
  las familias de sus coordenadas**, una en cada eje `b ⊔ U i`.
* `segmentaria`: la versión dual, los objetos transversales al origen quedan determinados por sus
  cortes con los ejes.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false

namespace CoordCart

open Resto Resto.Valuado

/-! ## Supremo de una familia sobre una base -/

section Sup

variable {α : Type*} [SemilatticeSup α] {ι : Type*} [DecidableEq ι]

/-- `J o A s = o ⊔ ⋁_{i ∈ s} A i`. -/
def J (o : α) (A : ι → α) (s : Finset ι) : α := s.fold (· ⊔ ·) o A

@[simp] theorem J_empty (o : α) (A : ι → α) : J o A ∅ = o := Finset.fold_empty

theorem J_insert (o : α) (A : ι → α) {s : Finset ι} {i : ι} (h : i ∉ s) :
    J o A (insert i s) = A i ⊔ J o A s := Finset.fold_insert h

theorem base_le (o : α) (A : ι → α) (s : Finset ι) : o ≤ J o A s := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [J_insert o A hi]; exact ih.trans le_sup_right

theorem le_J (o : α) (A : ι → α) {s : Finset ι} {i : ι} (h : i ∈ s) : A i ≤ J o A s := by
  induction s using Finset.induction_on with
  | empty => simp at h
  | insert j s hj ih =>
    rw [J_insert o A hj]
    rcases Finset.mem_insert.1 h with rfl | h
    · exact le_sup_left
    · exact (ih h).trans le_sup_right

theorem J_le {o x : α} {A : ι → α} {s : Finset ι} (ho : o ≤ x) (hs : ∀ i ∈ s, A i ≤ x) :
    J o A s ≤ x := by
  induction s using Finset.induction_on with
  | empty => simpa using ho
  | insert j s hj ih =>
    rw [J_insert o A hj]
    exact sup_le (hs j (Finset.mem_insert_self _ _))
      (ih fun i hi => hs i (Finset.mem_insert_of_mem hi))

theorem J_union (o : α) (A : ι → α) (s t : Finset ι) : J o A (s ∪ t) = J o A s ⊔ J o A t := by
  apply le_antisymm
  · refine J_le ((base_le o A s).trans le_sup_left) fun i hi => ?_
    rcases Finset.mem_union.1 hi with h | h
    · exact (le_J o A h).trans le_sup_left
    · exact (le_J o A h).trans le_sup_right
  · exact sup_le (J_le (base_le _ _ _) fun i hi => le_J o A (Finset.mem_union_left _ hi))
      (J_le (base_le _ _ _) fun i hi => le_J o A (Finset.mem_union_right _ hi))

theorem J_mono (o : α) (A : ι → α) {s t : Finset ι} (h : s ⊆ t) : J o A s ≤ J o A t :=
  J_le (base_le o A t) fun _ hi => le_J o A (h hi)

theorem J_congr {o : α} {A A' : ι → α} {s : Finset ι} (h : ∀ i ∈ s, A i = A' i) :
    J o A s = J o A' s := Finset.fold_congr h

/-- Cambiar la base por otra más alta. -/
theorem sup_J (o c : α) (A : ι → α) (s : Finset ι) (h : o ≤ c) : c ⊔ J o A s = J c A s := by
  apply le_antisymm
  · exact sup_le (base_le _ _ _) (J_le (h.trans (base_le _ _ _)) fun i hi => le_J c A hi)
  · exact J_le le_sup_left fun i hi => (le_J o A hi).trans le_sup_right

end Sup

variable {α : Type*} [Lattice α] [Valuado α] {ι : Type*} [DecidableEq ι]

/-- El dual: `o` menor que todo, `D ⊓ ⋀_{i ∈ s} K i`. -/
def Mi (D : α) (K : ι → α) (s : Finset ι) : α := s.fold (· ⊓ ·) D K

@[simp] theorem Mi_empty (D : α) (K : ι → α) : Mi D K ∅ = D := Finset.fold_empty

theorem Mi_insert (D : α) (K : ι → α) {s : Finset ι} {i : ι} (h : i ∉ s) :
    Mi D K (insert i s) = K i ⊓ Mi D K s := Finset.fold_insert h

theorem Mi_le_top (D : α) (K : ι → α) (s : Finset ι) : Mi D K s ≤ D := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Mi_insert D K hi]; exact inf_le_right.trans ih

theorem Mi_le (D : α) (K : ι → α) {s : Finset ι} {i : ι} (h : i ∈ s) : Mi D K s ≤ K i := by
  induction s using Finset.induction_on with
  | empty => simp at h
  | insert j s hj ih =>
    rw [Mi_insert D K hj]
    rcases Finset.mem_insert.1 h with rfl | h
    · exact inf_le_left
    · exact inf_le_right.trans (ih h)

theorem le_Mi {D x : α} {K : ι → α} {s : Finset ι} (hD : x ≤ D) (hs : ∀ i ∈ s, x ≤ K i) :
    x ≤ Mi D K s := by
  induction s using Finset.induction_on with
  | empty => simpa using hD
  | insert j s hj ih =>
    rw [Mi_insert D K hj]
    exact le_inf (hs j (Finset.mem_insert_self _ _))
      (ih fun i hi => hs i (Finset.mem_insert_of_mem hi))

/-- Cada corte con `K i ≤ D` baja a lo sumo `v D - v (K i)` niveles. -/
theorem v_Mi_ge {D : α} {K : ι → α} {s : Finset ι} (hK : ∀ i ∈ s, K i ≤ D) :
    v D - ∑ i ∈ s, (v D - v (K i)) ≤ v (Mi D K s) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Mi_insert D K hj, Finset.sum_insert hj]
    have h1 := ih fun i hi => hK i (Finset.mem_insert_of_mem hi)
    have h2 := v_mod (K j) (Mi D K s)
    have h3 := v_mono (sup_le (hK j (Finset.mem_insert_self _ _)) (Mi_le_top D K s))
    linarith

/-! ## Independencia -/

theorem v_sup_le {o x y : α} (hx : o ≤ x) (hy : o ≤ y) : v (x ⊔ y) ≤ v x + (v y - v o) := by
  have h1 := v_mod x y
  have h2 := v_mono (le_inf hx hy)
  linarith

theorem v_sup_J_le {o x : α} {A : ι → α} {s : Finset ι} (hx : o ≤ x) (hA : ∀ i ∈ s, o ≤ A i) :
    v (x ⊔ J o A s) ≤ v x + ∑ i ∈ s, (v (A i) - v o) := by
  induction s using Finset.induction_on with
  | empty => simp [sup_eq_left.2 hx]
  | insert j s hj ih =>
    rw [J_insert o A hj, Finset.sum_insert hj, ← sup_assoc, sup_comm x, sup_assoc, sup_comm (A j)]
    have h1 := v_sup_le (hx.trans (le_sup_left : x ≤ x ⊔ J o A s))
      (hA j (Finset.mem_insert_self _ _))
    have h2 := ih fun i hi => hA i (Finset.mem_insert_of_mem hi)
    linarith

/-- **El supremo sube a lo sumo la suma de las subidas** (solo Ax4). -/
theorem v_J_le {o : α} {A : ι → α} {s : Finset ι} (hA : ∀ i ∈ s, o ≤ A i) :
    v (J o A s) ≤ v o + ∑ i ∈ s, (v (A i) - v o) := by
  have := v_sup_J_le (le_refl o) hA
  rwa [sup_eq_right.2 (base_le o A s)] at this

/-- Los `A i` (`i ∈ s`) son **independientes sobre `o`**: su supremo tiene el mayor nivel posible.
Para objetos de nivel `v o + 1` es `v (J o A s) = v o + |s|` (`indep_puntos`). -/
def Indep (o : α) (A : ι → α) (s : Finset ι) : Prop :=
  (∀ i ∈ s, o ≤ A i) ∧ v (J o A s) = v o + ∑ i ∈ s, (v (A i) - v o)

theorem indep_puntos {o : α} {A : ι → α} {s : Finset ι} (hA : ∀ i ∈ s, o ≤ A i)
    (h1 : ∀ i ∈ s, v (A i) = v o + 1) : Indep o A s ↔ v (J o A s) = v o + s.card := by
  have : ∑ i ∈ s, (v (A i) - v o) = s.card := by
    rw [Finset.sum_congr rfl fun i hi => show v (A i) - v o = 1 by rw [h1 i hi]; ring]
    simp
  unfold Indep
  rw [this]
  exact ⟨fun h => h.2, fun h => ⟨hA, h⟩⟩

theorem Indep.sub {o : α} {A : ι → α} {s t : Finset ι} (h : Indep o A s) (ht : t ⊆ s) :
    Indep o A t := by
  refine ⟨fun i hi => h.1 i (ht hi), ?_⟩
  have hu : J o A s = J o A t ⊔ J o A (s \ t) := by rw [← J_union, Finset.union_sdiff_of_subset ht]
  have h1 := v_sup_J_le (base_le o A t) (A := A) (s := s \ t)
    fun i hi => h.1 i (Finset.sdiff_subset hi)
  rw [← hu, h.2] at h1
  have h2 := v_J_le (A := A) (s := t) fun i hi => h.1 i (ht hi)
  have h3 := Finset.sum_sdiff ht (f := fun i => v (A i) - v o)
  linarith

/-- **Intersección de coordenados**: `J S ⊓ J T = J (S ∩ T)`. -/
theorem Indep.inf_J {o : α} {A : ι → α} {P S T : Finset ι} (h : Indep o A P) (hS : S ⊆ P)
    (hT : T ⊆ P) : J o A S ⊓ J o A T = J o A (S ∩ T) := by
  have hle : J o A (S ∩ T) ≤ J o A S ⊓ J o A T :=
    le_inf (J_mono o A Finset.inter_subset_left) (J_mono o A Finset.inter_subset_right)
  have h1 := v_mod (J o A S) (J o A T)
  rw [← J_union] at h1
  have e1 := (h.sub hS).2
  have e2 := (h.sub hT).2
  have e3 := (h.sub (Finset.union_subset hS hT)).2
  have e4 := (h.sub (Finset.inter_subset_left.trans hS : S ∩ T ⊆ P)).2
  have e5 := Finset.sum_union_inter (s₁ := S) (s₂ := T) (f := fun i => v (A i) - v o)
  exact (eq_of_le_v hle (by linarith)).symm

/-- **Paso de la inducción**: agregar `A i` conserva la independencia si y solo si `A i` corta al
supremo de los anteriores solo en `o`. -/
theorem indep_insert {o : α} {A : ι → α} {s : Finset ι} {i : ι} (hi : i ∉ s) :
    Indep o A (insert i s) ↔ Indep o A s ∧ o ≤ A i ∧ A i ⊓ J o A s = o := by
  constructor
  · intro h
    have hs := h.sub (Finset.subset_insert i s)
    have ho := h.1 i (Finset.mem_insert_self _ _)
    refine ⟨hs, ho, ?_⟩
    have h1 := v_mod (A i) (J o A s)
    rw [← J_insert o A hi, h.2, Finset.sum_insert hi, hs.2] at h1
    exact (eq_of_le_v (le_inf ho (base_le _ _ _)) (by linarith)).symm
  · rintro ⟨hs, ho, hc⟩
    refine ⟨fun j hj => ?_, ?_⟩
    · rcases Finset.mem_insert.1 hj with rfl | hj
      · exact ho
      · exact hs.1 j hj
    · have h1 := v_mod (A i) (J o A s)
      rw [hc, ← J_insert o A hi, hs.2] at h1
      rw [Finset.sum_insert hi]
      linarith

theorem indep_empty (o : α) (A : ι → α) : Indep o A ∅ := ⟨by simp, by simp⟩

/-- **Con índices `0, …, n-1`**: independientes si y solo si en cada paso el objeto nuevo corta al
supremo de los anteriores solo en `o`. -/
theorem indep_iff_pasos {o : α} (A : ℕ → α) (n : ℕ) (hA : ∀ i < n, o ≤ A i) :
    Indep o A (Finset.range n) ↔ ∀ k < n, A k ⊓ J o A (Finset.range k) = o := by
  induction n with
  | zero => simp [indep_empty]
  | succ n ih =>
    rw [Finset.range_add_one, indep_insert Finset.notMem_range_self,
      ih fun i hi => hA i (by omega)]
    constructor
    · rintro ⟨h, -, h'⟩ k hk
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
      · exact h k hk
      · exact h'
    · exact fun h => ⟨fun k hk => h k (by omega), hA n (by omega), h n (by omega)⟩

/-- Independientes si y solo si cada uno corta al supremo de **todos los demás** solo en `o`. -/
theorem indep_iff_resto {o : α} {A : ι → α} {s : Finset ι} (hA : ∀ i ∈ s, o ≤ A i) :
    Indep o A s ↔ ∀ i ∈ s, A i ⊓ J o A (s.erase i) = o := by
  constructor
  · intro h i hi
    rw [← Finset.insert_erase hi, indep_insert (Finset.notMem_erase i s)] at h
    exact h.2.2
  · induction s using Finset.induction_on with
    | empty => exact fun _ => indep_empty o A
    | insert j s hj ih =>
      intro h
      rw [indep_insert hj]
      refine ⟨ih (fun i hi => hA i (Finset.mem_insert_of_mem hi)) fun i hi => ?_,
        hA j (Finset.mem_insert_self _ _), ?_⟩
      · have hio := hA i (Finset.mem_insert_of_mem hi)
        refine le_antisymm ?_ (le_inf hio (base_le _ _ _))
        exact (inf_le_inf_left _ (J_mono o A
          (Finset.erase_subset_erase i (Finset.subset_insert j s)))).trans_eq
          (h i (Finset.mem_insert_of_mem hi))
      · have := h j (Finset.mem_insert_self _ _)
        rwa [Finset.erase_insert hj] at this

/-! ## Marco: origen y direcciones -/

/-- **Transversal**: `x` corta a `H` solo en `o` y genera `D` con `H`. -/
def Trans (o D H x : α) : Prop := x ⊓ H = o ∧ x ⊔ H = D

theorem Trans.nivel {o D H x y : α} (hx : Trans o D H x) (hy : Trans o D H y) : v x = v y := by
  have h1 := v_mod x H
  have h2 := v_mod y H
  rw [hx.1, hx.2] at h1
  rw [hy.1, hy.2] at h2
  linarith

theorem trans_of_v {o D H x : α} (hle : x ⊔ H ≤ D) (hi : x ⊓ H = o)
    (hv : v x + v H = v o + v D) : Trans o D H x := by
  have h := v_mod x H
  rw [hi] at h
  exact ⟨hi, eq_of_le_v hle (by linarith)⟩

variable [Fintype ι]

/-- **Marco de coordenadas**: un origen `b` y una familia finita de direcciones `U i`, de cualquier
nivel, independientes entre sí y con `b` sobre el fondo `o`. -/
structure Marco (o b : α) (U : ι → α) : Prop where
  ob : o ≤ b
  oU : ∀ i, o ≤ U i
  nivel : v (b ⊔ J o U Finset.univ) = v b + ∑ i, (v (U i) - v o)

/-- La **dirección total** `H = ⋁ U i`. -/
def Hh (o : α) (U : ι → α) : α := J o U Finset.univ

/-- La dirección `Ĥ i = ⋁_{j ≠ i} U j`, la del hiperplano coordenado `i`. -/
def Hs (o : α) (U : ι → α) (i : ι) : α := J o U (Finset.univ.erase i)

/-- La coordenada `i` de `Q`: el corte del eje `b ⊔ U i` con el objeto `Q ⊔ Ĥ i`, que pasa por `Q`
en la dirección de los demás ejes. -/
def coo (o b : α) (U : ι → α) (Q : α) (i : ι) : α := (Q ⊔ Hs o U i) ⊓ (b ⊔ U i)

/-- El objeto de coordenadas `q`. -/
def obj (o b : α) (U : ι → α) (q : ι → α) : α :=
  Mi (b ⊔ Hh o U) (fun i => q i ⊔ Hs o U i) Finset.univ

namespace Marco

variable {o b : α} {U : ι → α} (h : Marco o b U)
include h

theorem indepU : Indep o U Finset.univ ∧ b ⊓ Hh o U = o := by
  have h1 := v_J_le (A := U) (s := Finset.univ) fun i _ => h.oU i
  have h2 := v_mod b (J o U Finset.univ)
  have h3 := v_mono (le_inf h.ob (base_le o U Finset.univ))
  have h4 := h.nivel
  exact ⟨⟨fun i _ => h.oU i, by linarith⟩,
    (eq_of_le_v (le_inf h.ob (base_le o U Finset.univ)) (by linarith)).symm⟩

theorem v_H : v (Hh o U) = v o + ∑ i, (v (U i) - v o) := h.indepU.1.2

theorem v_D : v (b ⊔ Hh o U) = v b + v (Hh o U) - v o := by
  have := h.nivel; have := h.v_H; unfold Hh at *; linarith

theorem v_Hs (i : ι) : v (Hs o U i) = v (Hh o U) - (v (U i) - v o) := by
  have h1 := (h.indepU.1.sub (Finset.erase_subset i Finset.univ)).2
  have h2 := h.v_H
  have h3 := Finset.add_sum_erase Finset.univ (fun i => v (U i) - v o) (Finset.mem_univ i)
  unfold Hs
  linarith

omit h [Valuado α] in
theorem o_le_Hs (i : ι) : o ≤ Hs o U i := base_le _ _ _

omit h [Valuado α] in
theorem Hs_le (i : ι) : Hs o U i ≤ Hh o U := J_mono _ _ (Finset.erase_subset _ _)

omit h [Valuado α] in
theorem U_le (i : ι) : U i ≤ Hh o U := le_J _ _ (Finset.mem_univ i)

omit h [Valuado α] in
theorem U_sup_Hs (i : ι) : U i ⊔ Hs o U i = Hh o U := by
  unfold Hs Hh
  rw [← J_insert o U (Finset.notMem_erase i _), Finset.insert_erase (Finset.mem_univ i)]

theorem U_inf_Hs (i : ι) : U i ⊓ Hs o U i = o :=
  (indep_iff_resto (fun i _ => h.oU i)).1 h.indepU.1 i (Finset.mem_univ i)

theorem b_inf_U (i : ι) : b ⊓ U i = o :=
  le_antisymm (by rw [← h.indepU.2]; exact inf_le_inf_left _ (U_le i)) (le_inf h.ob (h.oU i))

theorem v_eje (i : ι) : v (b ⊔ U i) = v b + v (U i) - v o := by
  have := v_mod b (U i); rw [h.b_inf_U i] at this; linarith

theorem eje_inf_Hs (i : ι) : (b ⊔ U i) ⊓ Hs o U i = o := by
  have h1 := v_mod (b ⊔ U i) (Hs o U i)
  have e : b ⊔ U i ⊔ Hs o U i = b ⊔ Hh o U := by rw [sup_assoc, U_sup_Hs]
  rw [e, h.v_D, h.v_eje i, h.v_Hs i] at h1
  exact (eq_of_le_v (le_inf (h.ob.trans le_sup_left) (o_le_Hs i)) (by linarith)).symm

/-- El origen es transversal. -/
theorem trans_b : Trans o (b ⊔ Hh o U) (Hh o U) b := ⟨h.indepU.2, rfl⟩

theorem trans_b_eje (i : ι) : Trans o (b ⊔ U i) (U i) b := ⟨h.b_inf_U i, rfl⟩

/-! ### De un objeto a sus coordenadas -/

section Directo

variable {Q : α} (hQ : Trans o (b ⊔ Hh o U) (Hh o U) Q)
include hQ

theorem o_le_Q : o ≤ Q := by rw [← hQ.1]; exact inf_le_left

theorem v_Q : v Q = v b := hQ.nivel h.trans_b

theorem Q_inf_Hs (i : ι) : Q ⊓ Hs o U i = o :=
  le_antisymm ((inf_le_inf_left _ (Hs_le i)).trans_eq hQ.1)
    (le_inf (h.o_le_Q hQ) (o_le_Hs i))

theorem v_K (i : ι) : v (Q ⊔ Hs o U i) = v b + v (Hs o U i) - v o := by
  have := v_mod Q (Hs o U i); rw [h.Q_inf_Hs hQ i, h.v_Q hQ] at this; linarith

theorem K_le (i : ι) : Q ⊔ Hs o U i ≤ b ⊔ Hh o U := by
  rw [← hQ.2]; exact sup_le_sup_left (Hs_le i) _

theorem K_inf_H (i : ι) : (Q ⊔ Hs o U i) ⊓ Hh o U = Hs o U i := by
  rw [sup_comm, modular Q (Hs_le i), hQ.1, sup_eq_left.2 (o_le_Hs i)]

theorem K_sup_eje (i : ι) : (Q ⊔ Hs o U i) ⊔ (b ⊔ U i) = b ⊔ Hh o U := by
  apply le_antisymm (sup_le (h.K_le hQ i) (sup_le_sup_left (U_le i) _))
  have hH : Hh o U ≤ (Q ⊔ Hs o U i) ⊔ (b ⊔ U i) := by
    rw [← U_sup_Hs i]
    exact sup_le (le_sup_right.trans le_sup_right) (le_sup_right.trans le_sup_left)
  exact sup_le (le_sup_left.trans le_sup_right) hH

theorem v_coo (i : ι) : v (coo o b U Q i) = v b := by
  have h1 := v_mod (Q ⊔ Hs o U i) (b ⊔ U i)
  rw [h.K_sup_eje hQ i, h.v_K hQ i, h.v_eje i, h.v_D, h.v_Hs i] at h1
  unfold coo; linarith

/-- Cada coordenada es un objeto del eje, transversal a la dirección del eje. -/
theorem trans_coo (i : ι) : Trans o (b ⊔ U i) (U i) (coo o b U Q i) := by
  refine trans_of_v (sup_le inf_le_right le_sup_right) (le_antisymm ?_ ?_) ?_
  · refine le_trans (le_inf inf_le_right ?_) (h.U_inf_Hs i).le
    exact (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans (U_le i))).trans_eq
      (h.K_inf_H hQ i)
  · exact le_inf (le_inf ((h.o_le_Q hQ).trans le_sup_left) (h.ob.trans le_sup_left)) (h.oU i)
  · rw [h.v_coo hQ i, h.v_eje i]; ring

end Directo

/-! ### De las coordenadas al objeto -/

section Inverso

variable {q : ι → α} (hq : ∀ i, Trans o (b ⊔ U i) (U i) (q i))
include hq

theorem v_q (i : ι) : v (q i) = v b := (hq i).nivel (h.trans_b_eje i)

omit h [Valuado α] in
theorem q_le (i : ι) : q i ≤ b ⊔ U i := by rw [← (hq i).2]; exact le_sup_left

omit h [Valuado α] in
theorem o_le_q (i : ι) : o ≤ q i := by rw [← (hq i).1]; exact inf_le_left

theorem q_inf_Hs (i : ι) : q i ⊓ Hs o U i = o :=
  le_antisymm ((inf_le_inf_right _ (q_le hq i)).trans_eq (h.eje_inf_Hs i))
    (le_inf (o_le_q hq i) (o_le_Hs i))

theorem v_Kq (i : ι) : v (q i ⊔ Hs o U i) = v b + v (Hs o U i) - v o := by
  have := v_mod (q i) (Hs o U i); rw [h.q_inf_Hs hq i, h.v_q hq i] at this; linarith

omit h [Valuado α] in
theorem Kq_le (i : ι) : q i ⊔ Hs o U i ≤ b ⊔ Hh o U :=
  sup_le ((q_le hq i).trans (sup_le_sup_left (U_le i) _)) ((Hs_le i).trans le_sup_right)

/-- `K i ⊓ H = Ĥ i`. -/
theorem Kq_inf_H (i : ι) : (q i ⊔ Hs o U i) ⊓ Hh o U = Hs o U i := by
  have e : (q i ⊔ Hs o U i) ⊔ Hh o U = b ⊔ Hh o U := by
    rw [← U_sup_Hs i, sup_assoc, sup_comm (Hs o U i), sup_assoc, sup_idem, ← sup_assoc, (hq i).2,
      sup_assoc]
  have h1 := v_mod (q i ⊔ Hs o U i) (Hh o U)
  rw [e, h.v_D, h.v_Kq hq i] at h1
  exact (eq_of_le_v (le_inf le_sup_right (Hs_le i)) (by linarith)).symm

theorem Hs_inter_le {x : α} (hx : x ≤ Hh o U) (hxs : ∀ i, x ≤ Hs o U i) (ho : o ≤ x) : x = o := by
  -- `⋀ Ĥ i = o`, por inducción en las direcciones quitadas
  have key : ∀ s : Finset ι, x ≤ J o U (Finset.univ \ s) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa [Hh] using hx
    | insert j s hj ih =>
      have := le_inf ih (hxs j)
      unfold Hs at this
      rw [h.indepU.1.inf_J (Finset.subset_univ _) (Finset.subset_univ _)] at this
      refine this.trans (J_mono _ _ fun k hk => ?_)
      simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_erase,
        true_and, and_true, Finset.mem_insert, not_or] at hk ⊢
      exact ⟨hk.2, hk.1⟩
  have := key Finset.univ
  rw [Finset.sdiff_self, J_empty] at this
  exact le_antisymm this ho

theorem o_le_obj : o ≤ obj o b U q :=
  le_Mi (h.ob.trans le_sup_left) fun i _ => (o_le_q hq i).trans le_sup_left

/-- **Toda familia de coordenadas es la de un objeto transversal.** -/
theorem trans_obj : Trans o (b ⊔ Hh o U) (Hh o U) (obj o b U q) := by
  have hi : obj o b U q ⊓ Hh o U = o := by
    refine h.Hs_inter_le hq inf_le_right (fun i => ?_) (le_inf (h.o_le_obj hq) (base_le _ _ _))
    rw [← h.Kq_inf_H hq i]
    exact inf_le_inf_right _ (Mi_le _ _ (Finset.mem_univ i))
  have h1 := v_mod (obj o b U q) (Hh o U)
  have h2 := v_mono (sup_le (Mi_le_top (b ⊔ Hh o U) (fun i => q i ⊔ Hs o U i) Finset.univ)
    (le_sup_right : Hh o U ≤ b ⊔ Hh o U))
  have h3 := v_Mi_ge (D := b ⊔ Hh o U) (K := fun i => q i ⊔ Hs o U i) (s := Finset.univ)
    fun i _ => Kq_le hq i
  have h4 : ∑ i, (v (b ⊔ Hh o U) - v (q i ⊔ Hs o U i)) = ∑ i, (v (U i) - v o) :=
    Finset.sum_congr rfl fun i _ => by rw [h.v_D, h.v_Kq hq i, h.v_Hs i]; ring
  have h5 := h.v_H
  have h6 := h.v_D
  rw [hi] at h1
  refine trans_of_v (sup_le (Mi_le_top _ _ _) le_sup_right) hi ?_
  change v (obj o b U q ⊔ Hh o U) ≤ _ at h2
  change _ ≤ v (obj o b U q) at h3
  rw [h4] at h3
  linarith

/-- Sus coordenadas son las dadas. -/
theorem coo_obj (i : ι) : coo o b U (obj o b U q) i = q i := by
  have hT := h.trans_obj hq
  have hle : obj o b U q ⊔ Hs o U i ≤ q i ⊔ Hs o U i :=
    sup_le (Mi_le _ _ (Finset.mem_univ i)) le_sup_right
  have e := eq_of_le_v hle (by rw [h.v_K hT i, h.v_Kq hq i])
  refine (eq_of_le_v ?_ ?_).symm
  · unfold coo; rw [e]; exact le_inf le_sup_left (q_le hq i)
  · rw [h.v_coo hT i, h.v_q hq i]

end Inverso

/-- **Un objeto transversal queda determinado por sus coordenadas.** -/
theorem obj_coo {Q : α} (hQ : Trans o (b ⊔ Hh o U) (Hh o U) Q) : obj o b U (coo o b U Q) = Q := by
  have hq := fun i => h.trans_coo hQ i
  refine (eq_of_le_v (le_Mi ?_ fun i _ => ?_) ?_).symm
  · rw [← hQ.2]; exact le_sup_left
  · have hle : coo o b U Q i ⊔ Hs o U i ≤ Q ⊔ Hs o U i := sup_le inf_le_left le_sup_right
    have e := eq_of_le_v hle (by rw [h.v_K hQ i, h.v_Kq hq i])
    change Q ≤ coo o b U Q i ⊔ Hs o U i
    rw [e]; exact le_sup_left
  · rw [h.v_Q hQ]; exact ((h.trans_obj hq).nivel h.trans_b).symm

/-- **Teorema de las coordenadas.** Con solo el supremo, el ínfimo y el Ax4: los objetos
transversales a la dirección total se corresponden uno a uno con las familias de coordenadas, una
en cada eje, elegidas con independencia. -/
def coordenadas : {Q // Trans o (b ⊔ Hh o U) (Hh o U) Q} ≃
    ∀ i, {q // Trans o (b ⊔ U i) (U i) q} where
  toFun Q i := ⟨coo o b U Q.1 i, h.trans_coo Q.2 i⟩
  invFun q := ⟨obj o b U fun i => (q i).1, h.trans_obj fun i => (q i).2⟩
  left_inv Q := Subtype.ext (h.obj_coo Q.2)
  right_inv q := funext fun i => Subtype.ext (h.coo_obj (fun i => (q i).2) i)

/-- El origen tiene todas sus coordenadas iguales al origen. -/
theorem coo_origen (i : ι) : coo o b U b i = b := by
  refine (eq_of_le_v (le_inf le_sup_left le_sup_left) ?_).symm
  exact (h.v_coo h.trans_b i).symm

/-- Un objeto transversal del hiperplano coordenado `b ⊔ Ĥ i` tiene coordenada `i` igual al
origen, y al revés. -/
theorem coo_eq_origen_iff {Q : α} (hQ : Trans o (b ⊔ Hh o U) (Hh o U) Q) (i : ι) :
    coo o b U Q i = b ↔ Q ≤ b ⊔ Hs o U i := by
  have e1 := h.v_K hQ i
  have e2 := h.v_K h.trans_b i
  constructor
  · intro hc
    have hb : b ⊔ Hs o U i ≤ Q ⊔ Hs o U i := by
      refine sup_le ?_ le_sup_right
      calc b = coo o b U Q i := hc.symm
        _ ≤ _ := inf_le_left
    rw [eq_of_le_v hb (by rw [e1, e2])]
    exact le_sup_left
  · intro hle
    have e := eq_of_le_v (sup_le hle le_sup_right) (by rw [e1, e2] : v (Q ⊔ Hs o U i) = _)
    have := h.coo_origen i
    unfold coo at this ⊢
    rw [e, this]

/-! ### Versión dual: cortes con los ejes -/

omit h in
/-- Los cortes de `K` con los ejes. -/
def corte (b : α) (U : ι → α) (K : α) (i : ι) : α := K ⊓ (b ⊔ U i)

theorem v_corte {K : α} (hK : Trans o (b ⊔ Hh o U) b K) (i : ι) :
    Trans o (b ⊔ U i) b (corte b U K i) := by
  have h0 := v_mod K b
  rw [hK.1, hK.2, h.v_D] at h0
  have e : K ⊔ (b ⊔ U i) = b ⊔ Hh o U :=
    le_antisymm (sup_le (by rw [← hK.2]; exact le_sup_left) (sup_le_sup_left (U_le i) _))
      (by rw [← hK.2]; exact sup_le_sup_left le_sup_left _)
  have h1 := v_mod K (b ⊔ U i)
  rw [e, h.v_D, h.v_eje i] at h1
  have hoK : o ≤ K := by rw [← hK.1]; exact inf_le_left
  refine trans_of_v (sup_le inf_le_right le_sup_left) (le_antisymm ?_ ?_) ?_
  · rw [← hK.1]; exact inf_le_inf_right _ inf_le_left
  · exact le_inf (le_inf hoK (h.ob.trans le_sup_left)) h.ob
  · rw [h.v_eje i]; unfold corte; linarith

theorem trans_sup {t : ι → α} (ht : ∀ i, Trans o (b ⊔ U i) b (t i)) :
    Trans o (b ⊔ Hh o U) b (J o t Finset.univ) := by
  have ho : ∀ i, o ≤ t i := fun i => by rw [← (ht i).1]; exact inf_le_left
  have hv : ∀ i, v (t i) = v (U i) := fun i => by
    have := v_mod (t i) b
    rw [(ht i).1, (ht i).2, h.v_eje i] at this; linarith
  have e : J o t Finset.univ ⊔ b = b ⊔ Hh o U := by
    apply le_antisymm
    · refine sup_le (J_le (h.ob.trans le_sup_left) fun i _ => ?_) le_sup_left
      exact (by rw [← (ht i).2]; exact le_sup_left : t i ≤ b ⊔ U i).trans
        (sup_le_sup_left (U_le i) _)
    · refine sup_le le_sup_right (J_le (h.ob.trans le_sup_right) fun i _ => ?_)
      have : U i ≤ t i ⊔ b := by rw [(ht i).2]; exact le_sup_right
      exact this.trans (sup_le_sup_right (le_J o t (Finset.mem_univ i)) _)
  have h1 := v_J_le (A := t) (s := Finset.univ) fun i _ => ho i
  simp only [hv] at h1
  have h2 := v_mod (J o t Finset.univ) b
  rw [e, h.v_D] at h2
  have h3 := v_mono (le_inf (base_le o t Finset.univ) h.ob)
  have h4 := h.v_H
  exact ⟨(eq_of_le_v (le_inf (base_le o t Finset.univ) h.ob) (by linarith)).symm, e⟩

/-- **Ecuación segmentaria** (versión dual): los objetos transversales al origen (los hiperplanos
que no pasan por `b`, si `b` es un punto) se corresponden uno a uno con las familias de sus cortes
con los ejes. -/
def segmentaria : {K // Trans o (b ⊔ Hh o U) b K} ≃ ∀ i, {t // Trans o (b ⊔ U i) b t} where
  toFun K i := ⟨corte b U K.1 i, h.v_corte K.2 i⟩
  invFun t := ⟨J o (fun i => (t i).1) Finset.univ, h.trans_sup fun i => (t i).2⟩
  left_inv K := by
    refine Subtype.ext (eq_of_le_v (J_le ?_ fun i _ => inf_le_left) ?_)
    · have := K.2.1; calc o = K.1 ⊓ b := this.symm
        _ ≤ K.1 := inf_le_left
    · exact (h.trans_sup fun i => h.v_corte K.2 i).nivel K.2
  right_inv t := by
    funext i
    refine Subtype.ext (eq_of_le_v ?_ ?_).symm
    · refine le_inf (le_J o (fun i => (t i).1) (Finset.mem_univ i)) ?_
      have := (t i).2.2; calc (t i).1 ≤ (t i).1 ⊔ b := le_sup_left
        _ = _ := this
    · exact (t i).2.nivel (h.v_corte (h.trans_sup fun i => (t i).2) i)

end Marco

end CoordCart
