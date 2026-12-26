import CoordCart.Prolonga

/-!
# El sistema de coordenadas completo, en todos los niveles de `ℤ`

Alternando un paso hacia arriba (`sube`) y uno hacia abajo (`baja`), cualquier sistema finito de
ejes se completa a uno indexado por **todo `ℤ`**: a cada conjunto `S ⊆ ℤ` que difiere en un número
finito de elementos de los negativos le corresponde un objeto `X S`, con `X (S ∪ T) = X S ⊔ X T`,
`X (S ∩ T)` el ínfimo, y nivel `δ o + |S ∩ {i ≥ 0}| - |{i < 0} \ S|`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false

namespace CoordCart

open Incidencia Finset

variable {P : Type*} [Incidencia P]

/-- Los índices de la etapa `n`: `-n, …, k + n - 1`. -/
def E (k n : ℕ) : Finset ℤ := Finset.Ico (-(n : ℤ)) (k + n)

theorem E_succ (k n : ℕ) :
    E k (n + 1) = insert (-(n : ℤ) - 1) (insert ((k : ℤ) + n) (E k n)) := by
  ext i; simp only [E, mem_Ico, mem_insert]; push_cast; omega

theorem abajo_notMem (k n : ℕ) : (-(n : ℤ) - 1) ∉ insert ((k : ℤ) + n) (E k n) := by
  simp only [E, mem_Ico, mem_insert]; omega

theorem arriba_notMem (k n : ℕ) : ((k : ℤ) + n) ∉ E k n := by simp [E]

/-- Una etapa: base y ejes con índices en `E k n`. -/
structure Etapa (P : Type*) [Incidencia P] (k n : ℕ) where
  o : P
  A : ℤ → P
  ejes : Ejes o A (E k n)

/-- La etapa siguiente continúa a la anterior. -/
def Sigue {k n : ℕ} (M : Etapa P k n) (M' : Etapa P k (n + 1)) : Prop :=
  δ M.o = δ M'.o + 1 ∧
    ∀ S ⊆ E k n, J M'.o M'.A (insert (-(n : ℤ) - 1) S) = J M.o M.A S

theorem existe_sigue (h3 : Suc P) (h3' : Sec P) {k n : ℕ} (M : Etapa P k n) :
    ∃ M' : Etapa P k (n + 1), Sigue M M' := by
  obtain ⟨p, -, -, -, h1⟩ := sube h3 M.ejes (arriba_notMem k n)
  obtain ⟨o', A', hB⟩ := baja h3' h1
  have h2 := hB.ejes (abajo_notMem k n)
  rw [← E_succ] at h2
  refine ⟨⟨o', _, h2⟩, hB.2.1, fun S hS => ?_⟩
  have hS' : S ⊆ insert ((k : ℤ) + n) (E k n) := hS.trans (subset_insert _ _)
  have hn : (-(n : ℤ) - 1) ∉ S := fun h => abajo_notMem k n (hS' h)
  change J o' (Function.update A' (-(n : ℤ) - 1) M.o) _ = _
  rw [J_insert _ _ hn, Function.update_self,
    J_congr (A' := A') fun i hi => Function.update_of_ne (by rintro rfl; exact hn hi) _ _,
    hB.J_eq hS']
  exact J_congr fun i hi => Function.update_of_ne (by rintro rfl; exact arriba_notMem k n (hS hi)) _ _

/-- La sucesión de etapas. -/
noncomputable def etapas (h3 : Suc P) (h3' : Sec P) {k : ℕ} (M : Etapa P k 0) :
    ∀ n, Etapa P k n
  | 0 => M
  | n + 1 => Classical.choose (existe_sigue h3 h3' (etapas h3 h3' M n))

theorem etapas_sigue (h3 : Suc P) (h3' : Sec P) {k : ℕ} (M : Etapa P k 0) (n : ℕ) :
    Sigue (etapas h3 h3' M n) (etapas h3 h3' M (n + 1)) :=
  Classical.choose_spec (existe_sigue h3 h3' (etapas h3 h3' M n))

/-- `S` tiene todos los índices menores que `-n` y ninguno desde `k + n`. -/
def Entre (k n : ℕ) (S : Set ℤ) : Prop :=
  (∀ i : ℤ, i < -n → i ∈ S) ∧ ∀ i : ℤ, (k : ℤ) + n ≤ i → i ∉ S

/-- `S` difiere de los negativos en un número finito de índices. -/
def Conm (S : Set ℤ) : Prop := ∃ n : ℕ, Entre 0 n S

theorem Entre.mono {k n n' : ℕ} {S : Set ℤ} (h : Entre k n S) (hn : n ≤ n') : Entre k n' S :=
  ⟨fun i hi => h.1 i (by omega), fun i hi => h.2 i (by omega)⟩

theorem Conm.entre {S : Set ℤ} (h : Conm S) (k : ℕ) : ∃ n, Entre k n S := by
  obtain ⟨n, h1, h2⟩ := h
  exact ⟨n, h1, fun i hi => h2 i (by push_cast; omega)⟩

/-- La parte de `S` que ve la etapa `n`. -/
noncomputable def parte (k n : ℕ) (S : Set ℤ) : Finset ℤ :=
  @Finset.filter ℤ (fun i => i ∈ S) (Classical.decPred _) (E k n)


theorem mem_parte {k n : ℕ} {S : Set ℤ} {i : ℤ} : i ∈ parte k n S ↔ i ∈ E k n ∧ i ∈ S := by
  simp [parte]

theorem parte_subset (k n : ℕ) (S : Set ℤ) : parte k n S ⊆ E k n := fun _ h => (mem_parte.1 h).1

theorem parte_succ {k n : ℕ} {S : Set ℤ} (h : Entre k n S) :
    parte k (n + 1) S = insert (-(n : ℤ) - 1) (parte k n S) := by
  ext i
  simp only [mem_parte, mem_insert, E_succ]
  have h1 := h.1 (-(n : ℤ) - 1) (by omega)
  have h2 := h.2 ((k : ℤ) + n) le_rfl
  constructor
  · rintro ⟨rfl | rfl | hi, hs⟩
    · exact Or.inl rfl
    · exact absurd hs h2
    · exact Or.inr ⟨hi, hs⟩
  · rintro (rfl | ⟨hi, hs⟩)
    · exact ⟨Or.inl rfl, h1⟩
    · exact ⟨Or.inr (Or.inr hi), hs⟩

theorem parte_union (k n : ℕ) (S T : Set ℤ) :
    parte k n (S ∪ T) = parte k n S ∪ parte k n T := by
  ext i; simp only [mem_parte, mem_union, Set.mem_union]; tauto

theorem parte_inter (k n : ℕ) (S T : Set ℤ) :
    parte k n (S ∩ T) = parte k n S ∩ parte k n T := by
  ext i; simp only [mem_parte, mem_inter, Set.mem_inter_iff]; tauto

section

variable (h3 : Suc P) (h3' : Sec P) {k : ℕ} (M : Etapa P k 0)

/-- El valor de `S` en la etapa `n`. -/
noncomputable def val (n : ℕ) (S : Set ℤ) : P :=
  J (etapas h3 h3' M n).o (etapas h3 h3' M n).A (parte k n S)

theorem val_succ {n : ℕ} {S : Set ℤ} (h : Entre k n S) :
    val h3 h3' M (n + 1) S = val h3 h3' M n S := by
  unfold val
  rw [parte_succ h]
  exact (etapas_sigue h3 h3' M n).2 _ (parte_subset _ _ _)

theorem val_estable {n n' : ℕ} {S : Set ℤ} (h : Entre k n S) (hn : n ≤ n') :
    val h3 h3' M n' S = val h3 h3' M n S := by
  induction n', hn using Nat.le_induction with
  | base => rfl
  | succ m hm ih => rw [val_succ h3 h3' M (h.mono hm), ih]

theorem o_nivel (n : ℕ) : δ (etapas h3 h3' M n).o = δ M.o - n := by
  induction n with
  | zero => simp [etapas]
  | succ n ih => have := (etapas_sigue h3 h3' M n).1; push_cast; omega

open Classical in
/-- El objeto de coordenadas `S` (el valor desde la etapa en que `S` queda entre los índices). -/
noncomputable def X (S : Set ℤ) : P :=
  if h : ∃ n, Entre k n S then val h3 h3' M (Nat.find h) S else M.o

theorem X_eq {n : ℕ} {S : Set ℤ} (h : Entre k n S) : X h3 h3' M S = val h3 h3' M n S := by
  classical
  have hex : ∃ n, Entre k n S := ⟨n, h⟩
  unfold X
  rw [dite_eq_left hex]
  exact (val_estable h3 h3' M (Nat.find_spec hex) (Nat.find_min' hex h)).symm

theorem dos {S T : Set ℤ} (hS : Conm S) (hT : Conm T) : ∃ n, Entre k n S ∧ Entre k n T := by
  obtain ⟨a, ha⟩ := hS.entre k
  obtain ⟨b, hb⟩ := hT.entre k
  exact ⟨max a b, ha.mono (le_max_left _ _), hb.mono (le_max_right _ _)⟩

theorem X_union {S T : Set ℤ} (hS : Conm S) (hT : Conm T) :
    X h3 h3' M (S ∪ T) = X h3 h3' M S ⊔ X h3 h3' M T := by
  obtain ⟨n, h1, h2⟩ := dos (k := k) hS hT
  have h12 : Entre k n (S ∪ T) := ⟨fun i hi => Or.inl (h1.1 i hi),
    fun i hi => fun h => h.elim (h1.2 i hi) (h2.2 i hi)⟩
  rw [X_eq h3 h3' M h12, X_eq h3 h3' M h1, X_eq h3 h3' M h2]
  unfold val
  rw [parte_union, J_union]

theorem X_inter {S T : Set ℤ} (hS : Conm S) (hT : Conm T) :
    IsGLB {X h3 h3' M S, X h3 h3' M T} (X h3 h3' M (S ∩ T)) := by
  obtain ⟨n, h1, h2⟩ := dos (k := k) hS hT
  have h12 : Entre k n (S ∩ T) := ⟨fun i hi => ⟨h1.1 i hi, h2.1 i hi⟩,
    fun i hi => fun h => h1.2 i hi h.1⟩
  rw [X_eq h3 h3' M h12, X_eq h3 h3' M h1, X_eq h3 h3' M h2]
  unfold val
  rw [parte_inter]
  exact (etapas h3 h3' M n).ejes.glb_J (parte_subset _ _ _) (parte_subset _ _ _)

/-- Nivel en la etapa `n`: `δ o - n + |S ∩ E|`. -/
theorem X_nivel_etapa {n : ℕ} {S : Set ℤ} (h : Entre k n S) :
    δ (X h3 h3' M S) = δ M.o - n + (parte k n S).card := by
  rw [X_eq h3 h3' M h]
  unfold val
  rw [((etapas h3 h3' M n).ejes.sub (parte_subset _ _ _)).2, o_nivel]

/-- **Nivel**: `δ (X S) = δ o + |{i ∈ S, i ≥ 0}| - |{i < 0, i ∉ S}|`. -/
theorem X_nivel {S : Set ℤ} (hS : Conm S) :
    δ (X h3 h3' M S) = δ M.o + ({i | i ∈ S ∧ 0 ≤ i} : Set ℤ).ncard
      - ({i | i ∉ S ∧ i < 0} : Set ℤ).ncard := by
  classical
  obtain ⟨n, h⟩ := hS.entre k
  rw [X_nivel_etapa h3 h3' M h]
  have e1 : ({i | i ∈ S ∧ 0 ≤ i} : Set ℤ) = ↑((parte k n S).filter (0 ≤ ·)) := by
    ext i
    simp only [Set.mem_ofPred_eq, coe_filter, mem_parte, E, mem_Ico]
    refine ⟨fun hi => ⟨⟨⟨by omega, ?_⟩, hi.1⟩, hi.2⟩, fun hi => ⟨hi.1.2, hi.2⟩⟩
    by_contra hc; exact h.2 i (by omega) hi.1
  have e2 : ({i | i ∉ S ∧ i < 0} : Set ℤ) =
      ↑((Finset.Ico (-(n : ℤ)) 0) \ (parte k n S).filter (¬ 0 ≤ ·)) := by
    ext i
    simp only [Set.mem_ofPred_eq, coe_sdiff, coe_filter, mem_parte, E, mem_Ico, Set.mem_sdiff,
      coe_Ico, Set.mem_Ico]
    constructor
    · intro hi
      refine ⟨⟨?_, hi.2⟩, fun h' => hi.1 h'.1.2⟩
      by_contra hc; exact hi.1 (h.1 i (by omega))
    · intro hi
      exact ⟨fun hs => hi.2 ⟨⟨⟨hi.1.1, by omega⟩, hs⟩, by omega⟩, hi.1.2⟩
  rw [e1, e2, Set.ncard_coe_finset, Set.ncard_coe_finset]
  have hsub : (parte k n S).filter (¬ 0 ≤ ·) ⊆ Finset.Ico (-(n : ℤ)) 0 := by
    intro i hi
    simp only [mem_filter, mem_parte, E, mem_Ico] at hi ⊢
    omega
  have c1 := Finset.card_sdiff_add_card_eq_card hsub
  have c2 := Finset.card_filter_add_card_filter_not (s := parte k n S) (fun i : ℤ => 0 ≤ i)
  have c3 : (Finset.Ico (-(n : ℤ)) 0).card = n := by simp
  omega

/-- `X S ≤ X T` si y solo si `S ⊆ T`: las coordenadas no se confunden. -/
theorem X_le_iff {S T : Set ℤ} (hS : Conm S) (hT : Conm T) :
    X h3 h3' M S ≤ X h3 h3' M T ↔ S ⊆ T := by
  constructor
  · intro hle
    obtain ⟨n, h1, h2⟩ := dos (k := k) hS hT
    have h12 : Entre k n (S ∩ T) := ⟨fun i hi => ⟨h1.1 i hi, h2.1 i hi⟩,
      fun i hi => fun h => h1.2 i hi h.1⟩
    have g := X_inter h3 h3' M hS hT
    have e : X h3 h3' M (S ∩ T) = X h3 h3' M S := le_antisymm (glb_left g) (le_glb g le_rfl hle)
    have n1 := X_nivel_etapa h3 h3' M h12
    have n2 := X_nivel_etapa h3 h3' M h1
    rw [e, n2] at n1
    have hsub : parte k n (S ∩ T) ⊆ parte k n S := by
      rw [parte_inter]; exact inter_subset_left
    have ec := Finset.eq_of_subset_of_card_le hsub (by omega)
    intro i hi
    by_cases hlo : i < -n
    · exact h2.1 i hlo
    · by_cases hhi : (k : ℤ) + n ≤ i
      · exact absurd hi (h1.2 i hhi)
      · have : i ∈ parte k n S := mem_parte.2 ⟨by simp only [E, mem_Ico]; omega, hi⟩
        rw [← ec] at this
        exact (mem_parte.1 this).2.2
  · intro hsub
    have := X_union h3 h3' M hS hT
    rw [Set.union_eq_self_of_subset_left hsub] at this
    rw [this]; exact le_sup_left

/-- La base dada es la de los negativos. -/
theorem X_base : X h3 h3' M (Set.Iio 0) = M.o := by
  have h : Entre k 0 (Set.Iio (0 : ℤ)) :=
    ⟨fun i hi => by simpa using hi, fun i hi => by simp at hi ⊢; omega⟩
  rw [X_eq h3 h3' M h]
  unfold val
  have : parte k 0 (Set.Iio (0 : ℤ)) = ∅ := by
    ext i; simp only [mem_parte, E, mem_Ico, Set.mem_Iio, notMem_empty, iff_false]; omega
  rw [this, J_empty]; rfl

/-- Los ejes dados son los de los índices `0, …, k - 1`. -/
theorem X_eje {i : ℤ} (h0 : 0 ≤ i) (hk : i < k) :
    X h3 h3' M (insert i (Set.Iio 0)) = M.A i := by
  have h : Entre k 0 (insert i (Set.Iio (0 : ℤ))) :=
    ⟨fun j hj => by simp at hj ⊢; omega, fun j hj => by simp at hj ⊢; omega⟩
  rw [X_eq h3 h3' M h]
  unfold val
  have : parte k 0 (insert i (Set.Iio (0 : ℤ))) = insert i ∅ := by
    ext j; simp only [mem_parte, E, mem_Ico, Set.mem_insert_iff, Set.mem_Iio, mem_insert,
      notMem_empty, or_false]; omega
  rw [this, J_insert _ _ (notMem_empty i), J_empty]
  exact sup_eq_left.2 (M.ejes.1 i (by simp only [E, mem_Ico]; omega)).1

end

/-- **Sistema de coordenadas completo.** Con Ax2, Ax4, el Ax3.b y el predecesor secante, todo
sistema finito de ejes `A 0, …, A (k-1)` por `o` se extiende a una familia `X S`, con `S ⊆ ℤ`
conmensurable con los negativos, que lleva `∪` a `⊔`, `∩` al ínfimo, la inclusión al orden y el
número de índices al nivel. -/
theorem sistema_completo (h3 : Suc P) (h3' : Sec P) (o : P) (k : ℕ) (A : ℤ → P)
    (hE : Ejes o A (Finset.Ico 0 (k : ℤ))) :
    ∃ X : Set ℤ → P, X (Set.Iio 0) = o ∧ (∀ i : ℤ, 0 ≤ i → i < k → X (insert i (Set.Iio 0)) = A i) ∧
      ∀ S T, Conm S → Conm T →
        X (S ∪ T) = X S ⊔ X T ∧ IsGLB {X S, X T} (X (S ∩ T)) ∧ (X S ≤ X T ↔ S ⊆ T) ∧
        δ (X S) = δ o + ({i | i ∈ S ∧ 0 ≤ i} : Set ℤ).ncard
          - ({i | i ∉ S ∧ i < 0} : Set ℤ).ncard := by
  let M : Etapa P k 0 := ⟨o, A, by simpa [E] using hE⟩
  exact ⟨X h3 h3' M, X_base h3 h3' M, fun i h0 hk => X_eje h3 h3' M h0 hk, fun S T hS hT =>
    ⟨X_union h3 h3' M hS hT, X_inter h3 h3' M hS hT, X_le_iff h3 h3' M hS hT,
      X_nivel h3 h3' M hS⟩⟩

end CoordCart
