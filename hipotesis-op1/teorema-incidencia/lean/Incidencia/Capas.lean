import Resto.DistMinima
import DistribMin.Dedekind

/-!
# Fórmula por capas: cota siempre válida y criterio exacto de distributividad

En un retículo con valuación (Ax4 sobre una cota inferior común), para una familia finita
`f : ι → α` se define, para cada `J`, la **capa**
`w J = v(⋀_J f) − v(⋁_{i ∉ J} (⋀_J f ⊓ f i))` (y `w univ = v(⋀ f)`).

* `v_le_capas`: siempre `v(⋁ f) ≤ Σ_J w J`;
* `criterio_capas`: hay igualdad si y solo si el subretículo generado por la familia es
  distributivo (`D = 0` en él, es decir, no contiene rombos).

Todo vale con niveles enteros de cualquier signo.
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false
set_option linter.deprecated false

namespace Resto
namespace Capas

open Valuado Finset

variable {α : Type*} [Lattice α] [Valuado α] {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- `⋀_J f`; para `J = ∅` se toma `⋁ f`, que está encima de todo lo que genera la familia. -/
noncomputable def g (f : ι → α) (J : Finset ι) : α :=
  if h : J.Nonempty then J.inf' h f else univ.sup' univ_nonempty f

theorem g_ne (f : ι → α) {J : Finset ι} (h : J.Nonempty) : g f J = J.inf' h f := dif_pos h
theorem g_empty (f : ι → α) : g f ∅ = univ.sup' univ_nonempty f := dif_neg Finset.not_nonempty_empty
theorem g_single (f : ι → α) (i : ι) : g f {i} = f i := by
  rw [g_ne f (singleton_nonempty i)]; simp

theorem g_le_top (f : ι → α) (J : Finset ι) : g f J ≤ g f ∅ := by
  rcases J.eq_empty_or_nonempty with rfl | h
  · exact le_rfl
  · obtain ⟨i, hi⟩ := h
    rw [g_ne f ⟨i, hi⟩, g_empty]
    exact (inf'_le f hi).trans (le_sup' f (mem_univ i))

theorem g_union (f : ι → α) (J K : Finset ι) : g f (J ∪ K) = g f J ⊓ g f K := by
  rcases J.eq_empty_or_nonempty with rfl | hJ
  · rw [empty_union, inf_eq_right.2 (g_le_top f K)]
  rcases K.eq_empty_or_nonempty with rfl | hK
  · rw [union_empty, inf_eq_left.2 (g_le_top f J)]
  rw [g_ne f hJ, g_ne f hK, g_ne f (hJ.mono subset_union_left), inf'_union hJ hK]

theorem g_anti (f : ι → α) {J K : Finset ι} (h : J ⊆ K) : g f K ≤ g f J := by
  rw [← union_eq_right.2 h, g_union]; exact inf_le_left

/-! ## Familias de conjuntos cerradas hacia arriba -/

/-- Cerrada hacia arriba y no vacía. -/
def Arr (U : Finset (Finset ι)) : Prop := univ ∈ U ∧ ∀ J ∈ U, ∀ K, J ⊆ K → K ∈ U

theorem Arr.ne {U : Finset (Finset ι)} (h : Arr U) : U.Nonempty := ⟨_, h.1⟩

theorem Arr.union {U V : Finset (Finset ι)} (h : Arr U) (h' : Arr V) : Arr (U ∪ V) :=
  ⟨mem_union_left _ h.1, fun J hJ K hK => by
    rcases mem_union.1 hJ with hj | hj
    · exact mem_union_left _ (h.2 J hj K hK)
    · exact mem_union_right _ (h'.2 J hj K hK)⟩

theorem Arr.inter {U V : Finset (Finset ι)} (h : Arr U) (h' : Arr V) : Arr (U ∩ V) :=
  ⟨mem_inter.2 ⟨h.1, h'.1⟩, fun J hJ K hK =>
    mem_inter.2 ⟨h.2 J (mem_inter.1 hJ).1 K hK, h'.2 J (mem_inter.1 hJ).2 K hK⟩⟩

theorem arr_univ : Arr (univ : Finset (Finset ι)) := ⟨mem_univ _, fun _ _ _ _ => mem_univ _⟩

/-- Supremo de los ínfimos `⋀_J f` con `J ∈ U`. -/
noncomputable def T (f : ι → α) (U : Finset (Finset ι)) : α :=
  if h : U.Nonempty then U.sup' h (g f) else g f ∅

theorem T_ne (f : ι → α) {U : Finset (Finset ι)} (h : U.Nonempty) : T f U = U.sup' h (g f) :=
  dif_pos h

theorem T_union (f : ι → α) {U V : Finset (Finset ι)} (h : U.Nonempty) (h' : V.Nonempty) :
    T f (U ∪ V) = T f U ⊔ T f V := by
  rw [T_ne f h, T_ne f h', T_ne f (h.mono subset_union_left), sup'_union h h']

theorem T_mono (f : ι → α) {U V : Finset (Finset ι)} (h : U.Nonempty) (hUV : U ⊆ V) :
    T f U ≤ T f V := by
  rw [T_ne f h, T_ne f (h.mono hUV)]; exact sup'_mono _ hUV h

theorem g_le_T (f : ι → α) {U : Finset (Finset ι)} {J : Finset ι} (h : J ∈ U) : g f J ≤ T f U := by
  rw [T_ne f ⟨J, h⟩]; exact le_sup' (g f) h

theorem T_univ (f : ι → α) : T f univ = g f ∅ := by
  refine le_antisymm ?_ (g_le_T f (mem_univ _))
  rw [T_ne f ⟨∅, mem_univ _⟩]
  exact sup'_le _ _ fun J _ => g_le_top f J

/-- El supremo de las capas de abajo de `J`. -/
noncomputable def bajo (f : ι → α) (J : Finset ι) (h : Jᶜ.Nonempty) : α :=
  Jᶜ.sup' h fun i => g f (insert i J)

/-- La **capa** de `J`. -/
noncomputable def w (f : ι → α) (J : Finset ι) : ℤ :=
  v (g f J) - if h : Jᶜ.Nonempty then v (bajo f J h) else 0

theorem w_univ (f : ι → α) : w f univ = v (g f univ) := by simp [w]

theorem bajo_le (f : ι → α) {U : Finset (Finset ι)} {J : Finset ι} (h : Jᶜ.Nonempty)
    (hU : ∀ i ∉ J, insert i J ∈ U) : bajo f J h ≤ T f U ⊓ g f J :=
  sup'_le _ _ fun i hi =>
    le_inf (g_le_T f (hU i (mem_compl.1 hi))) (g_anti f (subset_insert i J))

theorem insert_T (f : ι → α) {U : Finset (Finset ι)} (hU : U.Nonempty) (J : Finset ι) :
    T f (insert J U) = T f U ⊔ g f J := by
  rw [T_ne f hU, T_ne f (insert_nonempty J U), sup'_insert, sup_comm]

theorem compl_ne {U : Finset (Finset ι)} (hU : Arr U) {J : Finset ι} (hJ : J ∉ U) :
    Jᶜ.Nonempty := by
  rw [nonempty_iff_ne_empty]
  intro h
  rw [compl_eq_empty_iff] at h
  exact hJ (h ▸ hU.1)

/-- Agregar una capa sube el nivel a lo sumo en `w J`. -/
theorem paso (f : ι → α) {U : Finset (Finset ι)} (hU : Arr U) {J : Finset ι} (hJ : J ∉ U)
    (hJU : Arr (insert J U)) : v (T f (insert J U)) ≤ v (T f U) + w f J := by
  have hc := compl_ne hU hJ
  have hin : ∀ i ∉ J, insert i J ∈ U := fun i hi => by
    rcases mem_insert.1 (hJU.2 J (mem_insert_self _ _) _ (subset_insert i J)) with h | h
    · exact absurd (h ▸ mem_insert_self i J) hi
    · exact h
  have h1 := v_mono (bajo_le f hc hin)
  have h2 := v_mod (T f U) (g f J)
  rw [insert_T f hU.ne, w, dif_pos hc]
  linarith

/-- Entre dos familias cerradas hacia arriba se pasa agregando conjuntos de a uno. -/
theorem existe_paso {U V : Finset (Finset ι)} (hU : Arr U) (hV : Arr V) (hUV : U ⊆ V)
    (hne : U ≠ V) : ∃ J ∈ V, J ∉ U ∧ Arr (insert J U) := by
  have hd : (V \ U).Nonempty := by
    rw [nonempty_iff_ne_empty, Ne, sdiff_eq_empty_iff_subset]
    exact fun h => hne (hUV.antisymm h)
  obtain ⟨J, hJ, hmax⟩ := exists_max_image (V \ U) card hd
  obtain ⟨hJV, hJU⟩ := mem_sdiff.1 hJ
  refine ⟨J, hJV, hJU, mem_insert_of_mem hU.1, fun K hK L hKL => ?_⟩
  rcases mem_insert.1 hK with rfl | hK
  · by_cases hLU : L ∈ U
    · exact mem_insert_of_mem hLU
    · have := hmax L (mem_sdiff.2 ⟨hV.2 K hJV L hKL, hLU⟩)
      rw [eq_of_subset_of_card_le hKL this]
      exact mem_insert_self _ _
  · exact mem_insert_of_mem (hU.2 K hK L hKL)

theorem subir (f : ι → α) {V : Finset (Finset ι)} (hV : Arr V) :
    ∀ n : ℕ, ∀ U : Finset (Finset ι), Arr U → U ⊆ V → (V \ U).card = n →
      v (T f V) ≤ v (T f U) + ∑ J ∈ V \ U, w f J := by
  intro n
  induction n with
  | zero =>
    intro U _ hUV h
    have : U = V := hUV.antisymm (sdiff_eq_empty_iff_subset.1 (card_eq_zero.1 h))
    subst this; simp
  | succ n ih =>
    intro U hU hUV h
    have hne : U ≠ V := by rintro rfl; simp at h
    obtain ⟨J, hJV, hJU, hA⟩ := existe_paso hU hV hUV hne
    have hsub : insert J U ⊆ V := insert_subset hJV hUV
    have hmem : J ∈ V \ U := mem_sdiff.2 ⟨hJV, hJU⟩
    have hsd : V \ insert J U = (V \ U).erase J := by
      ext K; simp only [mem_sdiff, mem_insert, mem_erase]; tauto
    have := ih (insert J U) hA hsub (by rw [hsd, card_erase_of_mem hmem, h]; rfl)
    have hp := paso f hU hJU hA
    have hs := add_sum_erase (V \ U) (w f) hmem
    rw [hsd] at this
    linarith

theorem arr_top : Arr ({univ} : Finset (Finset ι)) :=
  ⟨mem_singleton_self _, fun J hJ K hK => by
    rw [mem_singleton.1 hJ] at hK
    exact mem_singleton.2 (univ_subset_iff.1 hK)⟩

theorem T_top (f : ι → α) : T f {univ} = g f univ := by
  rw [T_ne f (singleton_nonempty _)]; simp

/-- **Cota por capas**, siempre: el nivel de `⋁_{J ∈ U} ⋀_J f` no pasa de la suma de capas. -/
theorem T_le (f : ι → α) {V : Finset (Finset ι)} (hV : Arr V) : v (T f V) ≤ ∑ J ∈ V, w f J := by
  have hs : ({univ} : Finset (Finset ι)) ⊆ V := singleton_subset_iff.2 hV.1
  have := subir f hV _ {univ} arr_top hs rfl
  have h2 := sum_sdiff (f := w f) hs
  rw [sum_singleton, w_univ] at h2
  rw [T_top] at this
  linarith

/-- La suma de todas las capas. -/
noncomputable def suma (f : ι → α) : ℤ := ∑ J : Finset ι, w f J

/-- **`v(⋁ f) ≤ Σ capas`**, sin hipótesis de distributividad. -/
theorem v_le_capas (f : ι → α) : v (univ.sup' univ_nonempty f) ≤ suma f := by
  rw [← g_empty, ← T_univ]; exact T_le f arr_univ

/-- Si la suma total es exacta, toda suma parcial es exacta. -/
theorem T_eq (f : ι → α) (h : v (univ.sup' univ_nonempty f) = suma f)
    {U : Finset (Finset ι)} (hU : Arr U) : v (T f U) = ∑ J ∈ U, w f J := by
  refine le_antisymm (T_le f hU) ?_
  have h1 := subir f arr_univ _ U hU (subset_univ _) rfl
  have h2 := sum_sdiff (f := w f) (subset_univ U)
  rw [T_univ, g_empty, h] at h1
  unfold suma at h1
  linarith

theorem T_inter (f : ι → α) (h : v (univ.sup' univ_nonempty f) = suma f)
    {U V : Finset (Finset ι)} (hU : Arr U) (hV : Arr V) : T f U ⊓ T f V = T f (U ∩ V) := by
  have hI := hU.inter hV
  refine (eq_of_le_v (le_inf (T_mono f hI.ne inter_subset_left)
    (T_mono f hI.ne inter_subset_right)) ?_).symm
  have h1 := v_mod (T f U) (T f V)
  rw [← T_union f hU.ne hV.ne, T_eq f h (hU.union hV), T_eq f h hU, T_eq f h hV] at h1
  have h2 := sum_union_inter (s₁ := U) (s₂ := V) (f := w f)
  rw [T_eq f h hI]
  linarith

/-- Los supremos de ínfimos de la familia forman un subretículo cuando la suma es exacta. -/
noncomputable def sub (f : ι → α) (h : v (univ.sup' univ_nonempty f) = suma f) : Sublattice α where
  carrier := {x | ∃ U, Arr U ∧ x = T f U}
  supClosed' := by
    rintro _ ⟨U, hU, rfl⟩ _ ⟨V, hV, rfl⟩
    exact ⟨_, hU.union hV, (T_union f hU.ne hV.ne).symm⟩
  infClosed' := by
    rintro _ ⟨U, hU, rfl⟩ _ ⟨V, hV, rfl⟩
    exact ⟨_, hU.inter hV, T_inter f h hU hV⟩

theorem distrib_sub (f : ι → α) (h : v (univ.sup' univ_nonempty f) = suma f) :
    DistribEn (sub f h) := by
  rintro _ ⟨U, hU, rfl⟩ _ ⟨V, hV, rfl⟩ _ ⟨W, hW, rfl⟩
  rw [← dist_inf_iff, ← T_union f hV.ne hW.ne, T_inter f h hU (hV.union hW), T_inter f h hU hV,
    T_inter f h hU hW, ← T_union f (hU.inter hV).ne (hU.inter hW).ne, inter_union_distrib_left]

theorem mem_sub (f : ι → α) (h : v (univ.sup' univ_nonempty f) = suma f) (i : ι) :
    f i ∈ sub f h := by
  classical
  refine ⟨univ.filter fun J => i ∈ J, ⟨by simp, fun J hJ K hK => ?_⟩, ?_⟩
  · simp only [mem_filter, mem_univ, true_and] at hJ ⊢; exact hK hJ
  · refine le_antisymm ?_ ?_
    · rw [← g_single f i]
      exact g_le_T f (by simp)
    · rw [T_ne f ⟨{i}, by simp⟩]
      refine sup'_le _ _ fun J hJ => ?_
      simp only [mem_filter, mem_univ, true_and] at hJ
      rw [← g_single f i]
      exact g_anti f (singleton_subset_iff.2 hJ)

/-! ## Recíproco -/

theorem g_mem {L : Sublattice α} (f : ι → α) (hf : ∀ i, f i ∈ L) (J : Finset ι) : g f J ∈ L := by
  unfold g
  split_ifs with h
  · exact inf'_mem_L h hf
  · exact sup'_mem_L _ hf

theorem paso_eq {L : Sublattice α} (hL : DistribEn L) (f : ι → α) (hf : ∀ i, f i ∈ L)
    {U : Finset (Finset ι)} (hU : Arr U) {J : Finset ι} (hJ : J ∉ U)
    (hJU : Arr (insert J U)) : v (T f (insert J U)) = v (T f U) + w f J := by
  have hc := compl_ne hU hJ
  have hin : ∀ i ∉ J, insert i J ∈ U := fun i hi => by
    rcases mem_insert.1 (hJU.2 J (mem_insert_self _ _) _ (subset_insert i J)) with h | h
    · exact absurd (h ▸ mem_insert_self i J) hi
    · exact h
  have key : T f U ⊓ g f J = bajo f J hc := by
    refine le_antisymm ?_ (bajo_le f hc hin)
    rw [inf_comm, T_ne f hU.ne, inf_sup'_en hL (g_mem f hf J) hU.ne (g_mem f hf)]
    refine sup'_le _ _ fun K hK => ?_
    have : ¬ K ⊆ J := fun h => hJ (hU.2 K hK J h)
    obtain ⟨i, hiK, hiJ⟩ := not_subset.1 this
    rw [← g_union]
    refine le_trans (g_anti f ?_) (le_sup' (fun i => g f (insert i J)) (mem_compl.2 hiJ))
    exact insert_subset (mem_union_right _ hiK) subset_union_left
  have h2 := v_mod (T f U) (g f J)
  rw [insert_T f hU.ne, w, dif_pos hc, ← key]
  linarith

theorem subir_eq {L : Sublattice α} (hL : DistribEn L) (f : ι → α) (hf : ∀ i, f i ∈ L)
    {V : Finset (Finset ι)} (hV : Arr V) :
    ∀ n : ℕ, ∀ U : Finset (Finset ι), Arr U → U ⊆ V → (V \ U).card = n →
      v (T f V) = v (T f U) + ∑ J ∈ V \ U, w f J := by
  intro n
  induction n with
  | zero =>
    intro U _ hUV h
    have : U = V := hUV.antisymm (sdiff_eq_empty_iff_subset.1 (card_eq_zero.1 h))
    subst this; simp
  | succ n ih =>
    intro U hU hUV h
    have hne : U ≠ V := by rintro rfl; simp at h
    obtain ⟨J, hJV, hJU, hA⟩ := existe_paso hU hV hUV hne
    have hmem : J ∈ V \ U := mem_sdiff.2 ⟨hJV, hJU⟩
    have hsd : V \ insert J U = (V \ U).erase J := by
      ext K; simp only [mem_sdiff, mem_insert, mem_erase]; tauto
    have := ih (insert J U) hA (insert_subset hJV hUV)
      (by rw [hsd, card_erase_of_mem hmem, h]; rfl)
    have hp := paso_eq hL f hf hU hJU hA
    have hs := add_sum_erase (V \ U) (w f) hmem
    rw [hsd] at this
    linarith

/-- En un subretículo distributivo la suma de capas es exacta. -/
theorem capas_exacta {L : Sublattice α} (hL : DistribEn L) (f : ι → α) (hf : ∀ i, f i ∈ L) :
    v (univ.sup' univ_nonempty f) = suma f := by
  have hs : ({univ} : Finset (Finset ι)) ⊆ univ := subset_univ _
  have := subir_eq hL f hf arr_univ _ {univ} arr_top hs rfl
  have h2 := sum_sdiff (f := w f) hs
  rw [sum_singleton, w_univ] at h2
  rw [T_top, T_univ, g_empty] at this
  unfold suma
  linarith

/-- **Criterio de una sola cuenta.** El subretículo generado por la familia es distributivo si y
solo si el nivel del supremo es la suma de las capas. -/
theorem criterio_capas (f : ι → α) :
    DistribEn (generado (Set.range f)) ↔ v (univ.sup' univ_nonempty f) = suma f := by
  constructor
  · intro h
    exact capas_exacta h f fun i => subset_generado _ ⟨i, rfl⟩
  · intro h a ha b hb c hc
    have hle : generado (Set.range f) ≤ sub f h :=
      sInf_le (by rintro _ ⟨i, rfl⟩; exact mem_sub f h i)
    exact distrib_sub f h a (hle ha) b (hle hb) c (hle hc)

/-- El mismo criterio con rombos: la suma de capas es estrictamente mayor que el nivel del
supremo si y solo si la familia genera un rombo. -/
theorem criterio_rombo (f : ι → α) :
    TieneRombo (generado (Set.range f)) ↔ v (univ.sup' univ_nonempty f) < suma f := by
  rw [lt_iff_le_and_ne, and_iff_right (v_le_capas f), Ne, ← criterio_capas,
    distribEn_iff_sin_rombo, not_not]

/-- La capa escrita con los objetos de la familia. -/
theorem w_eq (f : ι → α) {J : Finset ι} (hJ : J.Nonempty) (hc : Jᶜ.Nonempty) :
    w f J = v (J.inf' hJ f) - v (Jᶜ.sup' hc fun i => J.inf' hJ f ⊓ f i) := by
  rw [w, dif_pos hc, g_ne f hJ]
  congr 2
  unfold bajo
  refine sup'_congr hc rfl fun i _ => ?_
  rw [insert_eq, g_union, g_single, inf_comm, g_ne f hJ]

/-- La capa vacía vale `0`. -/
theorem w_empty (f : ι → α) : w f ∅ = 0 := by
  have hc : (∅ : Finset ι)ᶜ.Nonempty := by rw [compl_empty]; exact univ_nonempty
  have : bajo f ∅ hc = g f ∅ := by
    rw [g_empty]
    unfold bajo
    refine le_antisymm (sup'_le _ _ fun i _ => ?_) (sup'_le _ _ fun i _ => ?_)
    · rw [insert_empty_eq, g_single]; exact le_sup' f (mem_univ i)
    · refine le_trans (le_of_eq ?_) (le_sup' (fun i => g f (insert i ∅)) (by simp : i ∈ (∅ : Finset ι)ᶜ))
      rw [insert_empty_eq, g_single]
  rw [w, dif_pos hc, this, sub_self]

end Capas
end Resto
