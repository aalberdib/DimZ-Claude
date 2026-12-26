import Incidencia.Ideal
import NoEuclidiana.Klein
import Resto.DistMinima

/-!
# El ínfimo ideal en `LinΩ`: existencia y su límite

* `representa_omega`: si `Ω` tiene dos vectores independientes módulo todo objeto (`Amplio Ω`),
  toda familia finita de `LinΩ` tiene representante, y su `μ` es la dimensión relativa de la
  intersección de la familia en `Lin K`. Cumplen `Amplio`: `Lin K`, el modelo afín, el de dos
  hiperplanos y el de Klein.
* `sin_representante`: con `Ω` de tres vectores, `LinΩ` cumple el sistema completo y hay tres
  objetos sin representante, en todo nivel.
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false
set_option linter.deprecated false

namespace Dimz
namespace Incidencia

open Conglomerado EstructuraConglomerado Sato Finsupp

variable {K : Type*} [Field K] {Ω : Set (ℤ →₀ K)} [Fact Ω.Nonempty]

/-- `Ω` tiene dos vectores independientes módulo cualquier subespacio conmensurable. -/
def Amplio (Ω : Set (ℤ →₀ K)) : Prop :=
  ∀ S : Submodule K (ℤ →₀ K), Conm S → ∃ f ∈ Ω, ∃ g ∈ Ω, f ∉ S ∧ g ∉ S ⊔ K ∙ f

theorem conm_span {W : Submodule K (ℤ →₀ K)} (h : Conm W) (f : ℤ →₀ K) : Conm (W ⊔ K ∙ f) := by
  obtain ⟨a, b, hab, h1, h2⟩ := h
  obtain ⟨c, hc⟩ := f.support.bddAbove
  refine ⟨a, max b (c + 1), hab.trans (le_max_left _ _), h1.trans le_sup_left, sup_le
    (h2.trans (S_mono (le_max_left _ _))) ?_⟩
  rw [Submodule.span_singleton_le_iff_mem, S, mem_supported]
  intro i hi
  have := hc hi
  exact lt_of_lt_of_le (Int.lt_add_one_iff.2 this) (le_max_right _ _)

theorem conm_iInf {ι : Type*} [Finite ι] [Nonempty ι] (A : ι → Submodule K (ℤ →₀ K))
    (h : ∀ i, Conm (A i)) : Conm (⨅ i, A i) := by
  classical
  cases nonempty_fintype ι
  have : ∀ s : Finset ι, s.Nonempty → Conm (s.inf A) := by
    intro s hs
    induction hs using Finset.Nonempty.cons_induction with
    | singleton i => simpa using h i
    | cons i s hi hs ih => rw [Finset.inf_cons]; exact Dimz.Sato.conm_inf _ (h i) ih
  rw [← Finset.inf_univ_eq_iInf]
  exact this _ Finset.univ_nonempty

theorem conm_iSup {ι : Type*} [Finite ι] [Nonempty ι] (A : ι → Submodule K (ℤ →₀ K))
    (h : ∀ i, Conm (A i)) : Conm (⨆ i, A i) := by
  classical
  cases nonempty_fintype ι
  have : ∀ s : Finset ι, s.Nonempty → Conm (s.sup A) := by
    intro s hs
    induction hs using Finset.Nonempty.cons_induction with
    | singleton i => simpa using h i
    | cons i s hi hs ih => rw [Finset.sup_cons]; exact Dimz.Sato.conm_sup _ (h i) ih
  rw [← Finset.sup_univ_eq_iSup]
  exact this _ Finset.univ_nonempty

/-- Si `f ∉ S` y todos los `A i` están en `S`, `⋂ (A i + ⟨f⟩) = (⋂ A i) + ⟨f⟩`. -/
theorem inter_mas {ι : Type*} [Nonempty ι] {A : ι → Submodule K (ℤ →₀ K)}
    {S : Submodule K (ℤ →₀ K)} (hA : ∀ i, A i ≤ S) {f x : ℤ →₀ K} (hf : f ∉ S)
    (hx : ∀ i, x ∈ A i ⊔ K ∙ f) : x ∈ (⨅ i, A i) ⊔ K ∙ f := by
  have h : ∀ i, ∃ c : K, x - c • f ∈ A i := fun i => by
    obtain ⟨a, ha, z, hz, rfl⟩ := Submodule.mem_sup.1 (hx i)
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
    exact ⟨c, by simpa using ha⟩
  choose c hc using h
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have he : ∀ i, c i = c i₀ := by
    intro i
    by_contra hne
    apply hf
    have h1 := S.sub_mem (hA i₀ (hc i₀)) (hA i (hc i))
    have h2 : (x - c i₀ • f) - (x - c i • f) = (c i - c i₀) • f := by rw [sub_smul]; abel
    rw [h2] at h1
    have := S.smul_mem (c i - c i₀)⁻¹ h1
    rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.2 hne), one_smul] at this
  refine Submodule.mem_sup.2 ⟨x - c i₀ • f, Submodule.mem_iInf _ |>.2 fun i => he i ▸ hc i,
    c i₀ • f, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self f), by abel⟩

/-- **Existencia del ínfimo ideal en `LinΩ`** con `Ω` amplio: representante y su valor. -/
theorem representa_omega {ι : Type*} [Finite ι] [Nonempty ι] (hΩ : Amplio Ω)
    (A : ι → LinOmega K Ω) :
    ∃ X Y : LinOmega K Ω, Representa A X Y ∧ infimoIdeal X Y = dimRel (⨅ i, (A i).1) := by
  set M : Submodule K (ℤ →₀ K) := ⨅ i, (A i).1 with hM
  have cM : Conm M := conm_iInf _ fun i => (A i).2.1
  set T : Submodule K (ℤ →₀ K) := ⨆ i, (A i).1 with hT
  have cT : Conm T := conm_iSup _ fun i => (A i).2.1
  obtain ⟨f, hfΩ, g, hgΩ, hf, hg⟩ := hΩ T cT
  have hAT : ∀ i, (A i).1 ≤ T := fun i => le_iSup (fun i => (A i).1) i
  have hg' : g ∉ T := fun h => hg (Submodule.mem_sup_left h)
  let X : LinOmega K Ω := ⟨M ⊔ K ∙ f, conm_span cM f, f,
    Submodule.mem_sup_right (Submodule.mem_span_singleton_self f), hfΩ⟩
  let Y : LinOmega K Ω := ⟨M ⊔ K ∙ g, conm_span cM g, g,
    Submodule.mem_sup_right (Submodule.mem_span_singleton_self g), hgΩ⟩
  have hMA : ∀ i, M ≤ (A i).1 := fun i => iInf_le (fun i => (A i).1) i
  have eX : ∀ i, (A i ⇧ X).1 = (A i).1 ⊔ K ∙ f := fun i => by
    rw [arriba_lin]; show (A i).1 ⊔ (M ⊔ K ∙ f) = _
    rw [← sup_assoc, sup_eq_left.2 (hMA i)]
  have eY : ∀ i, (A i ⇧ Y).1 = (A i).1 ⊔ K ∙ g := fun i => by
    rw [arriba_lin]; show (A i).1 ⊔ (M ⊔ K ∙ g) = _
    rw [← sup_assoc, sup_eq_left.2 (hMA i)]
  -- (B + ⟨f⟩) ∩ (B + ⟨g⟩) = B para B ≤ T
  have cort : ∀ B : Submodule K (ℤ →₀ K), B ≤ T → ∀ x, x ∈ B ⊔ K ∙ f → x ∈ B ⊔ K ∙ g → x ∈ B := by
    intro B hB x h1 h2
    obtain ⟨b, hb, z, hz, rfl⟩ := Submodule.mem_sup.1 h2
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
    by_cases hc : c = 0
    · subst hc; simpa using hb
    · exfalso; apply hg
      have h3 : b + c • g ∈ T ⊔ K ∙ f := sup_le_sup_right hB _ h1
      have h4 := Submodule.sub_mem _ h3 (Submodule.mem_sup_left (hB hb) : b ∈ T ⊔ K ∙ f)
      rw [add_sub_cancel_left] at h4
      have := Submodule.smul_mem _ c⁻¹ h4
      rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this
  refine ⟨X, Y, ⟨fun Z hZ => u_lin.2 fun x hx => ?_, fun Z hZ => u_lin.2 fun x hx => ?_,
    fun i Z h1 h2 => u_lin.2 fun x hx => ?_⟩, ?_⟩
  · exact inter_mas hAT hf fun i => eX i ▸ u_lin.1 (hZ i) hx
  · exact inter_mas hAT hg' fun i => eY i ▸ u_lin.1 (hZ i) hx
  · exact cort _ (hAT i) x (eX i ▸ u_lin.1 h1 hx) (eY i ▸ u_lin.1 h2 hx)
  · rw [mu_lin]
    congr 1
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    exact le_antisymm (fun x hx => cort M ((hMA i₀).trans (hAT i₀)) x
      (Submodule.mem_inf.1 hx).1 (Submodule.mem_inf.1 hx).2) (le_inf le_sup_left le_sup_left)

/-! ### Los modelos con `Ω` amplio -/

omit [Fact Ω.Nonempty] in
/-- Basta que `Ω` tenga vectores `h + e m` con `h` fijo y `m` grande. -/
theorem amplio_de (h : ℤ →₀ K) (m₀ : ℤ) (H : ∀ m ≥ m₀, h + single m 1 ∈ Ω) : Amplio Ω := by
  intro S hS
  obtain ⟨a, b, -, -, hb⟩ := conm_span hS h
  have hSb : S ≤ Sato.S K b := le_sup_left.trans hb
  have hhb : h ∈ Sato.S K b := hb (Submodule.mem_sup_right (Submodule.mem_span_singleton_self h))
  set m := max m₀ b with hm
  have ap : ∀ {x : ℤ →₀ K} {i : ℤ}, x ∈ Sato.S K b → b ≤ i → x i = 0 := fun hx hi =>
    apply_eq_zero_of_mem_S hx hi
  have hmb : b ≤ m := le_max_right _ _
  refine ⟨h + single m 1, H m (le_max_left _ _), h + single (m + 1) 1,
    H (m + 1) (by have := le_max_left m₀ b; omega), fun hf => ?_, fun hg => ?_⟩
  · have := ap (hSb hf) hmb
    simp [ap hhb hmb] at this
  · obtain ⟨s, hs, z, hz, hsz⟩ := Submodule.mem_sup.1 hg
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
    have := DFunLike.congr_fun hsz (m + 1)
    simp [ap hhb (show b ≤ m + 1 by omega), ap (hSb hs) (show b ≤ m + 1 by omega)] at this

/-- `Lin K` (todo vector es visible). -/
theorem amplio_lin : Amplio (Set.univ : Set (ℤ →₀ K)) := amplio_de 0 0 fun _ _ => trivial

/-- El modelo afín: `f 0 ≠ 0`. -/
theorem amplio_afin : Amplio {f : ℤ →₀ K | f 0 ≠ 0} :=
  amplio_de (single 0 1) 1 fun m hm => by
    have : m ≠ 0 := by omega
    simp [this]

/-- Dos hiperplanos quitados: `f 0 ≠ 0` y `f 1 ≠ 0`. -/
theorem amplio_dos : Amplio {f : ℤ →₀ K | f 0 ≠ 0 ∧ f 1 ≠ 0} :=
  amplio_de (single 0 1 + single 1 1) 2 fun m hm => by
    have h0 : m ≠ 0 := by omega
    have h1 : m ≠ 1 := by omega
    simp [h0, h1]

/-- El modelo de Klein: `2 e₀ + e_m` es temporal para `m ≥ 1`. -/
theorem amplio_klein : Amplio OmegaH :=
  amplio_de (single 0 2) 1 fun m hm => by
    have h0 : m ≠ 0 := by omega
    have hd : Disjoint (single (0 : ℤ) (2 : ℚ)).support (single m (1 : ℚ)).support := 
      Disjoint.mono support_single_subset support_single_subset (by simpa using h0.symm)
    show qL _ < 0
    unfold qL
    rw [sum_add_index_of_disjoint hd, sum_single_index (by simp), sum_single_index (by simp)]
    simp [h0]
    norm_num

/-! ### Un modelo donde el representante no existe -/

/-- Solo tres vectores visibles. -/
def Tres (n : ℤ) : Set (ℤ →₀ ℚ) :=
  {f | f = single n 1 ∨ f = single (n + 1) 1 ∨ f = single (n + 2) 1}

instance (n : ℤ) : Fact (Tres n).Nonempty := ⟨⟨_, Or.inl rfl⟩⟩

/-- El vector visible `k`. -/
noncomputable def vis (n : ℤ) (k : Fin 3) : ℤ →₀ ℚ := single (n + k) 1

/-- Las ecuaciones de las tres rectas. -/
noncomputable def ec (n : ℤ) : Fin 3 → (ℤ →₀ ℚ) →ₗ[ℚ] ℚ
  | 0 => lapply (n + 1) - lapply (n + 2)
  | 1 => lapply n - lapply (n + 2)
  | 2 => lapply (n + 1) - (2 : ℚ) • lapply n

theorem ec_vis (n : ℤ) (i j : Fin 3) : ec n i (vis n j) = 0 ↔ i = j := by
  fin_cases i <;> fin_cases j <;> simp [ec, vis, Finsupp.lapply_apply]

theorem vis_mem (n : ℤ) (k : Fin 3) : vis n k ∈ Sato.S ℚ (n + 3) :=
  single_mem_supported ℚ _ (by have := k.2; simp only [Set.mem_Iio]; omega)

/-- La recta `i` del triángulo: contiene a la cola `S n` y al vector visible `i`, y a ningún otro. -/
noncomputable def lado (n : ℤ) (i : Fin 3) : LinOmega ℚ (Tres n) :=
  ⟨Sato.S ℚ (n + 3) ⊓ LinearMap.ker (ec n i), ⟨n, n + 3, by omega, by
      refine le_inf (S_mono (by omega)) fun x hx => ?_
      have h : ∀ j, n ≤ j → x j = 0 := fun j hj => apply_eq_zero_of_mem_S hx hj
      rw [LinearMap.mem_ker]
      fin_cases i <;> simp [ec, Finsupp.lapply_apply, h n le_rfl, h (n + 1) (by omega), h (n + 2) (by omega)],
      inf_le_left⟩, vis n i, ⟨vis_mem n i, (ec_vis n i i).2 rfl⟩, by
      fin_cases i <;> simp [vis, Tres]⟩

/-- **Un triángulo sin representante**, sobre la cola `S n` con `n` entero cualquiera: en `LinΩ` con
tres vectores visibles, que cumple el sistema completo (`sistema_omega`), ningún par de objetos
representa el ínfimo ideal de las tres rectas. -/
theorem sin_representante (n : ℤ) : ¬ ∃ X Y : LinOmega ℚ (Tres n), Representa (lado n) X Y := by
  rintro ⟨X, Y, h⟩
  have vis_de : ∀ W : LinOmega ℚ (Tres n), ∃ k, vis n k ∈ W.1 := by
    intro W
    obtain ⟨f, hf, hΩ⟩ := W.2.2
    rcases hΩ with rfl | rfl | rfl
    · exact ⟨0, by simpa [vis] using hf⟩
    · exact ⟨1, by simpa [vis] using hf⟩
    · exact ⟨2, by simpa [vis] using hf⟩
  obtain ⟨i, hi⟩ := vis_de X
  obtain ⟨k, hk⟩ := vis_de Y
  have ex : ∀ i k : Fin 3, ∃ j : Fin 3, j ≠ i ∧ j ≠ k := by decide
  obtain ⟨j, hji, hjk⟩ := ex i k
  let Z : LinOmega ℚ (Tres n) := ⟨Sato.S ℚ (n + 3), ⟨n + 3, n + 3, le_rfl, le_rfl, le_rfl⟩,
    vis n 0, vis_mem n 0, by simp [vis, Tres]⟩
  have sube : ∀ (W : LinOmega ℚ (Tres n)) (l : Fin 3), vis n l ∈ W.1 → j ≠ l →
      Z ≤ᵤ lado n j ⇧ W := by
    intro W l hl hjl
    rw [u_lin, arriba_lin]
    intro x hx
    have hne : ec n j (vis n l) ≠ 0 := fun h => hjl ((ec_vis n j l).1 h)
    set c := ec n j x / ec n j (vis n l) with hc
    refine Submodule.mem_sup.2 ⟨x - c • vis n l, ⟨Submodule.sub_mem _ hx
      (Submodule.smul_mem _ _ (vis_mem n l)), ?_⟩, c • vis n l, Submodule.smul_mem _ _ hl, by abel⟩
    show ec n j _ = 0
    rw [map_sub, map_smul, smul_eq_mul, hc, div_mul_cancel₀ _ hne, sub_self]
  have := u_lin.1 (h.corte j Z (sube X i hi hji) (sube Y k hk hjk)) (vis_mem n i)
  exact hji ((ec_vis n j i).1 this.2)

end Incidencia
end Dimz
