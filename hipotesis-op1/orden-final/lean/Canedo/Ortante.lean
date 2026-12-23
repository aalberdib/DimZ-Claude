import Canedo.Revision

/-!
# La familia de ortantes: generalización del modelo de Canedo

Cada coordenada `i ∈ ι` tiene un **tipo** `τ i`: `ent` (valores en `ℤ`), `pos` (en `ℕ`) o
`neg` (en `−ℕ`). Los objetos son los `v : ι →₀ ℤ` que respetan los tipos, `δ` es la suma de
coordenadas y `t A B` significa `B = A + eᵢ`.

* Todo `ent`: el modelo de exponentes `ι →₀ ℤ` (Canedo `ℚ₊` con `ι = ℕ`).
* `ι = P ⊕ N` con `pos` en `P` y `neg` en `N`: el conglomerado monoidal de Canedo.

Sean `U⁻ = {i | τ i ≠ pos}` (coordenadas sin cota inferior) y `U⁺ = {i | τ i ≠ neg}` (sin
cota superior).

* `rico_iff`: D1–D2 valen ⟺ hay `i ∈ U⁺`, `j ∈ U⁻` con `i ≠ j` (clase `Rico`).
* `caracterizacion`: con `Rico`, el sistema mínimo de la opción 1 ⟺ `U⁻` y `U⁺` infinitos;
  lo mismo para el sistema oficial (`oficial_iff`). Ax2 vale siempre (no hay paralelas).
* `representable_iff`: el modelo es de exponentes ⟺ todas las coordenadas son `ent`.
-/

namespace Dimz

namespace Ortante

open Conglomerado EstructuraConglomerado

/-- Tipo de una coordenada. -/
inductive Tipo
  | ent
  | pos
  | neg
  deriving DecidableEq

variable {ι : Type*} (τ : ι → Tipo)

/-- Vectores que respetan los tipos. -/
def Adm (w : ι →₀ ℤ) : Prop := ∀ i, (τ i = .pos → 0 ≤ w i) ∧ (τ i = .neg → w i ≤ 0)

/-- Objetos del modelo ortante. -/
@[ext] structure Ort where
  v : ι →₀ ℤ
  adm : Adm τ v

/-- Coordenadas sin cota inferior. -/
def Uabajo : Set ι := {i | τ i ≠ .pos}
/-- Coordenadas sin cota superior. -/
def Uarriba : Set ι := {i | τ i ≠ .neg}

/-- Hipótesis mínima para D1–D2. -/
class Rico : Prop where
  ex : ∃ i j, i ≠ j ∧ τ i ≠ .neg ∧ τ j ≠ .pos

variable {τ}

/-! ## Lemas del ortante -/

theorem adm_add_single {w : ι →₀ ℤ} (hw : Adm τ w) {i : ι} (hi : τ i ≠ .neg) {c : ℤ}
    (hc : 0 ≤ c) : Adm τ (w + Finsupp.single i c) := by
  classical
  intro k
  have := hw k
  simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]
  split_ifs with h
  · subst h; exact ⟨fun h1 => by have := this.1 h1; omega, fun h2 => absurd h2 hi⟩
  · simpa using this

theorem adm_sub_single {w : ι →₀ ℤ} (hw : Adm τ w) {j : ι} (hj : τ j ≠ .pos) {c : ℤ}
    (hc : 0 ≤ c) : Adm τ (w - Finsupp.single j c) := by
  classical
  intro k
  have := hw k
  simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_apply]
  split_ifs with h
  · subst h; exact ⟨fun h1 => absurd h1 hj, fun h2 => by have := this.2 h2; omega⟩
  · simpa using this

theorem adm_entre {u w v : ι →₀ ℤ} (hu : Adm τ u) (hv : Adm τ v) (h1 : u ≤ w) (h2 : w ≤ v) :
    Adm τ w := fun i =>
  ⟨fun h => le_trans ((hu i).1 h) (h1 i), fun h => le_trans (h2 i) ((hv i).2 h)⟩

theorem adm_sup {u v : ι →₀ ℤ} (hu : Adm τ u) (hv : Adm τ v) : Adm τ (u ⊔ v) := fun i =>
  ⟨fun h => by simp only [Finsupp.sup_apply]; exact le_sup_of_le_left ((hu i).1 h),
    fun h => by simp only [Finsupp.sup_apply]; exact sup_le ((hu i).2 h) ((hv i).2 h)⟩

theorem adm_inf {u v : ι →₀ ℤ} (hu : Adm τ u) (hv : Adm τ v) : Adm τ (u ⊓ v) := fun i =>
  ⟨fun h => by simp only [Finsupp.inf_apply]; exact le_inf ((hu i).1 h) ((hv i).1 h),
    fun h => by simp only [Finsupp.inf_apply]; exact inf_le_of_left_le ((hu i).2 h)⟩

theorem adm_zero : Adm τ (0 : ι →₀ ℤ) := fun _ => ⟨fun _ => le_rfl, fun _ => le_rfl⟩

/-- La relación `t` concreta. -/
def tO (A B : Ort τ) : Prop := ∃ i, B.v = A.v + Finsupp.single i 1

/-! ## La estructura de conglomerado (con `Rico`) -/

section Estructura

variable [Rico τ]

noncomputable instance : EstructuraConglomerado (Ort τ) where
  δ A := Exponentes.deg A.v
  no_vacio := ⟨⟨0, adm_zero⟩⟩
  t := tO
  D0 := by
    rintro A B ⟨i, hi⟩
    show Exponentes.deg B.v = _
    rw [hi, map_add, Exponentes.deg_single]
  D1 A := by
    obtain ⟨i, j, -, hi, hj⟩ := Rico.ex (τ := τ)
    refine ⟨⟨⟨A.v + Finsupp.single i 1, adm_add_single A.adm hi zero_le_one⟩, ?_, i, rfl⟩,
      ⟨⟨A.v - Finsupp.single j 1, adm_sub_single A.adm hj zero_le_one⟩, ?_, j, ?_⟩⟩
    · show Exponentes.deg _ = Exponentes.deg _ + 1
      rw [map_add, Exponentes.deg_single]
    · show Exponentes.deg _ = Exponentes.deg _ - 1
      rw [map_sub, Exponentes.deg_single]
    · show A.v = A.v - _ + _; abel
  D2 A := by
    classical
    obtain ⟨i, j, hij, hi, hj⟩ := Rico.ex (τ := τ)
    have a1 := adm_sub_single (adm_add_single A.adm hi (c := 2) (by norm_num)) hj zero_le_one
    have a2 := adm_add_single (adm_sub_single A.adm hj (c := 2) (by norm_num)) hi zero_le_one
    refine ⟨⟨⟨_, a1⟩, ?_, ?_⟩, ⟨⟨_, a2⟩, ?_, ?_⟩⟩
    · show Exponentes.deg _ = Exponentes.deg _ + 1
      rw [map_sub, map_add, Exponentes.deg_single, Exponentes.deg_single]; ring
    · rintro ⟨k, hk⟩
      have := congrArg (· j) hk
      simp [Finsupp.single_apply, hij, Ne.symm hij] at this
      split_ifs at this <;> omega
    · show Exponentes.deg _ = Exponentes.deg _ - 1
      rw [map_add, map_sub, Exponentes.deg_single, Exponentes.deg_single]; ring
    · rintro ⟨k, hk⟩
      have := congrArg (· i) hk
      simp [Finsupp.single_apply, hij, Ne.symm hij] at this
      split_ifs at this <;> omega

theorem delta_eq (A : Ort τ) : δ A = Exponentes.deg A.v := rfl

/-- **Todo nivel entero, también los negativos, está ocupado.** -/
theorem todo_nivel (z : ℤ) : ∃ A : Ort τ, δ A = z := by
  obtain ⟨i, j, -, hi, hj⟩ := Rico.ex (τ := τ)
  rcases le_or_gt 0 z with hz | hz
  · exact ⟨⟨_, by simpa using adm_add_single (adm_zero (τ := τ)) hi hz⟩, by
      rw [delta_eq]; simp [Exponentes.deg_single]⟩
  · exact ⟨⟨_, by simpa using adm_sub_single (adm_zero (τ := τ)) hj (c := -z) (by omega)⟩, by
      rw [delta_eq]; simp [Exponentes.deg_single]⟩

theorem t_iff (A B : Ort τ) : t A B ↔ ∃ i, B.v = A.v + Finsupp.single i 1 := Iff.rfl

/-- `≅` es la igualdad (basta un `j ∈ U⁻`). -/
theorem cong_eq {A A' : Ort τ} (h : A ≅ₜ A') : A = A' := by
  classical
  obtain ⟨h1, h2⟩ := (obs2_1 A A').1 h
  obtain ⟨-, h1⟩ := (semicong_iff_sin_nivel A A').1 h1
  obtain ⟨-, h2⟩ := (semicong_iff_sin_nivel A' A).1 h2
  obtain ⟨-, j, -, -, hj⟩ := Rico.ex (τ := τ)
  obtain ⟨k, hk⟩ := (t_iff _ _).1
    (h1 ⟨A.v - Finsupp.single j 1, adm_sub_single A.adm hj zero_le_one⟩ ⟨j, by simp⟩)
  obtain ⟨m, hm⟩ := (t_iff _ _).1
    (h2 ⟨A'.v - Finsupp.single j 1, adm_sub_single A'.adm hj zero_le_one⟩ ⟨j, by simp⟩)
  simp only at hk hm
  by_cases hkj : k = j
  · subst hkj; ext1; rw [hk]; abel
  · exfalso
    rw [hk] at hm
    have := congrArg (· k) hm
    simp [Finsupp.single_apply, hkj] at this
    split_ifs at this <;> omega

theorem cong_iff {A B : Ort τ} : A ≅ₜ B ↔ A = B :=
  ⟨cong_eq, fun h => h ▸ cong_refl A⟩

theorem existe_paso {A B : Ort τ} (h : A.v ≤ B.v) (hne : A.v ≠ B.v) :
    ∃ A' : Ort τ, t A A' ∧ A'.v ≤ B.v := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, A.v i < B.v i := by
    by_contra hall
    push Not at hall
    exact hne (Finsupp.ext fun i => le_antisymm (Finsupp.le_def.1 h i) (hall i))
  have hle : A.v + Finsupp.single i 1 ≤ B.v := by
    rw [Finsupp.le_def]; intro j
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]
    split_ifs with hij
    · subst hij; omega
    · simpa using Finsupp.le_def.1 h j
  have hadm : Adm τ (A.v + Finsupp.single i 1) :=
    adm_entre A.adm B.adm (le_add_of_nonneg_right (by simp)) hle
  exact ⟨⟨_, hadm⟩, ⟨i, rfl⟩, hle⟩

/-- `≤ᵤ` es el orden coordenada a coordenada. -/
theorem u_iff (A B : Ort τ) : A ≤ᵤ B ↔ A.v ≤ B.v := by
  classical
  constructor
  · rintro ⟨hle, D, -, hDA, hDB, hDt⟩
    have hA : D (δ A) = A := cong_iff.1 hDA
    have hB : D (δ B) = B := cong_iff.1 hDB
    have key : ∀ k : ℕ, (k : ℤ) ≤ δ B - δ A → A.v ≤ (D (δ A + k)).v := by
      intro k
      induction k with
      | zero => intro _; simp [hA]
      | succ n ih =>
        intro hn
        push_cast at hn
        obtain ⟨i, hi⟩ := (t_iff _ _).1 (hDt (δ A + n) (by omega) (by omega))
        rw [show δ A + ((n + 1 : ℕ) : ℤ) = δ A + n + 1 by push_cast; ring, hi]
        refine le_trans (ih (by omega)) ?_
        rw [Finsupp.le_def]; intro j
        simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]
        split_ifs <;> omega
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hle)
    have := key k (by omega)
    rwa [show δ A + (k : ℤ) = δ B by omega, hB] at this
  · intro h
    obtain ⟨n, hn⟩ : ∃ n : ℕ, Exponentes.deg B.v - Exponentes.deg A.v = n :=
      Int.eq_ofNat_of_zero_le (sub_nonneg.2 (Exponentes.deg_mono h))
    induction n generalizing A with
    | zero =>
      exact prop13b (cong_iff.2 (Ort.ext (Exponentes.eq_of_le_of_deg h (by push_cast at hn; omega))))
    | succ n ih =>
      have hne : A.v ≠ B.v := by intro he; rw [he] at hn; push_cast at hn; omega
      obtain ⟨A', hAA', hA'B⟩ := existe_paso h hne
      have hd := D0 A A' hAA'
      refine prop15c (prop13a hAA') (ih A' hA'B ?_)
      rw [← delta_eq, ← delta_eq] at hn ⊢; push_cast at hn; omega

/-- Ínfimo y supremo coordenada a coordenada. -/
noncomputable def inf (A B : Ort τ) : Ort τ := ⟨A.v ⊓ B.v, adm_inf A.adm B.adm⟩
noncomputable def sup (A B : Ort τ) : Ort τ := ⟨A.v ⊔ B.v, adm_sup A.adm B.adm⟩

theorem mExiste_mVal (A B : Ort τ) :
    mExiste A B ∧ mVal A B = Exponentes.deg (A.v ⊓ B.v) := by
  have hDA : inf A B ≤ᵤ A := (u_iff _ _).2 inf_le_left
  have hDB : inf A B ≤ᵤ B := (u_iff _ _).2 inf_le_right
  obtain ⟨hex, hle⟩ := le_mVal hDA hDB
  refine ⟨hex, le_antisymm ?_ hle⟩
  obtain ⟨D', hD', hA, hB⟩ := prop22a hex
  rw [u_iff] at hA hB
  rw [← hD', delta_eq]
  exact Exponentes.deg_mono (le_inf hA hB)

/-- **Sin paralelas**: `m(A,B)` existe siempre. -/
theorem sin_paralelas (A B : Ort τ) : mExiste A B := (mExiste_mVal A B).1

instance ax2Reforzado : Ax2Reforzado (Ort τ) where
  ax2a A B _ := by
    obtain ⟨-, hm⟩ := mExiste_mVal A B
    refine ⟨inf A B, by rw [hm]; rfl, fun z _ C hC => ?_⟩
    obtain ⟨hz, hCA, hCB⟩ := mem_uInf2.1 hC
    rw [u_iff] at hCA hCB
    exact ⟨hz, (u_iff _ _).2 (le_inf hCA hCB)⟩
  ax2b A B := by
    obtain ⟨hex, hm⟩ := mExiste_mVal A B
    refine ⟨sup A B, ?_, (u_iff _ _).2 le_sup_left, (u_iff _ _).2 le_sup_right,
      fun z _ C hC => ?_⟩
    · rw [prop20b hex, hm, delta_eq, delta_eq, delta_eq]
      have := congrArg Exponentes.deg (Libre.inf_add_sup A.v B.v)
      rw [map_add, map_add] at this
      show Exponentes.deg (A.v ⊔ B.v) = _
      omega
    · obtain ⟨hz, hAC, hBC⟩ := mem_uSup2.1 hC
      rw [u_iff] at hAC hBC
      exact ⟨hz, (u_iff _ _).2 (sup_le hAC hBC)⟩

/-- **Ax2** vale en toda la familia. -/
instance : Ax2 (Ort τ) := ax2_iff_reforzado.2 ax2Reforzado

/-- Distributividad. -/
theorem distributiva (A B C : Ort τ) : inf A (sup B C) = sup (inf A B) (inf A C) := by
  ext1; ext i; simp only [inf, sup, Finsupp.inf_apply, Finsupp.sup_apply]
  exact inf_sup_left _ _ _

/-- Sin rombo. -/
theorem sin_rombo : ¬ Exponentes.TieneRombo (Ort τ) :=
  fun h => Exponentes.no_encaje_de_rombo h Ort.v u_iff (fun _ => rfl)

/-! ### Necesidad de la infinitud -/

/-- **Si `U⁻` es finito, falla Ax3.a.** -/
theorem ax3a_falla (hfin : (Uabajo τ).Finite) : ¬ Ax3a (Ort τ) := by
  classical
  intro h
  set S := hfin.toFinset
  set a : ι →₀ ℤ := -∑ j ∈ S, Finsupp.single j 1
  have ha : ∀ k, a k = if τ k ≠ .pos then -1 else 0 := by
    intro k
    have : (∑ j ∈ S, Finsupp.single j (1 : ℤ)) k = if k ∈ S then 1 else 0 := by
      rw [Finset.sum_apply']; simp [Finsupp.single_apply]
    simp only [a, Finsupp.neg_apply, this, S, Set.Finite.mem_toFinset]
    by_cases hk : τ k = .pos <;> simp [Uabajo, hk]
  have hadm : Adm τ a := fun k => by rw [ha k]; constructor <;> intro hk <;> simp [hk]
  set A : Ort τ := ⟨a, hadm⟩
  set B : Ort τ := ⟨0, adm_zero⟩
  have hδA : δ A = -(S.card : ℤ) := by
    rw [delta_eq]; simp [A, a, map_neg, map_sum, Exponentes.deg_single]
  have hne : S.Nonempty := by
    obtain ⟨-, j, -, -, hj⟩ := Rico.ex (τ := τ)
    exact ⟨j, by simpa [S, Uabajo] using hj⟩
  have hδB : δ B = 0 := by rw [delta_eq]; simp [B]
  have hAB : A ≤ᵤ B := by
    rw [u_iff]; intro k; show a k ≤ 0; rw [ha k]; split_ifs <;> norm_num
  have hcard := hne.card_pos
  obtain ⟨C, hδC, hCB, hX⟩ := h A B (by omega) hAB (-(S.card : ℤ) - 1) (by omega)
  have hB := hX (sup A C) ((u_iff _ _).2 le_sup_left) ((u_iff _ _).2 le_sup_right)
  rw [u_iff] at hB hCB
  have hC0 : C.v = 0 := by
    ext k
    have h1 : (0 : ℤ) ≤ max (a k) (C.v k) := hB k
    have h2 : C.v k ≤ 0 := hCB k
    have h3 := C.adm k
    rw [ha k] at h1
    simp only [Finsupp.coe_zero, Pi.zero_apply]
    split_ifs at h1 with hk
    · have : 0 ≤ C.v k := by
        rcases le_max_iff.1 h1 with h | h
        · norm_num at h
        · exact h
      omega
    · push Not at hk; have := h3.1 hk; omega
  rw [delta_eq, hC0, map_zero] at hδC
  omega

/-- **Si `U⁺` es finito, falla Ax3.b.** -/
theorem ax3b_falla (hfin : (Uarriba τ).Finite) : ¬ Ax3b (Ort τ) := by
  classical
  intro h
  set S := hfin.toFinset
  set b : ι →₀ ℤ := ∑ j ∈ S, Finsupp.single j 1
  have hb : ∀ k, b k = if τ k ≠ .neg then 1 else 0 := by
    intro k
    have : (∑ j ∈ S, Finsupp.single j (1 : ℤ)) k = if k ∈ S then 1 else 0 := by
      rw [Finset.sum_apply']; simp [Finsupp.single_apply]
    simp only [b, this, S, Set.Finite.mem_toFinset]
    by_cases hk : τ k = .neg <;> simp [Uarriba, hk]
  have hadm : Adm τ b := fun k => by rw [hb k]; constructor <;> intro hk <;> simp [hk]
  set A : Ort τ := ⟨0, adm_zero⟩
  set B : Ort τ := ⟨b, hadm⟩
  have hδB : δ B = (S.card : ℤ) := by
    rw [delta_eq]; simp [B, b, map_sum, Exponentes.deg_single]
  have hne : S.Nonempty := by
    obtain ⟨i, -, -, hi, -⟩ := Rico.ex (τ := τ)
    exact ⟨i, by simpa [S, Uarriba] using hi⟩
  have hδA : δ A = 0 := by rw [delta_eq]; simp [A]
  have hAB : A ≤ᵤ B := by
    rw [u_iff]; intro k; show 0 ≤ b k; rw [hb k]; split_ifs <;> norm_num
  have hcard := hne.card_pos
  obtain ⟨D, hδD, hAD, hX⟩ := h A B (by omega) hAB ((S.card : ℤ) + 1) (by omega)
  have hA := hX (inf B D) ((u_iff _ _).2 inf_le_left) ((u_iff _ _).2 inf_le_right)
  rw [u_iff] at hA hAD
  have hD0 : D.v = 0 := by
    ext k
    have h1 : min (b k) (D.v k) ≤ 0 := hA k
    have h2 : 0 ≤ D.v k := hAD k
    have h3 := D.adm k
    rw [hb k] at h1
    simp only [Finsupp.coe_zero, Pi.zero_apply]
    split_ifs at h1 with hk
    · have : D.v k ≤ 0 := by
        rcases min_le_iff.1 h1 with h | h
        · norm_num at h
        · exact h
      omega
    · push Not at hk; have := h3.2 hk; omega
  rw [delta_eq, hD0, map_zero] at hδD
  omega

/-! ### Representación por exponentes -/

/-- Con todas las coordenadas `ent`, es el modelo de exponentes `ι →₀ ℤ`. -/
theorem representable_de_ent (h : ∀ i, τ i = .ent) : Exponentes.Representable (Ort τ) ι :=
  ⟨Ort.v, u_iff, fun _ => rfl, fun w => ⟨⟨w, fun i => by simp [h i]⟩, rfl⟩⟩

/-- Con una coordenada `pos` o `neg`, **no** es representable por exponentes en ninguna base. -/
theorem no_representable (h : ∃ i, τ i ≠ .ent) (κ : Type*) :
    ¬ Exponentes.Representable (Ort τ) κ := by
  classical
  rintro ⟨φ, hφ, hδ, hsurj⟩
  obtain ⟨p, hp⟩ := h
  have hφeq : ∀ X Y : Ort τ, φ X = φ Y → X = Y := fun X Y he =>
    Ort.ext (le_antisymm ((u_iff X Y).1 ((hφ X Y).2 he.le)) ((u_iff Y X).1 ((hφ Y X).2 he.ge)))
  have hdeg : ∀ X, Exponentes.deg (φ X) = Exponentes.deg X.v := fun X => hδ X
  -- cubierta B ⋖ A con A − B = eⱼ en la imagen
  have cubre : ∀ X Y : Ort τ, X.v ≤ Y.v → Exponentes.deg Y.v = Exponentes.deg X.v + 1 →
      ∃ j, φ Y = φ X + Finsupp.single j 1 := by
    intro X Y hXY hd
    have hle : φ X ≤ φ Y := (hφ X Y).1 ((u_iff X Y).2 hXY)
    obtain ⟨j, hj⟩ := CMC.unitario (y := φ Y - φ X) (sub_nonneg.2 hle)
      (by rw [map_sub, hdeg, hdeg, hd]; ring)
    exact ⟨j, by rw [← hj]; abel⟩
  rcases hτ : τ p with _ | _ | _
  · exact hp hτ
  · -- `p` es `pos`: A = eₚ, B = 0
    have hpn : τ p ≠ .neg := by rw [hτ]; decide
    set B : Ort τ := ⟨0, adm_zero⟩
    set A : Ort τ := ⟨Finsupp.single p 1, by simpa using adm_add_single (adm_zero (τ := τ)) hpn zero_le_one⟩
    obtain ⟨j, hj⟩ := cubre B A (by simp [A, B]) (by simp [A, B, Exponentes.deg_single])
    obtain ⟨C, hC⟩ := hsurj (φ B - Finsupp.single j 1)
    have hCB : C.v ≤ 0 := (u_iff C B).1 ((hφ C B).2 (by rw [hC]; exact sub_le_self _ (by simp)))
    have hdC : Exponentes.deg C.v = -1 := by
      rw [← hdeg, hC, map_sub, Exponentes.deg_single, hdeg]; simp [B]
    set D : Ort τ := ⟨C.v + Finsupp.single p 1, adm_add_single C.adm hpn zero_le_one⟩
    have hDB : φ D = φ B := CMC.intervalo_cadena j
      (by rw [← hC]; exact (hφ C D).1 ((u_iff _ _).2 (le_add_of_nonneg_right (by simp))))
      (by rw [← hj]; exact (hφ D A).1 ((u_iff _ _).2 (add_le_of_nonpos_left hCB)))
      (by rw [hdeg, hdeg]; simp [D, B, map_add, hdC, Exponentes.deg_single])
    have := congrArg (fun X : Ort τ => X.v p) (hφeq _ _ hDB)
    have hp0 := (C.adm p).1 hτ
    simp [D, B] at this; omega
  · -- `p` es `neg`: A = −eₚ, B = 0
    have hpp : τ p ≠ .pos := by rw [hτ]; decide
    set B : Ort τ := ⟨0, adm_zero⟩
    set A : Ort τ := ⟨-Finsupp.single p 1, by simpa using adm_sub_single (adm_zero (τ := τ)) hpp zero_le_one⟩
    obtain ⟨j, hj⟩ := cubre A B (by simp [A, B]) (by simp [A, B, Exponentes.deg_single])
    obtain ⟨E, hE⟩ := hsurj (φ B + Finsupp.single j 1)
    have hBE : 0 ≤ E.v := (u_iff B E).1 ((hφ B E).2 (by rw [hE]; exact le_add_of_nonneg_right (by simp)))
    have hdE : Exponentes.deg E.v = 1 := by
      rw [← hdeg, hE, map_add, Exponentes.deg_single, hdeg]; simp [B]
    set D : Ort τ := ⟨E.v - Finsupp.single p 1, adm_sub_single E.adm hpp zero_le_one⟩
    have hφA : φ A = φ B - Finsupp.single j 1 := by rw [hj]; abel
    have hDB : φ D = φ B := CMC.intervalo_cadena j
      (by rw [← hφA]; exact (hφ A D).1 ((u_iff _ _).2 (by
        show -Finsupp.single p 1 ≤ E.v - Finsupp.single p 1
        rw [sub_eq_add_neg, add_comm]; exact le_add_of_nonneg_right hBE)))
      (by rw [← hE]; exact (hφ D E).1 ((u_iff _ _).2 (sub_le_self _ (by simp))))
      (by rw [hdeg, hdeg]; simp [D, B, map_sub, hdE, Exponentes.deg_single])
    have := congrArg (fun X : Ort τ => X.v p) (hφeq _ _ hDB)
    have hp0 := (E.adm p).2 hτ
    simp [D, B] at this; omega

/-- **Representable por exponentes ⟺ todas las coordenadas son `ent`.** -/
theorem representable_iff : Exponentes.Representable (Ort τ) ι ↔ ∀ i, τ i = .ent := by
  constructor
  · intro hκ
    by_contra hc; push Not at hc
    exact no_representable hc ι hκ
  · exact representable_de_ent

end Estructura

/-! ## Suficiencia: `U⁻` y `U⁺` infinitos -/

section Infinito

variable [Rico τ] (hab : (Uabajo τ).Infinite) (har : (Uarriba τ).Infinite)
include hab

theorem fresco_abajo (A B : Ort τ) : ∃ j, τ j ≠ .pos ∧ A.v j = 0 ∧ B.v j = 0 := by
  classical
  obtain ⟨j, hj, hjS⟩ := (hab.diff (A.v.support ∪ B.v.support).finite_toSet).nonempty
  simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, Finsupp.mem_support_iff,
    not_or, not_not] at hjS
  exact ⟨j, hj, hjS⟩

/-- Con `U⁻` infinito, `≺ₜ` es la igualdad (dos cubiertas inferiores distintas). -/
theorem semicong_eq {A A' : Ort τ} (h : A ≺ₜ A') : A = A' := by
  classical
  obtain ⟨-, h⟩ := (semicong_iff_sin_nivel A A').1 h
  obtain ⟨j₁, hj₁⟩ := hab.nonempty
  obtain ⟨j₂, hj₂, hne⟩ := (hab.diff (Set.finite_singleton j₁)).nonempty
  have hne : j₂ ≠ j₁ := hne
  obtain ⟨k, hk⟩ := (t_iff _ _).1
    (h ⟨A.v - Finsupp.single j₁ 1, adm_sub_single A.adm hj₁ zero_le_one⟩ ⟨j₁, by simp⟩)
  obtain ⟨l, hl⟩ := (t_iff _ _).1
    (h ⟨A.v - Finsupp.single j₂ 1, adm_sub_single A.adm hj₂ zero_le_one⟩ ⟨j₂, by simp⟩)
  simp only at hk hl
  by_cases hkj : k = j₁
  · subst hkj; ext1; rw [hk]; abel
  · exfalso
    rw [hk] at hl
    have := congrArg (· j₁) hl
    simp [Finsupp.single_apply, hkj, Ne.symm hkj, hne, Ne.symm hne] at this
    split_ifs at this <;> omega

theorem ax1 : Ax1 (Ort τ) where
  ax1 _ _ _ _ _ hBC hsc := by rw [semicong_eq hab hsc]; exact hBC

omit hab in
include har in
theorem fresco_arriba (A B : Ort τ) : ∃ i, τ i ≠ .neg ∧ A.v i = 0 ∧ B.v i = 0 := by
  classical
  obtain ⟨j, hj, hjS⟩ := (har.diff (A.v.support ∪ B.v.support).finite_toSet).nonempty
  simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, Finsupp.mem_support_iff,
    not_or, not_not] at hjS
  exact ⟨j, hj, hjS⟩

include har in
theorem ax3 : Ax3 (Ort τ) where
  ax3a A B hlt hAB z hz := by
    classical
    obtain ⟨p, hp, hpA, hpB⟩ := fresco_abajo hab A B
    have hk : 0 ≤ δ B - z := by omega
    set C : Ort τ := ⟨B.v - Finsupp.single p (δ B - z), adm_sub_single B.adm hp hk⟩
    refine ⟨C, ?_, ?_⟩
    · rw [delta_eq]; simp only [C, map_sub, Exponentes.deg_single]; rw [← delta_eq]; ring
    have hAB' := (u_iff _ _).1 hAB
    have hCB : C ≤ᵤ B := (u_iff _ _).2 (sub_le_self _ (by simpa using hk))
    obtain ⟨hAE, hCE⟩ := prop29b A C
    rw [u_iff] at hAE hCE
    have hBE : B ≤ᵤ A ↟ C := by
      rw [u_iff, Finsupp.le_def]; intro i
      by_cases hi : i = p
      · subst hi; rw [hpB]; have := Finsupp.le_def.1 hAE i; rw [hpA] at this; exact this
      · have := Finsupp.le_def.1 hCE i
        simpa [C, Finsupp.single_apply, Ne.symm hi] using this
    exact prop15b hBE (prop34a hAB hCB)
  ax3b A B hlt hAB w hw := by
    classical
    obtain ⟨p, hp, hpA, hpB⟩ := fresco_arriba har A B
    have hk : 0 ≤ w - δ A := by omega
    set D : Ort τ := ⟨A.v + Finsupp.single p (w - δ A), adm_add_single A.adm hp hk⟩
    have hAD : A ≤ᵤ D := (u_iff _ _).2 (le_add_of_nonneg_right (by simpa using hk))
    have hex := (le_mVal hAB hAD).1
    refine ⟨D, ?_, hex, ?_⟩
    · rw [delta_eq]; simp only [D, map_add, Exponentes.deg_single]; rw [← delta_eq]; ring
    obtain ⟨-, hGB, hGD⟩ := abajo_spec hex
    rw [u_iff] at hGB hGD
    have hGA : B ↡ D ≤ᵤ A := by
      rw [u_iff, Finsupp.le_def]; intro i
      by_cases hi : i = p
      · subst hi; rw [hpA]; have := Finsupp.le_def.1 hGB i; rw [hpB] at this; exact this
      · have := Finsupp.le_def.1 hGD i
        simpa [D, Finsupp.single_apply, Ne.symm hi] using this
    exact prop15b (prop34b hex hAB hAD) hGA

end Infinito

/-! ## Caracterización -/

section Caracterizacion

variable [Rico τ]

/-- **El sistema mínimo de la opción 1 vale ⟺ `U⁻` y `U⁺` son infinitos.** -/
theorem caracterizacion :
    SistemaMinimo (Ort τ) ↔ (Uabajo τ).Infinite ∧ (Uarriba τ).Infinite := by
  constructor
  · rintro ⟨-, -, h3a, h3b, -, -⟩
    exact ⟨fun hf => ax3a_falla hf h3a, fun hf => ax3b_falla hf h3b⟩
  · rintro ⟨hab, har⟩
    haveI := ax1 hab
    haveI := ax3 hab har
    exact EstructuraConglomerado.oficial_implica_minimo

/-- **El sistema oficial (Ax1, Ax3; Ax2 vale siempre) ⟺ `U⁻` y `U⁺` infinitos.** -/
theorem oficial_iff :
    (Ax1 (Ort τ) ∧ Ax3 (Ort τ)) ↔ (Uabajo τ).Infinite ∧ (Uarriba τ).Infinite := by
  constructor
  · rintro ⟨h1, h3⟩
    exact caracterizacion.1 EstructuraConglomerado.oficial_implica_minimo
  · rintro ⟨hab, har⟩
    exact ⟨ax1 hab, ax3 hab har⟩

attribute [local instance] EstructuraConglomerado.congSetoid in
open Hilbert Hilbert.Puente in
/-- **Grupo I de Hilbert generalizado** en todo nivel, para toda la familia admisible. -/
theorem hilbert (hab : (Uabajo τ).Infinite) (har : (Uarriba τ).Infinite) (d : ℤ) :
    ∃ i2 : Ax2O (Ort τ), ∃ i3 : Ax3O (Ort τ),
      ∃ o Ω : ClaseO (Ort τ), EstructuraO.δ o = d ∧ EspacioN o 3 Ω ∧ Separa o Ω := by
  haveI : Nonempty (Ort τ) := ⟨⟨0, adm_zero⟩⟩
  exact Hilbert.Consolidado.hilbert_grupo_I (caracterizacion.2 ⟨hab, har⟩) d

end Caracterizacion

/-! ## `Rico` es exactamente D1–D2 -/

/-- D1 y D2 para la relación concreta `tO`, sin suponer `Rico`. -/
def D12 (τ : ι → Tipo) : Prop :=
  ∀ A : Ort τ, (∃ B, Exponentes.deg B.v = Exponentes.deg A.v + 1 ∧ tO A B) ∧
    (∃ C, Exponentes.deg C.v = Exponentes.deg A.v - 1 ∧ tO C A) ∧
    (∃ B', Exponentes.deg B'.v = Exponentes.deg A.v + 1 ∧ ¬ tO A B')

theorem rico_iff : D12 τ ↔ Rico τ := by
  classical
  constructor
  · intro h
    obtain ⟨⟨B, -, i, hi⟩, ⟨C, -, j, hj⟩, ⟨B', hB', hnt⟩⟩ := h ⟨0, adm_zero⟩
    simp only [zero_add] at hi
    have hi' : τ i ≠ .neg := by
      intro hn; have := (B.adm i).2 hn; rw [hi] at this; simp at this
    have hj' : τ j ≠ .pos := by
      intro hp; have := (C.adm j).1 hp
      have e := congrArg (· j) hj; simp at e; omega
    by_cases hij : i = j
    · subst hij
      by_cases hk : ∃ k, k ≠ i
      · obtain ⟨k, hk⟩ := hk
        rcases hτk : τ k with _ | _ | _
        · exact ⟨⟨k, i, hk, by rw [hτk]; decide, hj'⟩⟩
        · exact ⟨⟨k, i, hk, by rw [hτk]; decide, hj'⟩⟩
        · exact ⟨⟨i, k, Ne.symm hk, hi', by rw [hτk]; decide⟩⟩
      · push Not at hk
        exfalso; apply hnt
        refine ⟨i, ?_⟩
        simp only [zero_add]
        have hsupp : B'.v = Finsupp.single i (B'.v i) := by
          ext k; rw [hk k]; simp
        have hd := hB'; simp only [map_zero, zero_add] at hd
        rw [hsupp, Exponentes.deg_single] at hd
        rw [hsupp, hd]
    · exact ⟨⟨i, j, hij, hi', hj'⟩⟩
  · intro hR A
    exact ⟨(EstructuraConglomerado.D1 A).1, (EstructuraConglomerado.D1 A).2,
      (EstructuraConglomerado.D2 A).1⟩

/-! ## El modelo de Canedo es el caso `X₊ ↦ pos`, `X₋ ↦ neg` -/

/-- Tipos del modelo de Canedo. -/
def tipoCanedo {P N : Type*} : P ⊕ N → Tipo := Sum.elim (fun _ => .pos) (fun _ => .neg)

/-- Inmersión del modelo de Canedo: el vector con signo es admisible para `tipoCanedo`. -/
noncomputable def deCanedo {P N : Type*} (A : CMC.Obj P N) : Ort (tipoCanedo (P := P) (N := N)) :=
  ⟨CMC.vec A, fun i => by
    rcases i with p | n
    · exact ⟨fun _ => (CMC.adm_vec A).1 p, fun h => by simp [tipoCanedo] at h⟩
    · exact ⟨fun h => by simp [tipoCanedo] at h, fun _ => (CMC.adm_vec A).2 n⟩⟩

/-- Es biyectiva, conserva `δ` y la relación `t` (luego es un isomorfismo de conglomerados). -/
theorem deCanedo_iso {P N : Type*} [Nonempty P] [Nonempty N] :
    Function.Bijective (deCanedo (P := P) (N := N)) ∧
      (∀ A : CMC.Obj P N, Exponentes.deg (deCanedo A).v = δ A) ∧
      ∀ A B : CMC.Obj P N, t A B ↔ tO (deCanedo A) (deCanedo B) := by
  refine ⟨⟨fun A B h => CMC.vec_inj (congrArg Ort.v h), fun w => ?_⟩, fun _ => rfl,
    fun A B => CMC.t_iff_vec A B⟩
  have hw : CMC.Adm w.v := ⟨fun p => (w.adm (Sum.inl p)).1 rfl, fun n => (w.adm (Sum.inr n)).2 rfl⟩
  exact ⟨CMC.ofVec w.v, Ort.ext (CMC.vec_ofVec hw)⟩

/-- Para Canedo, `U⁻ = X₋` y `U⁺ = X₊`. -/
theorem canedo_U {P N : Type*} :
    Uabajo (tipoCanedo (P := P) (N := N)) = Set.range Sum.inr ∧
      Uarriba (tipoCanedo (P := P) (N := N)) = Set.range Sum.inl := by
  constructor <;> ext i <;> rcases i with p | n <;> simp [Uabajo, Uarriba, tipoCanedo]

end Ortante

end Dimz
