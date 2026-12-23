import Consolidado.Sistema
import Dimz.Exponentes

/-!
# El conglomerado monoidal conmutativo de Marcos Canedo

Formalización del modelo de *Conglomerados Monoidales Conmutativos* (M. Canedo, documento
parcial, octubre de 2023), frente a la opción 1 de «Dimensiones en ℤ».

* Objetos: `ℕ[X]`, sumas formales con coeficientes naturales de `X = X₊ ⊔ X₋`
  (aquí `X₊ = P`, `X₋ = N`, `X = P ⊕ N`).
* `d(x) = 1` en `X₊`, `d(x) = -1` en `X₋`, extendida por linealidad.
* `α ≺ β` (la relación `t`): `β = α + x` con `x ∈ X₊`, o `α = β + x` con `x ∈ X₋`.

La herramienta es el **vector con signo** `vec α : X →₀ ℤ` (`+α(x)` en `X₊`, `-α(x)` en `X₋`):
es inyectivo, su imagen es el «ortante» `Adm` (`≥ 0` en `X₊`, `≤ 0` en `X₋`) y `d = deg ∘ vec`.
Con eso el modelo es un subretículo convexo del modelo de exponentes `X →₀ ℤ`.
-/

set_option linter.style.show false
set_option linter.deprecated false

namespace Dimz

namespace CMC

open Conglomerado EstructuraConglomerado
open scoped Classical

/-- Objetos del conglomerado monoidal conmutativo: elementos de `ℕ[X₊ ⊔ X₋]`. -/
@[ext] structure Obj (P N : Type*) where
  /-- Los coeficientes de la suma formal. -/
  α : (P ⊕ N) →₀ ℕ

variable {P N : Type*}

/-- Signo de un generador: `1` en `X₊`, `-1` en `X₋`. -/
def sg : P ⊕ N → ℤ := Sum.elim (fun _ => 1) (fun _ => -1)

@[simp] theorem sg_inl (p : P) : sg (Sum.inl p : P ⊕ N) = 1 := rfl
@[simp] theorem sg_inr (n : N) : sg (Sum.inr n : P ⊕ N) = -1 := rfl

/-- Vector con signo de una suma formal. -/
noncomputable def vecα (a : (P ⊕ N) →₀ ℕ) : (P ⊕ N) →₀ ℤ :=
  Finsupp.ofSupportFinite (fun i => sg i * (a i : ℤ)) (a.support.finite_toSet.subset fun i hi => by
    simp only [Function.mem_support, ne_eq, Finset.mem_coe, Finsupp.mem_support_iff] at hi ⊢
    intro h; exact hi (by simp [h]))

theorem vecα_apply (a : (P ⊕ N) →₀ ℕ) (i : P ⊕ N) : vecα a i = sg i * (a i : ℤ) := rfl

@[simp] theorem vecα_inl (a : (P ⊕ N) →₀ ℕ) (p : P) : vecα a (Sum.inl p) = (a (Sum.inl p) : ℤ) := by
  simp [vecα_apply]

@[simp] theorem vecα_inr (a : (P ⊕ N) →₀ ℕ) (n : N) :
    vecα a (Sum.inr n) = -(a (Sum.inr n) : ℤ) := by
  simp [vecα_apply]

/-- Vector con signo de un objeto. -/
noncomputable def vec (A : Obj P N) : (P ⊕ N) →₀ ℤ := vecα A.α

@[simp] theorem vec_mk (a : (P ⊕ N) →₀ ℕ) : vec (⟨a⟩ : Obj P N) = vecα a := rfl

/-- El ortante: `≥ 0` en `X₊`, `≤ 0` en `X₋`. -/
def Adm (w : (P ⊕ N) →₀ ℤ) : Prop := (∀ p, 0 ≤ w (Sum.inl p)) ∧ ∀ n, w (Sum.inr n) ≤ 0

theorem adm_vec (A : Obj P N) : Adm (vec A) := ⟨fun p => by simp [vec], fun n => by simp [vec]⟩

/-- El objeto con vector `w` (si `w` está en el ortante). -/
noncomputable def ofVec (w : (P ⊕ N) →₀ ℤ) : Obj P N :=
  ⟨Finsupp.ofSupportFinite (fun i => (sg i * w i).toNat) (w.support.finite_toSet.subset fun i hi => by
    simp only [Function.mem_support, ne_eq, Finset.mem_coe, Finsupp.mem_support_iff] at hi ⊢
    intro h; exact hi (by simp [h]))⟩

theorem ofVec_apply (w : (P ⊕ N) →₀ ℤ) (i : P ⊕ N) : (ofVec w).α i = (sg i * w i).toNat := rfl

theorem vec_ofVec {w : (P ⊕ N) →₀ ℤ} (hw : Adm w) : vec (ofVec w) = w := by
  ext i
  rcases i with p | n
  · have := hw.1 p
    simp only [vec, vecα_inl, ofVec_apply, sg_inl, one_mul]
    omega
  · have := hw.2 n
    simp only [vec, vecα_inr, ofVec_apply, sg_inr, neg_mul, one_mul]
    omega

theorem vec_inj {A B : Obj P N} (h : vec A = vec B) : A = B := by
  ext i
  have := congrArg (· i) h
  rcases i with p | n
  · simp only [vec, vecα_inl] at this; exact_mod_cast this
  · simp only [vec, vecα_inr, neg_inj] at this; exact_mod_cast this

theorem vec_inj_iff {A B : Obj P N} : vec A = vec B ↔ A = B := ⟨vec_inj, fun h => h ▸ rfl⟩

@[simp] theorem vecα_add (a b : (P ⊕ N) →₀ ℕ) : vecα (a + b) = vecα a + vecα b := by
  ext i; rcases i with p | n <;> simp; ring

theorem vecα_single (i : P ⊕ N) (k : ℕ) :
    vecα (Finsupp.single i k) = Finsupp.single i (sg i * k) := by
  ext j
  rcases i with p | n <;> rcases j with q | m <;> simp [vecα_apply, Finsupp.single_apply] <;>
    split_ifs <;> simp

@[simp] theorem vecα_single_inl (p : P) (k : ℕ) :
    vecα (Finsupp.single (Sum.inl p : P ⊕ N) k) = Finsupp.single (Sum.inl p) (k : ℤ) := by
  rw [vecα_single, sg_inl, one_mul]

@[simp] theorem vecα_single_inr (n : N) (k : ℕ) :
    vecα (Finsupp.single (Sum.inr n : P ⊕ N) k) = -Finsupp.single (Sum.inr n) (k : ℤ) := by
  rw [vecα_single, sg_inr, neg_one_mul, Finsupp.single_neg]

@[simp] theorem vecα_zero : vecα (0 : (P ⊕ N) →₀ ℕ) = 0 := by ext i; rcases i <;> simp

/-- La función `d` de Canedo: `d = deg ∘ vec`. -/
noncomputable def d (A : Obj P N) : ℤ := Libre.deg (vec A)

theorem d_mk_add_single (a : (P ⊕ N) →₀ ℕ) (i : P ⊕ N) (k : ℕ) :
    d (⟨a + Finsupp.single i k⟩ : Obj P N) = d ⟨a⟩ + sg i * k := by
  simp only [d, vec_mk, vecα_add, vecα_single, map_add, Libre.deg_single]

/-- La relación `≺` de Canedo (la `t` del conglomerado). -/
def prec (A B : Obj P N) : Prop :=
  (∃ p, B.α = A.α + Finsupp.single (Sum.inl p) 1) ∨
    (∃ n, A.α = B.α + Finsupp.single (Sum.inr n) 1)

/-- `α ≺ β` si y solo si el vector con signo sube una unidad en una coordenada. -/
theorem prec_iff {A B : Obj P N} : prec A B ↔ ∃ i, vec B = vec A + Finsupp.single i 1 := by
  constructor
  · rintro (⟨p, h⟩ | ⟨n, h⟩)
    · exact ⟨Sum.inl p, by rw [vec, h]; simp [vec]⟩
    · refine ⟨Sum.inr n, ?_⟩
      have : vec A = vec B - Finsupp.single (Sum.inr n) 1 := by
        rw [vec, h]; simp [vec, sub_eq_add_neg]
      rw [this]; abel
  · rintro ⟨i, h⟩
    rcases i with p | n
    · left
      refine ⟨p, congrArg Obj.α (vec_inj (B := ⟨A.α + Finsupp.single (Sum.inl p) 1⟩) ?_)⟩
      rw [h]; simp [vec]
    · right
      refine ⟨n, congrArg Obj.α (vec_inj (B := ⟨B.α + Finsupp.single (Sum.inr n) 1⟩) ?_)⟩
      simp only [vec_mk, vecα_add, vecα_single_inr, Nat.cast_one]
      change vec A = vec B + _
      rw [h]; abel

/-- Un vector que sube `e_i` desde el de `A`: lo que aporta un cubrimiento a `d`. -/
theorem d_of_vec_eq {A B : Obj P N} {w : (P ⊕ N) →₀ ℤ} (h : vec B = vec A + w) :
    d B = d A + Libre.deg w := by
  simp only [d, h, map_add]

/-! ## La estructura de conglomerado -/

variable [Nonempty P] [Nonempty N]

noncomputable instance : EstructuraConglomerado (Obj P N) where
  δ := d
  no_vacio := ⟨⟨0⟩⟩
  t := prec
  D0 := by
    intro A B h
    obtain ⟨i, hi⟩ := prec_iff.1 h
    rw [d_of_vec_eq hi, Libre.deg_single]
  D1 A := by
    obtain ⟨p⟩ := (inferInstance : Nonempty P)
    obtain ⟨n⟩ := (inferInstance : Nonempty N)
    refine ⟨⟨⟨A.α + Finsupp.single (Sum.inl p) 1⟩, ?_, Or.inl ⟨p, rfl⟩⟩,
      ⟨⟨A.α + Finsupp.single (Sum.inr n) 1⟩, ?_, Or.inr ⟨n, rfl⟩⟩⟩
    · rw [d_mk_add_single]; simp
    · rw [d_mk_add_single]; simp; ring
  D2 A := by
    obtain ⟨p⟩ := (inferInstance : Nonempty P)
    obtain ⟨n⟩ := (inferInstance : Nonempty N)
    refine ⟨⟨⟨A.α + Finsupp.single (Sum.inl p) 2 + Finsupp.single (Sum.inr n) 1⟩, ?_, ?_⟩,
      ⟨⟨A.α + Finsupp.single (Sum.inr n) 2 + Finsupp.single (Sum.inl p) 1⟩, ?_, ?_⟩⟩
    · rw [d_mk_add_single, d_mk_add_single]; simp; ring
    · rw [prec_iff]; rintro ⟨k, hk⟩
      have := congrArg (· (Sum.inl p)) hk
      simp [vec, Finsupp.single_apply] at this
      split_ifs at this <;> omega
    · rw [d_mk_add_single, d_mk_add_single]; simp; ring
    · rw [prec_iff]; rintro ⟨k, hk⟩
      have := congrArg (· (Sum.inr n)) hk
      simp [vec, Finsupp.single_apply] at this
      split_ifs at this <;> omega

theorem delta_eq (A : Obj P N) : δ A = d A := rfl

theorem delta_eq_deg (A : Obj P N) : δ A = Libre.deg (vec A) := rfl

theorem t_iff (A B : Obj P N) : t A B ↔ prec A B := Iff.rfl

theorem t_iff_vec (A B : Obj P N) : t A B ↔ ∃ i, vec B = vec A + Finsupp.single i 1 := prec_iff

/-- Convexidad del ortante. -/
theorem adm_entre {u w v : (P ⊕ N) →₀ ℤ} (hu : Adm u) (hv : Adm v) (h1 : u ≤ w) (h2 : w ≤ v) :
    Adm w :=
  ⟨fun p => le_trans (hu.1 p) (h1 _), fun n => le_trans (h2 _) (hv.2 n)⟩

theorem adm_sup {u v : (P ⊕ N) →₀ ℤ} (hu : Adm u) (hv : Adm v) : Adm (u ⊔ v) :=
  ⟨fun p => by simp only [Finsupp.sup_apply]; exact le_sup_of_le_left (hu.1 p),
    fun n => by simp only [Finsupp.sup_apply]; exact sup_le (hu.2 n) (hv.2 n)⟩

theorem adm_inf {u v : (P ⊕ N) →₀ ℤ} (hu : Adm u) (hv : Adm v) : Adm (u ⊓ v) :=
  ⟨fun p => by simp only [Finsupp.inf_apply]; exact le_inf (hu.1 p) (hv.1 p),
    fun n => by simp only [Finsupp.inf_apply]; exact inf_le_of_left_le (hu.2 n)⟩

/-! ## `≅` es la igualdad y vale Ax1 (hace falta `|X₋| ≥ 2`) -/

variable [Nontrivial N]

/-- `≺ₜ` (semicongruencia) implica igualdad: cada objeto tiene dos cubiertos inferiores
distintos, `α + y₁` y `α + y₂` con `y₁ ≠ y₂ ∈ X₋`. -/
theorem semicong_eq {A A' : Obj P N} (h : A ≺ₜ A') : A = A' := by
  obtain ⟨-, h⟩ := (semicong_iff_sin_nivel A A').1 h
  obtain ⟨n₁, n₂, hn⟩ := exists_pair_ne N
  obtain ⟨k, hk⟩ := prec_iff.1 (h ⟨A.α + Finsupp.single (Sum.inr n₁) 1⟩ (Or.inr ⟨n₁, rfl⟩))
  obtain ⟨l, hl⟩ := prec_iff.1 (h ⟨A.α + Finsupp.single (Sum.inr n₂) 1⟩ (Or.inr ⟨n₂, rfl⟩))
  by_cases hkn : k = Sum.inr n₁
  · subst hkn
    refine vec_inj ?_
    rw [hk]; ext i; rcases i with p | m <;> simp [vec, Finsupp.single_apply]
  · exfalso
    have e1 := congrArg (· (Sum.inr n₁)) hk
    have e2 := congrArg (· (Sum.inr n₁)) hl
    simp [vec, Finsupp.single_apply, hn, Ne.symm hkn] at e1 e2
    split_ifs at e2 <;> omega

/-- `≅` es la igualdad. -/
theorem cong_iff {A B : Obj P N} : A ≅ₜ B ↔ A = B := by
  constructor
  · intro h; exact semicong_eq ((obs2_1 A B).1 h).1
  · rintro rfl; exact cong_refl A

instance : Ax1 (Obj P N) where
  ax1 _ _ _ _ _ hBC hsc := by rw [semicong_eq hsc]; exact hBC

/-- Paso de una unidad dentro del ortante. -/
theorem existe_paso {A B : Obj P N} (h : vec A ≤ vec B) (hne : vec A ≠ vec B) :
    ∃ A' : Obj P N, t A A' ∧ vec A' ≤ vec B := by
  obtain ⟨i, hi⟩ : ∃ i, vec A i < vec B i := by
    by_contra hall
    push Not at hall
    exact hne (Finsupp.ext fun i => le_antisymm (Finsupp.le_def.1 h i) (hall i))
  have hle : vec A + Finsupp.single i 1 ≤ vec B := by
    rw [Finsupp.le_def]; intro j
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]
    split_ifs with hij
    · subst hij; omega
    · simpa using Finsupp.le_def.1 h j
  have hadm : Adm (vec A + Finsupp.single i 1) :=
    adm_entre (adm_vec A) (adm_vec B) (le_add_of_nonneg_right (by simp)) hle
  exact ⟨ofVec _, prec_iff.2 ⟨i, vec_ofVec hadm⟩, by rw [vec_ofVec hadm]; exact hle⟩

/-- `u` es el orden coordenada a coordenada del vector con signo: más generadores de `X₊`,
menos generadores de `X₋`. -/
theorem u_iff (A B : Obj P N) : A ≤ᵤ B ↔ vec A ≤ vec B := by
  constructor
  · rintro ⟨hle, D, -, hDA, hDB, hDt⟩
    have hA : D (δ A) = A := cong_iff.1 hDA
    have hB : D (δ B) = B := cong_iff.1 hDB
    have key : ∀ k : ℕ, (k : ℤ) ≤ δ B - δ A → vec A ≤ vec (D (δ A + k)) := by
      intro k
      induction k with
      | zero => intro _; simp [hA]
      | succ n ih =>
        intro hn
        push_cast at hn
        obtain ⟨i, hi⟩ := prec_iff.1 (hDt (δ A + n) (by omega) (by omega))
        rw [show δ A + ((n + 1 : ℕ) : ℤ) = δ A + n + 1 by push_cast; ring, hi]
        refine le_trans (ih (by omega)) ?_
        rw [Finsupp.le_def]; intro j
        simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]
        split_ifs <;> omega
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hle)
    have := key k (by omega)
    rwa [show δ A + (k : ℤ) = δ B by omega, hB] at this
  · intro h
    obtain ⟨n, hn⟩ : ∃ n : ℕ, Libre.deg (vec B) - Libre.deg (vec A) = n :=
      Int.eq_ofNat_of_zero_le (sub_nonneg.2 (Libre.deg_mono h))
    induction n generalizing A with
    | zero =>
      exact prop13b (cong_iff.2 (vec_inj (Libre.eq_of_le_of_deg h (by push_cast at hn; omega))))
    | succ n ih =>
      have hne : vec A ≠ vec B := by intro he; rw [he] at hn; push_cast at hn; omega
      obtain ⟨A', hAA', hA'B⟩ := existe_paso h hne
      have hd := D0 A A' hAA'
      refine prop15c (prop13a hAA') (ih A' hA'B ?_)
      rw [← delta_eq_deg, ← delta_eq_deg] at hn ⊢; push_cast at hn; omega

/-- `m(A,B)` siempre existe (no hay paralelas): es el grado del ínfimo coordenada a coordenada. -/
theorem mExiste_mVal (A B : Obj P N) :
    mExiste A B ∧ mVal A B = Libre.deg (vec A ⊓ vec B) := by
  have hadm := adm_inf (adm_vec A) (adm_vec B)
  set D : Obj P N := ofVec (vec A ⊓ vec B)
  have hDA : D ≤ᵤ A := (u_iff _ _).2 (by rw [vec_ofVec hadm]; exact inf_le_left)
  have hDB : D ≤ᵤ B := (u_iff _ _).2 (by rw [vec_ofVec hadm]; exact inf_le_right)
  obtain ⟨hex, hle⟩ := le_mVal hDA hDB
  refine ⟨hex, le_antisymm ?_ (by rw [delta_eq_deg, vec_ofVec hadm] at hle; exact hle)⟩
  obtain ⟨D', hD', hA, hB⟩ := prop22a hex
  rw [u_iff] at hA hB
  rw [← hD', delta_eq_deg]
  exact Libre.deg_mono (le_inf hA hB)

/-- El modelo cumple el **Ax2 reforzado**: `↓` es el ínfimo y `↑` el supremo del ortante. -/
instance ax2Reforzado : Ax2Reforzado (Obj P N) where
  ax2a A B _ := by
    obtain ⟨-, hm⟩ := mExiste_mVal A B
    have hadm := adm_inf (adm_vec A) (adm_vec B)
    refine ⟨ofVec (vec A ⊓ vec B), by rw [hm, delta_eq_deg, vec_ofVec hadm], fun z _ C hC => ?_⟩
    obtain ⟨hz, hCA, hCB⟩ := mem_uInf2.1 hC
    rw [u_iff] at hCA hCB
    exact ⟨hz, (u_iff _ _).2 (by rw [vec_ofVec hadm]; exact le_inf hCA hCB)⟩
  ax2b A B := by
    obtain ⟨hex, hm⟩ := mExiste_mVal A B
    have hadm := adm_sup (adm_vec A) (adm_vec B)
    refine ⟨ofVec (vec A ⊔ vec B), ?_, (u_iff _ _).2 (by rw [vec_ofVec hadm]; exact le_sup_left),
      (u_iff _ _).2 (by rw [vec_ofVec hadm]; exact le_sup_right), fun z _ C hC => ?_⟩
    · rw [prop20b hex, hm, delta_eq_deg, delta_eq_deg, delta_eq_deg, vec_ofVec hadm]
      have := congrArg Libre.deg (Libre.inf_add_sup (vec A) (vec B))
      rw [map_add, map_add] at this
      omega
    · obtain ⟨hz, hAC, hBC⟩ := mem_uSup2.1 hC
      rw [u_iff] at hAC hBC
      exact ⟨hz, (u_iff _ _).2 (by rw [vec_ofVec hadm]; exact sup_le hAC hBC)⟩

/-- El modelo cumple **Ax2** (con igualdades). -/
instance : Ax2 (Obj P N) := ax2_iff_reforzado.2 ax2Reforzado

/-- Un generador negativo fresco (que no aparece en `A` ni en `B`). -/
theorem neg_fresco [Infinite N] (A B : Obj P N) :
    ∃ n : N, vec A (Sum.inr n) = 0 ∧ vec B (Sum.inr n) = 0 := by
  obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset
    ((A.α.support ∪ B.α.support).preimage Sum.inr Sum.inr_injective.injOn)
  simp only [Finset.mem_preimage, Finset.mem_union, Finsupp.mem_support_iff, not_or,
    not_not] at hn
  exact ⟨n, by simp [vec, hn.1], by simp [vec, hn.2]⟩

/-- Un generador positivo fresco. -/
theorem pos_fresco [Infinite P] (A B : Obj P N) :
    ∃ p : P, vec A (Sum.inl p) = 0 ∧ vec B (Sum.inl p) = 0 := by
  obtain ⟨p, hp⟩ := Infinite.exists_notMem_finset
    ((A.α.support ∪ B.α.support).preimage Sum.inl Sum.inl_injective.injOn)
  simp only [Finset.mem_preimage, Finset.mem_union, Finsupp.mem_support_iff, not_or,
    not_not] at hp
  exact ⟨p, by simp [vec, hp.1], by simp [vec, hp.2]⟩

variable [Infinite P] [Infinite N]

/-- El modelo cumple **Ax3**. Para `C` se agregan generadores de `X₋` frescos a `B`; para `D`,
generadores de `X₊` frescos a `A`. Aquí hace falta que `X₋` y `X₊` sean infinitos. -/
instance : Ax3 (Obj P N) where
  ax3a A B hlt hAB z hz := by
    obtain ⟨p, hpA, hpB⟩ := neg_fresco A B
    have hadm : Adm (vec B - Finsupp.single (Sum.inr p) (δ B - z)) := by
      refine ⟨fun q => by simpa using (adm_vec B).1 q, fun m => ?_⟩
      simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_apply]
      have := (adm_vec B).2 m
      split_ifs with h
      · cases h; omega
      · omega
    set C : Obj P N := ofVec (vec B - Finsupp.single (Sum.inr p) (δ B - z))
    have hC : vec C = vec B - Finsupp.single (Sum.inr p) (δ B - z) := vec_ofVec hadm
    refine ⟨C, ?_, ?_⟩
    · rw [delta_eq_deg, hC, map_sub, Libre.deg_single, ← delta_eq_deg]; ring
    have hAB' := (u_iff _ _).1 hAB
    have hCB : C ≤ᵤ B := by
      rw [u_iff, hC, Finsupp.le_def]; intro i
      simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_apply]
      split_ifs <;> omega
    obtain ⟨hAE, hCE⟩ := prop29b A C
    rw [u_iff] at hAE hCE
    have hBE : B ≤ᵤ A ↟ C := by
      rw [u_iff, Finsupp.le_def]; intro i
      by_cases hi : i = Sum.inr p
      · subst hi; rw [hpB]; have := Finsupp.le_def.1 hAE (Sum.inr p); rw [hpA] at this
        exact this
      · have := Finsupp.le_def.1 hCE i
        rw [hC] at this
        simpa [Finsupp.single_apply, Ne.symm hi] using this
    exact prop15b hBE (prop34a hAB hCB)
  ax3b A B hlt hAB w hw := by
    obtain ⟨p, hpA, hpB⟩ := pos_fresco A B
    have hadm : Adm (vec A + Finsupp.single (Sum.inl p) (w - δ A)) := by
      refine ⟨fun q => ?_, fun m => by simpa using (adm_vec A).2 m⟩
      simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]
      have := (adm_vec A).1 q
      split_ifs <;> omega
    set D : Obj P N := ofVec (vec A + Finsupp.single (Sum.inl p) (w - δ A))
    have hD : vec D = vec A + Finsupp.single (Sum.inl p) (w - δ A) := vec_ofVec hadm
    have hAD : A ≤ᵤ D := by
      rw [u_iff, hD, Finsupp.le_def]; intro i
      simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]
      split_ifs <;> omega
    have hex := (le_mVal hAB hAD).1
    refine ⟨D, ?_, hex, ?_⟩
    · rw [delta_eq_deg, hD, map_add, Libre.deg_single, ← delta_eq_deg]; ring
    obtain ⟨-, hGB, hGD⟩ := abajo_spec hex
    rw [u_iff] at hGB hGD
    have hGA : B ↡ D ≤ᵤ A := by
      rw [u_iff, Finsupp.le_def]; intro i
      by_cases hi : i = Sum.inl p
      · subst hi; rw [hpA]; have := Finsupp.le_def.1 hGB (Sum.inl p); rw [hpB] at this
        exact this
      · have := Finsupp.le_def.1 hGD i
        rw [hD] at this
        simpa [Finsupp.single_apply, Ne.symm hi] using this
    exact prop15b (prop34b hex hAB hAD) hGA

end CMC

end Dimz
