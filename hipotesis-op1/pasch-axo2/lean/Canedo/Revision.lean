import Canedo.Modelo

/-!
# Revisión del documento de Canedo frente a la opción 1

1. **Resultado principal**: con `X₊` y `X₋` infinitos, el modelo cumple el sistema oficial
   (Ax1, Ax2, Ax3), luego el sistema mínimo de la opción 1, no tiene paralelas y cumple el
   grupo I de Hilbert generalizado en todo nivel.
2. **Novedad**: no tiene rombo (no es isomorfo a `Lin K`) y **no es representable por
   exponentes** en ninguna base `ι` (no es isomorfo a Canedo `ℚ₊` ni a ningún `ι →₀ ℤ`).
3. **Las operaciones `∨`, `∧` del documento** (máx. en `X₊`, mín. en `X₋`) son el supremo y el
   ínfimo del orden; vale la igualdad fundamental `d(x∨y) + d(x∧y) = dx + dy`.
4. **Errores del documento**, cada uno con contraejemplo, y su versión corregida.
-/

namespace Dimz

namespace CMC

open Conglomerado EstructuraConglomerado

variable {P N : Type*}

/-! ## Cálculos básicos de `d` -/

theorem d_single_inl (p : P) (k : ℕ) :
    d (⟨Finsupp.single (Sum.inl p) k⟩ : Obj P N) = k := by
  simp [d, Libre.deg_single]

theorem d_single_inr (n : N) (k : ℕ) :
    d (⟨Finsupp.single (Sum.inr n) k⟩ : Obj P N) = -k := by
  simp [d, map_neg, Libre.deg_single]

/-! ## Errores de §2 (monoide libre y dual) -/

/-- **Prop. (Hahn), tal como está escrita, es falsa**: si `X₋ ≠ ∅`, `d` no es suma de
morfismos a `ℕ` (toma el valor `-1`). -/
theorem hahn_falla [Nonempty N] :
    ¬ ∃ f g h : ((P ⊕ N) →₀ ℕ) →+ ℕ, ∀ a, d (⟨a⟩ : Obj P N) = (f a : ℤ) + g a + h a := by
  rintro ⟨f, g, h, hfgh⟩
  obtain ⟨n⟩ := ‹Nonempty N›
  have := hfgh (Finsupp.single (Sum.inr n) 1)
  rw [d_single_inr] at this
  have h1 := Int.natCast_nonneg (f (Finsupp.single (Sum.inr n) 1))
  have h2 := Int.natCast_nonneg (g (Finsupp.single (Sum.inr n) 1))
  have h3 := Int.natCast_nonneg (h (Finsupp.single (Sum.inr n) 1))
  push_cast at this; omega

/-- Suma de coeficientes de un lado de `X`. -/
noncomputable def ladoP : ((P ⊕ N) →₀ ℕ) →+ ℕ :=
  Finsupp.liftAddHom (Sum.elim (fun _ => AddMonoidHom.id ℕ) (fun _ => 0))

noncomputable def ladoN : ((P ⊕ N) →₀ ℕ) →+ ℕ :=
  Finsupp.liftAddHom (Sum.elim (fun _ => 0) (fun _ => AddMonoidHom.id ℕ))

/-- **Versión corregida**: `d = d₊ − d₋` con `d₊, d₋ ∈ Hom(ℕ[X], ℕ)`. -/
theorem hahn_corregido (a : (P ⊕ N) →₀ ℕ) :
    d (⟨a⟩ : Obj P N) = (ladoP a : ℤ) - ladoN a := by
  induction a using Finsupp.induction_linear with
  | zero => simp [d]
  | add a b ha hb =>
    simp only [d, vec_mk, vecα_add, map_add] at ha hb ⊢
    rw [ha, hb]; push_cast; ring
  | single i k =>
    rcases i with p | n
    · rw [d_single_inl]; simp [ladoP, ladoN]
    · rw [d_single_inr]; simp [ladoP, ladoN]

/-- **Obs. «`d` sobreyectiva ⇒ `X₊`, `X₋` infinitos» es falsa**: con `X₊ = X₋ = {∗}`,
`d` ya es sobreyectiva. -/
theorem sobreyectiva_finito : Function.Surjective (d : Obj Unit Unit → ℤ) := by
  intro z
  rcases le_or_gt 0 z with hz | hz
  · refine ⟨⟨Finsupp.single (Sum.inl ()) z.toNat⟩, ?_⟩
    rw [d_single_inl]; omega
  · refine ⟨⟨Finsupp.single (Sum.inr ()) (-z).toNat⟩, ?_⟩
    rw [d_single_inr]; omega

/-! ## Ejemplos 2 y 4 de §2 -/

/-- **Ejemplo 2 es falso**: en `ℤ²` con `d(e₊) = 1`, `d(e₋) = -1`, el subespacio
`V = ⟨e₊ + e₋⟩` no es `V₊ ⊕ V₋` (ambos son `0`). -/
theorem ejemplo2_falla :
    let w : Bool → ℤ := fun _ => 1
    let V : Submodule ℤ (Bool → ℤ) := Submodule.span ℤ {w}
    let Vp : Submodule ℤ (Bool → ℤ) := LinearMap.ker (LinearMap.proj false)
    let Vn : Submodule ℤ (Bool → ℤ) := LinearMap.ker (LinearMap.proj true)
    V ⊓ Vp = ⊥ ∧ V ⊓ Vn = ⊥ ∧ V ≠ (V ⊓ Vp) ⊔ (V ⊓ Vn) := by
  intro w V Vp Vn
  have key : ∀ b : Bool, V ⊓ LinearMap.ker (LinearMap.proj b) = ⊥ := by
    intro b
    rw [eq_bot_iff]; rintro x ⟨hxV, hxK⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hxV
    have : c * 1 = 0 := by simpa [w] using hxK
    simp only [mul_one] at this
    subst this; simp
  refine ⟨key false, key true, ?_⟩
  rw [key false, key true, sup_bot_eq]
  intro hV
  have : w ∈ V := Submodule.subset_span rfl
  rw [hV, Submodule.mem_bot] at this
  have := congrFun this true
  simp [w] at this

/-- **Ejemplo 4 es falso**: con `b(x,x) = x₁² − x₂²`, `V₊ = {b(x,x) > 0}` no es subespacio
(no contiene a `0` ni es cerrado bajo la suma). -/
theorem ejemplo4_falla :
    let Vp : Set (ℚ × ℚ) := {x | 0 < x.1 ^ 2 - x.2 ^ 2}
    (0 : ℚ × ℚ) ∉ Vp ∧ ((2, 1) : ℚ × ℚ) ∈ Vp ∧ ((-2, 1) : ℚ × ℚ) ∈ Vp ∧
      ((2, 1) + (-2, 1) : ℚ × ℚ) ∉ Vp := by
  intro Vp
  simp only [Vp, Set.mem_setOf_eq, Prod.mk_add_mk]
  norm_num

/-! ## El modelo como conglomerado: resultados principales -/

instance : Nonempty (Obj P N) := ⟨⟨0⟩⟩

section Principal

variable [Nonempty P] [Nontrivial N]

/-- `vec` es un encaje de orden que lee `δ` en el modelo de exponentes `X →₀ ℤ`. -/
theorem encaje_exponentes :
    (∀ A B : Obj P N, A ≤ᵤ B ↔ vec A ≤ vec B) ∧ (∀ A : Obj P N, Exponentes.deg (vec A) = δ A) :=
  ⟨u_iff, fun _ => rfl⟩

/-- **Sin paralelas**: todo par tiene `m` (cota inferior común de nivel máximo). -/
theorem sin_paralelas (A B : Obj P N) : mExiste A B := (mExiste_mVal A B).1

/-- **Sin rombo** (luego no es isomorfo a ningún `Lin K`). -/
theorem sin_rombo : ¬ Exponentes.TieneRombo (Obj P N) :=
  fun h => Exponentes.no_encaje_de_rombo h vec u_iff (fun _ => rfl)

/-! ### No representable por exponentes -/

/-- Un vector `≥ 0` de grado `1` es un vector unitario. -/
theorem unitario {ι : Type*} {y : ι →₀ ℤ} (h0 : 0 ≤ y) (h1 : Exponentes.deg y = 1) :
    ∃ j, y = Finsupp.single j 1 := by
  have hne : y ≠ 0 := by rintro rfl; simp at h1
  obtain ⟨j, hj⟩ : ∃ j, y j ≠ 0 := by
    by_contra hc; push_neg at hc; exact hne (Finsupp.ext hc)
  have hpos : 1 ≤ y j := by have := Finsupp.le_def.1 h0 j; simp at this; omega
  have hle : Finsupp.single j 1 ≤ y := by
    rw [Finsupp.le_def]; intro k
    by_cases hk : k = j
    · subst hk; simpa using hpos
    · simpa [Finsupp.single_apply, Ne.symm hk] using Finsupp.le_def.1 h0 k
  exact ⟨j, (Exponentes.eq_of_le_of_deg hle (by rw [Exponentes.deg_single, h1])).symm⟩

/-- En `ι →₀ ℤ`, el intervalo `[v − eⱼ, v + eⱼ]` es una cadena: su único elemento de grado
`deg v` es `v`. -/
theorem intervalo_cadena {ι : Type*} {v w : ι →₀ ℤ} (j : ι)
    (h1 : v - Finsupp.single j 1 ≤ w) (h2 : w ≤ v + Finsupp.single j 1)
    (hd : Exponentes.deg w = Exponentes.deg v) : w = v := by
  have hle : w ≤ v ∨ v ≤ w := by
    by_cases hj : w j ≤ v j
    · left; rw [Finsupp.le_def]; intro k
      by_cases hk : k = j
      · subst hk; exact hj
      · simpa [Finsupp.single_apply, Ne.symm hk] using Finsupp.le_def.1 h2 k
    · right; rw [Finsupp.le_def]; intro k
      by_cases hk : k = j
      · subst hk; omega
      · simpa [Finsupp.single_apply, Ne.symm hk] using Finsupp.le_def.1 h1 k
  rcases hle with h | h
  · exact Exponentes.eq_of_le_of_deg h hd
  · exact (Exponentes.eq_of_le_of_deg h hd.symm).symm

/-- **El modelo de Canedo no es representable por exponentes**, en ninguna base `ι`: no es
isomorfo (con su orden y su `δ`) a `ι →₀ ℤ`, en particular no es isomorfo al modelo `ℚ₊`. -/
theorem no_representable (ι : Type*) : ¬ Exponentes.Representable (Obj P N) ι := by
  rintro ⟨φ, hφ, hδ, hsurj⟩
  obtain ⟨p⟩ := ‹Nonempty P›
  set A : Obj P N := ⟨Finsupp.single (Sum.inl p) 1⟩
  set B : Obj P N := ⟨0⟩
  have hvA : vec A = Finsupp.single (Sum.inl p) 1 := by simp [A]
  have hvB : vec B = 0 := by simp [B]
  have hBA : φ B ≤ φ A := (hφ B A).1 (by rw [u_iff, hvA, hvB]; exact Finsupp.single_nonneg.2 one_pos.le)
  have hdA : Exponentes.deg (φ A) = Exponentes.deg (φ B) + 1 := by
    rw [hδ, hδ, delta_eq_deg, delta_eq_deg, hvA, hvB]; simp [Libre.deg_single]
  obtain ⟨j, hj⟩ := unitario (y := φ A - φ B) (sub_nonneg.2 hBA)
    (by rw [map_sub, hdA]; ring)
  have hφA : φ A = φ B + Finsupp.single j 1 := by rw [← hj]; abel
  obtain ⟨C, hC⟩ := hsurj (φ B - Finsupp.single j 1)
  have hCB : C ≤ᵤ B := (hφ C B).2 (by rw [hC]; exact sub_le_self _ (Finsupp.single_nonneg.2 one_pos.le))
  have hCB' : vec C ≤ 0 := by rw [← hvB, ← u_iff]; exact hCB
  have hδC : δ C = -1 := by
    rw [← hδ, hC, map_sub, Exponentes.deg_single, hδ, delta_eq_deg, hvB, map_zero]; ring
  -- D = C + e_{inl p}
  have hadm : Adm (vec C + Finsupp.single (Sum.inl p) 1) := by
    refine ⟨fun q => ?_, fun n => by simpa using (adm_vec C).2 n⟩
    have h1 := (adm_vec C).1 q
    have h2 := Finsupp.le_def.1
      ((Finsupp.single_nonneg (i := (Sum.inl p : P ⊕ N))).2 (zero_le_one' ℤ)) (Sum.inl q)
    simp only [Finsupp.coe_zero, Pi.zero_apply] at h2
    simp only [Finsupp.add_apply]; omega
  set D : Obj P N := ofVec (vec C + Finsupp.single (Sum.inl p) 1)
  have hD : vec D = vec C + Finsupp.single (Sum.inl p) 1 := vec_ofVec hadm
  have hCD : C ≤ᵤ D := by
    rw [u_iff, hD]; exact le_add_of_nonneg_right (Finsupp.single_nonneg.2 one_pos.le)
  have hDA : D ≤ᵤ A := by
    rw [u_iff, hD, hvA]; exact add_le_of_nonpos_left hCB'
  have hδD : Exponentes.deg (φ D) = Exponentes.deg (φ B) := by
    rw [hδ, hδ, delta_eq_deg, delta_eq_deg, hD, hvB, map_add, ← delta_eq_deg, hδC,
      Libre.deg_single, map_zero]; ring
  have heq : φ D = φ B := intervalo_cadena j
    (by rw [← hC]; exact (hφ C D).1 hCD) (by rw [← hφA]; exact (hφ D A).1 hDA) hδD
  have hDB : vec D = vec B := le_antisymm ((u_iff D B).1 ((hφ D B).2 heq.le))
    ((u_iff B D).1 ((hφ B D).2 heq.ge))
  have := congrArg (· (Sum.inl p)) hDB
  simp only [hD, hvB, Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
    Finsupp.coe_zero, Pi.zero_apply] at this
  have := (adm_vec C).1 p
  omega

/-! ### Las operaciones `∨`, `∧` del documento -/

/-- `x ∨ x'` de Canedo (máximo en `X₊`, mínimo en `X₋`), definido por su vector. -/
noncomputable def canSup (A B : Obj P N) : Obj P N := ofVec (vec A ⊔ vec B)

/-- `x ∧ x'` de Canedo (mínimo en `X₊`, máximo en `X₋`). -/
noncomputable def canInf (A B : Obj P N) : Obj P N := ofVec (vec A ⊓ vec B)

theorem vec_canSup (A B : Obj P N) : vec (canSup A B) = vec A ⊔ vec B :=
  vec_ofVec (adm_sup (adm_vec A) (adm_vec B))

theorem vec_canInf (A B : Obj P N) : vec (canInf A B) = vec A ⊓ vec B :=
  vec_ofVec (adm_inf (adm_vec A) (adm_vec B))

/-- Coincide con la definición literal del documento. -/
theorem canSup_coord (A B : Obj P N) :
    (∀ p, (canSup A B).α (Sum.inl p) = max (A.α (Sum.inl p)) (B.α (Sum.inl p))) ∧
      ∀ n, (canSup A B).α (Sum.inr n) = min (A.α (Sum.inr n)) (B.α (Sum.inr n)) := by
  constructor
  · intro p; have := congrArg (· (Sum.inl p)) (vec_canSup A B)
    simp only [vec, Finsupp.sup_apply, vecα_inl] at this; omega
  · intro n; have := congrArg (· (Sum.inr n)) (vec_canSup A B)
    simp only [vec, Finsupp.sup_apply, vecα_inr] at this; omega

theorem canInf_coord (A B : Obj P N) :
    (∀ p, (canInf A B).α (Sum.inl p) = min (A.α (Sum.inl p)) (B.α (Sum.inl p))) ∧
      ∀ n, (canInf A B).α (Sum.inr n) = max (A.α (Sum.inr n)) (B.α (Sum.inr n)) := by
  constructor
  · intro p; have := congrArg (· (Sum.inl p)) (vec_canInf A B)
    simp only [vec, Finsupp.inf_apply, vecα_inl] at this; omega
  · intro n; have := congrArg (· (Sum.inr n)) (vec_canInf A B)
    simp only [vec, Finsupp.inf_apply, vecα_inr] at this; omega

/-- `∨` es el supremo del orden `≤ᵤ`. -/
theorem canSup_le_iff (A B X : Obj P N) : canSup A B ≤ᵤ X ↔ A ≤ᵤ X ∧ B ≤ᵤ X := by
  simp only [u_iff, vec_canSup, sup_le_iff]

/-- `∧` es el ínfimo: **la versión correcta de la Obs. de §3** es `↓(x ∧ x') = ↓x ∩ ↓x'`. -/
theorem le_canInf_iff (A B X : Obj P N) : X ≤ᵤ canInf A B ↔ X ≤ᵤ A ∧ X ≤ᵤ B := by
  simp only [u_iff, vec_canInf, le_inf_iff]

/-- **Obs. de §3, segunda mitad, es falsa**: `↓(x ∨ x') ≠ ↓x ∩ ↓x'`. -/
theorem abajo_sup_falla :
    ∃ A B X : Obj P N, X ≤ᵤ canSup A B ∧ ¬ (X ≤ᵤ A ∧ X ≤ᵤ B) := by
  obtain ⟨p⟩ := ‹Nonempty P›
  refine ⟨⟨Finsupp.single (Sum.inl p) 1⟩, ⟨0⟩, canSup ⟨Finsupp.single (Sum.inl p) 1⟩ ⟨0⟩,
    (u_iff _ _).2 le_rfl, ?_⟩
  rintro ⟨-, h⟩
  rw [u_iff, vec_canSup] at h
  have := Finsupp.le_def.1 h (Sum.inl p)
  simp at this

/-- **Igualdad fundamental** (Prop. de §3, sin prueba en el documento): es Ax4 (modular). -/
theorem igualdad_fundamental (A B : Obj P N) :
    δ (canSup A B) + δ (canInf A B) = δ A + δ B := by
  simp only [delta_eq_deg, vec_canSup, vec_canInf]
  rw [add_comm, ← map_add, Libre.inf_add_sup, map_add]

/-- **Distributividad**. -/
theorem distributiva (A B C : Obj P N) :
    canInf A (canSup B C) = canSup (canInf A B) (canInf A C) := by
  apply vec_inj
  simp only [vec_canSup, vec_canInf]
  ext i; simp only [Finsupp.inf_apply, Finsupp.sup_apply]; exact inf_sup_left _ _ _

/-! ### Corolarios de §3 -/

/-- **Cor. «`z ≺ x`, `y ≺ x` ⇒ `x = y ∨ z`» es falso** si `y = z`. -/
theorem cor_falla : ∃ x y z : Obj P N, t z x ∧ t y x ∧ x ≠ canSup y z := by
  obtain ⟨p⟩ := ‹Nonempty P›
  refine ⟨⟨Finsupp.single (Sum.inl p) 1⟩, ⟨0⟩, ⟨0⟩, ?_, ?_, ?_⟩
  · rw [t_iff_vec]; exact ⟨Sum.inl p, by simp⟩
  · rw [t_iff_vec]; exact ⟨Sum.inl p, by simp⟩
  · intro h
    have := congrArg (fun X => vec X (Sum.inl p)) h
    simp [vec_canSup] at this

/-- **Versión corregida**: con `y ≠ z` sí vale `x = y ∨ z`. -/
theorem cor_corregido {x y z : Obj P N} (hz : t z x) (hy : t y x) (hyz : y ≠ z) :
    x = canSup y z := by
  obtain ⟨i, hi⟩ := (t_iff_vec _ _).1 hz
  obtain ⟨k, hk⟩ := (t_iff_vec _ _).1 hy
  have hik : i ≠ k := by
    rintro rfl; apply hyz; apply vec_inj
    have := hk.symm.trans hi; exact add_right_cancel this
  apply vec_inj
  rw [vec_canSup]
  have ey : vec y = vec x - Finsupp.single k 1 := by rw [hk]; abel
  have ez : vec z = vec x - Finsupp.single i 1 := by rw [hi]; abel
  rw [ey, ez]; ext c; classical
  simp only [Finsupp.sup_apply, Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_apply]
  split_ifs with h1 h2 <;> subst_vars <;> first | omega | exact absurd rfl hik

/-- **Cor. «`∀ y ≺ x, y ≺ x'` ⇒ `x = x'`»** (correcto en este modelo). -/
theorem cor_tercero {x x' : Obj P N} (h : ∀ y, t y x → t y x') : x = x' := by
  obtain ⟨y, -, hy⟩ := (EstructuraConglomerado.D1 x).2
  have hd : δ x = δ x' := by
    rw [EstructuraConglomerado.D0 _ _ hy, EstructuraConglomerado.D0 _ _ (h y hy)]
  exact semicong_eq ((semicong_iff_sin_nivel x x').2 ⟨hd, h⟩)

/-! ### Última proposición de §3 -/

/-- **La última Prop. de §3, tal como está escrita, es falsa**: pide `x ∈ M(X₊)` con
`d(x) = z < d(β)`, pero `d ≥ 0` en `M(X₊)`; basta `α = β = 0`, `z = -1`. -/
theorem prop_final_falla :
    ∃ α β : Obj P N, α ≤ᵤ β ∧ ∃ z < δ β,
      ¬ ∃ x : Obj P N, (∀ n, x.α (Sum.inr n) = 0) ∧ δ x = z := by
  refine ⟨⟨0⟩, ⟨0⟩, (u_iff _ _).2 le_rfl, -1, by simp [delta_eq_deg], ?_⟩
  rintro ⟨x, hx, hδ⟩
  have h0 : (0 : (P ⊕ N) →₀ ℤ) ≤ vec x := by
    rw [Finsupp.le_def]; rintro (q | n)
    · simpa using (adm_vec x).1 q
    · simp [vec, hx n]
  have := Libre.deg_mono h0
  rw [map_zero, ← delta_eq_deg, hδ] at this
  omega

/-- **Versión corregida** (la que la prueba del documento realmente construye): `x ∈ M(X)`
(con negativos frescos), `x ≤ β` y `α ∨ x = β`. Requiere `X₋` infinito. -/
theorem prop_final_corregida [Infinite N] {α β : Obj P N} (h : α ≤ᵤ β) (z : ℤ) (hz : z < δ β) :
    ∃ x : Obj P N, δ x = z ∧ x ≤ᵤ β ∧ canSup α x = β := by
  classical
  obtain ⟨n, hnα, hnβ⟩ := neg_fresco α β
  have hαβ := (u_iff α β).1 h
  have hadm : Adm (vec β - Finsupp.single (Sum.inr n) (δ β - z)) := by
    refine ⟨fun q => by simpa using (adm_vec β).1 q, fun m => ?_⟩
    have := (adm_vec β).2 m
    simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_apply]
    split_ifs <;> omega
  refine ⟨ofVec (vec β - Finsupp.single (Sum.inr n) (δ β - z)), ?_, ?_, ?_⟩
  · rw [delta_eq_deg, vec_ofVec hadm, map_sub, Libre.deg_single, ← delta_eq_deg]; ring
  · rw [u_iff, vec_ofVec hadm]
    exact sub_le_self _ (Finsupp.single_nonneg.2 (by omega))
  · apply vec_inj
    rw [vec_canSup, vec_ofVec hadm]
    ext c
    have := Finsupp.le_def.1 hαβ c
    simp only [Finsupp.sup_apply, Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_apply]
    split_ifs with hc
    · subst hc; rw [hnα, hnβ]; omega
    · omega

/-- Versión dual corregida: `y` con positivos frescos, `α ≤ y` y `β ∧ y = α`. -/
theorem prop_final_corregida_dual [Infinite P] {α β : Obj P N} (h : α ≤ᵤ β) (w : ℤ)
    (hw : δ α < w) : ∃ y : Obj P N, δ y = w ∧ α ≤ᵤ y ∧ canInf β y = α := by
  classical
  obtain ⟨p, hpα, hpβ⟩ := pos_fresco α β
  have hαβ := (u_iff α β).1 h
  have hadm : Adm (vec α + Finsupp.single (Sum.inl p) (w - δ α)) := by
    refine ⟨fun q => ?_, fun m => by simpa using (adm_vec α).2 m⟩
    have := (adm_vec α).1 q
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]
    split_ifs <;> omega
  refine ⟨ofVec (vec α + Finsupp.single (Sum.inl p) (w - δ α)), ?_, ?_, ?_⟩
  · rw [delta_eq_deg, vec_ofVec hadm, map_add, Libre.deg_single, ← delta_eq_deg]; ring
  · rw [u_iff, vec_ofVec hadm]
    exact le_add_of_nonneg_right (Finsupp.single_nonneg.2 (by omega))
  · apply vec_inj
    rw [vec_canInf, vec_ofVec hadm]
    ext c
    have := Finsupp.le_def.1 hαβ c
    simp only [Finsupp.inf_apply, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]
    split_ifs with hc
    · subst hc; rw [hpα, hpβ]; omega
    · omega

end Principal

/-! ## Con `X₊`, `X₋` infinitos: el sistema oficial y la opción 1 -/

section Infinito

variable [Infinite P] [Infinite N]

/-- **El modelo cumple el sistema oficial** (Ax1, Ax2, Ax3 del paper). -/
theorem oficial : Ax1 (Obj P N) ∧ Ax2 (Obj P N) ∧ Ax3 (Obj P N) :=
  ⟨inferInstance, inferInstance, inferInstance⟩

/-- **El modelo cumple el sistema mínimo de la opción 1** (Ax1, Ax2.b, Ax3.a, Ax3.b, Ax4,
Ax5.i), luego el sistema completo. -/
theorem minimo : SistemaMinimo (Obj P N) := EstructuraConglomerado.oficial_implica_minimo

attribute [local instance] EstructuraConglomerado.congSetoid in
open Hilbert Hilbert.Puente in
/-- **Grupo I de Hilbert generalizado** en todo nivel entero `d`: hay un fondo `o` de nivel `d`
y un espacio generado `Ω` de dimensión 3 sobre `o` (donde valen GI1–GI8). -/
theorem hilbert (d : ℤ) :
    ∃ i2 : Ax2O (Obj P N), ∃ i3 : Ax3O (Obj P N),
      ∃ o Ω : ClaseO (Obj P N), EstructuraO.δ o = d ∧ EspacioN o 3 Ω ∧ Separa o Ω :=
  Hilbert.Consolidado.hilbert_grupo_I minimo d

/-- Resumen: sistema mínimo, sin paralelas, sin rombo, no representable por exponentes. -/
theorem resumen :
    SistemaMinimo (Obj P N) ∧ (∀ A B : Obj P N, mExiste A B) ∧
      ¬ Exponentes.TieneRombo (Obj P N) ∧
      ∀ ι : Type, ¬ Exponentes.Representable (Obj P N) ι :=
  ⟨minimo, sin_paralelas, sin_rombo, fun ι => no_representable ι⟩

end Infinito

/-! ## La definición necesita `X₊` y `X₋` infinitos -/

/-- **Con `X₋` finito falla Ax3.a** (`X₊ = ℕ`, `X₋ = {v, f}`). -/
theorem ax3a_falla_N_finito : ¬ Ax3a (Obj ℕ Bool) := by
  classical
  intro h
  set A : Obj ℕ Bool := ⟨Finsupp.single (Sum.inr true) 1 + Finsupp.single (Sum.inr false) 1⟩
  set B : Obj ℕ Bool := ⟨0⟩
  have hvA : vec A = -Finsupp.single (Sum.inr true) 1 - Finsupp.single (Sum.inr false) 1 := by
    simp [A]; abel
  have hδA : δ A = -2 := by
    rw [delta_eq_deg, hvA, map_sub, map_neg, Libre.deg_single, Libre.deg_single]; norm_num
  have hδB : δ B = 0 := by simp [B, delta_eq_deg]
  have hAB : A ≤ᵤ B := by
    rw [u_iff, hvA]; simp only [B, vec_mk, vecα_zero]
    rw [Finsupp.le_def]; intro c
    simp only [Finsupp.coe_sub, Finsupp.coe_neg, Pi.sub_apply, Pi.neg_apply, Finsupp.single_apply,
      Finsupp.coe_zero, Pi.zero_apply]
    split_ifs <;> omega
  obtain ⟨C, hδC, hCB, hX⟩ := h A B (by omega) hAB (-3) (by omega)
  have hB := hX (canSup A C) ((canSup_le_iff A C _).1 ((u_iff _ _).2 le_rfl)).1
    ((canSup_le_iff A C _).1 ((u_iff _ _).2 le_rfl)).2
  rw [u_iff, vec_canSup, hvA] at hB
  rw [u_iff] at hCB
  have hC0 : vec C = 0 := by
    ext c
    have h1 := Finsupp.le_def.1 hB c
    have h2 := Finsupp.le_def.1 hCB c
    simp only [B, vec_mk, vecα_zero, Finsupp.coe_zero, Pi.zero_apply, Finsupp.sup_apply,
      Finsupp.coe_sub, Finsupp.coe_neg, Pi.sub_apply, Pi.neg_apply, Finsupp.single_apply] at h1 h2
    rcases c with q | b
    · have := (adm_vec C).1 q; simp; omega
    · cases b <;> simp at h1 h2 ⊢ <;> omega
  rw [delta_eq_deg, hC0, map_zero] at hδC
  omega

/-- **Con `X₊` finito falla Ax3.b** (`X₊ = {v, f}`, `X₋ = ℕ`). -/
theorem ax3b_falla_P_finito : ¬ Ax3b (Obj Bool ℕ) := by
  classical
  intro h
  set A : Obj Bool ℕ := ⟨0⟩
  set B : Obj Bool ℕ := ⟨Finsupp.single (Sum.inl true) 1 + Finsupp.single (Sum.inl false) 1⟩
  have hvB : vec B = Finsupp.single (Sum.inl true) 1 + Finsupp.single (Sum.inl false) 1 := by
    simp [B]
  have hδB : δ B = 2 := by
    rw [delta_eq_deg, hvB, map_add, Libre.deg_single, Libre.deg_single]; norm_num
  have hδA : δ A = 0 := by simp [A, delta_eq_deg]
  have hAB : A ≤ᵤ B := by
    rw [u_iff, hvB]; simp only [A, vec_mk, vecα_zero]
    exact add_nonneg (Finsupp.single_nonneg.2 zero_le_one) (Finsupp.single_nonneg.2 zero_le_one)
  obtain ⟨D, hδD, hAD, hX⟩ := h A B (by omega) hAB 3 (by omega)
  have hA := hX (canInf B D) ((le_canInf_iff B D _).1 ((u_iff _ _).2 le_rfl)).1
    ((le_canInf_iff B D _).1 ((u_iff _ _).2 le_rfl)).2
  rw [u_iff, vec_canInf, hvB] at hA
  rw [u_iff] at hAD
  have hD0 : vec D = 0 := by
    ext c
    have h1 := Finsupp.le_def.1 hA c
    have h2 := Finsupp.le_def.1 hAD c
    simp only [A, vec_mk, vecα_zero, Finsupp.coe_zero, Pi.zero_apply, Finsupp.inf_apply,
      Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply] at h1 h2
    rcases c with b | q
    · cases b <;> simp at h1 h2 ⊢ <;> omega
    · have := (adm_vec D).2 q; simp; omega
  rw [delta_eq_deg, hD0, map_zero] at hδD
  omega

end CMC

end Dimz
