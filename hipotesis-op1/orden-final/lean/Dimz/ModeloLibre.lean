import Dimz.Seccion6

/-!
# Modelo libre: consistencia de Ax1 + Ax2 + Ax3

Modelo abstracto de los dos artículos de Marcos Canedo, *Un Modelo de Conglomerado en ℚ₊*
(2019) y *Modelos de Conglomerado a partir del Cuerpo de Fracciones de un DFU* (2020).

Un objeto es un par `(v, w)` con `v : ι →₀ ℤ` (vector de exponentes con soporte finito, uno
por irreducible) y `w : U` (la unidad). Con `ι` = primos y `U` = un punto se obtiene `ℚ₊`;
con `ι` = irreducibles módulo asociados y `U` = unidades se obtiene `Q*_A` de un DFU.

* `δ(v, w) = Σ v(i)` (la `Ω(p) − Ω(q)` de los artículos).
* `(v, w) t (v', w')` si y solo si `v' = v + e_i` para algún `i` (multiplicar por un irreducible).

## Resultados

* `cong_iff`: `A ≅ B ⟺ A.v = B.v` (en un DFU: asociados). `cong_sin_igualdad`: con dos unidades,
  `≅` no es la igualdad.
* `u_iff`: `A u B ⟺ A.v ≤ B.v` coordenada a coordenada (divisibilidad).
* Con `ι` infinito el modelo cumple Ax1, Ax2 (con igualdades) y Ax3; `consistencia` lo resume.
* `ι` infinito hace falta para Ax3: con `ι` de dos elementos se tiene `ℤ × ℤ`, que no cumple
  Ax3 (`ZZ_no_ax3`).
-/

set_option linter.style.show false

namespace Dimz

open Conglomerado EstructuraConglomerado
open scoped Classical
set_option linter.deprecated false

/-- Objetos del modelo: exponentes con soporte finito y una unidad. -/
@[ext] structure Libre (ι U : Type*) where
  /-- Exponentes de cada irreducible. -/
  v : ι →₀ ℤ
  /-- Unidad. -/
  w : U

namespace Libre

variable {ι U : Type*}

/-- Grado: suma de los exponentes. -/
noncomputable def deg : (ι →₀ ℤ) →+ ℤ := Finsupp.liftAddHom fun _ => AddMonoidHom.id ℤ

@[simp] theorem deg_single (i : ι) (n : ℤ) : deg (Finsupp.single i n) = n := by
  simp [deg]

theorem deg_nonneg {f : ι →₀ ℤ} (hf : 0 ≤ f) : 0 ≤ deg f := by
  simp only [deg, Finsupp.liftAddHom_apply, AddMonoidHom.id_apply, Finsupp.sum]
  exact Finset.sum_nonneg fun i _ => Finsupp.le_def.1 hf i

theorem deg_mono {f g : ι →₀ ℤ} (h : f ≤ g) : deg f ≤ deg g := by
  have := deg_nonneg (f := g - f) (by
    rw [Finsupp.le_def]; intro i; simp only [Finsupp.coe_zero, Pi.zero_apply,
      Finsupp.coe_sub, Pi.sub_apply, sub_nonneg]; exact Finsupp.le_def.1 h i)
  rw [map_sub] at this; omega

/-- Si `f ≤ g` y tienen el mismo grado, son iguales. -/
theorem eq_of_le_of_deg {f g : ι →₀ ℤ} (h : f ≤ g) (hd : deg f = deg g) : f = g := by
  by_contra hne
  obtain ⟨i, hi⟩ : ∃ i, f i < g i := by
    by_contra hall
    push Not at hall
    exact hne (Finsupp.ext fun i => le_antisymm (Finsupp.le_def.1 h i) (hall i))
  have hle : f + Finsupp.single i 1 ≤ g := by
    rw [Finsupp.le_def]; intro j
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]
    split_ifs with hij
    · subst hij; omega
    · simpa using Finsupp.le_def.1 h j
  have := deg_mono hle
  rw [map_add, deg_single] at this; omega

theorem inf_add_sup (f g : ι →₀ ℤ) : f ⊓ g + f ⊔ g = f + g := by
  ext i; simp [Finsupp.inf_apply, Finsupp.sup_apply, min_add_max]

variable [Infinite ι] [Nonempty U]

theorem exists_dos : ∃ i j : ι, i ≠ j := by
  obtain ⟨i⟩ := (inferInstance : Nonempty ι)
  obtain ⟨j, hj⟩ := Infinite.exists_notMem_finset ({i} : Finset ι)
  exact ⟨i, j, fun h => hj (by simp [h])⟩

noncomputable instance : EstructuraConglomerado (Libre ι U) where
  δ x := deg x.v
  no_vacio := ⟨⟨0, Classical.arbitrary U⟩⟩
  t A B := ∃ i, B.v = A.v + Finsupp.single i 1
  D0 := by
    rintro A B ⟨i, h⟩
    show deg B.v = deg A.v + 1
    rw [h, map_add, deg_single]
  D1 A := by
    obtain ⟨i, -, -⟩ := exists_dos (ι := ι)
    refine ⟨⟨⟨A.v + Finsupp.single i 1, A.w⟩, ?_, i, rfl⟩,
      ⟨⟨A.v - Finsupp.single i 1, A.w⟩, ?_, i, by simp⟩⟩
    · show deg (A.v + _) = deg A.v + 1; rw [map_add, deg_single]
    · show deg (A.v - _) = deg A.v - 1; rw [map_sub, deg_single]
  D2 A := by
    obtain ⟨i, j, hij⟩ := exists_dos (ι := ι)
    refine ⟨⟨⟨A.v + Finsupp.single i 2 - Finsupp.single j 1, A.w⟩, ?_, ?_⟩,
      ⟨⟨A.v - Finsupp.single i 2 + Finsupp.single j 1, A.w⟩, ?_, ?_⟩⟩
    · show deg (_ - _) = deg A.v + 1
      rw [map_sub, map_add, deg_single, deg_single]; ring
    · rintro ⟨k, hk⟩
      have := congrArg (· i) hk
      simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_sub, Pi.sub_apply,
        Finsupp.single_apply] at this
      split_ifs at this <;> omega
    · show deg (_ + _) = deg A.v - 1
      rw [map_add, map_sub, deg_single, deg_single]; ring
    · rintro ⟨k, hk⟩
      have := congrArg (· i) hk
      simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_sub, Pi.sub_apply,
        Finsupp.single_apply] at this
      split_ifs at this <;> omega

theorem delta_eq (A : Libre ι U) : δ A = deg A.v := rfl

theorem t_iff (A B : Libre ι U) : t A B ↔ ∃ i, B.v = A.v + Finsupp.single i 1 := Iff.rfl

/-- `≺` implica que los exponentes coinciden. -/
theorem semicong_v {A B : Libre ι U} (h : A ≺ₜ B) : A.v = B.v := by
  obtain ⟨-, h⟩ := (semicong_iff_sin_nivel A B).1 h
  obtain ⟨i, j, hij⟩ := exists_dos (ι := ι)
  obtain ⟨k, hk⟩ := h ⟨A.v - Finsupp.single i 1, A.w⟩ ⟨i, by simp⟩
  obtain ⟨l, hl⟩ := h ⟨A.v - Finsupp.single j 1, A.w⟩ ⟨j, by simp⟩
  dsimp only at hk hl
  have e1 := congrArg (· i) hk
  have e2 := congrArg (· i) hl
  simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_sub, Pi.sub_apply,
    Finsupp.single_apply] at e1 e2
  by_cases hki : k = i
  · subst hki; rw [hk]; simp
  · have hik : i ≠ k := fun h => hki h.symm
    simp only [if_true, hik, hij, if_false] at e1 e2
    split_ifs at e2 <;> omega

/-- `≅` es "mismos exponentes" (asociados, en un DFU). -/
theorem cong_iff {A B : Libre ι U} : A ≅ₜ B ↔ A.v = B.v := by
  constructor
  · intro h; exact semicong_v ((obs2_1 A B).1 h).1
  · intro h
    refine (cong_iff_sin_nivel A B).2 ⟨by rw [delta_eq, delta_eq, h], fun C => ?_⟩
    rw [t_iff, t_iff, h]

instance : Ax1 (Libre ι U) where
  ax1 _ _ _ _ _ hBC hsc := by
    rw [t_iff] at hBC ⊢; rwa [semicong_v hsc]

/-- `u` es el orden coordenada a coordenada de los exponentes (divisibilidad). -/
theorem u_iff (A B : Libre ι U) : A ≤ᵤ B ↔ A.v ≤ B.v := by
  constructor
  · rintro ⟨hle, D, -, hDA, hDB, hDt⟩
    have hA : (D (δ A)).v = A.v := cong_iff.1 hDA
    have hB : (D (δ B)).v = B.v := cong_iff.1 hDB
    have key : ∀ k : ℕ, (k : ℤ) ≤ δ B - δ A → A.v ≤ (D (δ A + k)).v := by
      intro k
      induction k with
      | zero => intro _; simp [hA]
      | succ n ih =>
        intro hn
        push_cast at hn
        obtain ⟨i, hi⟩ := hDt (δ A + n) (by omega) (by omega)
        rw [show δ A + ((n + 1 : ℕ) : ℤ) = δ A + n + 1 by push_cast; ring, hi]
        refine le_trans (ih (by omega)) ?_
        rw [Finsupp.le_def]; intro j
        simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]
        split_ifs <;> omega
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hle)
    have := key k (by omega)
    rwa [show δ A + (k : ℤ) = δ B by omega, hB] at this
  · intro h
    obtain ⟨n, hn⟩ : ∃ n : ℕ, deg B.v - deg A.v = n :=
      Int.eq_ofNat_of_zero_le (sub_nonneg.2 (deg_mono h))
    induction n generalizing A with
    | zero =>
      exact prop13b (cong_iff.2 (eq_of_le_of_deg h (by push_cast at hn; omega)))
    | succ n ih =>
      have hne : A.v ≠ B.v := by intro he; rw [he] at hn; push_cast at hn; omega
      obtain ⟨i, hi⟩ : ∃ i, A.v i < B.v i := by
        by_contra hall
        push Not at hall
        exact hne (Finsupp.ext fun i => le_antisymm (Finsupp.le_def.1 h i) (hall i))
      set A' : Libre ι U := ⟨A.v + Finsupp.single i 1, A.w⟩
      have hA' : A'.v ≤ B.v := by
        rw [Finsupp.le_def]; intro j
        simp only [A', Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]
        split_ifs with hij
        · subst hij; omega
        · simpa using Finsupp.le_def.1 h j
      have hAA' : t A A' := ⟨i, rfl⟩
      refine prop15c (prop13a hAA') (ih A' hA' ?_)
      simp only [A', map_add, deg_single]; push_cast at hn ⊢; omega

/-- `m(A,B)` siempre existe y es el grado del mínimo coordenada a coordenada (el m.c.d.). -/
theorem mExiste_mVal (A B : Libre ι U) : mExiste A B ∧ mVal A B = deg (A.v ⊓ B.v) := by
  set D : Libre ι U := ⟨A.v ⊓ B.v, A.w⟩
  have hDA : D ≤ᵤ A := (u_iff _ _).2 inf_le_left
  have hDB : D ≤ᵤ B := (u_iff _ _).2 inf_le_right
  obtain ⟨hex, hle⟩ := le_mVal hDA hDB
  refine ⟨hex, le_antisymm ?_ hle⟩
  obtain ⟨D', hD', hA, hB⟩ := prop22a hex
  rw [u_iff] at hA hB
  rw [← hD', delta_eq]
  exact deg_mono (le_inf hA hB)

/-- El modelo cumple el **Ax2 reforzado**: `↓` es el m.c.d. y `↑` el m.c.m. -/
instance ax2Reforzado : Ax2Reforzado (Libre ι U) where
  ax2a A B _ := by
    obtain ⟨-, hm⟩ := mExiste_mVal A B
    refine ⟨⟨A.v ⊓ B.v, A.w⟩, by rw [hm]; rfl, fun z _ C hC => ?_⟩
    obtain ⟨hz, hCA, hCB⟩ := mem_uInf2.1 hC
    rw [u_iff] at hCA hCB
    exact ⟨hz, (u_iff _ _).2 (le_inf hCA hCB)⟩
  ax2b A B := by
    obtain ⟨hex, hm⟩ := mExiste_mVal A B
    refine ⟨⟨A.v ⊔ B.v, A.w⟩, ?_, (u_iff _ _).2 le_sup_left, (u_iff _ _).2 le_sup_right,
      fun z _ C hC => ?_⟩
    · rw [prop20b hex, hm, delta_eq, delta_eq, delta_eq]
      have := congrArg deg (inf_add_sup A.v B.v)
      rw [map_add, map_add] at this
      dsimp only
      omega
    · obtain ⟨hz, hAC, hBC⟩ := mem_uSup2.1 hC
      rw [u_iff] at hAC hBC
      exact ⟨hz, (u_iff _ _).2 (sup_le hAC hBC)⟩

/-- El modelo cumple **Ax2** (con igualdades). -/
instance : Ax2 (Libre ι U) := ax2_iff_reforzado.2 ax2Reforzado

/-- El modelo cumple **Ax3**. Para C (resp. D) se usa un irreducible `p` que no aparece en
`A` ni en `B`; aquí es donde hace falta que haya infinitos. -/
instance : Ax3 (Libre ι U) where
  ax3a A B hlt hAB z hz := by
    obtain ⟨p, hp⟩ := Infinite.exists_notMem_finset (A.v.support ∪ B.v.support)
    simp only [Finset.mem_union, Finsupp.mem_support_iff, not_or, not_not] at hp
    set C : Libre ι U := ⟨B.v - Finsupp.single p (δ B - z), B.w⟩
    refine ⟨C, ?_, ?_⟩
    · simp only [C, delta_eq, map_sub, deg_single]; ring
    have hAB' := (u_iff _ _).1 hAB
    have hCB : C ≤ᵤ B := by
      rw [u_iff, Finsupp.le_def]; intro i
      simp only [C, Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_apply]
      split_ifs <;> omega
    obtain ⟨hAE, hCE⟩ := prop29b A C
    rw [u_iff] at hAE hCE
    have hBE : B ≤ᵤ A ↟ C := by
      rw [u_iff, Finsupp.le_def]; intro i
      by_cases hi : i = p
      · subst hi; rw [hp.2]; have := Finsupp.le_def.1 hAE i; rw [hp.1] at this; exact this
      · have := Finsupp.le_def.1 hCE i
        simpa [C, Finsupp.single_apply, hi, Ne.symm hi] using this
    exact prop15b hBE (prop34a hAB hCB)
  ax3b A B hlt hAB w hw := by
    obtain ⟨p, hp⟩ := Infinite.exists_notMem_finset (A.v.support ∪ B.v.support)
    simp only [Finset.mem_union, Finsupp.mem_support_iff, not_or, not_not] at hp
    set D : Libre ι U := ⟨A.v + Finsupp.single p (w - δ A), A.w⟩
    have hAD : A ≤ᵤ D := by
      rw [u_iff, Finsupp.le_def]; intro i
      simp only [D, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]
      split_ifs <;> omega
    have hex := (le_mVal hAB hAD).1
    refine ⟨D, ?_, hex, ?_⟩
    · simp only [D, delta_eq, map_add, deg_single]; ring
    obtain ⟨-, hGB, hGD⟩ := abajo_spec hex
    rw [u_iff] at hGB hGD
    have hGA : B ↡ D ≤ᵤ A := by
      rw [u_iff, Finsupp.le_def]; intro i
      by_cases hi : i = p
      · subst hi; rw [hp.1]; have := Finsupp.le_def.1 hGB i; rw [hp.2] at this; exact this
      · have := Finsupp.le_def.1 hGD i
        simpa [D, Finsupp.single_apply, hi, Ne.symm hi] using this
    exact prop15b (prop34b hex hAB hAD) hGA

end Libre

/-- **Consistencia de Ax1 + Ax2 + Ax3.** El modelo libre sobre `ℕ` (los primos de `ℚ₊`
numerados) cumple los tres axiomas. -/
theorem consistencia :
    Ax1 (Libre ℕ Unit) ∧ Ax2 (Libre ℕ Unit) ∧ Ax3 (Libre ℕ Unit) :=
  ⟨inferInstance, inferInstance, inferInstance⟩

/-- Con dos unidades (por ejemplo `ℤ`, con unidades `±1`), `≅` no es la igualdad: el modelo
cumple los tres axiomas sin que `≅` sea la identidad. -/
theorem cong_sin_igualdad :
    ∃ A B : Libre ℕ Bool, A ≅ₜ B ∧ A ≠ B :=
  ⟨⟨0, true⟩, ⟨0, false⟩, Libre.cong_iff.2 rfl, by simp [Libre.ext_iff]⟩

end Dimz
