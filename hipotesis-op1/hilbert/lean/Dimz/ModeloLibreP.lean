import Dimz.OpcionBase

/-!
# Variante del modelo de exponentes con paralelas: `LibreP`

Objetivo: buscar una variante del modelo de
exponentes de Canedo (`Libre`) con parejas sin `m` que cumpla **todo** el sistema de la
opción 1: Ax1, Ax2O, Ax3O, el axioma modular `ModularO` y el axioma de dirección `AxDireccion`.

## El modelo

Objetos: vectores de exponentes `v : ℕ →₀ ℤ` (soporte finito) tales que las dos coordenadas
especiales `0` y `1` valen `0` o `1` y no las dos `0`; las demás coordenadas son libres en `ℤ`.
En `ℚ₊`: los racionales `2^a · 3^b · s` con `a, b ∈ {0,1}`, no los dos `0`, y `s` coprimo con
`6` (es decir, los de la forma `2s`, `3s` o `6s`).

* `δ(v) = Σ v(i)` (el grado), `t` = sumar `1` a una coordenada.
* `u` es el orden coordenada a coordenada (`u_iff`) y `≅` es la igualdad (`cong_iff`).
* `m(A,B)` existe si y solo si `A ⊓ B` es objeto (`mExiste_iff`); `M(A,B) = δ(A ⊔ B)`.
* Las parejas sin `m` son las que reparten las coordenadas especiales: una tiene `(1,0)` y la
  otra `(0,1)` (por ejemplo `2` y `3`). Su dirección común está un nivel por encima de
  `A ⊓ B`, que no es objeto.

## Resultado

`consistencia_sistema_opcion1_con_paralelas`: `LibreP` cumple Ax1, Ax2O, Ax3O, `ModularO` y
`AxDireccion`, y tiene parejas sin `m` (`P2` y `P3`).
-/

set_option linter.style.show false
set_option linter.style.numericProjections false

namespace Dimz

open Conglomerado EstructuraConglomerado

/-! ## Grado y vectores -/

/-- Grado de un vector de exponentes: la suma de sus coordenadas. -/
noncomputable def degP : (ℕ →₀ ℤ) →+ ℤ := Finsupp.liftAddHom fun _ => AddMonoidHom.id ℤ

theorem degP_apply (v : ℕ →₀ ℤ) : degP v = v.sum fun _ a => a := by
  show Finsupp.liftAddHom _ v = _
  rw [Finsupp.liftAddHom_apply]
  rfl

theorem degP_single (i : ℕ) (a : ℤ) : degP (Finsupp.single i a) = a := by
  simp [degP]

theorem degP_mono {v w : ℕ →₀ ℤ} (h : v ≤ w) : degP v ≤ degP w := by
  have h0 : 0 ≤ degP (w - v) := by
    rw [degP_apply]
    exact Finsupp.sum_nonneg fun i _ => by
      simp only [Finsupp.coe_sub, Pi.sub_apply, sub_nonneg]
      exact Finsupp.le_def.1 h i
  rw [map_sub] at h0
  omega

theorem le_add_single {v w : ℕ →₀ ℤ} {i : ℕ} (h : v ≤ w) (hi : v i < w i) :
    v + Finsupp.single i 1 ≤ w := by
  rw [Finsupp.le_def]
  intro j
  simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]
  split_ifs with hij
  · subst hij; omega
  · have := Finsupp.le_def.1 h j; omega

theorem exists_lt_of_le_of_ne {v w : ℕ →₀ ℤ} (h : v ≤ w) (hne : v ≠ w) : ∃ i, v i < w i := by
  by_contra hc
  push Not at hc
  exact hne (Finsupp.ext fun i => le_antisymm (Finsupp.le_def.1 h i) (hc i))

theorem eq_of_le_of_degP {v w : ℕ →₀ ℤ} (h : v ≤ w) (hd : degP v = degP w) : v = w := by
  by_contra hne
  obtain ⟨i, hi⟩ := exists_lt_of_le_of_ne h hne
  have := degP_mono (le_add_single h hi)
  rw [map_add, degP_single] at this
  omega

theorem degP_lt {v w : ℕ →₀ ℤ} (h : v ≤ w) (hne : v ≠ w) : degP v < degP w :=
  lt_of_le_of_ne (degP_mono h) fun e => hne (eq_of_le_of_degP h e)

theorem degP_sup_add_inf (v w : ℕ →₀ ℤ) : degP (v ⊔ w) + degP (v ⊓ w) = degP v + degP w := by
  rw [← map_add, ← map_add]
  congr 1
  ext i
  simp [Finsupp.inf_apply, Finsupp.sup_apply]

theorem infAp (v w : ℕ →₀ ℤ) (i : ℕ) : (v ⊓ w) i = min (v i) (w i) := Finsupp.inf_apply _ _ _

theorem supAp (v w : ℕ →₀ ℤ) (i : ℕ) : (v ⊔ w) i = max (v i) (w i) := Finsupp.sup_apply _ _ _

/-- Una coordenada libre (`≥ 2`) donde `v` y `w` valen `0`. -/
def fresh (v w : ℕ →₀ ℤ) : ℕ := (v.support ∪ w.support).sup id + 2

theorem two_le_fresh (v w : ℕ →₀ ℤ) : 2 ≤ fresh v w := by
  unfold fresh; omega

theorem fresh_left (v w : ℕ →₀ ℤ) : v (fresh v w) = 0 := by
  by_contra h
  have hm : fresh v w ∈ v.support ∪ w.support :=
    Finset.mem_union_left _ (Finsupp.mem_support_iff.2 h)
  have := Finset.le_sup (f := id) hm
  simp only [id, fresh] at this
  omega

theorem fresh_right (v w : ℕ →₀ ℤ) : w (fresh v w) = 0 := by
  by_contra h
  have hm : fresh v w ∈ v.support ∪ w.support :=
    Finset.mem_union_right _ (Finsupp.mem_support_iff.2 h)
  have := Finset.le_sup (f := id) hm
  simp only [id, fresh] at this
  omega

/-! ## La condición de las coordenadas especiales -/

/-- Las coordenadas `0` y `1` valen `0` o `1`, y no las dos `0`. -/
def okP (v : ℕ →₀ ℤ) : Prop :=
  0 ≤ v 0 ∧ v 0 ≤ 1 ∧ 0 ≤ v 1 ∧ v 1 ≤ 1 ∧ 1 ≤ v 0 + v 1

theorem okP_add_single {v : ℕ →₀ ℤ} (h : okP v) {n : ℕ} (hn : 2 ≤ n) (c : ℤ) :
    okP (v + Finsupp.single n c) := by
  have h0 : n ≠ 0 := by omega
  have h1 : n ≠ 1 := by omega
  unfold okP at *
  simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]
  split_ifs <;> omega

/-- `okP` es convexa para el orden. -/
theorem okP_between {a b x : ℕ →₀ ℤ} (ha : okP a) (hb : okP b) (hax : a ≤ x) (hxb : x ≤ b) :
    okP x := by
  unfold okP at *
  have h0 := Finsupp.le_def.1 hax 0
  have h1 := Finsupp.le_def.1 hax 1
  have h2 := Finsupp.le_def.1 hxb 0
  have h3 := Finsupp.le_def.1 hxb 1
  omega

theorem okP_sup {a b : ℕ →₀ ℤ} (ha : okP a) (hb : okP b) : okP (a ⊔ b) := by
  unfold okP at *
  rw [supAp, supAp]
  omega

/-! ## El modelo -/

/-- **Modelo `LibreP`**: exponentes con dos coordenadas especiales acotadas. -/
@[ext]
structure LibreP where
  v : ℕ →₀ ℤ
  ok : okP v

namespace LibreP

theorem ok_single0 : okP (Finsupp.single 0 1) := by
  unfold okP; simp [Finsupp.single_apply]

theorem ok_single1 : okP (Finsupp.single 1 1) := by
  unfold okP; simp [Finsupp.single_apply]

/-- `2` en `ℚ₊`. -/
noncomputable def P2 : LibreP := ⟨Finsupp.single 0 1, ok_single0⟩

/-- `3` en `ℚ₊`. -/
noncomputable def P3 : LibreP := ⟨Finsupp.single 1 1, ok_single1⟩

/-- `A + c·e_n` con `n ≥ 2`. -/
noncomputable def mov (A : LibreP) (n : ℕ) (hn : 2 ≤ n) (c : ℤ) : LibreP :=
  ⟨A.v + Finsupp.single n c, okP_add_single A.ok hn c⟩

theorem D0P (A B : LibreP) (h : ∃ i, B.v = A.v + Finsupp.single i 1) :
    degP B.v = degP A.v + 1 := by
  obtain ⟨i, h⟩ := h
  rw [h, map_add, degP_single]

theorem degP_mov (A : LibreP) (n : ℕ) (hn : 2 ≤ n) (c : ℤ) : degP (mov A n hn c).v = degP A.v + c := by
  simp [mov, map_add, degP_single]

theorem add_neg_add (v : ℕ →₀ ℤ) (n : ℕ) : v + Finsupp.single n (-1) + Finsupp.single n 1 = v := by
  rw [add_assoc, ← Finsupp.single_add]; simp

theorem D1P (A : LibreP) :
    (∃ B : LibreP, degP B.v = degP A.v + 1 ∧ ∃ i, B.v = A.v + Finsupp.single i 1) ∧
    (∃ C : LibreP, degP C.v = degP A.v - 1 ∧ ∃ i, A.v = C.v + Finsupp.single i 1) := by
  refine ⟨⟨mov A 2 le_rfl 1, by rw [degP_mov], 2, rfl⟩,
    ⟨mov A 2 le_rfl (-1), by rw [degP_mov]; ring, 2, ?_⟩⟩
  simp only [mov]; rw [add_neg_add]

theorem D2P (A : LibreP) :
    (∃ B : LibreP, degP B.v = degP A.v + 1 ∧ ¬ ∃ i, B.v = A.v + Finsupp.single i 1) ∧
    (∃ C : LibreP, degP C.v = degP A.v - 1 ∧ ¬ ∃ i, A.v = C.v + Finsupp.single i 1) := by
  refine ⟨⟨mov (mov A 2 le_rfl 2) 3 (by norm_num) (-1), ?_, ?_⟩,
    ⟨mov (mov A 2 le_rfl (-2)) 3 (by norm_num) 1, ?_, ?_⟩⟩
  · rw [degP_mov, degP_mov]; ring
  · rintro ⟨i, h⟩
    have e := DFunLike.congr_fun h 3
    simp only [mov, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply] at e
    split_ifs at e <;> omega
  · rw [degP_mov, degP_mov]; ring
  · rintro ⟨i, h⟩
    have e := DFunLike.congr_fun h 3
    simp only [mov, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply] at e
    split_ifs at e <;> omega

noncomputable instance : EstructuraConglomerado LibreP where
  δ A := degP A.v
  no_vacio := ⟨P2⟩
  t A B := ∃ i, B.v = A.v + Finsupp.single i 1
  D0 := D0P
  D1 := D1P
  D2 := D2P

theorem delta_eq (A : LibreP) : δ A = degP A.v := rfl

theorem t_iff (A B : LibreP) : t A B ↔ ∃ i, B.v = A.v + Finsupp.single i 1 := Iff.rfl

theorem t_le {A B : LibreP} (h : t A B) : A.v ≤ B.v := by
  obtain ⟨i, h⟩ := h
  rw [h, Finsupp.le_def]
  intro j
  simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]
  split_ifs <;> omega

/-! ## `≅` es la igualdad y Ax1 -/

theorem semicong_eq {A B : LibreP} (h : A ≺ₜ B) : A = B := by
  obtain ⟨-, hB⟩ := h
  have h2 := hB (mov A 2 le_rfl (-1)) (by rw [delta_eq, delta_eq, degP_mov]; ring)
    ⟨2, by simp only [mov]; rw [add_neg_add]⟩
  have h3 := hB (mov A 3 (by norm_num) (-1)) (by rw [delta_eq, delta_eq, degP_mov]; ring)
    ⟨3, by simp only [mov]; rw [add_neg_add]⟩
  obtain ⟨i2, e2⟩ := h2
  obtain ⟨i3, e3⟩ := h3
  simp only [mov] at e2 e3
  have hi : i2 = 2 := by
    by_contra hi
    have e := DFunLike.congr_fun (e2.symm.trans e3) 2
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply] at e
    split_ifs at e <;> omega
  subst hi
  ext1
  rw [e2, add_neg_add]

theorem cong_iff (A B : LibreP) : A ≅ₜ B ↔ A = B := by
  constructor
  · intro h; exact semicong_eq ((obs2_1 A B).1 h).1
  · rintro rfl; exact cong_refl A

instance : Ax1 LibreP where
  ax1 A B C _ _ hBC hAB := by rw [semicong_eq hAB]; exact hBC

/-! ## `u` es el orden coordenada a coordenada -/

theorem u_iff (A B : LibreP) : A ≤ᵤ B ↔ A.v ≤ B.v := by
  constructor
  · rintro ⟨hle, D, -, hDA, hDB, hDt⟩
    rw [cong_iff] at hDA hDB
    have key : ∀ n : ℕ, δ A + n ≤ δ B → A.v ≤ (D (δ A + n)).v := by
      intro n
      induction n with
      | zero => intro _; simp [hDA]
      | succ n ih =>
        intro hn
        have hstep := t_le (hDt (δ A + n) (by omega) (by push_cast at hn; omega))
        rw [show δ A + ((n + 1 : ℕ) : ℤ) = δ A + n + 1 by push_cast; ring]
        exact le_trans (ih (by push_cast at hn; omega)) hstep
    have h := key (δ B - δ A).toNat (by omega)
    rwa [show δ A + ((δ B - δ A).toNat : ℤ) = δ B by omega, hDB] at h
  · intro h
    have main : ∀ n : ℕ, ∀ X Y : LibreP, X.v ≤ Y.v → degP Y.v - degP X.v = n → X ≤ᵤ Y := by
      intro n
      induction n with
      | zero =>
        intro X Y hXY hd
        have : X = Y := LibreP.ext (eq_of_le_of_degP hXY (by push_cast at hd; omega))
        subst this; exact prop15a X
      | succ n ih =>
        intro X Y hXY hd
        have hne : X.v ≠ Y.v := by
          intro e; rw [e] at hd; push_cast at hd; omega
        obtain ⟨i, hi⟩ := exists_lt_of_le_of_ne hXY hne
        have hle := le_add_single hXY hi
        have hXle : X.v ≤ X.v + Finsupp.single i 1 := by
          rw [Finsupp.le_def]; intro j
          simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]
          split_ifs <;> omega
        let X' : LibreP := ⟨X.v + Finsupp.single i 1, okP_between X.ok Y.ok hXle hle⟩
        have hXX' : t X X' := (t_iff X X').2 ⟨i, rfl⟩
        refine prop15c (prop13a hXX') (ih X' Y hle ?_)
        show degP Y.v - degP (X.v + Finsupp.single i 1) = n
        rw [map_add, degP_single]; push_cast at hd; omega
    exact main (degP B.v - degP A.v).toNat A B h (by have := degP_mono h; omega)

theorem lower_iff (C A B : LibreP) : (C ≤ᵤ A ∧ C ≤ᵤ B) ↔ C.v ≤ A.v ⊓ B.v := by
  rw [u_iff, u_iff, le_inf_iff]

theorem upper_iff (A B C : LibreP) : (A ≤ᵤ C ∧ B ≤ᵤ C) ↔ A.v ⊔ B.v ≤ C.v := by
  rw [u_iff, u_iff, sup_le_iff]

/-! ## `m`, `M` -/

theorem mExiste_iff (A B : LibreP) : mExiste A B ↔ okP (A.v ⊓ B.v) := by
  constructor
  · rintro ⟨X, hX⟩
    rw [mem_orbInf2, lower_iff] at hX
    exact okP_between X.ok A.ok hX inf_le_left
  · intro h
    exact ⟨⟨A.v ⊓ B.v, h⟩, mem_orbInf2.2 ((lower_iff _ A B).2 le_rfl)⟩

theorem mVal_eq {A B : LibreP} (h : okP (A.v ⊓ B.v)) : mVal A B = degP (A.v ⊓ B.v) := by
  have hZ := (lower_iff ⟨A.v ⊓ B.v, h⟩ A B).2 le_rfl
  obtain ⟨hex, hle⟩ := le_mVal hZ.1 hZ.2
  obtain ⟨D, hD, hDA, hDB⟩ := prop22a hex
  have hD' := (lower_iff D A B).1 ⟨hDA, hDB⟩
  refine le_antisymm ?_ hle
  rw [← hD, delta_eq]
  exact degP_mono hD'

/-- La unión (`A ⊔ B`, el mínimo común múltiplo en `ℚ₊`). -/
noncomputable def sup (A B : LibreP) : LibreP := ⟨A.v ⊔ B.v, okP_sup A.ok B.ok⟩

theorem MValO_eq (A B : LibreP) : MValO A B = degP (A.v ⊔ B.v) := by
  have hS := (upper_iff A B (sup A B)).2 le_rfl
  refine le_antisymm (MValO_le hS.1 hS.2) ?_
  obtain ⟨C, hC, hCe⟩ := (MValO_isLeast ⟨sup A B, mem_orbSup2.2 hS⟩).1
  rw [mem_orbSup2, upper_iff] at hC
  rw [← hCe, delta_eq]
  exact degP_mono hC

/-! ## Ax2O -/

instance : Ax2O LibreP where
  cota A B := ⟨sup A B, mem_orbSup2.2 ((upper_iff A B (sup A B)).2 le_rfl)⟩
  ax2a A B hm := by
    have hZ := (mExiste_iff A B).1 hm
    refine ⟨⟨A.v ⊓ B.v, hZ⟩, (mVal_eq hZ).symm, fun z _ => ?_⟩
    ext C
    rw [mem_uInf2]
    exact and_congr_right fun _ => (lower_iff C A B).trans (u_iff C ⟨A.v ⊓ B.v, hZ⟩).symm
  ax2b A B := by
    refine ⟨sup A B, (MValO_eq A B).symm, fun z _ => ?_⟩
    ext C
    rw [mem_uSup2]
    exact and_congr_right fun _ => (upper_iff A B C).trans (u_iff (sup A B) C).symm

theorem arriba_eq (A C : LibreP) : (A ⇧ C).v = A.v ⊔ C.v := by
  obtain ⟨h1, h2, h3⟩ := arriba_specO A C
  have hle := (upper_iff A C _).1 ⟨h2, h3⟩
  refine (eq_of_le_of_degP hle ?_).symm
  rw [← delta_eq, h1, MValO_eq]

theorem abajo_eq {B D : LibreP} (h : mExiste B D) : (B ⇩ D).v = B.v ⊓ D.v := by
  obtain ⟨h1, h2, h3⟩ := abajo_specO h
  have hle := (lower_iff _ B D).1 ⟨h2, h3⟩
  refine eq_of_le_of_degP hle ?_
  rw [← delta_eq, h1, mVal_eq ((mExiste_iff B D).1 h)]

/-! ## Ax3O -/

instance : Ax3O LibreP where
  ax3a A B _ hAB z _ := by
    rw [u_iff] at hAB
    set p := fresh A.v B.v with hp
    refine ⟨mov B p (two_le_fresh _ _) (-(δ B - z)), ?_, ?_⟩
    · rw [delta_eq, degP_mov, delta_eq]; ring
    · rw [cong_iff]
      ext1
      rw [arriba_eq]
      ext j
      simp only [mov, supAp, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]
      by_cases hj : p = j
      · subst hj
        rw [fresh_left, fresh_right]
        try simp only [if_true]
        have : (0 : ℤ) < δ B - z := by omega
        omega
      · simp only [show ¬ (j = p) from fun e => hj e.symm, hj, if_false, add_zero]
        have := Finsupp.le_def.1 hAB j
        omega
  ax3b A B _ hAB w hw := by
    have hAB' := (u_iff A B).1 hAB
    set p := fresh A.v B.v with hp
    set D := mov A p (two_le_fresh _ _) (w - δ A) with hD
    have hAD : A.v ≤ D.v := by
      rw [Finsupp.le_def]; intro j
      simp only [hD, mov, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]
      split_ifs <;> omega
    have hm : mExiste B D := prop22c hAB ((u_iff A D).2 hAD)
    refine ⟨D, ?_, hm, ?_⟩
    · rw [delta_eq, hD, degP_mov, delta_eq]; ring
    · rw [cong_iff]
      ext1
      rw [abajo_eq hm]
      ext j
      simp only [hD, mov, infAp, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]
      by_cases hj : p = j
      · subst hj
        rw [fresh_left, fresh_right]
        try simp only [if_true]
        omega
      · simp only [show ¬ (j = p) from fun e => hj e.symm, hj, if_false, add_zero]
        have := Finsupp.le_def.1 hAB' j
        omega

/-! ## Axioma modular -/

instance : ModularO LibreP where
  modular A B hm := by
    rw [MValO_eq, mVal_eq ((mExiste_iff A B).1 hm), delta_eq, delta_eq]
    have := degP_sup_add_inf A.v B.v
    omega

/-! ## Axioma de dirección -/

/-- Un par paralelo es igual, o bien su ínfimo no es objeto y queda un nivel abajo. -/
theorem paralelo_cases {C D : LibreP} (h : ParaleloO C D) :
    C = D ∨ (¬ okP (C.v ⊓ D.v) ∧ degP (C.v ⊓ D.v) = δ C - 1) := by
  obtain ⟨hδ, hc | ⟨hm, hM⟩⟩ := h
  · exact Or.inl ((cong_iff C D).1 hc)
  · refine Or.inr ⟨fun h' => hm ((mExiste_iff C D).2 h'), ?_⟩
    rw [MValO_eq] at hM
    have := degP_sup_add_inf C.v D.v
    simp only [delta_eq] at hδ hM ⊢
    omega

/-- Con `m`: la dirección común es la de `A ⊓ B`. -/
theorem greatest_con_m {A B : LibreP} (hm : mExiste A B) : IsGreatest (dirSet A B) (mVal A B) := by
  have hZ := (mExiste_iff A B).1 hm
  refine ⟨?_, ?_⟩
  · obtain ⟨D, hD, hDA, hDB⟩ := prop22a hm
    exact ⟨D, D, hDA, hDB, paraleloO_refl D, hD⟩
  · rintro z ⟨C, D, hCA, hDB, hP, rfl⟩
    rcases paralelo_cases hP with rfl | ⟨hn, hdeg⟩
    · exact (le_mVal hCA hDB).2
    · have hCD : C.v ⊓ D.v ≤ A.v ⊓ B.v :=
        inf_le_inf ((u_iff C A).1 hCA) ((u_iff D B).1 hDB)
      have hlt := degP_lt hCD (fun e => hn (e ▸ hZ))
      rw [mVal_eq hZ]
      omega

/-- Valores de las coordenadas especiales en una pareja sin `m`. -/
theorem especiales_sin_m {A B : LibreP} (hn : ¬ okP (A.v ⊓ B.v)) :
    A.v 0 + A.v 1 = 1 ∧ B.v 0 + B.v 1 = 1 ∧ A.v 0 + B.v 0 = 1 ∧ A.v 1 + B.v 1 = 1 := by
  have hA := A.ok
  have hB := B.ok
  unfold okP at hA hB hn
  rw [infAp, infAp] at hn
  omega

theorem ev (Z : ℕ →₀ ℤ) (a b : ℤ) (j : ℕ) :
    (Z + Finsupp.single 0 a + Finsupp.single 1 b : ℕ →₀ ℤ) j =
      Z j + (if j = 0 then a else 0) + (if j = 1 then b else 0) := by
  simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]
  try (split_ifs <;> omega)

/-- Primer objeto del par paralelo: `A ⊓ B` más las coordenadas especiales de `A`. -/
noncomputable def parIzq (A B : LibreP) (hn : ¬ okP (A.v ⊓ B.v)) : LibreP :=
  ⟨A.v ⊓ B.v + Finsupp.single 0 (A.v 0) + Finsupp.single 1 (A.v 1), by
    have h := especiales_sin_m hn
    have hA := A.ok
    have hB := B.ok
    unfold okP at hA hB ⊢
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, infAp]
    norm_num
    omega⟩

/-- Segundo objeto del par paralelo: `A ⊓ B` más las coordenadas especiales de `B`. -/
noncomputable def parDer (A B : LibreP) (hn : ¬ okP (A.v ⊓ B.v)) : LibreP :=
  ⟨A.v ⊓ B.v + Finsupp.single 0 (B.v 0) + Finsupp.single 1 (B.v 1), by
    have h := especiales_sin_m hn
    have hA := A.ok
    have hB := B.ok
    unfold okP at hA hB ⊢
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, infAp]
    norm_num
    omega⟩

/-- Sin `m`: la dirección común está un nivel por encima de `A ⊓ B`. -/
theorem greatest_sin_m {A B : LibreP} (hm : ¬ mExiste A B) :
    IsGreatest (dirSet A B) (degP (A.v ⊓ B.v) + 1) := by
  have hn : ¬ okP (A.v ⊓ B.v) := fun h => hm ((mExiste_iff A B).2 h)
  have h := especiales_sin_m hn
  have hA := A.ok
  have hB := B.ok
  unfold okP at hA hB
  have z0 : (A.v ⊓ B.v) 0 = 0 := by rw [infAp]; omega
  have z1 : (A.v ⊓ B.v) 1 = 0 := by rw [infAp]; omega
  refine ⟨⟨parIzq A B hn, parDer A B hn, ?_, ?_, ⟨?_, Or.inr ⟨?_, ?_⟩⟩, ?_⟩, ?_⟩
  · rw [u_iff, Finsupp.le_def]; intro j
    simp only [parIzq, ev, infAp]
    split_ifs <;> subst_vars <;> omega
  · rw [u_iff, Finsupp.le_def]; intro j
    simp only [parDer, ev, infAp]
    split_ifs <;> subst_vars <;> omega
  · simp only [delta_eq, parIzq, parDer, map_add, degP_single]; omega
  · rw [mExiste_iff]
    have e : (parIzq A B hn).v ⊓ (parDer A B hn).v = A.v ⊓ B.v := by
      ext j
      simp only [parIzq, parDer, infAp, ev]
      split_ifs <;> subst_vars <;> omega
    rw [e]; exact hn
  · rw [MValO_eq]
    have e : (parIzq A B hn).v ⊔ (parDer A B hn).v =
        A.v ⊓ B.v + Finsupp.single 0 1 + Finsupp.single 1 1 := by
      ext j
      simp only [parIzq, parDer, supAp, infAp, ev]
      split_ifs <;> subst_vars <;> omega
    rw [e]
    simp only [delta_eq, parIzq, map_add, degP_single]
    omega
  · simp only [delta_eq, parIzq, map_add, degP_single]; omega
  · rintro z ⟨C, D, hCA, hDB, hP, rfl⟩
    have hCD : C.v ⊓ D.v ≤ A.v ⊓ B.v :=
      inf_le_inf ((u_iff C A).1 hCA) ((u_iff D B).1 hDB)
    rcases paralelo_cases hP with rfl | ⟨-, hdeg⟩
    · exfalso
      have hC := C.ok
      unfold okP at hC
      rw [inf_idem] at hCD
      have a0 := Finsupp.le_def.1 hCD 0
      have a1 := Finsupp.le_def.1 hCD 1
      omega
    · have := degP_mono hCD
      omega

instance : AxDireccion LibreP where
  existe A B := by
    by_cases hm : mExiste A B
    · exact ⟨_, (greatest_con_m hm).1⟩
    · exact ⟨_, (greatest_sin_m hm).1⟩
  con_m A B hm := (greatest_con_m hm).csSup_eq
  sin_m A B hm := by
    have hd : dComun A B = degP (A.v ⊓ B.v) + 1 := (greatest_sin_m hm).csSup_eq
    rw [hd, MValO_eq, delta_eq, delta_eq]
    have := degP_sup_add_inf A.v B.v
    omega

/-! ## Parejas sin `m` -/

/-- `2` y `3` no tienen `m`: son paralelas. -/
theorem P2_P3_sin_m : ¬ mExiste P2 P3 := by
  rw [mExiste_iff]
  unfold okP
  simp [P2, P3, infAp, Finsupp.single_apply]

/-- `2` y `3`: niveles `1` y `1`, unión `6` de nivel `2`, dirección común de nivel `1`
(la de `2` y `3` mismos: son paralelas). -/
theorem P2_P3_datos :
    δ P2 = 1 ∧ δ P3 = 1 ∧ MValO P2 P3 = 2 ∧ dComun P2 P3 = 1 := by
  have hd : dComun P2 P3 = degP (P2.v ⊓ P3.v) + 1 := (greatest_sin_m P2_P3_sin_m).csSup_eq
  have hinf : P2.v ⊓ P3.v = 0 := by
    ext j; simp only [P2, P3, infAp, Finsupp.single_apply, Finsupp.coe_zero, Pi.zero_apply]
    split_ifs <;> omega
  have hsup : P2.v ⊔ P3.v = Finsupp.single 0 1 + Finsupp.single 1 1 := by
    ext j; simp only [P2, P3, supAp, Finsupp.single_apply, Finsupp.coe_add, Pi.add_apply]
    split_ifs <;> omega
  refine ⟨by simp [delta_eq, P2, degP_single], by simp [delta_eq, P3, degP_single], ?_, ?_⟩
  · rw [MValO_eq, hsup, map_add, degP_single, degP_single]; norm_num
  · rw [hd, hinf, map_zero]; norm_num

end LibreP

open LibreP in
/-- **Consistencia del sistema completo de la opción 1 con paralelas.** El modelo `LibreP`
cumple Ax1, Ax2O, Ax3O, el axioma modular y el axioma de dirección, y tiene parejas sin `m`. -/
theorem consistencia_sistema_opcion1_con_paralelas :
    Ax1 LibreP ∧ Ax2O LibreP ∧ Ax3O LibreP ∧ ModularO LibreP ∧ AxDireccion LibreP ∧
      ∃ A B : LibreP, ¬ mExiste A B :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, P2, P3, P2_P3_sin_m⟩

end Dimz

#print axioms Dimz.consistencia_sistema_opcion1_con_paralelas
#print axioms Dimz.LibreP.P2_P3_datos
