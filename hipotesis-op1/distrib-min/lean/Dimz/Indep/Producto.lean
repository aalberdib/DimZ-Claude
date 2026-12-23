import Dimz.Indep.OrdenGrad
import Dimz.Indep.LibreN

/-!
# Modelos producto `Q × ℤ^(ℕ)`

`Q` es un orden parcial graduado sin huecos (finito en los ejemplos) y `ℤ^(ℕ) = ℕ →₀ ℤ` lleva el
orden coordenada a coordenada. El producto, con rango `rq q + deg x`, es un `OrdenGrad`, así que
cumple D0–D2 y Ax1; además cumple siempre Ax3 (forma de orden), por una coordenada fresca.

Ax2, Ax4 y Ax5.i del producto se reducen a propiedades finitas de `Q` (`SupQ`, `InfQ`, `ModQ`,
`ParQ`), que en los ejemplos se comprueban con `decide`.
-/

set_option linter.style.show false
set_option linter.style.numericProjections false

namespace Dimz

open Conglomerado EstructuraConglomerado OrdenGrad

/-- Orden graduado sin huecos (el factor finito del producto). -/
class QGrad (Q : Type*) [PartialOrder Q] where
  rq : Q → ℤ
  ne : Nonempty Q
  mono : ∀ a b : Q, a < b → rq a < rq b
  inter : ∀ a b : Q, a < b → ∃ c, a ≤ c ∧ rq c = rq a + 1 ∧ c ≤ b

namespace Producto

open QGrad LibreN

variable {Q : Type*} [PartialOrder Q] [QGrad Q]

theorem rq_le {a b : Q} (h : a ≤ b) : rq a ≤ rq b := by
  rcases h.lt_or_eq with h | rfl
  · exact (QGrad.mono a b h).le
  · exact le_rfl

/-- Rango del producto. -/
noncomputable def rP (p : Q × (ℕ →₀ ℤ)) : ℤ := rq p.1 + deg p.2

theorem monoP (a b : Q × (ℕ →₀ ℤ)) (h : a < b) : rP a < rP b := by
  have hle := Prod.le_def.1 h.le
  unfold rP
  by_cases h1 : a.1 = b.1
  · have h2 : a.2 ≠ b.2 := fun e => h.ne (Prod.ext h1 e)
    have := deg_lt (lt_of_le_of_ne hle.2 h2)
    rw [h1]; omega
  · have := QGrad.mono _ _ (lt_of_le_of_ne hle.1 h1)
    have := deg_mono hle.2
    omega

theorem interP (a b : Q × (ℕ →₀ ℤ)) (h : a < b) :
    ∃ c, a ≤ c ∧ rP c = rP a + 1 ∧ c ≤ b := by
  have hle := Prod.le_def.1 h.le
  by_cases h2 : a.2 = b.2
  · have h1 : a.1 ≠ b.1 := fun e => h.ne (Prod.ext e h2)
    obtain ⟨c, hac, hrc, hcb⟩ := QGrad.inter _ _ (lt_of_le_of_ne hle.1 h1)
    refine ⟨(c, a.2), Prod.le_def.2 ⟨hac, le_rfl⟩, ?_, Prod.le_def.2 ⟨hcb, h2 ▸ le_rfl⟩⟩
    simp only [rP, hrc]; ring
  · obtain ⟨i, hi⟩ := exists_lt_of_le_of_ne hle.2 h2
    refine ⟨(a.1, a.2 + e i), Prod.le_def.2 ⟨le_rfl, le_add_e _ _⟩, ?_,
      Prod.le_def.2 ⟨hle.1, le_add_single hle.2 hi⟩⟩
    simp only [rP, deg_add_e]; ring

noncomputable instance ordenGrad : OrdenGrad (Q × (ℕ →₀ ℤ)) where
  r := rP
  ne := ⟨(Classical.choice QGrad.ne, 0)⟩
  mono := monoP
  inter := interP
  arriba a := ⟨(a.1, a.2 + e 0), Prod.le_def.2 ⟨le_rfl, le_add_e _ _⟩, by
    simp only [rP, deg_add_e]; ring⟩
  abajo a := ⟨(a.1, a.2 - e 0), Prod.le_def.2 ⟨le_rfl, sub_e_le _ _⟩, by
    simp only [rP, deg_sub_e]; ring⟩
  noarriba a := ⟨(a.1, a.2 - e 0 + Finsupp.single 1 2), by
    simp only [rP, (noarriba_v a.2).1]; ring, fun h => (noarriba_v a.2).2 (Prod.le_def.1 h).2⟩
  noabajo a := ⟨(a.1, a.2 + e 0 - Finsupp.single 1 2), by
    simp only [rP, (noabajo_v a.2).1]; ring, fun h => (noabajo_v a.2).2 (Prod.le_def.1 h).2⟩
  sep a a' _ h := by
    have h0 := Prod.le_def.1 (h (a.1, a.2 - e 0) (Prod.le_def.2 ⟨le_rfl, sub_e_le _ _⟩)
      (by simp only [rP, deg_sub_e]; ring))
    have h1 := Prod.le_def.1 (h (a.1, a.2 - e 1) (Prod.le_def.2 ⟨le_rfl, sub_e_le _ _⟩)
      (by simp only [rP, deg_sub_e]; ring))
    exact Prod.le_def.2 ⟨h0.1, sep01 h0.2 h1.2⟩

theorem r_eq (p : Q × (ℕ →₀ ℤ)) : OrdenGrad.r p = rq p.1 + deg p.2 := rfl

theorem delta_eqP (p : Q × (ℕ →₀ ℤ)) : δ p = rq p.1 + deg p.2 := rfl

/-! ## Ax3 vale siempre -/

instance ax3Orden : Ax3Orden (Q × (ℕ →₀ ℤ)) := by
  apply ax3Orden_of
  · intro A B hlt z hz
    have hAB := Prod.le_def.1 hlt.le
    obtain ⟨p, -, hpA, hpB⟩ := fresco A.2 B.2
    refine ⟨(B.1, B.2 - Finsupp.single p (OrdenGrad.r B - z)), ?_, ?_, ?_⟩
    · simp only [r_eq, map_sub, deg_single]; ring
    · refine Prod.le_def.2 ⟨le_rfl, (le_iff _ _).2 fun j => ?_⟩
      simp only [Finsupp.sub_apply, single_ap]
      split_ifs <;> omega
    · intro X hAX hCX
      have h1 := Prod.le_def.1 hAX
      have h2 := Prod.le_def.1 hCX
      refine Prod.le_def.2 ⟨h2.1, (le_iff _ _).2 fun j => ?_⟩
      have a1 := (le_iff _ _).1 h1.2 j
      have a2 := (le_iff _ _).1 h2.2 j
      simp only [Finsupp.sub_apply, single_ap] at a2
      by_cases hj : j = p
      · subst hj; omega
      · simp only [hj, ite_false] at a2; omega
  · intro A B hlt w hw
    have hAB := Prod.le_def.1 hlt.le
    obtain ⟨p, -, hpA, hpB⟩ := fresco A.2 B.2
    refine ⟨(A.1, A.2 + Finsupp.single p (w - OrdenGrad.r A)), ?_, ?_, ?_⟩
    · simp only [r_eq, map_add, deg_single]; ring
    · refine Prod.le_def.2 ⟨le_rfl, (le_iff _ _).2 fun j => ?_⟩
      simp only [Finsupp.add_apply, single_ap]
      split_ifs <;> omega
    · intro X hXB hXD
      have h1 := Prod.le_def.1 hXB
      have h2 := Prod.le_def.1 hXD
      refine Prod.le_def.2 ⟨h2.1, (le_iff _ _).2 fun j => ?_⟩
      have a1 := (le_iff _ _).1 h1.2 j
      have a2 := (le_iff _ _).1 h2.2 j
      simp only [Finsupp.add_apply, single_ap] at a2
      by_cases hj : j = p
      · subst hj; omega
      · simp only [hj, ite_false] at a2; omega

/-! ## Propiedades finitas de `Q` -/

variable (Q) in
/-- Toda pareja de `Q` tiene supremo. -/
def SupQ : Prop := ∀ a b : Q, ∃ e, a ≤ e ∧ b ≤ e ∧ ∀ q, a ≤ q → b ≤ q → e ≤ q

variable (Q) in
/-- Toda pareja de `Q` con cota inferior tiene ínfimo. -/
def InfQ : Prop :=
  ∀ a b : Q, (∃ c, c ≤ a ∧ c ≤ b) → ∃ i, i ≤ a ∧ i ≤ b ∧ ∀ q, q ≤ a → q ≤ b → q ≤ i

variable (Q) in
/-- Fórmula modular en `Q` (con cotas de rango extremo) para las parejas con cota inferior. -/
def ModQ : Prop :=
  ∀ a b : Q, (∃ c, c ≤ a ∧ c ≤ b) → ∃ e i, a ≤ e ∧ b ≤ e ∧ (∀ q, a ≤ q → b ≤ q → rq e ≤ rq q) ∧
    i ≤ a ∧ i ≤ b ∧ (∀ q, q ≤ a → q ≤ b → rq q ≤ rq i) ∧ rq e + rq i = rq a + rq b

variable (Q) in
/-- Toda pareja de `Q` sin cota inferior tiene debajo una pareja disjunta con unión un nivel
arriba. -/
def ParQ : Prop :=
  ∀ a b : Q, ¬ (∃ c, c ≤ a ∧ c ≤ b) → ∃ c d e, c ≤ a ∧ d ≤ b ∧ rq c = rq d ∧
    ¬ (∃ x, x ≤ c ∧ x ≤ d) ∧ c ≤ e ∧ d ≤ e ∧ rq e = rq c + 1

/-! ## Ax2 -/

theorem mExiste_iffP (A B : Q × (ℕ →₀ ℤ)) : mExiste A B ↔ ∃ c, c ≤ A.1 ∧ c ≤ B.1 := by
  rw [mExiste_iff]
  constructor
  · rintro ⟨C, hCA, hCB⟩; exact ⟨C.1, (Prod.le_def.1 hCA).1, (Prod.le_def.1 hCB).1⟩
  · rintro ⟨c, hcA, hcB⟩
    exact ⟨(c, A.2 ⊓ B.2), Prod.le_def.2 ⟨hcA, inf_le_left⟩, Prod.le_def.2 ⟨hcB, inf_le_right⟩⟩

theorem ax2O (hs : SupQ Q) (hi : InfQ Q) : Ax2O (Q × (ℕ →₀ ℤ)) := by
  apply ax2O_of
  · intro A B
    obtain ⟨e, hae, hbe, he⟩ := hs A.1 B.1
    refine ⟨(e, A.2 ⊔ B.2), (esSupU_iff _ _ _).2 ⟨Prod.le_def.2 ⟨hae, le_sup_left⟩,
      Prod.le_def.2 ⟨hbe, le_sup_right⟩, fun X hAX hBX => ?_⟩⟩
    have h1 := Prod.le_def.1 hAX; have h2 := Prod.le_def.1 hBX
    exact Prod.le_def.2 ⟨he _ h1.1 h2.1, sup_le h1.2 h2.2⟩
  · intro A B hex
    obtain ⟨i, hia, hib, hi'⟩ := hi A.1 B.1 ((mExiste_iffP A B).1 hex)
    refine ⟨(i, A.2 ⊓ B.2), (esInfU_iff _ _ _).2 ⟨Prod.le_def.2 ⟨hia, inf_le_left⟩,
      Prod.le_def.2 ⟨hib, inf_le_right⟩, fun X hXA hXB => ?_⟩⟩
    have h1 := Prod.le_def.1 hXA; have h2 := Prod.le_def.1 hXB
    exact Prod.le_def.2 ⟨hi' _ h1.1 h2.1, le_inf h1.2 h2.2⟩

/-- Un supremo para `u` en el producto da un supremo en `Q`. -/
theorem sup_fst {E A B : Q × (ℕ →₀ ℤ)} (h : EsSupU E A B) :
    ∃ e, A.1 ≤ e ∧ B.1 ≤ e ∧ ∀ q, A.1 ≤ q → B.1 ≤ q → e ≤ q := by
  obtain ⟨hAE, hBE, hX⟩ := (esSupU_iff _ _ _).1 h
  refine ⟨E.1, (Prod.le_def.1 hAE).1, (Prod.le_def.1 hBE).1, fun q hq1 hq2 => ?_⟩
  exact (Prod.le_def.1 (hX (q, E.2) (Prod.le_def.2 ⟨hq1, (Prod.le_def.1 hAE).2⟩)
    (Prod.le_def.2 ⟨hq2, (Prod.le_def.1 hBE).2⟩))).1

/-- Si en `Q` la pareja `a, b` no tiene supremo, en el producto falla Ax2.b para `(a,x), (b,y)`. -/
theorem no_ax2b {a b : Q} (h : ¬ ∃ e, a ≤ e ∧ b ≤ e ∧ ∀ q, a ≤ q → b ≤ q → e ≤ q)
    (x y : ℕ →₀ ℤ) : ¬ Ax2bPar ((a, x) : Q × (ℕ →₀ ℤ)) (b, y) := by
  intro h2
  obtain ⟨E, hE⟩ := sup_of_ax2b h2
  exact h (sup_fst hE)

/-! ## Ax4 -/

theorem modularO (h : ModQ Q) : ModularO (Q × (ℕ →₀ ℤ)) where
  modular A B hex := by
    obtain ⟨e, i, hae, hbe, he, hia, hib, hi, heq⟩ := h A.1 B.1 ((mExiste_iffP A B).1 hex)
    have hM : MValO A B = OrdenGrad.r ((e, A.2 ⊔ B.2) : Q × (ℕ →₀ ℤ)) := by
      apply MValO_eq_of (Prod.le_def.2 ⟨hae, le_sup_left⟩) (Prod.le_def.2 ⟨hbe, le_sup_right⟩)
      intro X hAX hBX
      have h1 := Prod.le_def.1 hAX; have h2 := Prod.le_def.1 hBX
      have := he X.1 h1.1 h2.1
      have := deg_mono (sup_le h1.2 h2.2)
      simp only [r_eq]; omega
    have hm : mVal A B = OrdenGrad.r ((i, A.2 ⊓ B.2) : Q × (ℕ →₀ ℤ)) := by
      apply mVal_eq_of (Prod.le_def.2 ⟨hia, inf_le_left⟩) (Prod.le_def.2 ⟨hib, inf_le_right⟩)
      intro X hXA hXB
      have h1 := Prod.le_def.1 hXA; have h2 := Prod.le_def.1 hXB
      have := hi X.1 h1.1 h2.1
      have := deg_mono (le_inf h1.2 h2.2)
      simp only [r_eq]; omega
    rw [hM, hm, delta_eqP, delta_eqP]
    simp only [r_eq]
    have := deg_sup_add_inf A.2 B.2
    omega

/-! ## Ax5.i -/

theorem ax5i (h : ParQ Q) : Ax5i (Q × (ℕ →₀ ℤ)) := by
  intro A B hn
  have hnq : ¬ ∃ c, c ≤ A.1 ∧ c ≤ B.1 := fun hc => hn ((mExiste_iffP A B).2 hc)
  obtain ⟨c, d, e, hca, hdb, hcd, hno, hce, hde, hre⟩ := h A.1 B.1 hnq
  let z := A.2 ⊓ B.2
  let C : Q × (ℕ →₀ ℤ) := (c, z)
  let D : Q × (ℕ →₀ ℤ) := (d, z)
  have hCA : C ≤ A := Prod.le_def.2 ⟨hca, inf_le_left⟩
  have hDB : D ≤ B := Prod.le_def.2 ⟨hdb, inf_le_right⟩
  have hδ : δ C = δ D := by
    show rq c + deg z = rq d + deg z; rw [hcd]
  have hnm : ¬ mExiste C D := fun hm => hno ((mExiste_iffP C D).1 hm)
  have hM : MValO C D = δ C + 1 := by
    rw [MValO_eq_of (A := C) (B := D) (E := ((e, z) : Q × (ℕ →₀ ℤ))) (Prod.le_def.2 ⟨hce, le_rfl⟩)
      (Prod.le_def.2 ⟨hde, le_rfl⟩)]
    · show rq e + deg z = rq c + deg z + 1; rw [hre]; ring
    · intro X hCX hDX
      have hne : C ≠ X := by
        rintro rfl
        exact hno ⟨d, (Prod.le_def.1 hDX).1, le_rfl⟩
      have := OrdenGrad.mono C X (lt_of_le_of_ne hCX hne)
      have h2 : OrdenGrad.r ((e, z) : Q × (ℕ →₀ ℤ)) = OrdenGrad.r C + 1 := by
        simp only [r_eq, C, hre]; ring
      omega
  exact ⟨δ C, C, D, (u_iff _ _).2 hCA, (u_iff _ _).2 hDB, ⟨hδ, Or.inr ⟨hnm, hM⟩⟩, rfl⟩

/-- Si toda pareja de `Q` tiene cota inferior, Ax5.i vale (no hay parejas sin `m`). -/
theorem parQ_of_fondo (h : ∀ a b : Q, ∃ c, c ≤ a ∧ c ≤ b) : ParQ Q :=
  fun a b hn => absurd (h a b) hn

end Producto

end Dimz
