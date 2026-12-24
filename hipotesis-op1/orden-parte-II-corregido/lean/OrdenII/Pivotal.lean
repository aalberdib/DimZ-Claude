import Orden.Pasch
import Orden.Axiomas
import OrdenII.CRayo

/-!
# Axiomas de Orden, Parte II (corregido): AxO1 y AxO2 en términos de pares 1-pivotales

Marco: retículo valuado (los objetos sobre un fondo `o`, módulo `≅`; vale para todo nivel).

* `AxO1P`: la separación restringida a cada 1-pivote derecho cumple S1–S6.
* `AxO2P`: si `(Z,R)` y `(Z,R')` son 1-pivotales con `Z↓R = Z↓R'` y `Z↑R = Z↑R'`, la función
  `X ↦ (X ↑ Z) ↓ R'` (la 1-pivotal d-i seguida de la i-d) lleva separaciones de `[Z;R⟩` a
  separaciones de `[Z;R'⟩`.
* `axO1P_iff`, `axO2P_iff`: equivalen a `AxO1` y `AxO2`.
* `no_vacuidad`: con Ax3.b, todo punto `A` sobre todo fondo `o` tiene una recta `R` con
  `(A,R)` 1-pivotal, `A ↓ R = o` y dos objetos distintos `B, C` en `[A;R⟩` con `Δ{A,B,C}`.
* `crayo_pivote`: el C-rayo de un 1-pivote derecho sin su punto impropio.
* `tecnica_punto`, `tecnica_falla`: Anexo 3.
-/

set_option linter.unusedSectionVars false

namespace OrdenII

open Orden Resto Resto.Valuado

variable {α : Type*} [Lattice α] [Valuado α]

/-- Ax3.b leído en el retículo de los objetos sobre un fondo. -/
def Ax3b (α : Type*) [Lattice α] [Valuado α] : Prop :=
  ∀ a b : α, a < b → ∀ w : ℤ, v a < w → ∃ d : α, v d = w ∧ b ⊓ d = a

/-- Restricción de `S` a un conjunto. -/
def Restr (S : α → α → α → α → Prop) (T : Set α) (a b c d : α) : Prop :=
  S a b c d ∧ a ∈ T ∧ b ∈ T ∧ c ∈ T ∧ d ∈ T

/-- **AxO1** en términos de 1-pivotes derechos. -/
def AxO1P (S : α → α → α → α → Prop) : Prop :=
  ∀ A R : α, ParPivotal A R → Sep (PivDer A R) (Restr S (PivDer A R))

/-- **AxO2** en términos de funciones 1-pivotales. -/
def AxO2P (S : α → α → α → α → Prop) : Prop :=
  ∀ Z R R' : α, ParPivotal Z R → ParPivotal Z R' → Z ⊓ R = Z ⊓ R' → Z ⊔ R = Z ⊔ R' →
    ∀ a b c d, Restr S (PivDer Z R) a b c d →
      Restr S (PivDer Z R') ((a ⊔ Z) ⊓ R') ((b ⊔ Z) ⊓ R') ((c ⊔ Z) ⊓ R') ((d ⊔ Z) ⊓ R')

theorem puntos_eq_ptos (o R : α) : Puntos o R = Ptos o R := by
  ext B; simp only [Puntos, Ptos, Pto, Set.mem_setOf_eq]; tauto

theorem piv_ptos {A R : α} (h : ParPivotal A R) : PivDer A R = Ptos (A ⊓ R) R := by
  rw [pivDer_eq_puntos h, puntos_eq_ptos]

theorem par_rec {A R : α} (h : ParPivotal A R) : Rec (A ⊓ R) R ∧ Pto (A ⊓ R) A := by
  have h1 := v_fondo h
  have h2 := h.1
  exact ⟨⟨inf_le_right, by omega⟩, ⟨inf_le_left, by omega⟩⟩

/-- Un punto `A` sobre `o` fuera de la recta `R` da un par 1-pivotal con fondo `o`. -/
theorem par_de_punto {o A R : α} (hR : Rec o R) (hA : Pto o A) (hn : ¬ A ≤ R) :
    ParPivotal A R ∧ A ⊓ R = o := by
  have hle : o ≤ A ⊓ R := le_inf hA.1 hR.1
  have hlt := v_lt_of_lt_of_le (inf_le_left : A ⊓ R ≤ A) (fun e => hn (e ▸ inf_le_right))
  have h1 := v_mono hle
  have h2 := hA.2
  have e : A ⊓ R = o := (eq_of_le_v hle (by omega)).symm
  have hm := v_mod A R
  rw [e] at hm
  refine ⟨⟨by rw [hR.2, hA.2]; ring, ?_⟩, e⟩
  rw [sup_comm]; have := hR.2; omega

theorem existe_punto_fuera (h3 : Ax3b α) {o R : α} (hlt : o < R) :
    ∃ A, Pto o A ∧ ¬ A ≤ R := by
  obtain ⟨A, hA, e⟩ := h3 o R hlt (v o + 1) (by omega)
  refine ⟨A, ⟨e ▸ inf_le_right, hA⟩, fun hle => ?_⟩
  rw [inf_eq_right.2 hle] at e
  rw [e] at hA; omega

theorem lt_of_v {a b : α} (h : a ≤ b) (hv : v a < v b) : a < b :=
  lt_of_le_of_ne h (fun e => by rw [e] at hv; exact lt_irrefl _ hv)

theorem axO1P_iff (h3 : Ax3b α) (S : α → α → α → α → Prop) : AxO1P S ↔ AxO1 S := by
  constructor
  · intro h o R hR
    obtain ⟨A, hA, hn⟩ := existe_punto_fuera h3 (lt_of_v hR.1 (by rw [hR.2]; omega))
    obtain ⟨hp, e⟩ := par_de_punto hR hA hn
    have := h A R hp
    rw [piv_ptos hp, e] at this
    exact this
  · intro h A R hp
    have := h _ R (par_rec hp).1
    rw [piv_ptos hp]; exact this

theorem axO2P_iff (S : α → α → α → α → Prop) : AxO2P S ↔ AxO2 S := by
  constructor
  · intro h o P ℓ m Z hP hℓ hm hℓP hmP hZ hZP hZℓ hZm a b c d hs
    obtain ⟨p1, e1⟩ := par_de_punto hℓ hZ hZℓ
    obtain ⟨p2, e2⟩ := par_de_punto hm hZ hZm
    have s1 : Z ⊔ ℓ = P := by
      refine eq_of_le_v (sup_le hZP hℓP) ?_
      have := p1.2; rw [sup_comm] at this; rw [this, hℓ.2, hP.2]; ring
    have s2 : Z ⊔ m = P := by
      refine eq_of_le_v (sup_le hZP hmP) ?_
      have := p2.2; rw [sup_comm] at this; rw [this, hm.2, hP.2]; ring
    have := h Z ℓ m p1 p2 (e1.trans e2.symm) (s1.trans s2.symm) a b c d
      (by rw [piv_ptos p1, e1]; exact hs)
    rw [piv_ptos p2, e2] at this
    simp only [sup_comm _ Z] at this
    exact this
  · intro h Z R R' p1 p2 e1 e2 a b c d hs
    obtain ⟨r1, z1⟩ := par_rec p1
    obtain ⟨r2, -⟩ := par_rec p2
    rw [← e1] at r2
    have hP : Pla (Z ⊓ R) (Z ⊔ R) := by
      refine ⟨inf_le_left.trans le_sup_left, ?_⟩
      have := p1.2; rw [sup_comm] at this; rw [this, r1.2]; ring
    have := h (Z ⊓ R) (Z ⊔ R) R R' Z hP r1 r2 le_sup_right (e2 ▸ le_sup_right) z1 le_sup_left
      (prop94 p1).1 (prop94 p2).1 a b c d (by rw [piv_ptos p1] at hs; exact hs)
    rw [piv_ptos p2, ← e1]
    simp only [sup_comm _ Z]
    exact this

/-- **No vacuidad corregida.** -/
theorem no_vacuidad (h3 : Ax3b α) {o A : α} (hA : Pto o A) :
    ∃ R B C, ParPivotal A R ∧ A ⊓ R = o ∧ B ∈ PivDer A R ∧ C ∈ PivDer A R ∧ B ≠ C ∧
      B ⊔ C = R ∧ Triang A B C := by
  obtain ⟨B, hB, hBA⟩ := existe_punto_fuera h3 (lt_of_v hA.1 (by rw [hA.2]; omega))
  have hne : A ≠ B := fun e => hBA (e ▸ le_rfl)
  have r1 := (pto_inf hA hB hne).2
  obtain ⟨C, hC, hCn⟩ := existe_punto_fuera h3 (lt_of_v r1.1 (by rw [r1.2]; omega))
  have hBC : B ≠ C := fun e => hCn (e ▸ le_sup_right)
  have r2 := (pto_inf hB hC hBC).2
  have hAR : ¬ A ≤ B ⊔ C := by
    intro hle
    have : A ⊔ B = B ⊔ C := rec_eq r1 r2 (sup_le hle le_sup_left)
    exact hCn (this ▸ le_sup_right)
  obtain ⟨hp, e⟩ := par_de_punto r2 hA hAR
  have mB : B ∈ PivDer A (B ⊔ C) := by rw [piv_ptos hp, e]; exact ⟨hB, le_sup_left⟩
  have mC : C ∈ PivDer A (B ⊔ C) := by rw [piv_ptos hp, e]; exact ⟨hC, le_sup_right⟩
  exact ⟨B ⊔ C, B, C, hp, e, mB, mC, hBC, rfl, triang_de_pivote hp mB mC hBC⟩

/-- **C-rayo de un 1-pivote derecho sin su punto impropio `X`.** -/
theorem crayo_pivote {S : α → α → α → α → Prop} (h1 : AxO1P S) {A R X : α}
    (hp : ParPivotal A R) (hX : X ∈ PivDer A R) :
    ∃ r : α → Set α, EsRayo (Prop' (PivDer A R) X) r ∧
      (∀ Y ∈ Prop' (PivDer A R) X, ∀ Z ∈ Prop' (PivDer A R) X, r Y = r Z → Y = Z) ∧
      ∀ B C D, EntreR (Prop' (PivDer A R) X) r B C D ↔
        Restr S (PivDer A R) C D B X :=
  crayo_de_separacion (h1 A R hp) hX

/-! ## Anexo 3 -/

/-- La técnica con un punto `Q` sobre un fondo común `o`: dados `P < B < R` con
`δB = δP + 1`, `δR = δP + 2` y un punto `Q` sobre `o ≤ P`, bajo `R` y fuera de `B`, el objeto
`P ↑ Q` tiene nivel `δP + 1`, está entre `P` y `R` y no es `B`. -/
theorem tecnica_punto {o P B R Q : α} (hoP : o ≤ P) (hPB : P ≤ B) (hPR : P ≤ R)
    (hQ : Pto o Q) (hQR : Q ≤ R) (hQB : ¬ Q ≤ B) :
    v (P ⊔ Q) = v P + 1 ∧ P ≤ P ⊔ Q ∧ P ⊔ Q ≤ R ∧ P ⊔ Q ≠ B := by
  have hle : o ≤ P ⊓ Q := le_inf hoP hQ.1
  have hlt := v_lt_of_lt_of_le (inf_le_right : P ⊓ Q ≤ Q)
    (fun e => hQB ((e ▸ inf_le_left : Q ≤ P).trans hPB))
  have h1 := v_mono hle
  have h2 := hQ.2
  have hm := v_mod P Q
  exact ⟨by omega, le_sup_left, sup_le hPR hQR, fun e => hQB (e ▸ le_sup_right)⟩

/-- El salto de nivel al agregar `Q` es la profundidad del corte. -/
theorem salto (A Q : α) : v (A ⊔ Q) - v A = v Q - v (A ⊓ Q) := by
  have := v_mod A Q; omega

end OrdenII
