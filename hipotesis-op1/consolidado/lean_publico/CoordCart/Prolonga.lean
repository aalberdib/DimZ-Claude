import CoordCart.Bloques

/-!
# Prolongar un sistema de ejes: hacia arriba (Ax3.b) y hacia abajo (Ax3.a y Ax5)

`Incidencia P` recoge lo que da el cociente de un conglomerado con **solo Ax2 y Ax4**: supremo de
todo par, ínfimo de los pares con cota inferior común y la fórmula modular. No incluye el Ax3 ni el
Ax5, que entran como hipótesis (`Suc`, `Pred`, `Sec`).

* `Ejes o A s`: los `A i` (`i ∈ s`) son del nivel siguiente a `o`, están sobre `o` y su supremo
  sube `|s|` niveles.
* `sube`, `prolonga_arriba_iff`: **todo sistema de ejes se puede prolongar con un eje más si y solo
  si vale el Ax3.b**.
* `baja`, `pred_de_prolonga_abajo`: con el predecesor secante (Ax3.a con Ax2, Ax4 y Ax5) todo sistema
  de ejes se puede bajar un nivel; y si siempre se puede bajar, vale el Ax3.a.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false

namespace CoordCart

open Resto Resto.Valuado

/-- El cociente de un conglomerado con Ax2 y Ax4. -/
class Incidencia (P : Type*) extends SemilatticeSup P where
  δ : P → ℤ
  δ_lt : ∀ {a b : P}, a < b → δ a < δ b
  inf_ex : ∀ a b c : P, c ≤ a → c ≤ b → ∃ d, IsGLB {a, b} d
  modular : ∀ a b d : P, IsGLB {a, b} d → δ (a ⊔ b) + δ d = δ a + δ b

open Incidencia

variable {P : Type*} [Incidencia P]

theorem δ_mono {a b : P} (h : a ≤ b) : δ a ≤ δ b := by
  rcases h.lt_or_eq with h | h
  · exact (δ_lt h).le
  · rw [h]

theorem eq_of_le_δ {a b : P} (h : a ≤ b) (hd : δ b ≤ δ a) : a = b := by
  rcases h.lt_or_eq with h | h
  · exact absurd (δ_lt h) (not_lt.mpr hd)
  · exact h

theorem glb_left {x y d : P} (h : IsGLB {x, y} d) : d ≤ x := h.1 (by simp)
theorem glb_right {x y d : P} (h : IsGLB {x, y} d) : d ≤ y := h.1 (by simp)
theorem le_glb {x y d z : P} (h : IsGLB {x, y} d) (hx : z ≤ x) (hy : z ≤ y) : z ≤ d :=
  h.2 (by rintro w (rfl | rfl); exacts [hx, hy])

/-! ## El retículo sobre una cota -/

/-- Los objetos sobre `L`. -/
def Sobre (L : P) : Type _ := {x : P // L ≤ x}

namespace Sobre

variable {L : P}

noncomputable def glb (x y : Sobre L) : P := Classical.choose (inf_ex x.1 y.1 L x.2 y.2)

theorem glb_spec (x y : Sobre L) : IsGLB {x.1, y.1} (glb x y) :=
  Classical.choose_spec (inf_ex x.1 y.1 L x.2 y.2)

noncomputable instance : Lattice (Sobre L) :=
  { (Subtype.semilatticeSup (P := fun x : P => L ≤ x) fun _ _ hx _ => hx.trans le_sup_left) with
    inf := fun x y => ⟨glb x y, le_glb (glb_spec x y) x.2 y.2⟩
    inf_le_left := fun x y => glb_left (glb_spec x y)
    inf_le_right := fun x y => glb_right (glb_spec x y)
    le_inf := fun _ x y hx hy => le_glb (glb_spec x y) hx hy }

theorem le_iff {x y : Sobre L} : x ≤ y ↔ x.1 ≤ y.1 := Iff.rfl
theorem coe_sup (x y : Sobre L) : (x ⊔ y).1 = x.1 ⊔ y.1 := rfl
theorem isGLB_inf (x y : Sobre L) : IsGLB {x.1, y.1} (x ⊓ y).1 := glb_spec x y

noncomputable instance valuado : Valuado (Sobre L) where
  v x := δ x.1
  v_lt h := δ_lt (lt_of_le_of_ne h.le fun e => h.ne (Subtype.ext e))
  v_mod x y := modular x.1 y.1 _ (glb_spec x y)

theorem v_eq (x : Sobre L) : v x = δ x.1 := rfl

theorem coe_J {ι : Type*} [DecidableEq ι] (o : Sobre L) (A : ι → Sobre L) (s : Finset ι) :
    (J o A s).1 = J o.1 (fun i => (A i).1) s := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [J_insert _ _ hi, J_insert _ _ hi, coe_sup, ih]

end Sobre

variable {ι : Type*} [DecidableEq ι]

/-! ## Ejes -/

/-- **Sistema de ejes por `o`**: los `A i` (`i ∈ s`) están sobre `o`, son del nivel siguiente y su
supremo tiene nivel `δ o + |s|`. Es la hipótesis «solo tienen `B` en común y forman `C`». -/
def Ejes (o : P) (A : ι → P) (s : Finset ι) : Prop :=
  (∀ i ∈ s, o ≤ A i ∧ δ (A i) = δ o + 1) ∧ δ (J o A s) = δ o + s.card

/-- La base como objeto de `Sobre L`. -/
def bs {L o : P} (h : L ≤ o) : Sobre L := ⟨o, h⟩

/-- La familia subida a `Sobre L` (fuera de `s` no importa). -/
def fam (L o : P) (h : L ≤ o) (A : ι → P) (i : ι) : Sobre L := ⟨o ⊔ A i, h.trans le_sup_left⟩

theorem coe_J_fam {L o : P} (h : L ≤ o) {A : ι → P} {s : Finset ι} (hA : ∀ i ∈ s, o ≤ A i) :
    (J (bs h) (fam L o h A) s).1 = J o A s := by
  rw [Sobre.coe_J]
  exact J_congr fun i hi => sup_eq_right.2 (hA i hi)

theorem ejes_iff {L o : P} (h : L ≤ o) {A : ι → P} {s : Finset ι}
    (hA : ∀ i ∈ s, o ≤ A i ∧ δ (A i) = δ o + 1) :
    Ejes o A s ↔ Indep (bs h) (fam L o h A) s := by
  rw [indep_puntos (o := bs h) (A := fam L o h A) (s := s) (fun i _ => (le_sup_left : o ≤ o ⊔ A i))
    (fun i hi => by
      change δ (o ⊔ A i) = δ o + 1
      rw [sup_eq_right.2 (hA i hi).1, (hA i hi).2])]
  change _ ↔ δ (J (bs h) (fam L o h A) s).1 = δ o + _
  rw [coe_J_fam h fun i hi => (hA i hi).1]
  exact ⟨fun h => h.2, fun h => ⟨hA, h⟩⟩

theorem Ejes.indep {L o : P} (h : L ≤ o) {A : ι → P} {s : Finset ι} (hE : Ejes o A s) :
    Indep (bs h) (fam L o h A) s := (ejes_iff h hE.1).1 hE

theorem Ejes.sub {o : P} {A : ι → P} {s t : Finset ι} (h : Ejes o A s) (ht : t ⊆ s) :
    Ejes o A t :=
  (ejes_iff le_rfl fun i hi => h.1 i (ht hi)).2 ((h.indep le_rfl).sub ht)

/-- `J S` y `J T` tienen ínfimo `J (S ∩ T)`: los objetos coordenados se cortan como los conjuntos. -/
theorem Ejes.glb_J {o : P} {A : ι → P} {s S T : Finset ι} (h : Ejes o A s) (hS : S ⊆ s)
    (hT : T ⊆ s) : IsGLB {J o A S, J o A T} (J o A (S ∩ T)) := by
  have e := (h.indep le_rfl).inf_J hS hT
  have g := Sobre.isGLB_inf (J (bs (le_refl o)) (fam o o le_rfl A) S)
    (J (bs (le_refl o)) (fam o o le_rfl A) T)
  rw [e] at g
  rwa [coe_J_fam _ fun i hi => (h.1 i (hS hi)).1, coe_J_fam _ fun i hi => (h.1 i (hT hi)).1,
    coe_J_fam _ fun i hi => (h.1 i (hS (Finset.mem_inter.1 hi).1)).1] at g

theorem ejes_congr {o : P} {A A' : ι → P} {s : Finset ι} (e : ∀ i ∈ s, A i = A' i)
    (h : Ejes o A s) : Ejes o A' s :=
  ⟨fun i hi => e i hi ▸ h.1 i hi, by rw [← J_congr e]; exact h.2⟩

/-- **Paso de la inducción**: si `p` es un objeto de nivel `δ o + 1` sobre `o` que no está debajo
del supremo de los ejes, agregarlo da otro sistema de ejes, de un nivel más. -/
theorem Ejes.agrega {o p : P} {A : ι → P} {s : Finset ι} {j : ι} (h : Ejes o A s) (hj : j ∉ s)
    (hop : o ≤ p) (hp : δ p = δ o + 1) (hn : ¬ p ≤ J o A s) :
    Ejes o (Function.update A j p) (insert j s) := by
  have hne : ∀ i ∈ s, A i = Function.update A j p i := fun i hi => by
    rw [Function.update_of_ne (by rintro rfl; exact hj hi)]
  have hJ : J o (Function.update A j p) s = J o A s := (J_congr hne).symm
  refine ⟨fun i hi => ?_, ?_⟩
  · rcases Finset.mem_insert.1 hi with rfl | hi
    · simpa using ⟨hop, hp⟩
    · rw [← hne i hi]; exact h.1 i hi
  · rw [J_insert _ _ hj, Function.update_self, hJ, Finset.card_insert_of_notMem hj]
    obtain ⟨d, hd⟩ := inf_ex p (J o A s) o hop (base_le _ _ _)
    have h1 := modular _ _ _ hd
    have h2 := δ_mono (le_glb hd hop (base_le o A s))
    have h3 : δ d < δ p := δ_lt (lt_of_le_of_ne (glb_left hd) fun e => hn (e ▸ glb_right hd))
    have h4 := h.2
    push_cast
    omega

/-! ## Hacia arriba: Ax3.b -/

/-- El Ax3.b: `a` tiene un sucesor que no está debajo de `b`. -/
def Suc (P : Type*) [Incidencia P] : Prop := ∀ a b : P, ∃ d, δ d = δ a + 1 ∧ a ≤ d ∧ ¬ d ≤ b

/-- El Ax3.a: `b` tiene un predecesor que no está sobre `a`. -/
def Pred (P : Type*) [Incidencia P] : Prop := ∀ a b : P, ∃ c, δ c = δ b - 1 ∧ c ≤ b ∧ ¬ a ≤ c

/-- El predecesor secante: si `a ≤ b`, el predecesor se puede elegir con cota inferior común con
`a`. Sale de Ax2, Ax3.a, Ax4 y Ax5. -/
def Sec (P : Type*) [Incidencia P] : Prop :=
  ∀ a b : P, a ≤ b → ∃ c, δ c = δ b - 1 ∧ c ≤ b ∧ ¬ a ≤ c ∧ ∃ x, x ≤ a ∧ x ≤ c

/-- **El enunciado original**, con índices `0, …, n-1` y `n ≥ 1`. Si `A 0, …, A (n-1)`, de nivel
`x = δ B + 1`, están sobre `B` y forman `C` de nivel `x + n - 1`, hay un `A n` de nivel `x` sobre
`B`, que no está debajo de `C`, y juntos forman un objeto de nivel `x + n`. -/
def ProlongaArriba (P : Type*) [Incidencia P] : Prop :=
  ∀ (x : ℤ) (n : ℕ) (B C : P) (A : ℕ → P), 1 ≤ n → δ B = x - 1 →
    (∀ i < n, B ≤ A i ∧ δ (A i) = x) → C = J B A (Finset.range n) → δ C = x + n - 1 →
    ∃ An, B ≤ An ∧ δ An = x ∧ ¬ An ≤ C ∧ δ (C ⊔ An) = x + n

/-- Con el Ax3.b, todo sistema de ejes se prolonga. -/
theorem sube (h3 : Suc P) {o : P} {A : ι → P} {s : Finset ι} (h : Ejes o A s) {j : ι}
    (hj : j ∉ s) : ∃ p, o ≤ p ∧ δ p = δ o + 1 ∧ ¬ p ≤ J o A s ∧
      Ejes o (Function.update A j p) (insert j s) := by
  obtain ⟨p, hp, hop, hn⟩ := h3 o (J o A s)
  exact ⟨p, hop, hp, hn, h.agrega hj hop hp hn⟩

theorem prolonga_de_suc (h3 : Suc P) : ProlongaArriba P := by
  rintro x n B C A - hB hA rfl hC
  have hE : Ejes B A (Finset.range n) :=
    ⟨fun i hi => ⟨(hA i (Finset.mem_range.1 hi)).1, by rw [(hA i (Finset.mem_range.1 hi)).2, hB]; ring⟩,
      by rw [hC, hB, Finset.card_range]; ring⟩
  obtain ⟨p, hop, hp, hn, hE'⟩ := sube h3 hE (j := n) Finset.notMem_range_self
  refine ⟨p, hop, by omega, hn, ?_⟩
  have h2 := hE'.2
  rw [J_insert _ _ Finset.notMem_range_self, Function.update_self, sup_comm,
    J_congr (A' := A) fun i hi => Function.update_of_ne (by rintro rfl; simp at hi) _ _,
    Finset.card_insert_of_notMem Finset.notMem_range_self, Finset.card_range] at h2
  rw [h2]; push_cast; omega

/-- **El enunciado equivale al Ax3.b** (con Ax2, Ax4 y D1: todo objeto tiene un sucesor). -/
theorem prolonga_arriba_iff (hd1 : ∀ a : P, ∃ d, δ d = δ a + 1 ∧ a ≤ d) :
    ProlongaArriba P ↔ Suc P := by
  refine ⟨fun h a b => ?_, prolonga_de_suc⟩
  by_contra hN
  have hN' : ∀ d, δ d = δ a + 1 → a ≤ d → d ≤ b := fun d h1 h2 => by
    by_contra h3; exact hN ⟨d, h1, h2, h3⟩
  have key : ∀ n : ℕ, ∃ A : ℕ → P, Ejes a A (Finset.range (n + 1)) := by
    intro n
    induction n with
    | zero =>
      obtain ⟨d, hd, had⟩ := hd1 a
      refine ⟨fun _ => d, fun i _ => ⟨had, hd⟩, ?_⟩
      rw [Finset.range_one, ← insert_empty_eq, J_insert _ _ (by simp), J_empty,
        sup_eq_left.2 had, hd]; simp
    | succ n ih =>
      obtain ⟨A, hA⟩ := ih
      obtain ⟨p, hap, hp, hn, -⟩ := h (δ a + 1) (n + 1) a _ A (by omega) (by ring)
        (fun i hi => hA.1 i (Finset.mem_range.2 hi)) rfl
        (by rw [hA.2, Finset.card_range]; push_cast; ring)
      refine ⟨Function.update A (n + 1) p, ?_⟩
      have := hA.agrega (j := n + 1) Finset.notMem_range_self hap hp hn
      rwa [← Finset.range_add_one] at this
  obtain ⟨A, hA⟩ := key (δ b - δ a).toNat
  have hab : a ≤ b := by
    obtain ⟨d, hd, had⟩ := hd1 a
    exact had.trans (hN' d hd had)
  have h1 := δ_mono (J_le hab fun i hi => hN' _ (hA.1 i hi).2 (hA.1 i hi).1)
  rw [hA.2, Finset.card_range] at h1
  have h2 := δ_mono hab
  push_cast at h1
  omega

/-! ## Hacia abajo: Ax3.a y Ax5 -/

/-- `(o', A')` **baja** el sistema `(o, A)` un nivel: `o` es ahora un eje más sobre `o'` y cada eje
`A i` es `A' i ⊔ o`. -/
def Baja (o : P) (A : ι → P) (s : Finset ι) (o' : P) (A' : ι → P) : Prop :=
  o' ≤ o ∧ δ o = δ o' + 1 ∧ Ejes o' A' s ∧ ¬ o ≤ J o' A' s ∧ ∀ i ∈ s, A' i ⊔ o = A i

theorem Baja.le_eje {o o' : P} {A A' : ι → P} {s : Finset ι} (h : Baja o A s o' A') {i : ι}
    (hi : i ∈ s) : A' i ≤ A i := by
  rw [← h.2.2.2.2 i hi]; exact le_sup_left

theorem Baja.J_eq {o o' : P} {A A' : ι → P} {s : Finset ι} (h : Baja o A s o' A') {S : Finset ι}
    (hS : S ⊆ s) : o ⊔ J o' A' S = J o A S := by
  rw [sup_J o' o A' S h.1]
  apply le_antisymm
  · refine J_le (base_le _ _ _) fun i hi => ?_
    refine le_trans ?_ (le_J o A hi)
    rw [← h.2.2.2.2 i (hS hi)]; exact le_sup_left
  · refine J_le (base_le _ _ _) fun i hi => ?_
    rw [← h.2.2.2.2 i (hS hi)]
    exact sup_le (le_J _ _ hi) (base_le _ _ _)

/-- **Con el predecesor secante, todo sistema de ejes baja un nivel.** -/
theorem baja (h3 : Sec P) {o : P} {A : ι → P} {s : Finset ι} (h : Ejes o A s) :
    ∃ o' A', Baja o A s o' A' := by
  obtain ⟨H, hH, hHJ, hn, x, hxo, hxH⟩ := h3 o (J o A s) (base_le _ _ _)
  obtain ⟨o', ho'⟩ := inf_ex o H x hxo hxH
  have e1 : o ⊔ H = J o A s := by
    refine eq_of_le_δ (sup_le (base_le _ _ _) hHJ) ?_
    have : δ H < δ (o ⊔ H) := δ_lt (lt_of_le_of_ne le_sup_right fun e => hn (by
      rw [e]; exact le_sup_left))
    omega
  have h1 := modular _ _ _ ho'
  rw [e1] at h1
  have hdo : δ o = δ o' + 1 := by omega
  have hex : ∀ i, ∃ a, i ∈ s → IsGLB {A i, H} a := fun i => by
    by_cases hi : i ∈ s
    · obtain ⟨a, ha⟩ := inf_ex (A i) H o' ((glb_left ho').trans (h.1 i hi).1) (glb_right ho')
      exact ⟨a, fun _ => ha⟩
    · exact ⟨o, fun h => absurd h hi⟩
  choose A' hA' using hex
  have hAH : ∀ i ∈ s, A i ⊔ H = J o A s := fun i hi =>
    le_antisymm (sup_le (le_J _ _ hi) hHJ) (by rw [← e1]; exact sup_le_sup_right (h.1 i hi).1 _)
  have hd : ∀ i ∈ s, δ (A' i) = δ o' + 1 := fun i hi => by
    have := modular _ _ _ (hA' i hi)
    rw [hAH i hi, (h.1 i hi).2] at this; omega
  have ho'A : ∀ i ∈ s, o' ≤ A' i := fun i hi =>
    le_glb (hA' i hi) ((glb_left ho').trans (h.1 i hi).1) (glb_right ho')
  have hsup : ∀ i ∈ s, A' i ⊔ o = A i := fun i hi => by
    refine eq_of_le_δ (sup_le (glb_left (hA' i hi)) (h.1 i hi).1) ?_
    have : δ o < δ (A' i ⊔ o) := δ_lt (lt_of_le_of_ne le_sup_right fun e => by
      have h1 : A' i ≤ o := by rw [e]; exact le_sup_left
      have h2 := δ_mono (le_glb ho' h1 (glb_right (hA' i hi)))
      have := hd i hi; omega)
    rw [(h.1 i hi).2]; omega
  have hJH : J o' A' s ≤ H := J_le (glb_right ho') fun i hi => glb_right (hA' i hi)
  have hnJ : ¬ o ≤ J o' A' s := fun e => hn (e.trans hJH)
  refine ⟨o', A', glb_left ho', hdo, ⟨fun i hi => ⟨ho'A i hi, hd i hi⟩, ?_⟩, hnJ, hsup⟩
  -- nivel del supremo: `≤ |s|` por Ax4 y `≥` porque con `o` genera todo
  have hle := v_J_le (o := bs (le_refl o')) (A := fam o' o' le_rfl A') (s := s)
    fun i _ => (le_sup_left : o' ≤ o' ⊔ A' i)
  have hsum : ∑ i ∈ s, (v (fam o' o' le_rfl A' i) - v (bs (le_refl o'))) = s.card := by
    rw [Finset.sum_congr rfl fun i hi => show v (fam o' o' le_rfl A' i) - v (bs (le_refl o')) = 1 by
      change δ (o' ⊔ A' i) - δ o' = 1
      rw [sup_eq_right.2 (ho'A i hi), hd i hi]; ring]
    simp
  rw [hsum] at hle
  change δ (J (bs (le_refl o')) (fam o' o' le_rfl A') s).1 ≤ δ o' + _ at hle
  rw [coe_J_fam _ ho'A] at hle
  have hge : J o A s ≤ o ⊔ J o' A' s := by
    refine J_le le_sup_left fun i hi => ?_
    rw [← hsup i hi]
    exact sup_le ((le_J _ _ hi).trans le_sup_right) le_sup_left
  have h5 := δ_mono hge
  obtain ⟨d, hd'⟩ := inf_ex o (J o' A' s) o' (glb_left ho') (base_le _ _ _)
  have h6 := modular _ _ _ hd'
  have h7 := δ_mono (le_glb hd' (glb_left ho') (base_le o' A' s))
  have h8 := h.2
  omega

/-- Todo sistema de ejes se puede bajar. -/
def ProlongaAbajo (P : Type*) [Incidencia P] : Prop :=
  ∀ (o : P) (n : ℕ) (A : ℕ → P), Ejes o A (Finset.range n) →
    ∃ o' A', Baja o A (Finset.range n) o' A'

theorem prolonga_abajo_de_sec (h : Sec P) : ProlongaAbajo P := fun _ _ _ hA => baja h hA

/-- Al bajar, `o` pasa a ser un eje más. -/
theorem Baja.ejes {o o' : P} {A A' : ι → P} {s : Finset ι} (h : Baja o A s o' A') {j : ι}
    (hj : j ∉ s) : Ejes o' (Function.update A' j o) (insert j s) :=
  h.2.2.1.agrega hj h.1 h.2.1 h.2.2.2.1

/-- **Si todo sistema de ejes se puede bajar, vale el Ax3.a.** -/
theorem pred_de_prolonga_abajo (h : ProlongaAbajo P) : Pred P := by
  intro a b
  by_contra hN
  have hN' : ∀ c, δ c = δ b - 1 → c ≤ b → a ≤ c := fun c h1 h2 => by
    by_contra h3; exact hN ⟨c, h1, h2, h3⟩
  have key : ∀ n : ℕ, ∃ (o : P) (A : ℕ → P), Ejes o A (Finset.range n) ∧ a ≤ o ∧
      J o A (Finset.range n) = b := by
    intro n
    induction n with
    | zero =>
      refine ⟨b, fun _ => b, ⟨by simp, by simp⟩, ?_, by simp⟩
      obtain ⟨o', A', hB⟩ := h b 0 (fun _ => b) ⟨by simp, by simp⟩
      exact (hN' o' (by have := hB.2.1; omega) hB.1).trans hB.1
    | succ n ih =>
      obtain ⟨o, A, hE, hao, hJ⟩ := ih
      obtain ⟨o', A', hB⟩ := h o n A hE
      have hj := hB.J_eq (Finset.Subset.refl _)
      rw [hJ] at hj
      have hle : J o' A' (Finset.range n) ≤ b := by rw [← hj]; exact le_sup_right
      have hd1 := hB.2.2.1.2
      have hd2 := hE.2
      rw [hJ] at hd2
      have haH := hN' _ (by have := hB.2.1; omega) hle
      refine ⟨o', Function.update A' n o, ?_, ?_, ?_⟩
      · rw [Finset.range_add_one]; exact hB.ejes Finset.notMem_range_self
      · obtain ⟨d, hd⟩ := inf_ex o (J o' A' (Finset.range n)) o' hB.1 (base_le _ _ _)
        have h1 := modular _ _ _ hd
        rw [hj] at h1
        have : o' = d := eq_of_le_δ (le_glb hd hB.1 (base_le _ _ _)) (by have := hB.2.1; omega)
        rw [this]; exact le_glb hd hao haH
      · rw [Finset.range_add_one, J_insert _ _ Finset.notMem_range_self, Function.update_self,
          J_congr (A' := A') fun i hi => Function.update_of_ne (by rintro rfl; simp at hi) _ _, hj]
  obtain ⟨o, A, hE, hao, hJ⟩ := key (δ b - δ a + 1).toNat
  have h1 := δ_mono hao
  have h2 := hE.2
  have h3 := δ_mono (hao.trans (hJ ▸ base_le o A _))
  rw [hJ, Finset.card_range] at h2
  omega

end CoordCart
