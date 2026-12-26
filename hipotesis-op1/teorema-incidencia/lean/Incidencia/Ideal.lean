import Congruencia.Familias
import FondosInternos.Envolvente

/-!
# El ínfimo ideal de una familia finita y el teorema de incidencia sin cota inferior común

`Representa A X Y`: el par `(X, Y)` ocupa el lugar del ínfimo de la familia `A`, exista o no.
Solo se usan `u` y `⇧`, así que la definición no depende del orden de la familia.

* `representa_par`: todo par `{A, B}` está representado por `(A, B)`;
* `representa_cota`: con cota inferior común, el ínfimo real `(I, I)` representa a la familia;
* `con_cota_mu`: con cota inferior común, todo representante da `μ(X,Y) = δ I`, en todo modelo;
* `mu_unico`: con envolvente modular, `μ(X,Y)` no depende del representante;
* `incidencia_general`: teorema de incidencia para toda familia finita, sin cota inferior común.
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false
set_option linter.deprecated false

namespace Dimz
namespace Incidencia

open Conglomerado EstructuraConglomerado Congruencia Finset

variable {𝒞 : Type*} [EstructuraConglomerado 𝒞] {ι : Type*}

/-- `(X, Y)` **representa el ínfimo ideal** de la familia `A`:
1. todo lo que está debajo de todos los `A i ⇧ X` está debajo de `X` (es decir, `⋀ (A i ⇧ X) ≅ X`),
   y lo mismo con `Y`;
2. todo lo que está debajo de `A i ⇧ X` y de `A i ⇧ Y` está debajo de `A i`
   (es decir, `(A i ⇧ X) ⇩ (A i ⇧ Y) ≅ A i`). -/
structure Representa [Ax2O 𝒞] (A : ι → 𝒞) (X Y : 𝒞) : Prop where
  izq : ∀ Z, (∀ i, Z ≤ᵤ A i ⇧ X) → Z ≤ᵤ X
  der : ∀ Z, (∀ i, Z ≤ᵤ A i ⇧ Y) → Z ≤ᵤ Y
  corte : ∀ i Z, Z ≤ᵤ A i ⇧ X → Z ≤ᵤ A i ⇧ Y → Z ≤ᵤ A i

/-- La condición 2 dicha con `⇩`. -/
theorem corte_iff [Ax2O 𝒞] {A X Y : 𝒞} :
    (∀ Z, Z ≤ᵤ A ⇧ X → Z ≤ᵤ A ⇧ Y → Z ≤ᵤ A) ↔ (A ⇧ X) ⇩ (A ⇧ Y) ≅ₜ A := by
  have h1 := (prop29bO A X).1
  have h2 := (prop29bO A Y).1
  have hm : mExiste (A ⇧ X) (A ⇧ Y) := prop22cO h1 h2
  obtain ⟨a, b⟩ := prop30bO hm
  constructor
  · intro h; exact prop15b (h _ a b) (prop34bO hm h1 h2)
  · intro h Z hX hY; exact prop14b (prop34bO hm hX hY) h

/-- No depende del orden de la familia ni de los índices. -/
theorem Representa.reindexar [Ax2O 𝒞] {κ : Type*} {A : ι → 𝒞} {X Y : 𝒞} (h : Representa A X Y)
    (e : κ ≃ ι) : Representa (A ∘ e) X Y where
  izq Z hZ := h.izq Z fun i => by have := hZ (e.symm i); simpa using this
  der Z hZ := h.der Z fun i => by have := hZ (e.symm i); simpa using this
  corte i := h.corte (e i)

theorem Representa.symm [Ax2O 𝒞] {A : ι → 𝒞} {X Y : 𝒞} (h : Representa A X Y) :
    Representa A Y X := ⟨h.der, h.izq, fun i Z a b => h.corte i Z b a⟩

/-- Todo par está representado por sí mismo, en todo modelo. -/
theorem representa_par [Ax2O 𝒞] (A B : 𝒞) : Representa ![A, B] A B where
  izq Z hZ := prop14b (hZ 0) (prop29aO A)
  der Z hZ := prop14b (hZ 1) (prop29aO B)
  corte i Z := by
    fin_cases i
    · exact fun h _ => prop14b h (prop29aO A)
    · exact fun _ h => prop14b h (prop29aO B)

/-- Con cota inferior común, el ínfimo real representa a la familia. -/
theorem representa_cota [Ax2O 𝒞] {A : ι → 𝒞} {I : 𝒞} (hI : ∀ i, I ≤ᵤ A i)
    (hm : ∀ Z, (∀ i, Z ≤ᵤ A i) → Z ≤ᵤ I) : Representa A I I := by
  have e : ∀ i, A i ⇧ I ≅ₜ A i := fun i => (prop29dO _ _).trans (prop29cO.1 (hI i))
  exact ⟨fun Z h => hm Z fun i => prop14b (h i) (e i), fun Z h => hm Z fun i => prop14b (h i) (e i),
    fun i Z h _ => prop14b h (e i)⟩

/-- Un representante tiene cota inferior común si y solo si la familia la tiene. -/
theorem cota_iff [Ax2O 𝒞] {A : ι → 𝒞} {X Y : 𝒞} (h : Representa A X Y) (Z : 𝒞) :
    (Z ≤ᵤ X ∧ Z ≤ᵤ Y) ↔ ∀ i, Z ≤ᵤ A i := by
  constructor
  · rintro ⟨hX, hY⟩ i
    exact h.corte i Z (prop15c hX (prop29bO _ _).2) (prop15c hY (prop29bO _ _).2)
  · intro hZ
    exact ⟨h.izq Z fun i => prop15c (hZ i) (prop29bO _ _).1,
      h.der Z fun i => prop15c (hZ i) (prop29bO _ _).1⟩

/-- **Con cota inferior común no hay ambigüedad**: todo representante cumple `μ(X,Y) = δ I`, con
`I` el ínfimo real. Vale en todo modelo. -/
theorem con_cota_mu [Ax2O 𝒞] [AxDireccion 𝒞] {A : ι → 𝒞} {X Y I : 𝒞} (h : Representa A X Y)
    (hI : ∀ i, I ≤ᵤ A i) (hm : ∀ Z, (∀ i, Z ≤ᵤ A i) → Z ≤ᵤ I) : infimoIdeal X Y = δ I := by
  obtain ⟨hX, hY⟩ := (cota_iff h I).2 hI
  have hmXY : mExiste X Y := prop22cO hX hY
  have h1 : X ⇩ Y ≤ᵤ I := hm _ ((cota_iff h _).1 (prop30bO hmXY))
  have h2 : I ≤ᵤ X ⇩ Y := prop34bO hmXY hX hY
  rw [infimoIdeal_de_m hmXY, ← (abajo_specO hmXY).1]
  exact (prop15b h1 h2).1

/-! ## Con envolvente modular -/

section Envolvente

variable [Ax2O 𝒞] [ModularO 𝒞] [AxDireccion 𝒞] {L : Type*} [Lattice L]
  (E : EnvolventeModular 𝒞 L)

include E

theorem eq_of_le_v {a b : L} (h : a ≤ b) (hv : E.v a = E.v b) : a = b := by
  rcases h.lt_or_eq with h | h
  · exact absurd hv (E.v_lt h).ne
  · exact h

/-- `μ` es el nivel del ínfimo en la envolvente. -/
theorem mu_env (X Y : 𝒞) : infimoIdeal X Y = E.v (E.φ X ⊓ E.φ Y) := by
  have h1 := E.v_mod (E.φ X) (E.φ Y)
  have h2 := MValO_formula_mu X Y
  rw [← (arriba_specO X Y).1, ← E.v_φ (X ⇧ Y), E.φ_sup, ← E.v_φ X, ← E.v_φ Y] at h2
  linarith

/-- El ínfimo de dos objetos con cota inferior común es el de la envolvente. -/
theorem φ_inf {X Y : 𝒞} (h : mExiste X Y) : E.φ (X ⇩ Y) = E.φ X ⊓ E.φ Y := by
  obtain ⟨a, b⟩ := prop30bO h
  refine eq_of_le_v E (le_inf (E.u_iff.1 a) (E.u_iff.1 b)) ?_
  rw [← mu_env E, E.v_φ, infimoIdeal_de_m h, (abajo_specO h).1]

/-- Una familia finita con cota inferior común tiene un objeto que es su ínfimo en la envolvente. -/
theorem existe_inf {B : ι → 𝒞} {X : 𝒞} (hX : ∀ i, X ≤ᵤ B i) {s : Finset ι} (hs : s.Nonempty) :
    ∃ I : 𝒞, X ≤ᵤ I ∧ E.φ I = s.inf' hs fun i => E.φ (B i) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => exact ⟨B i, hX i, by simp⟩
  | cons i s hi hs ih =>
    obtain ⟨I, hI, hφ⟩ := ih
    have hm : mExiste (B i) I := prop22cO (hX i) hI
    refine ⟨B i ⇩ I, prop34bO hm (hX i) hI, ?_⟩
    rw [φ_inf E hm, hφ, inf'_cons]

variable [Fintype ι] [Nonempty ι]

/-- El ínfimo de la familia en la envolvente. -/
noncomputable def ideal (A : ι → 𝒞) : L := univ.inf' univ_nonempty fun i => E.φ (A i)

theorem ideal_le (A : ι → 𝒞) (i : ι) : ideal E A ≤ E.φ (A i) :=
  inf'_le (fun i => E.φ (A i)) (mem_univ i)

theorem ideal_le_izq {A : ι → 𝒞} {X : 𝒞} (h : ∀ Z, (∀ i, Z ≤ᵤ A i ⇧ X) → Z ≤ᵤ X) :
    ideal E A ≤ E.φ X := by
  obtain ⟨I, -, hφ⟩ := existe_inf E (B := fun i => A i ⇧ X) (X := X)
    (fun i => (prop29bO _ _).2) (univ_nonempty (α := ι))
  have hI : I ≤ᵤ X := h I fun i => E.u_iff.2 (hφ ▸ inf'_le _ (mem_univ i))
  refine le_trans ?_ (E.u_iff.1 hI)
  rw [hφ]
  refine le_inf' _ _ fun i _ => ?_
  rw [E.φ_sup]
  exact (ideal_le E A i).trans le_sup_left

/-- **El ínfimo ideal está bien definido cuando hay envolvente modular**: el corte de los dos
objetos de cualquier representante es el ínfimo de la familia en la envolvente. -/
theorem corte_ideal {A : ι → 𝒞} {X Y : 𝒞} (h : Representa A X Y) :
    E.φ X ⊓ E.φ Y = ideal E A := by
  refine le_antisymm (le_inf' _ _ fun i _ => ?_)
    (le_inf (ideal_le_izq E h.izq) (ideal_le_izq E h.der))
  have h1 := (prop29bO (A i) X).1
  have h2 := (prop29bO (A i) Y).1
  have hm : mExiste (A i ⇧ X) (A i ⇧ Y) := prop22cO h1 h2
  obtain ⟨a, b⟩ := prop30bO hm
  have := E.u_iff.1 (h.corte i _ a b)
  rw [φ_inf E hm, E.φ_sup, E.φ_sup] at this
  exact (inf_le_inf le_sup_right le_sup_right).trans this

theorem mu_eq_ideal {A : ι → 𝒞} {X Y : 𝒞} (h : Representa A X Y) :
    infimoIdeal X Y = E.v (ideal E A) := by rw [mu_env E, corte_ideal E h]

/-- `μ` de la familia no depende del representante. -/
theorem mu_unico {A : ι → 𝒞} {X Y X' Y' : 𝒞} (h : Representa A X Y) (h' : Representa A X' Y') :
    infimoIdeal X Y = infimoIdeal X' Y' := by rw [mu_eq_ideal E h, mu_eq_ideal E h']

end Envolvente

/-! ## Teorema de incidencia para toda familia finita -/

section General

variable [Ax2O 𝒞] [ModularO 𝒞] [AxDireccion 𝒞] {L : Type*} [Lattice L]
  (E : EnvolventeModular 𝒞 L)

/-- Ínfimos parciales en la envolvente. -/
def infE (A : ℕ → 𝒞) : ℕ → L
  | 0 => E.φ (A 0)
  | k + 1 => infE A k ⊓ E.φ (A (k + 1))

theorem infE_eq (A : ℕ → 𝒞) (n : ℕ) : infE E A n = ideal E fun i : Fin (n + 1) => A i := by
  refine le_antisymm (le_inf' _ _ fun i _ => ?_) ?_
  · obtain ⟨i, hi⟩ := i
    show infE E A n ≤ E.φ (A i)
    induction n with
    | zero => rw [show i = 0 by omega]; exact le_rfl
    | succ n ih =>
      rcases Nat.lt_or_ge i (n + 1) with h | h
      · exact inf_le_left.trans (ih h (mem_univ _))
      · rw [show i = n + 1 by omega]; exact inf_le_right
  · have key : ∀ k ≤ n, (ideal E fun i : Fin (n + 1) => A i) ≤ infE E A k := by
      intro k
      induction k with
      | zero => intro _; exact ideal_le E (fun i : Fin (n + 1) => A i) ⟨0, by omega⟩
      | succ k ih =>
        intro hk
        exact le_inf (ih (by omega)) (ideal_le E (fun i : Fin (n + 1) => A i) ⟨k + 1, by omega⟩)
    exact key n le_rfl

/-- Fórmula de cadena del ínfimo ideal. -/
theorem cadena_ideal (A : ℕ → 𝒞) (n : ℕ) :
    E.v (infE E A n) = ∑ i ∈ range (n + 1), δ (A i) -
      ∑ k ∈ range n, E.v (infE E A k ⊔ E.φ (A (k + 1))) := by
  induction n with
  | zero => simp [infE, E.v_φ]
  | succ n ih =>
    rw [sum_range_succ (fun i => δ (A i)) (n + 1),
      sum_range_succ (fun k => E.v (infE E A k ⊔ E.φ (A (k + 1)))) n]
    have := E.v_mod (infE E A n) (E.φ (A (n + 1)))
    rw [E.v_φ] at this
    show E.v (infE E A n ⊓ E.φ (A (n + 1))) = _
    linarith

/-- **Teorema de incidencia para toda familia finita**, tenga o no cota inferior común, en todo
modelo con envolvente modular:
`δ(S n) − μ(A 0, …, A n) = Σ_{k<n} (v(L k ∨ A (k+1)) − μ(S k, A (k+1)))`,
con `L k` el ínfimo ideal de `A 0, …, A k`. -/
theorem incidencia_general (A : ℕ → 𝒞) (n : ℕ) :
    δ (supIt A n) - E.v (infE E A n) =
      ∑ k ∈ range n, (E.v (infE E A k ⊔ E.φ (A (k + 1))) -
        infimoIdeal (supIt A k) (A (k + 1))) := by
  rw [cadena_sup_mu, cadena_ideal, sum_sub_distrib]; ring

/-- La misma fórmula con representantes: `μ (X, Y)` en lugar del nivel del ínfimo. -/
theorem incidencia_representada (A : ℕ → 𝒞) (n : ℕ) {X Y : 𝒞}
    (h : Representa (fun i : Fin (n + 1) => A i) X Y) :
    δ (supIt A n) - infimoIdeal X Y =
      ∑ k ∈ range n, (E.v (infE E A k ⊔ E.φ (A (k + 1))) -
        infimoIdeal (supIt A k) (A (k + 1))) := by
  rw [mu_eq_ideal E h, ← infE_eq E A n, incidencia_general]

/-- Con cota inferior común los términos son los del teorema original. -/
theorem infE_cota (A : ℕ → 𝒞) (n : ℕ) (hc : ∃ Z : 𝒞, ∀ i ≤ n, Z ≤ᵤ A i) :
    ∀ k ≤ n, infE E A k = E.φ (infIt A k) := by
  have hm := (cag_iff_cota A n).2 hc
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    show infE E A k ⊓ _ = E.φ (infIt A k ⇩ A (k + 1))
    rw [ih (by omega), φ_inf E (hm k (by omega))]

end General

end Incidencia
end Dimz
