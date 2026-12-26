import CoordCart.Ejes
import Congruencia.Familias
import Hilbert.Puente
import Ax3Debil.Equivalencia

/-!
# En un conglomerado de la opción 1

El cociente `𝒞/≅` de una Estructura de Conglomerado con Ax2 y Ax4 es una `Incidencia`; el Ax3.b es
`Suc`, el Ax3.a es `Pred`, y Ax3.a con Ax5 da `Sec`. Los enunciados se escriben aquí con los objetos
de `𝒞`, con `u` (`≤ᵤ`) y con el supremo iterado de la §10 (`Congruencia.supIt`).
-/

set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false

namespace CoordCart

open Dimz Dimz.Conglomerado Dimz.EstructuraConglomerado Dimz.Congruencia Hilbert.Puente

attribute [local instance] Dimz.EstructuraConglomerado.congSetoid

variable {𝒞 : Type*} [EstructuraConglomerado 𝒞]

/-- Con Ax2 y Ax4 el cociente es una `Incidencia` (sin Ax1, Ax3 ni Ax5). -/
noncomputable instance incidencia [Ax2O 𝒞] [ModularO 𝒞] : Incidencia (ClaseO 𝒞) where
  __ := Hilbert.Puente.semilatticeSup
  δ := δC
  δ_lt := δ_lt_cociente
  inf_ex a b c hca hcb := by
    induction a using Quotient.inductionOn with
    | h A =>
    induction b using Quotient.inductionOn with
    | h B =>
    induction c using Quotient.inductionOn with
    | h C => exact ⟨_, isGLB_abajo (prop22c hca hcb)⟩
  modular a b d hd := by
    induction a using Quotient.inductionOn with
    | h A =>
    induction b using Quotient.inductionOn with
    | h B =>
      have hm : mExiste A B := by
        induction d using Quotient.inductionOn with
        | h D => exact prop22c (hd.1 (Set.mem_insert _ _)) (hd.1 (Set.mem_insert_of_mem _ rfl))
      have hdeq : d = ⟦A ⇩ B⟧ := hd.unique (isGLB_abajo hm)
      subst hdeq
      change δ (A ⇧ B) + δ (A ⇩ B) = δ A + δ B
      rw [(arriba_specO A B).1, (abajo_specO hm).1, ModularO.modular A B hm]
      ring

section

variable [Ax2O 𝒞] [ModularO 𝒞]

@[simp] theorem δ_clase (A : 𝒞) : Incidencia.δ (⟦A⟧ : ClaseO 𝒞) = δ A := rfl

/-- El orden del cociente es `u`. -/
theorem le_clase (A B : 𝒞) : (⟦A⟧ : ClaseO 𝒞) ≤ ⟦B⟧ ↔ A ≤ᵤ B := Iff.rfl

theorem suc_iff : Suc (ClaseO 𝒞) ↔ Ax3bSuc 𝒞 := by
  constructor
  · intro h A B
    obtain ⟨d, h1, h2, h3⟩ := h ⟦A⟧ ⟦B⟧
    induction d using Quotient.inductionOn with
    | h D => exact ⟨D, h1, h2, h3⟩
  · intro h a b
    induction a using Quotient.inductionOn with
    | h A =>
    induction b using Quotient.inductionOn with
    | h B => obtain ⟨D, h1, h2, h3⟩ := h A B; exact ⟨⟦D⟧, h1, h2, h3⟩

theorem pred_iff : Pred (ClaseO 𝒞) ↔ Ax3aPred 𝒞 := by
  constructor
  · intro h A B
    obtain ⟨d, h1, h2, h3⟩ := h ⟦A⟧ ⟦B⟧
    induction d using Quotient.inductionOn with
    | h D => exact ⟨D, h1, h2, h3⟩
  · intro h a b
    induction a using Quotient.inductionOn with
    | h A =>
    induction b using Quotient.inductionOn with
    | h B => obtain ⟨D, h1, h2, h3⟩ := h A B; exact ⟨⟦D⟧, h1, h2, h3⟩

/-- El predecesor secante sale de Ax2, Ax3.a, Ax4 y Ax5 (`pred_secante`). -/
theorem sec_de (h5 : Ax5i 𝒞) (h3 : Ax3aPred 𝒞) : Sec (ClaseO 𝒞) := by
  intro a b hab
  induction a using Quotient.inductionOn with
  | h A =>
  induction b using Quotient.inductionOn with
  | h B =>
    have hu : A ≤ᵤ B := hab
    obtain ⟨C, h1, h2, h3, hm⟩ := pred_secante h5 (uno_de_pred h3) (δ B - δ A).toNat A B hu
      (by have := hu.1; omega)
    obtain ⟨X, hA, hC⟩ := cota_de hm
    exact ⟨⟦C⟧, h1, h2, h3, ⟦X⟧, hA, hC⟩

theorem d1_clase (a : ClaseO 𝒞) : ∃ d, Incidencia.δ d = Incidencia.δ a + 1 ∧ a ≤ d := by
  induction a using Quotient.inductionOn with
  | h A =>
    obtain ⟨B, -, hB, -⟩ := D1 A
    obtain ⟨B', hB', hAB⟩ := prop16a A (show δ A ≤ δ A + 1 by omega)
    exact ⟨⟦B'⟧, hB', hAB⟩

/-- **El enunciado original, con índices desde `0`, equivale al Ax3.b** (con Ax2 y Ax4). -/
theorem prolonga_arriba_iff_ax3b : ProlongaArriba (ClaseO 𝒞) ↔ Ax3bSuc 𝒞 :=
  (prolonga_arriba_iff d1_clase).trans suc_iff

/-- Con Ax2, Ax4 y Ax5: **todo sistema de ejes se puede bajar un nivel si y solo si vale el Ax3.a**. -/
theorem prolonga_abajo_iff_ax3a (h5 : Ax5i 𝒞) : ProlongaAbajo (ClaseO 𝒞) ↔ Ax3aPred 𝒞 :=
  ⟨fun h => pred_iff.1 (pred_de_prolonga_abajo h), fun h => prolonga_abajo_de_sec (sec_de h5 h)⟩

/-- El supremo iterado de la §10 es `J`. -/
theorem J_supIt {B : 𝒞} {A : ℕ → 𝒞} {n : ℕ} (hA : ∀ i ≤ n, B ≤ᵤ A i) :
    J (⟦B⟧ : ClaseO 𝒞) (fun i => ⟦A i⟧) (Finset.range (n + 1)) = ⟦supIt A n⟧ := by
  apply le_antisymm
  · refine J_le ?_ fun i hi => ?_
    · exact prop15c (hA 0 (by omega)) (le_supIt A n 0 (by omega))
    · exact le_supIt A n i (by have := Finset.mem_range.1 hi; omega)
  · have key : ∀ k ≤ n, (⟦supIt A k⟧ : ClaseO 𝒞) ≤
        J (⟦B⟧ : ClaseO 𝒞) (fun i => ⟦A i⟧) (Finset.range (n + 1)) := by
      intro k
      induction k with
      | zero =>
        exact fun _ => le_J (⟦B⟧ : ClaseO 𝒞) (fun i => (⟦A i⟧ : ClaseO 𝒞))
          (Finset.mem_range.2 (by omega : 0 < n + 1))
      | succ k ih =>
        intro hk
        exact sup_le (ih (by omega)) (le_J (⟦B⟧ : ClaseO 𝒞) (fun i => (⟦A i⟧ : ClaseO 𝒞))
          (Finset.mem_range.2 (by omega : k + 1 < n + 1)))
    exact key n le_rfl

/-- **El paso, con los objetos de `𝒞`.** `A 0, …, A n` de nivel `x` sobre `B ∈ [x-1]`, con
`C = A 0 ⇧ ⋯ ⇧ A n` de nivel `x + n`: hay `A' ∈ [x]` sobre `B`, que no está debajo de `C`, y
`C ⇧ A'` es de nivel `x + n + 1`. (Son `n + 1` objetos; con `n` objetos son los niveles
`x + n - 1` y `x + n` del enunciado.) Usa Ax2, Ax3.b y Ax4. -/
theorem paso_en_conglomerado (h3 : Ax3bSuc 𝒞) {x : ℤ} {n : ℕ} {B : 𝒞} {A : ℕ → 𝒞}
    (hB : δ B = x - 1) (hA : ∀ i ≤ n, B ≤ᵤ A i ∧ δ (A i) = x) (hC : δ (supIt A n) = x + n) :
    ∃ A', B ≤ᵤ A' ∧ δ A' = x ∧ ¬ A' ≤ᵤ supIt A n ∧ δ (supIt A n ⇧ A') = x + n + 1 := by
  have e := J_supIt fun i hi => (hA i hi).1
  obtain ⟨p, h1, h2, h4, h5⟩ := (prolonga_de_suc (suc_iff.2 h3)) x (n + 1) ⟦B⟧ ⟦supIt A n⟧
    (fun i => ⟦A i⟧) (by omega) hB
    (fun i hi => ⟨(hA i (by omega)).1, (hA i (by omega)).2⟩) e.symm
    (by rw [δ_clase, hC]; push_cast; ring)
  induction p using Quotient.inductionOn with
  | h Q => exact ⟨Q, h1, h2, h4, by have h5' : δ (supIt A n ⇧ Q) = _ := h5; rw [h5']; push_cast; ring⟩

/-- **Los índices.** `k` objetos de nivel `x` sobre `B ∈ [x-1]` tienen un supremo de nivel a lo sumo
`x - 1 + k`. Con `k = n - 1` objetos (`i = 1, …, n - 1`) no se llega al nivel `x + n - 1`. -/
theorem cota_de_indices {P : Type*} [Incidencia P] {x : ℤ} {ι : Type*} [DecidableEq ι] {B : P}
    {A : ι → P} {s : Finset ι} (hB : Incidencia.δ B = x - 1)
    (hA : ∀ i ∈ s, B ≤ A i ∧ Incidencia.δ (A i) = x) :
    Incidencia.δ (J B A s) ≤ x - 1 + s.card := by
  have h := v_J_le (o := bs (le_refl B)) (A := fam B B le_rfl A) (s := s)
    fun i _ => (le_sup_left : B ≤ B ⊔ A i)
  have hsum : ∑ i ∈ s, (Resto.Valuado.v (fam B B le_rfl A i) - Resto.Valuado.v (bs (le_refl B)))
      = s.card := by
    rw [Finset.sum_congr rfl fun i hi => show Resto.Valuado.v (fam B B le_rfl A i)
        - Resto.Valuado.v (bs (le_refl B)) = 1 by
      change Incidencia.δ (B ⊔ A i) - Incidencia.δ B = 1
      rw [sup_eq_right.2 (hA i hi).1, (hA i hi).2, hB]; ring]
    simp
  rw [hsum] at h
  change Incidencia.δ (J (bs (le_refl B)) (fam B B le_rfl A) s).1 ≤ Incidencia.δ B + _ at h
  rwa [coe_J_fam _ fun i hi => (hA i hi).1, hB] at h

end

/-- **En todo modelo del sistema mínimo**, todo sistema finito de ejes por `B`, de cualquier nivel,
se completa a un sistema de coordenadas indexado por `ℤ`, con objetos en todos los niveles. -/
theorem sistema_completo_minimo (h : SistemaMinimo 𝒞) :
    ∃ (_ : Ax2O 𝒞) (_ : ModularO 𝒞), ∀ (o : ClaseO 𝒞) (k : ℕ) (A : ℤ → ClaseO 𝒞),
      Ejes o A (Finset.Ico 0 (k : ℤ)) →
      ∃ X : Set ℤ → ClaseO 𝒞, X (Set.Iio 0) = o ∧
        (∀ i : ℤ, 0 ≤ i → i < k → X (insert i (Set.Iio 0)) = A i) ∧
        ∀ S T, Conm S → Conm T →
          X (S ∪ T) = X S ⊔ X T ∧ IsGLB {X S, X T} (X (S ∩ T)) ∧ (X S ≤ X T ↔ S ⊆ T) ∧
          δC (X S) = δC o + ({i | i ∈ S ∧ 0 ≤ i} : Set ℤ).ncard
            - ({i | i ∉ S ∧ i < 0} : Set ℤ).ncard := by
  obtain ⟨-, h2, h3, h4, h5, h6⟩ := minimo_iff_pred.1 h
  have i2 := ax2O_de_libre h2
  exact ⟨i2, h5, fun o k A hE => sistema_completo (suc_iff.2 h4) (sec_de h6 h3) o k A hE⟩

/-- **En todo modelo del sistema mínimo**, los ejes `A i` por `B` son los de un marco un nivel más
abajo, y valen las coordenadas (`Marco.coordenadas`). -/
theorem coordenadas_minimo (h : SistemaMinimo 𝒞) :
    ∃ (_ : Ax2O 𝒞) (_ : ModularO 𝒞), ∀ (n : ℕ) (B : ClaseO 𝒞) (A : Fin n → ClaseO 𝒞),
      Ejes B A Finset.univ →
      ∃ (o : ClaseO 𝒞) (ho : o ≤ B) (a : Fin n → Sobre o),
        δC B = δC o + 1 ∧ (∀ i, δC (a i).1 = δC B) ∧ Marco (bs (le_refl o)) (bs ho) a ∧
        (∀ i, (bs ho ⊔ a i : Sobre o).1 = A i) ∧
        (bs ho ⊔ Hh (bs (le_refl o)) a : Sobre o).1 = J B A Finset.univ := by
  obtain ⟨-, h2, h3, h4, h5, h6⟩ := minimo_iff_pred.1 h
  have i2 := ax2O_de_libre h2
  exact ⟨i2, h5, fun n B A hE => coordenadas_de_ejes (sec_de h6 h3) hE⟩

end CoordCart
