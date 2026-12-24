import BaseMin.Base
import Ax3Debil.Equivalencia

/-!
# La base mínima con el Ax3 débil

Sobre preestructuras `(δ, t)` sin condiciones (sin D0, D1 ni D2):

* `base_iff_libre`: Axioma D + Ax1, Ax2, **Ax3 sin niveles**, Ax4, Ax5 equivale a la base mínima.
* `base_iff_pred`: Ax1, Ax2, **Ax3 por predecesores y sucesores**, Ax4, Ax5, **sin el Axioma D**,
  equivale a la base mínima. En esta forma el Axioma D, D1 y D2 son consecuencias.

Nada supone signo en los niveles.
-/

set_option linter.style.show false
set_option linter.style.numericProjections false

namespace Dimz.IndepD

variable {𝒞 : Type*}

namespace Ord

variable (O : Ord 𝒞)

/-- Ax3.a sin niveles. -/
def Ax3aLibre : Prop := ∀ A B : 𝒞, O.U A B → ¬ O.Cong A B →
  ∃ C, O.U C B ∧ ¬ O.Cong C B ∧ ∀ X, O.U A X → O.U C X → O.U B X

/-- Ax3.b sin niveles. -/
def Ax3bLibre : Prop := ∀ A B : 𝒞, O.U A B → ¬ O.Cong A B →
  ∃ D, O.U A D ∧ ¬ O.Cong D A ∧ ∀ X, O.U X B → O.U X D → O.U X A

end Ord

namespace Pre

variable (S : Pre 𝒞)

/-- Ningún objeto está debajo de todos los predecesores (`u_*(B)_{δB−1}`) de `B`. -/
def Ax3aPred : Prop := ∀ A B : 𝒞, ∃ C, S.δ C = S.δ B - 1 ∧ S.U C B ∧ ¬ S.U A C

/-- Ningún objeto está encima de todos los sucesores (`u^*(A)_{δA+1}`) de `A`. -/
def Ax3bSuc : Prop := ∀ A B : 𝒞, ∃ D, S.δ D = S.δ A + 1 ∧ S.U A D ∧ ¬ S.U D B

/-- Axioma D y el sistema con el Ax3 sin niveles. -/
def BaseLibre : Prop := S.Dstar ∧ S.Ax1 ∧ (∀ A B : 𝒞, S.ord.Ax2bLibre A B) ∧ S.ord.Ax3aLibre ∧
  S.ord.Ax3bLibre ∧ S.ord.Modular ∧ S.ord.Ax5i

/-- El sistema con el Ax3 por predecesores y sucesores, **sin** el Axioma D. -/
def BasePred : Prop := S.Ax1 ∧ (∀ A B : 𝒞, S.ord.Ax2bLibre A B) ∧ S.Ax3aPred ∧ S.Ax3bSuc ∧
  S.ord.Modular ∧ S.ord.Ax5i

variable {S}

/-! ## Herramientas -/

theorem cong_symm {A B : 𝒞} (h : S.Cong A B) : S.Cong B A :=
  ⟨h.1.symm, fun C hC => (h.2 C (by have := h.1; omega)).symm⟩

theorem cong_trans {A B C : 𝒞} (h : S.Cong A B) (h' : S.Cong B C) : S.Cong A C :=
  ⟨h.1.trans h'.1, fun X hX => (h.2 X hX).trans (h'.2 X (by have := h.1; omega))⟩

theorem U_cong {A B : 𝒞} (h : S.U A B) (hd : S.δ A = S.δ B) : S.Cong A B := by
  obtain ⟨-, D, -, h1, h2, -⟩ := h
  rw [← hd] at h2
  exact cong_trans (cong_symm h1) h2

theorem U_der {A B C : 𝒞} (h : S.U A B) (hc : S.Cong B C) : S.U A C := by
  obtain ⟨hle, D, hDδ, h1, h2, h3⟩ := h
  have e : S.δ B = S.δ C := hc.1
  rw [e] at hle hDδ h2 h3
  exact ⟨hle, D, hDδ, h1, cong_trans h2 hc, h3⟩

theorem cong_U {A B : 𝒞} (h : S.Cong A B) : S.U A B := U_der (U_refl A) h

/-- Agregar un paso arriba (con Ax1). -/
theorem U_paso (h1 : S.Ax1) {A B C : 𝒞} (h : S.U A B) (hC : S.δ C = S.δ B + 1) (ht : S.t B C) :
    S.U A C := by
  classical
  obtain ⟨hle, D, hDδ, hA, hB, hDt⟩ := h
  have hlast : S.t (D (S.δ B)) C :=
    h1 _ B C hB.1 (by have := hB.1; omega) ht ⟨hB.1, fun X hX => (hB.2 X hX).1⟩
  refine ⟨by omega, fun i => if i ≤ S.δ B then D i else C, ?_, ?_, ?_, ?_⟩
  · intro i h₁ h₂
    dsimp only
    split_ifs with hi
    · exact hDδ i h₁ hi
    · omega
  · dsimp only; rw [if_pos hle]; exact hA
  · dsimp only; rw [if_neg (by omega)]; exact cong_refl _
  · intro i h₁ h₂
    dsimp only
    rw [if_pos (show i ≤ S.δ B by omega)]
    split_ifs with hi
    · exact hDt i h₁ (by omega)
    · have : i = S.δ B := by omega
      subst this; exact hlast

/-! ## Forma por predecesores y sucesores: D1 y D2 salen solos -/

theorem d1_de_pred (h1 : S.Ax1) (h2 : ∀ A B : 𝒞, S.ord.Ax2bLibre A B) (h5 : S.ord.Ax5i)
    (ha : S.Ax3aPred) (hb : S.Ax3bSuc) : S.D1 := fun A => by
  obtain ⟨C, hC, -⟩ := ha A A
  obtain ⟨D, hD, -⟩ := hb A A
  exact ⟨d1_arriba h1 h2 (X := D) (by omega), d1_abajo h5 (Y := C) (by omega)⟩

theorem d2_de_pred (hd1 : S.D1) (ha : S.Ax3aPred) (hb : S.Ax3bSuc) : S.D2 := fun A => by
  constructor
  · obtain ⟨⟨A₁, h1, -⟩, -⟩ := hd1 A
    obtain ⟨⟨B, h2, -⟩, -⟩ := hd1 A₁
    obtain ⟨C, hC, -, hn⟩ := ha A B
    exact ⟨C, by omega, fun ht => hn (U_uno (by omega) ht)⟩
  · obtain ⟨-, ⟨A₁, h1, -⟩⟩ := hd1 A
    obtain ⟨-, ⟨B, h2, -⟩⟩ := hd1 A₁
    obtain ⟨D, hD, -, hn⟩ := hb B A
    exact ⟨D, by omega, fun ht => hn (U_uno (by omega) ht)⟩

/-! ## Forma sin niveles: D1 y D2 salen del Axioma D -/

/-- No hay nivel máximo. -/
theorem sin_max (hst : S.Dstar) (h2 : ∀ A B : 𝒞, S.ord.Ax2bLibre A B)
    (hb : S.ord.Ax3bLibre) (A : 𝒞) : ∃ X, S.δ A < S.δ X := by
  by_contra hno
  push Not at hno
  obtain ⟨P, hP⟩ : ∃ P, S.δ P < S.δ A := by
    obtain ⟨X, Y, hXY⟩ := hst
    by_contra hc
    push Not at hc
    have := hno X; have := hno Y; have := hc X; have := hc Y; omega
  obtain ⟨E, hE, hPE, hAE⟩ := ax2b_de (h2 P A)
  have hEA : S.δ E = S.δ A := le_antisymm (hno E) hAE.1
  obtain ⟨D, hPD, hn, hX⟩ := hb P E hPE fun h => by
    have : S.δ P = S.δ E := h.1
    omega
  obtain ⟨F, hF, hEF, hDF⟩ := ax2b_de (h2 E D)
  have hFE : S.δ E = S.δ F := le_antisymm hEF.1 (hEA ▸ hno F)
  have hDP : S.U D P := hX D (U_der hDF (cong_symm (U_cong hEF hFE))) (U_refl D)
  exact hn (U_cong hDP (le_antisymm hDP.1 (U_le (S := S) hPD)))

/-- No hay nivel mínimo. -/
theorem sin_min (h1 : S.Ax1) (hst : S.Dstar) (h2 : ∀ A B : 𝒞, S.ord.Ax2bLibre A B)
    (ha : S.ord.Ax3aLibre) (hb : S.ord.Ax3bLibre) (h5 : S.ord.Ax5i) (A : 𝒞) :
    ∃ Y, S.δ Y < S.δ A := by
  by_contra hno
  push Not at hno
  -- todo objeto está encima de `A`
  have key : ∀ (n : ℕ) (C : 𝒞), S.δ C = S.δ A + n → S.U A C := by
    intro n
    induction n with
    | zero =>
      intro C hC
      have hd : S.δ A = S.δ C := by simp at hC; omega
      exact cong_U ⟨hd, fun B hB => by have := hno B; omega⟩
    | succ n ih =>
      intro C hC
      push_cast at hC
      obtain ⟨C', hC', ht⟩ := d1_abajo h5 (A := C) (Y := A) (by omega)
      exact U_paso h1 (ih C' (by omega)) (by omega) ht
  obtain ⟨X, hX⟩ := sin_max hst h2 hb A
  have hAX : S.U A X := key (S.δ X - S.δ A).toNat X (by omega)
  obtain ⟨C, hCX, hn, hU⟩ := ha A X hAX fun h => by
    have : S.δ A = S.δ X := h.1
    omega
  have hXC : S.U X C := hU C (key (S.δ C - S.δ A).toNat C (by have := hno C; omega)) (U_refl C)
  exact hn (U_cong hCX (le_antisymm (U_le (S := S) hCX) hXC.1))

theorem d1_de_libre (h : S.BaseLibre) : S.D1 := by
  obtain ⟨hst, h1, h2, ha, hb, -, h5⟩ := h
  intro A
  obtain ⟨X, hX⟩ := sin_max hst h2 hb A
  obtain ⟨Y, hY⟩ := sin_min h1 hst h2 ha hb h5 A
  exact ⟨d1_arriba h1 h2 hX, d1_abajo h5 hY⟩

/-- Con D1, el Ax3 sin niveles da D2. -/
theorem d2_de_libre (hd1 : S.D1) (h1 : S.Ax1) (ha : S.ord.Ax3aLibre) (hb : S.ord.Ax3bLibre) :
    S.D2 := by
  -- si `C` está debajo de `B` y no es congruente, hay un predecesor de `B` encima de `C`
  intro A
  constructor
  · by_contra hno
    push Not at hno
    obtain ⟨⟨A₁, hA₁, hAA₁⟩, -⟩ := hd1 A
    obtain ⟨⟨B, hB, hA₁B⟩, -⟩ := hd1 A₁
    have hAB : S.U A B := U_dos hA₁ (by omega) hAA₁ hA₁B
    obtain ⟨C, hCB, hn, hX⟩ := ha A B hAB fun h => by
      have : S.δ A = S.δ B := h.1
      omega
    have hlt : S.δ C < S.δ B := lt_of_le_of_ne (U_le (S := S) hCB) fun e => hn (U_cong hCB e)
    -- el objeto de la cadena en el nivel `δB − 1`
    obtain ⟨-, D, hDδ, hDC, hDB, hDt⟩ := hCB
    have e : S.δ (D (S.δ B - 1)) = S.δ B - 1 := hDδ _ (by show S.δ C ≤ _; omega) (by omega)
    have hCD : S.U C (D (S.δ B - 1)) :=
      ⟨by omega, D, fun i a b => hDδ i a (by omega), hDC, by rw [e]; exact cong_refl _,
        fun i a b => hDt i a (by omega)⟩
    have hAD : S.U A (D (S.δ B - 1)) := U_uno (by omega) (hno _ (by omega))
    have := U_le (S := S) (hX _ hAD hCD)
    omega
  · by_contra hno
    push Not at hno
    obtain ⟨-, ⟨A₁, hA₁, hAA₁⟩⟩ := hd1 A
    obtain ⟨-, ⟨B, hB, hA₁B⟩⟩ := hd1 A₁
    have hBA : S.U B A := U_dos (by omega) (by omega) hA₁B hAA₁
    obtain ⟨C, hBC, hn, hX⟩ := hb B A hBA fun h => by
      have : S.δ B = S.δ A := h.1
      omega
    have hlt : S.δ B < S.δ C := lt_of_le_of_ne (U_le (S := S) hBC) fun e =>
      hn (cong_symm (U_cong hBC e))
    obtain ⟨-, D, hDδ, hDB, hDC, hDt⟩ := hBC
    have e : S.δ (D (S.δ B + 1)) = S.δ B + 1 := hDδ _ (by omega) (by show _ ≤ S.δ C; omega)
    have hDC' : S.U (D (S.δ B + 1)) C :=
      ⟨by omega, D, fun i a b => hDδ i (by omega) b, by rw [e]; exact cong_refl _, hDC,
        fun i a b => hDt i (by omega) b⟩
    have hDA : S.U (D (S.δ B + 1)) A := U_uno (by omega) (hno _ (by omega))
    have := U_le (S := S) (hX _ hDA hDC')
    omega

/-! ## Las dos equivalencias -/

open Dimz EstructuraConglomerado in
/-- Con D0, D1 y D2: el sistema mínimo equivale al del Ax3 sin niveles y al de predecesores. -/
theorem sistema_debil [Nonempty 𝒞] (h0 : S.D0) (hd1 : S.D1) (hd2 : S.D2) :
    (S.SistemaMinimo ↔ (S.Ax1 ∧ (∀ A B : 𝒞, S.ord.Ax2bLibre A B) ∧ S.ord.Ax3aLibre ∧
      S.ord.Ax3bLibre ∧ S.ord.Modular ∧ S.ord.Ax5i)) ∧ (S.SistemaMinimo ↔ S.BasePred) := by
  let _ := toEstructura S h0 hd1 hd2
  have hm : S.SistemaMinimo ↔ EstructuraConglomerado.SistemaMinimo 𝒞 := pre_minimo_iff
  refine ⟨hm.trans (minimo_iff_libre.trans ?_), hm.trans (minimo_iff_pred.trans ?_)⟩
  · constructor
    · rintro ⟨h1, h2, h3a, h3b, h4, h5⟩
      exact ⟨h1.ax1, h2, h3a, h3b, h4.modular, h5⟩
    · rintro ⟨h1, h2, h3a, h3b, h4, h5⟩
      exact ⟨⟨h1⟩, h2, h3a, h3b, ⟨h4⟩, h5⟩
  · constructor
    · rintro ⟨h1, h2, h3a, h3b, h4, h5⟩
      refine ⟨h1.ax1, h2, fun A B => ?_, fun A B => ?_, h4.modular, h5⟩
      · exact h3a A B
      · exact h3b A B
    · rintro ⟨h1, h2, h3a, h3b, h4, h5⟩
      refine ⟨⟨h1⟩, h2, fun A B => ?_, fun A B => ?_, ⟨h4⟩, h5⟩
      · exact h3a A B
      · exact h3b A B

theorem norm_libre : S.norm.BaseLibre ↔ S.BaseLibre := by
  unfold BaseLibre
  rw [norm_ord, norm_dstar]
  have : S.norm.Ax1 ↔ S.Ax1 := ax1_conT tNorm_iff
  rw [this]

theorem norm_pred : S.norm.BasePred ↔ S.BasePred := by
  have hU : S.norm.U = S.U := U_conT tNorm_iff
  have h1 : S.norm.Ax1 ↔ S.Ax1 := ax1_conT tNorm_iff
  have ha : S.norm.Ax3aPred ↔ S.Ax3aPred := by unfold Ax3aPred; rw [hU]; rfl
  have hb : S.norm.Ax3bSuc ↔ S.Ax3bSuc := by unfold Ax3bSuc; rw [hU]; rfl
  unfold BasePred
  rw [norm_ord, h1, ha, hb]

/-- **Base mínima con el Ax3 sin niveles.** -/
theorem base_iff_libre [Nonempty 𝒞] : S.BaseMinima ↔ S.BaseLibre := by
  rw [← norm_base, ← norm_libre]
  constructor
  · intro h
    obtain ⟨-, hd1, hd2, hs⟩ := clasico_iff.2 ⟨norm_D0 (S := S), h⟩
    exact ⟨h.1, (sistema_debil norm_D0 hd1 hd2).1.1 hs⟩
  · intro h
    have hd1 := d1_de_libre h
    have hd2 := d2_de_libre hd1 h.2.1 h.2.2.2.1 h.2.2.2.2.1
    exact ⟨h.1, (sistema_debil norm_D0 hd1 hd2).1.2 h.2⟩

/-- **Base mínima con el Ax3 por predecesores y sucesores: el Axioma D sobra.** -/
theorem base_iff_pred [Nonempty 𝒞] : S.BaseMinima ↔ S.BasePred := by
  rw [← norm_base, ← norm_pred]
  constructor
  · intro h
    obtain ⟨-, hd1, hd2, hs⟩ := clasico_iff.2 ⟨norm_D0 (S := S), h⟩
    exact (sistema_debil norm_D0 hd1 hd2).2.1 hs
  · intro h
    have hd1 := d1_de_pred h.1 h.2.1 h.2.2.2.2.2 h.2.2.1 h.2.2.2.1
    have hd2 := d2_de_pred hd1 h.2.2.1 h.2.2.2.1
    exact (clasico_iff.1 ⟨norm_D0, hd1, hd2, (sistema_debil norm_D0 hd1 hd2).2.2 h⟩).2

/-- El Axioma D sigue siendo independiente en la forma sin niveles: un solo objeto de nivel `d`
(cualquier entero, también negativo) cumple lo demás y falla D. -/
theorem libre_D_independiente (d : ℤ) : ¬ (nivelUnico d).Dstar ∧ (nivelUnico d).Ax1 ∧
    (∀ A B, (nivelUnico d).ord.Ax2bLibre A B) ∧ (nivelUnico d).ord.Ax3aLibre ∧
    (nivelUnico d).ord.Ax3bLibre ∧ (nivelUnico d).ord.Modular ∧ (nivelUnico d).ord.Ax5i := by
  obtain ⟨-, ⟨h1, h2, -, -, h4, h5⟩, -, -, hD⟩ := sep_d12 d
  exact ⟨hD, h1, h2, fun A B _ hn => absurd (cong_refl A) hn,
    fun A B _ hn => absurd (cong_refl A) hn, h4, h5⟩

end Pre

end Dimz.IndepD
