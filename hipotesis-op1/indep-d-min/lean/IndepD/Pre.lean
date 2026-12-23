import Mathlib

/-!
# Independencia de D0, D1 y D2 en el sistema mínimo de la opción 1

Para hablar de D0–D2 como hipótesis hay que salir de `EstructuraConglomerado`, que las trae como
campos. Aquí se usa una **preestructura** `Pre 𝒞`: solo `δ : 𝒞 → ℤ` y `t : 𝒞 → 𝒞 → Prop`, sin
ninguna condición. Todas las nociones del sistema mínimo (`≺`, `≅`, `u`, `M`, `m`, `∥`, `d`) y sus
axiomas se escriben **con el mismo texto** que en `Dimz` (`Seccion2`, `Seccion3`, `Seccion4`,
`OrdenAlt`, `Direccion`, `Indep.Abstracto`, `Indep.Caja`, `Consolidado.Sistema`); el archivo
`IndepD.Puente` prueba que, sobre una estructura de conglomerado, coinciden con los oficiales.

Las nociones que se arman a partir de `u` y `≅` pasan por `Ord 𝒞` (los datos `δ`, `u`, `≅`), para
poder transferirlas de una preestructura a otra.

Resultados (todos sobre cualquier preestructura, sin restricción de signo en los niveles):

* `d2_de_d1`: **D1 + Ax3.a + Ax3.b ⟹ D2.**
* `d1_arriba`: Ax1 + Ax2.b, y un objeto de nivel mayor que `δA`, dan un `B` con `AtB`.
* `d1_abajo`: Ax5.i, y un objeto de nivel menor que `δA`, dan un `C` con `CtA`.
* `d1_de_d2`: **D2 + Ax1 + Ax2.b + Ax5.i ⟹ D1.**
* `niveles`: Ax2.b + Ax3.a + Ax3.b + «hay dos niveles distintos» ⟹ `δ` es sobreyectiva sobre `ℤ`.
* `d12_iff`: en el sistema mínimo, **D1 ∧ D2 ⟺ D★** (`Dstar`: hay dos objetos de nivel distinto).
* `sistemas_equiv`: D0 + D1 + D2 + sistema mínimo ⟺ D0 + D★ + sistema mínimo.
* `un_nivel`: toda preestructura con un solo nivel `d` (cualquier `d ∈ ℤ`) cumple el sistema
  mínimo y falla D1, D2 y D★. Así D★ (o sea, D1 y D2 juntos) no se deduce del resto.
* `conT`, `sistema_conT`, `d1_conT`, `d2_conT`: cambiar `t` fuera de niveles consecutivos no cambia
  ninguna noción del sistema; `sepD0` falla D0 y conserva todo lo demás.
-/

set_option linter.style.show false
set_option linter.style.numericProjections false

namespace Dimz.IndepD

/-- **Preestructura**: un conjunto con una función de niveles y una relación `t`, sin D0–D2. -/
structure Pre (𝒞 : Type*) where
  δ : 𝒞 → ℤ
  t : 𝒞 → 𝒞 → Prop

/-- Los datos de orden: niveles, la relación `u` y la congruencia. -/
structure Ord (𝒞 : Type*) where
  δ : 𝒞 → ℤ
  U : 𝒞 → 𝒞 → Prop
  Cong : 𝒞 → 𝒞 → Prop

namespace Ord

variable {𝒞 : Type*} (O : Ord 𝒞)

/-- `u^*(A)_y`. -/
def uSup (A : 𝒞) (y : ℤ) : Set 𝒞 := {B | O.δ B = y ∧ O.U A B}
/-- `u_*(A)_z`. -/
def uInf (A : 𝒞) (z : ℤ) : Set 𝒞 := {C | O.δ C = z ∧ O.U C A}
/-- `u^*(A,B)_y`. -/
def uSup2 (A B : 𝒞) (y : ℤ) : Set 𝒞 := O.uSup A y ∩ O.uSup B y
/-- `u_*(A,B)_z`. -/
def uInf2 (A B : 𝒞) (z : ℤ) : Set 𝒞 := O.uInf A z ∩ O.uInf B z
/-- `u^*(A,B)`. -/
def orbSup2 (A B : 𝒞) : Set 𝒞 := ⋃ z, O.uSup2 A B z
/-- `u_*(A,B)`. -/
def orbInf2 (A B : 𝒞) : Set 𝒞 := ⋃ z, O.uInf2 A B z
/-- «Existe `m(A,B)`». -/
def mExiste (A B : 𝒞) : Prop := (O.orbInf2 A B).Nonempty
/-- `m(A,B) = max δ(u_*(A,B))`. -/
noncomputable def mVal (A B : 𝒞) : ℤ := sSup (O.δ '' O.orbInf2 A B)
/-- `M(A,B) = min δ(u^*(A,B))` (opción 1). -/
noncomputable def MValO (A B : 𝒞) : ℤ := sInf (O.δ '' O.orbSup2 A B)

/-- **Ax2.b** (forma libre) para una pareja. -/
def Ax2bLibre (A B : 𝒞) : Prop :=
  ∃ E : 𝒞, max (O.δ A) (O.δ B) ≤ O.δ E ∧
    ∀ z, max (O.δ A) (O.δ B) ≤ z → O.uSup2 A B z = O.uSup E z

/-- **Ax3.a** en forma de orden. -/
def Ax3a : Prop := ∀ A B : 𝒞, O.δ A < O.δ B → O.U A B → ∀ z, z < O.δ B →
  ∃ C, O.δ C = z ∧ O.U C B ∧ ∀ X, O.U A X → O.U C X → O.U B X

/-- **Ax3.b** en forma de orden. -/
def Ax3b : Prop := ∀ A B : 𝒞, O.δ A < O.δ B → O.U A B → ∀ w, O.δ A < w →
  ∃ D, O.δ D = w ∧ O.U A D ∧ ∀ X, O.U X B → O.U X D → O.U X A

/-- **Ax4** (axioma modular). -/
def Modular : Prop := ∀ A B : 𝒞, O.mExiste A B → O.MValO A B = O.δ A + O.δ B - O.mVal A B

/-- `C ∥ D`. -/
def Paralelo (C D : 𝒞) : Prop :=
  O.δ C = O.δ D ∧ (O.Cong C D ∨ (¬ O.mExiste C D ∧ O.MValO C D = O.δ C + 1))

/-- Niveles de las direcciones comunes. -/
def dirSet (A B : 𝒞) : Set ℤ :=
  {z | ∃ C D : 𝒞, O.U C A ∧ O.U D B ∧ O.Paralelo C D ∧ O.δ C = z}

/-- **Ax5.i**. -/
def Ax5i : Prop := ∀ A B : 𝒞, ¬ O.mExiste A B → (O.dirSet A B).Nonempty

end Ord

namespace Pre

variable {𝒞 : Type*} (S : Pre 𝒞)

/-- **D0**: `AtB ⟹ δ(B) = δ(A) + 1`. -/
def D0 : Prop := ∀ A B : 𝒞, S.t A B → S.δ B = S.δ A + 1

/-- **D1**. -/
def D1 : Prop := ∀ A : 𝒞,
  (∃ B, S.δ B = S.δ A + 1 ∧ S.t A B) ∧ (∃ C, S.δ C = S.δ A - 1 ∧ S.t C A)

/-- **D2**. -/
def D2 : Prop := ∀ A : 𝒞,
  (∃ B', S.δ B' = S.δ A + 1 ∧ ¬ S.t A B') ∧ (∃ C', S.δ C' = S.δ A - 1 ∧ ¬ S.t C' A)

/-- **D★**: hay dos objetos de nivel distinto. -/
def Dstar : Prop := ∃ A B : 𝒞, S.δ A ≠ S.δ B

/-- `A ≺ A'`. -/
def Semicong (A A' : 𝒞) : Prop :=
  S.δ A = S.δ A' ∧ ∀ B : 𝒞, S.δ B = S.δ A - 1 → S.t B A → S.t B A'

/-- `A ≅ A'`. -/
def Cong (A A' : 𝒞) : Prop :=
  S.δ A = S.δ A' ∧ ∀ B : 𝒞, S.δ B = S.δ A - 1 → (S.t B A ↔ S.t B A')

/-- **Ax1**. -/
def Ax1 : Prop := ∀ A B C : 𝒞, S.δ A = S.δ B → S.δ C = S.δ A + 1 → S.t B C →
  S.Semicong A B → S.t A C

/-- `AuB` (Definición 10). -/
def U (A B : 𝒞) : Prop :=
  S.δ A ≤ S.δ B ∧ ∃ D : ℤ → 𝒞, (∀ i, S.δ A ≤ i → i ≤ S.δ B → S.δ (D i) = i) ∧
    S.Cong (D (S.δ A)) A ∧ S.Cong (D (S.δ B)) B ∧
    (∀ i, S.δ A ≤ i → i < S.δ B → S.t (D i) (D (i + 1)))

/-- Los datos de orden de una preestructura. -/
def ord : Ord 𝒞 := ⟨S.δ, S.U, S.Cong⟩

@[simp] theorem ord_δ : S.ord.δ = S.δ := rfl
@[simp] theorem ord_U : S.ord.U = S.U := rfl
@[simp] theorem ord_Cong : S.ord.Cong = S.Cong := rfl

/-- **Sistema mínimo de la opción 1** (sin D0–D2): Ax1, Ax2.b, Ax3.a, Ax3.b, Ax4, Ax5.i. -/
def SistemaMinimo : Prop :=
  S.Ax1 ∧ (∀ A B : 𝒞, S.ord.Ax2bLibre A B) ∧ S.ord.Ax3a ∧ S.ord.Ax3b ∧ S.ord.Modular ∧
    S.ord.Ax5i

variable {S}

/-! ## Herramientas sin D0–D2 -/

theorem cong_refl (A : 𝒞) : S.Cong A A := ⟨rfl, fun _ _ => Iff.rfl⟩

theorem U_refl (A : 𝒞) : S.U A A := by
  refine ⟨le_rfl, fun _ => A, fun i h₁ h₂ => ?_, cong_refl A, cong_refl A, fun i h₁ h₂ => ?_⟩
  · show S.δ A = i; omega
  · omega

theorem U_le {A B : 𝒞} (h : S.U A B) : S.δ A ≤ S.δ B := h.1

/-- Un paso de `t` entre niveles consecutivos da `u`. -/
theorem U_uno {A B : 𝒞} (hB : S.δ B = S.δ A + 1) (h : S.t A B) : S.U A B := by
  classical
  refine ⟨by omega, fun i => if i ≤ S.δ A then A else B, ?_, ?_, ?_, ?_⟩
  · intro i h₁ h₂
    dsimp only
    split_ifs <;> omega
  · dsimp only; split_ifs <;> first | exact cong_refl _ | omega
  · dsimp only; split_ifs <;> first | exact cong_refl _ | omega
  · intro i h₁ h₂
    dsimp only
    split_ifs <;> first | assumption | omega

/-- Dos pasos de `t` dan `u`. -/
theorem U_dos {A A₁ B : 𝒞} (h₁ : S.δ A₁ = S.δ A + 1) (h₂ : S.δ B = S.δ A + 2)
    (hA : S.t A A₁) (hB : S.t A₁ B) : S.U A B := by
  classical
  refine ⟨by omega, fun i => if i ≤ S.δ A then A else if i ≤ S.δ A + 1 then A₁ else B,
    ?_, ?_, ?_, ?_⟩
  · intro i hi₁ hi₂
    dsimp only
    split_ifs <;> omega
  · dsimp only; split_ifs <;> first | exact cong_refl _ | omega
  · dsimp only; split_ifs <;> first | exact cong_refl _ | omega
  · intro i hi₁ hi₂
    dsimp only
    split_ifs <;> first | assumption | omega

theorem ax2b_de {A B : 𝒞} (h : S.ord.Ax2bLibre A B) :
    ∃ E, max (S.δ A) (S.δ B) ≤ S.δ E ∧ S.U A E ∧ S.U B E := by
  obtain ⟨E, hmax, heq⟩ := h
  have hE : E ∈ S.ord.uSup E (S.ord.δ E) := ⟨rfl, U_refl E⟩
  rw [← heq _ hmax] at hE
  obtain ⟨⟨-, hAE⟩, ⟨-, hBE⟩⟩ := hE
  exact ⟨E, hmax, hAE, hBE⟩

/-! ## D2 se deduce de D1 y Ax3 -/

/-- **D1 + Ax3.a + Ax3.b ⟹ D2** (sin D0, Ax1, Ax2, Ax4 ni Ax5). -/
theorem d2_de_d1 (h1 : S.D1) (h3a : S.ord.Ax3a) (h3b : S.ord.Ax3b) : S.D2 := by
  intro A
  constructor
  · -- arriba: `A t A₁ t B`, y Ax3.a con `z = δA + 1`
    obtain ⟨⟨A₁, hA₁, hAA₁⟩, -⟩ := h1 A
    obtain ⟨⟨B, hB, hA₁B⟩, -⟩ := h1 A₁
    have hU : S.U A B := U_dos hA₁ (by omega) hAA₁ hA₁B
    obtain ⟨C, hC, -, hX⟩ :=
      h3a A B (show S.δ A < S.δ B by omega) hU (S.δ A + 1) (show S.δ A + 1 < S.δ B by omega)
    have hC' : S.δ C = S.δ A + 1 := hC
    refine ⟨C, hC', fun hAC => ?_⟩
    have := U_le (hX C (U_uno hC' hAC) (U_refl C))
    omega
  · -- abajo: `A t C₁ t B` con `B` dado, y Ax3.b con `w = δB − 1`
    obtain ⟨-, ⟨C₁, hC₁, hC₁A⟩⟩ := h1 A
    obtain ⟨-, ⟨B, hB, hBC₁⟩⟩ := h1 C₁
    have hU : S.U B A := U_dos (by omega) (by omega) hBC₁ hC₁A
    obtain ⟨D, hD, -, hX⟩ :=
      h3b B A (show S.δ B < S.δ A by omega) hU (S.δ A - 1) (show S.δ B < S.δ A - 1 by omega)
    have hD' : S.δ D = S.δ A - 1 := hD
    refine ⟨D, hD', fun hDA => ?_⟩
    have := U_le (hX D (U_uno (by omega) hDA) (U_refl D))
    omega

/-! ## D1 se deduce de D2 (con Ax1, Ax2.b y Ax5.i) -/

/-- **Mitad de arriba de D1**: con Ax1 y Ax2.b, si hay un objeto de nivel mayor que `δA`,
`A` está totalmente en algún objeto del nivel siguiente. -/
theorem d1_arriba (h1 : S.Ax1) (h2 : ∀ A B : 𝒞, S.ord.Ax2bLibre A B) {A X : 𝒞}
    (hX : S.δ A < S.δ X) : ∃ B, S.δ B = S.δ A + 1 ∧ S.t A B := by
  obtain ⟨E, hmax, hAE, -⟩ := ax2b_de (h2 A X)
  have hE : S.δ A < S.δ E := lt_of_lt_of_le hX (le_trans (le_max_right _ _) hmax)
  obtain ⟨-, D, hDδ, hDA, -, hDt⟩ := hAE
  have hD0 : S.δ (D (S.δ A)) = S.δ A := hDA.1
  have hsc : S.Semicong A (D (S.δ A)) :=
    ⟨hD0.symm, fun B hB hBA => (hDA.2 B (by omega)).2 hBA⟩
  refine ⟨D (S.δ A + 1), hDδ _ (by omega) (by omega), ?_⟩
  exact h1 A (D (S.δ A)) (D (S.δ A + 1)) hD0.symm (hDδ _ (by omega) (by omega))
    (hDt _ le_rfl (by omega)) hsc

/-- **Mitad de abajo de D1**: con Ax5.i, si hay un objeto de nivel menor que `δA`, algún objeto
del nivel anterior está totalmente en `A`. -/
theorem d1_abajo (h5 : S.ord.Ax5i) {A Y : 𝒞} (hY : S.δ Y < S.δ A) :
    ∃ C, S.δ C = S.δ A - 1 ∧ S.t C A := by
  by_contra hno
  push Not at hno
  -- sin `t` debajo, nada de nivel menor está en `u` debajo de `A`
  have key : ∀ C, S.U C A → S.δ C = S.δ A := by
    rintro C ⟨hle, D, hDδ, -, hDA, hDt⟩
    by_contra hne
    have h1 := hDt (S.δ A - 1) (by omega) (by omega)
    rw [show S.δ A - 1 + 1 = S.δ A by ring] at h1
    have h2 : S.δ (D (S.δ A - 1)) = S.δ A - 1 := hDδ _ (by omega) (by omega)
    have h3 : S.δ (D (S.δ A)) = S.δ A := hDA.1
    exact hno _ h2 ((hDA.2 _ (by omega)).1 h1)
  have hm : ¬ S.ord.mExiste A Y := by
    rintro ⟨C, hC⟩
    obtain ⟨z, hz⟩ := Set.mem_iUnion.1 hC
    obtain ⟨⟨-, hCA⟩, ⟨-, hCY⟩⟩ := hz
    have := key C hCA
    have := U_le (S := S) hCY
    omega
  obtain ⟨z, C, D, hCA, hDY, hP, -⟩ := h5 A Y hm
  have := key C hCA
  have := U_le (S := S) hDY
  have : S.δ C = S.δ D := hP.1
  omega

/-- **D2 + Ax1 + Ax2.b + Ax5.i ⟹ D1** (sin D0 ni Ax3, Ax4). -/
theorem d1_de_d2 (h1 : S.Ax1) (h2 : ∀ A B : 𝒞, S.ord.Ax2bLibre A B) (h5 : S.ord.Ax5i)
    (hd2 : S.D2) : S.D1 := by
  intro A
  obtain ⟨⟨B, hB, -⟩, ⟨C, hC, -⟩⟩ := hd2 A
  exact ⟨d1_arriba h1 h2 (X := B) (by omega), d1_abajo h5 (Y := C) (by omega)⟩

/-! ## Con dos niveles distintos hay todos los niveles -/

/-- Ax2.b + Ax3.a + Ax3.b: si hay dos niveles distintos, hay objetos en todo nivel entero. -/
theorem niveles (h2 : ∀ A B : 𝒞, S.ord.Ax2bLibre A B) (h3a : S.ord.Ax3a) (h3b : S.ord.Ax3b)
    (hst : S.Dstar) (z : ℤ) : ∃ X, S.δ X = z := by
  obtain ⟨A, B, hAB⟩ := hst
  obtain ⟨E, hmax, hAE, hBE⟩ := ax2b_de (h2 A B)
  -- `P` es el de nivel menor; queda estrictamente debajo de `E`
  obtain ⟨P, hPE, hlt⟩ : ∃ P, S.U P E ∧ S.δ P < S.δ E := by
    rcases lt_or_gt_of_ne hAB with h | h
    · exact ⟨A, hAE, lt_of_lt_of_le h (le_trans (le_max_right _ _) hmax)⟩
    · exact ⟨B, hBE, lt_of_lt_of_le h (le_trans (le_max_left _ _) hmax)⟩
  rcases lt_or_ge z (S.δ E) with hz | hz
  · obtain ⟨C, hC, -⟩ := h3a P E hlt hPE z hz
    exact ⟨C, hC⟩
  · obtain ⟨D, hD, -⟩ := h3b P E hlt hPE z (by
      show S.δ P < z; omega)
    exact ⟨D, hD⟩

/-! ## Teorema principal: D1 y D2 equivalen a D★ -/

/-- **En el sistema mínimo, D2 se deduce de D1.** -/
theorem dep_d2 (h : S.SistemaMinimo) (hd1 : S.D1) : S.D2 :=
  d2_de_d1 hd1 h.2.2.1 h.2.2.2.1

/-- **En el sistema mínimo, D1 se deduce de D2.** -/
theorem dep_d1 (h : S.SistemaMinimo) (hd2 : S.D2) : S.D1 :=
  d1_de_d2 h.1 h.2.1 h.2.2.2.2.2 hd2

/-- **En el sistema mínimo, D1 ∧ D2 ⟺ D★** (sobre un conjunto no vacío). -/
theorem d12_iff [Nonempty 𝒞] (h : S.SistemaMinimo) : S.D1 ∧ S.D2 ↔ S.Dstar := by
  obtain ⟨h1, h2, h3a, h3b, -, h5⟩ := h
  constructor
  · rintro ⟨hd1, -⟩
    obtain ⟨A⟩ := (inferInstance : Nonempty 𝒞)
    obtain ⟨⟨B, hB, -⟩, -⟩ := hd1 A
    exact ⟨A, B, by omega⟩
  · intro hst
    have hd1 : S.D1 := by
      intro A
      obtain ⟨X, hX⟩ := niveles h2 h3a h3b hst (S.δ A + 1)
      obtain ⟨Y, hY⟩ := niveles h2 h3a h3b hst (S.δ A - 1)
      exact ⟨d1_arriba h1 h2 (X := X) (by omega), d1_abajo h5 (Y := Y) (by omega)⟩
    exact ⟨hd1, d2_de_d1 hd1 h3a h3b⟩

/-- **Los dos sistemas son el mismo**: D0 + D1 + D2 + mínimo ⟺ D0 + D★ + mínimo. -/
theorem sistemas_equiv [Nonempty 𝒞] :
    (S.D0 ∧ S.D1 ∧ S.D2 ∧ S.SistemaMinimo) ↔ (S.D0 ∧ S.Dstar ∧ S.SistemaMinimo) := by
  constructor
  · rintro ⟨h0, h1, h2, h⟩
    exact ⟨h0, (d12_iff h).1 ⟨h1, h2⟩, h⟩
  · rintro ⟨h0, hst, h⟩
    obtain ⟨h1, h2⟩ := (d12_iff h).2 hst
    exact ⟨h0, h1, h2, h⟩

/-! ## Estructuras de un solo nivel: D★ es independiente -/

/-- **Un solo nivel.** Si todos los objetos están en el nivel `d` (cualquier entero, también
negativo), se cumple el sistema mínimo completo y fallan D1, D2 y D★. -/
theorem un_nivel [Nonempty 𝒞] (d : ℤ) (hd : ∀ A, S.δ A = d) :
    S.SistemaMinimo ∧ ¬ S.D1 ∧ ¬ S.D2 ∧ ¬ S.Dstar := by
  have hc : ∀ X Y : 𝒞, S.Cong X Y := fun X Y =>
    ⟨by rw [hd, hd], fun Z hZ => by rw [hd, hd] at hZ; omega⟩
  have hU : ∀ A B : 𝒞, S.U A B := by
    intro A B
    refine ⟨by rw [hd, hd], fun _ => B, fun i h₁ h₂ => ?_, hc _ _, hc _ _, fun i h₁ h₂ => ?_⟩
    · show S.δ B = i; have := hd A; have := hd B; omega
    · have := hd A; have := hd B; omega
  -- `δ` de un conjunto no vacío es `{d}`
  have himg : ∀ T : Set 𝒞, T.Nonempty → S.δ '' T = {d} := by
    rintro T ⟨X, hX⟩
    refine Set.eq_singleton_iff_unique_mem.2 ⟨⟨X, hX, hd X⟩, ?_⟩
    rintro _ ⟨Y, -, rfl⟩
    exact hd Y
  have hsup : ∀ A B : 𝒞, A ∈ S.ord.orbSup2 A B :=
    fun A B => Set.mem_iUnion.2 ⟨S.δ A, ⟨rfl, hU A A⟩, ⟨rfl, hU B A⟩⟩
  have hinf : ∀ A B : 𝒞, A ∈ S.ord.orbInf2 A B :=
    fun A B => Set.mem_iUnion.2 ⟨S.δ A, ⟨rfl, hU A A⟩, ⟨rfl, hU A B⟩⟩
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro A B C _ hC _ _
    rw [hd, hd] at hC; omega
  · intro A B
    refine ⟨A, by simp [hd], fun z _ => ?_⟩
    ext X
    simp only [Ord.uSup2, Ord.uSup, Set.mem_inter_iff, Set.mem_ofPred_eq, ord_δ, ord_U, hU,
      and_true, and_self]
  · intro A B hlt
    simp only [ord_δ, hd, lt_self_iff_false] at hlt
  · intro A B hlt
    simp only [ord_δ, hd, lt_self_iff_false] at hlt
  · intro A B _
    have h1 : S.ord.MValO A B = d := by
      show sInf (S.δ '' S.ord.orbSup2 A B) = d
      rw [himg _ ⟨A, hsup A B⟩, csInf_singleton]
    have h2 : S.ord.mVal A B = d := by
      show sSup (S.δ '' S.ord.orbInf2 A B) = d
      rw [himg _ ⟨A, hinf A B⟩, csSup_singleton]
    rw [h1, h2]
    simp only [ord_δ, hd]
    ring
  · intro A B hm
    exact absurd ⟨A, hinf A B⟩ hm
  · intro h
    obtain ⟨A⟩ := (inferInstance : Nonempty 𝒞)
    obtain ⟨⟨B, hB, -⟩, -⟩ := h A
    rw [hd, hd] at hB; omega
  · intro h
    obtain ⟨A⟩ := (inferInstance : Nonempty 𝒞)
    obtain ⟨⟨B, hB, -⟩, -⟩ := h A
    rw [hd, hd] at hB; omega
  · rintro ⟨A, B, h⟩
    exact h (by rw [hd, hd])

/-- **El modelo de un nivel**: un solo objeto en el nivel `d`, sin `t`. -/
def nivelUnico (d : ℤ) : Pre Unit := ⟨fun _ => d, fun _ _ => False⟩

/-- **Separador de D★ (= D1 ∧ D2)**, en cualquier nivel `d` (por ejemplo `d = -3`): cumple D0 y
el sistema mínimo, y falla D1, D2 y D★. -/
theorem sep_d12 (d : ℤ) :
    (nivelUnico d).D0 ∧ (nivelUnico d).SistemaMinimo ∧ ¬ (nivelUnico d).D1 ∧
      ¬ (nivelUnico d).D2 ∧ ¬ (nivelUnico d).Dstar :=
  ⟨fun _ _ h => h.elim, un_nivel d fun _ => rfl⟩

/-! ## D0: cambiar `t` fuera de niveles consecutivos no cambia nada -/

variable (S) in
/-- La misma preestructura con otra relación `t'`. -/
def conT (t' : 𝒞 → 𝒞 → Prop) : Pre 𝒞 := ⟨S.δ, t'⟩

@[simp] theorem conT_δ (t' : 𝒞 → 𝒞 → Prop) : (S.conT t').δ = S.δ := rfl
@[simp] theorem conT_t (t' : 𝒞 → 𝒞 → Prop) : (S.conT t').t = t' := rfl

section Transfer

variable {t' : 𝒞 → 𝒞 → Prop} (ht : ∀ A B, S.δ B = S.δ A + 1 → (S.t A B ↔ t' A B))
include ht

theorem cong_conT : (S.conT t').Cong = S.Cong := by
  funext A A'
  apply propext
  constructor
  · rintro ⟨h, hB⟩
    refine ⟨h, fun B hB' => ?_⟩
    exact (ht B A (by omega)).trans ((hB B hB').trans (ht B A' (by simp at h; omega)).symm)
  · rintro ⟨h, hB⟩
    refine ⟨h, fun B hB' => ?_⟩
    have hB'' : S.δ B = S.δ A - 1 := hB'
    exact (ht B A (by omega)).symm.trans ((hB B hB'').trans (ht B A' (by omega)))

theorem semicong_conT : (S.conT t').Semicong = S.Semicong := by
  funext A A'
  apply propext
  constructor
  · rintro ⟨h, hB⟩
    refine ⟨h, fun B hB' hBA => ?_⟩
    have h' : S.δ A = S.δ A' := h
    exact (ht B A' (by omega)).2 (hB B hB' ((ht B A (by omega)).1 hBA))
  · rintro ⟨h, hB⟩
    refine ⟨h, fun B hB' hBA => ?_⟩
    have hB'' : S.δ B = S.δ A - 1 := hB'
    exact (ht B A' (by omega)).1 (hB B hB'' ((ht B A (by omega)).2 hBA))

theorem U_conT : (S.conT t').U = S.U := by
  funext A B
  apply propext
  unfold Pre.U
  rw [cong_conT ht]
  simp only [conT_δ, conT_t]
  constructor
  · rintro ⟨hle, D, hDδ, h1, h2, hDt⟩
    refine ⟨hle, D, hDδ, h1, h2, fun i hi hi' => ?_⟩
    have e1 : S.δ (D i) = i := hDδ i hi hi'.le
    have e2 : S.δ (D (i + 1)) = i + 1 := hDδ (i + 1) (by omega) (by omega)
    exact (ht _ _ (by omega)).2 (hDt i hi hi')
  · rintro ⟨hle, D, hDδ, h1, h2, hDt⟩
    refine ⟨hle, D, hDδ, h1, h2, fun i hi hi' => ?_⟩
    have e1 : S.δ (D i) = i := hDδ i hi hi'.le
    have e2 : S.δ (D (i + 1)) = i + 1 := hDδ (i + 1) (by omega) (by omega)
    exact (ht _ _ (by omega)).1 (hDt i hi hi')

/-- Los datos de orden (`δ`, `u`, `≅`) no cambian. -/
theorem ord_conT : (S.conT t').ord = S.ord := by
  unfold Pre.ord
  rw [U_conT ht, cong_conT ht]
  rfl

theorem ax1_conT : (S.conT t').Ax1 ↔ S.Ax1 := by
  unfold Pre.Ax1
  rw [semicong_conT ht]
  constructor
  · intro h A B C hAB hC hBC hsc
    exact (ht A C (by omega)).2 (h A B C hAB hC ((ht B C (by omega)).1 hBC) hsc)
  · intro h A B C hAB hC hBC hsc
    have hAB' : S.δ A = S.δ B := hAB
    have hC' : S.δ C = S.δ A + 1 := hC
    exact (ht A C (by omega)).1 (h A B C hAB' hC' ((ht B C (by omega)).2 hBC) hsc)

/-- **El sistema mínimo no cambia.** -/
theorem sistema_conT : (S.conT t').SistemaMinimo ↔ S.SistemaMinimo := by
  unfold Pre.SistemaMinimo
  rw [ord_conT ht, ax1_conT ht]

theorem d1_conT : (S.conT t').D1 ↔ S.D1 := by
  constructor
  · intro h A
    obtain ⟨⟨B, hB, hAB⟩, ⟨C, hC, hCA⟩⟩ := h A
    exact ⟨⟨B, hB, (ht A B hB).2 hAB⟩, ⟨C, hC, (ht C A (by simp at hC; omega)).2 hCA⟩⟩
  · intro h A
    obtain ⟨⟨B, hB, hAB⟩, ⟨C, hC, hCA⟩⟩ := h A
    exact ⟨⟨B, hB, (ht A B hB).1 hAB⟩, ⟨C, hC, (ht C A (by omega)).1 hCA⟩⟩

theorem d2_conT : (S.conT t').D2 ↔ S.D2 := by
  constructor
  · intro h A
    obtain ⟨⟨B, hB, hAB⟩, ⟨C, hC, hCA⟩⟩ := h A
    exact ⟨⟨B, hB, fun h' => hAB ((ht A B hB).1 h')⟩,
      ⟨C, hC, fun h' => hCA ((ht C A (by simp at hC; omega)).1 h')⟩⟩
  · intro h A
    obtain ⟨⟨B, hB, hAB⟩, ⟨C, hC, hCA⟩⟩ := h A
    exact ⟨⟨B, hB, fun h' => hAB ((ht A B hB).2 h')⟩,
      ⟨C, hC, fun h' => hCA ((ht C A (by omega)).2 h')⟩⟩

end Transfer

variable (S) in
/-- `t` agrandada con **todos** los pares de niveles no consecutivos. -/
def tMas : 𝒞 → 𝒞 → Prop := fun A B => S.t A B ∨ S.δ B ≠ S.δ A + 1

variable (S) in
/-- `t` recortada a niveles consecutivos (la normalización que impone D0). -/
def tNorm : 𝒞 → 𝒞 → Prop := fun A B => S.t A B ∧ S.δ B = S.δ A + 1

theorem tMas_iff (A B : 𝒞) (h : S.δ B = S.δ A + 1) : S.t A B ↔ S.tMas A B := by
  simp [tMas, h]

theorem tNorm_iff (A B : 𝒞) (h : S.δ B = S.δ A + 1) : S.t A B ↔ S.tNorm A B := by
  simp [tNorm, h]

/-- **Separador de D0**: a partir de cualquier preestructura no vacía con el sistema mínimo, D1 y
D2, agregar a `t` los pares de niveles no consecutivos falla D0 y conserva todo lo demás, con los
mismos `δ`, `u` y `≅`. -/
theorem sepD0 [Nonempty 𝒞] (h : S.SistemaMinimo) (h1 : S.D1) (h2 : S.D2) :
    ¬ (S.conT S.tMas).D0 ∧ (S.conT S.tMas).SistemaMinimo ∧ (S.conT S.tMas).D1 ∧
      (S.conT S.tMas).D2 ∧ (S.conT S.tMas).ord = S.ord := by
  refine ⟨fun h0 => ?_, (sistema_conT tMas_iff).2 h, (d1_conT tMas_iff).2 h1,
    (d2_conT tMas_iff).2 h2, ord_conT tMas_iff⟩
  obtain ⟨A⟩ := (inferInstance : Nonempty 𝒞)
  have := h0 A A (Or.inr (by omega))
  simp at this

/-- **D0 es una normalización**: toda preestructura se puede recortar a niveles consecutivos sin
cambiar el sistema mínimo, D1 ni D2, y la recortada cumple D0. -/
theorem normalizar :
    (S.conT S.tNorm).D0 ∧ ((S.conT S.tNorm).SistemaMinimo ↔ S.SistemaMinimo) ∧
      ((S.conT S.tNorm).D1 ↔ S.D1) ∧ ((S.conT S.tNorm).D2 ↔ S.D2) ∧
      (S.conT S.tNorm).ord = S.ord :=
  ⟨fun _ _ h => h.2, sistema_conT tNorm_iff, d1_conT tNorm_iff, d2_conT tNorm_iff,
    ord_conT tNorm_iff⟩

end Pre

end Dimz.IndepD
