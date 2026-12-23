import Consolidado.Sistema

/-!
# Proposición 11.2: el operador `p`

Formalización de la proposición del operador `p` (Sección «Paralelismo», etiqueta `8.P p` del
documento consolidado de la opción 1).

* `pNivel A y = p(A)_y = {B ∈ [y] : ∄ m(A,B)}` y `pOp A = p(A) = ⋃_y p(A)_y`.
* a) `prop11_2a_simetria`, `prop11_2a_nivel`, `prop11_2a`: simetría; si `B ∈ p(A)`, entonces
  `A ≇ B`, `¬ AuB` y `¬ BuA` (es decir `B ∉ u^*(A) ∪ u_*(A)`).
* b) `prop11_2b`: si `B ∈ p(A)`, `CuB` y `DuA`, entonces `C ∈ p(D)`.
* c) `prop11_2c`, `prop11_2c_nivel`: si `A ≅ C`, `p(A) = p(C)` (también nivel por nivel).
* d) `prop11_2d`, `prop11_2d_nivel`: si `XuY`, `p(Y) ⊆ p(X)`; con cotas cualesquiera
  (`prop11_2d_cotaSup`, `prop11_2d_cotaInf`) y con `⇧`, `⇩` (`prop11_2d_flechas`,
  `prop11_2d_minimo`).

**Axiomas.** a), b), c) y d) no usan ningún axioma de conglomerado: solo la estructura
(`δ`, `t`, la relación `u`), la Proposición 4.P básicas b) (`prop22cO`), la transitividad de `u`
(`prop15c`) y las Proposiciones 14 (`prop14a`, `prop14b`). Para escribir `A ⇧ B` hace falta un
representante, que existe con `Ax2O`; `prop11_2d_minimo` lo obtiene del **sistema mínimo**.

**Niveles negativos.** Ningún enunciado supone `δ ≥ 0`: `y` recorre `ℤ` y los niveles de
`A, B, C, D, X, Y` son enteros arbitrarios (`prop11_2_niveles_negativos` lo explicita en un
nivel `y < 0` cualquiera).
-/

namespace Dimz

open Conglomerado EstructuraConglomerado

namespace EstructuraConglomerado

variable {𝒞 : Type*} [EstructuraConglomerado 𝒞]

/-- **Operador `p` por niveles**: `p(A)_y = {B ∈ [y] : ∄ m(A,B)}`. -/
def pNivel (A : 𝒞) (y : ℤ) : Set 𝒞 := {B | δ B = y ∧ ¬ mExiste A B}

/-- **Operador `p`**: `p(A) = ⋃_y p(A)_y = {B : ∄ m(A,B)}`. -/
def pOp (A : 𝒞) : Set 𝒞 := {B | ¬ mExiste A B}

theorem mem_pOp {A B : 𝒞} : B ∈ pOp A ↔ ¬ mExiste A B := Iff.rfl

theorem mem_pNivel {A B : 𝒞} {y : ℤ} : B ∈ pNivel A y ↔ δ B = y ∧ ¬ mExiste A B := Iff.rfl

/-- `p(A) = ⋃_{y ∈ ℤ} p(A)_y`. -/
theorem pOp_eq_iUnion (A : 𝒞) : pOp A = ⋃ y : ℤ, pNivel A y := by
  ext B
  simp only [Set.mem_iUnion, mem_pNivel, mem_pOp]
  exact ⟨fun h => ⟨δ B, rfl, h⟩, fun ⟨_, _, h⟩ => h⟩

/-- `p(A)_y = p(A) ∩ [y]`. -/
theorem pNivel_eq (A : 𝒞) (y : ℤ) : pNivel A y = pOp A ∩ {B | δ B = y} := by
  ext B; simp only [mem_pNivel, Set.mem_inter_iff, mem_pOp, Set.mem_ofPred_eq]; exact And.comm

/-- `∄ m(A,B)` equivale a no tener cota inferior común (Proposición 4.P básicas b, y a). -/
theorem not_mExiste_iff {A B : 𝒞} : ¬ mExiste A B ↔ ∀ D : 𝒞, D ≤ᵤ A → ¬ D ≤ᵤ B := by
  constructor
  · intro h D hA hB
    exact h (prop22cO hA hB)
  · intro h hm
    obtain ⟨D, -, hA, hB⟩ := prop22aO hm
    exact h D hA hB

/-! ## a) Simetría, y `B ∉ u^*(A) ∪ u_*(A)` -/

/-- **Prop. 11.2 a)**, simetría: `B ∈ p(A) ⟺ A ∈ p(B)`. -/
theorem prop11_2a_simetria {A B : 𝒞} : B ∈ pOp A ↔ A ∈ pOp B := by
  simp only [mem_pOp]
  exact not_congr (obs4_10O A B).1

/-- **Prop. 11.2 a)**, por niveles: `B ∈ p(A)_{δB} ⟺ A ∈ p(B)_{δA}`. -/
theorem prop11_2a_nivel {A B : 𝒞} : B ∈ pNivel A (δ B) ↔ A ∈ pNivel B (δ A) := by
  simp only [mem_pNivel, true_and]
  exact prop11_2a_simetria

/-- **Prop. 11.2 a)**: si `B ∈ p(A)`, entonces `A ≇ B`, `¬ AuB` (`B ∉ u^*(A)`) y `¬ BuA`
(`B ∉ u_*(A)`). -/
theorem prop11_2a {A B : 𝒞} (h : B ∈ pOp A) :
    ¬ A ≅ₜ B ∧ ¬ A ≤ᵤ B ∧ ¬ B ≤ᵤ A := by
  have hno := not_mExiste_iff.1 (mem_pOp.1 h)
  refine ⟨fun hc => hno A (prop15a A) (prop13b hc), fun hu => hno A (prop15a A) hu,
    fun hu => hno B hu (prop15a B)⟩

/-- **Prop. 11.2 a)** con las órbitas: si `B ∈ p(A)`, `B ∉ u^*(A) ∪ u_*(A)`, donde
`u^*(A) = {X : AuX}` y `u_*(A) = {X : XuA}`. -/
theorem prop11_2a_orbitas {A B : 𝒞} (h : B ∈ pOp A) :
    B ∉ {X : 𝒞 | A ≤ᵤ X} ∪ {X : 𝒞 | X ≤ᵤ A} := by
  obtain ⟨-, h1, h2⟩ := prop11_2a h
  rintro (hb | hb)
  · exact h1 hb
  · exact h2 hb

/-! ## b) Bajar en los dos lados conserva `p` -/

/-- **Prop. 11.2 b)**: si `B ∈ p(A)`, `CuB` y `DuA`, entonces `C ∈ p(D)`. -/
theorem prop11_2b {A B C D : 𝒞} (h : B ∈ pOp A) (hC : C ≤ᵤ B) (hD : D ≤ᵤ A) : C ∈ pOp D := by
  rw [mem_pOp, not_mExiste_iff]
  intro E hED hEC
  exact not_mExiste_iff.1 (mem_pOp.1 h) E (prop15c hED hD) (prop15c hEC hC)

/-! ## c) Invariancia por `≅` -/

/-- **Prop. 11.2 c)**: si `A ≅ C`, entonces `p(A) = p(C)`. -/
theorem prop11_2c {A C : 𝒞} (h : A ≅ₜ C) : pOp A = pOp C := by
  ext B
  simp only [mem_pOp]
  exact not_congr (prop25O (C := B) h).1

/-- **Prop. 11.2 c)**, por niveles: si `A ≅ C`, `p(A)_y = p(C)_y` para todo `y ∈ ℤ`. -/
theorem prop11_2c_nivel {A C : 𝒞} (h : A ≅ₜ C) (y : ℤ) : pNivel A y = pNivel C y := by
  rw [pNivel_eq, pNivel_eq, prop11_2c h]

/-! ## d) Monotonía (antítona) respecto de `u` -/

/-- **Prop. 11.2 d)**: si `XuY`, entonces `p(Y) ⊆ p(X)`. Es b) con `D = X`, `A = Y`. -/
theorem prop11_2d {X Y : 𝒞} (h : X ≤ᵤ Y) : pOp Y ⊆ pOp X :=
  fun _ hC => prop11_2b hC (prop15a _) h

/-- **Prop. 11.2 d)**, por niveles: si `XuY`, `p(Y)_y ⊆ p(X)_y` para todo `y ∈ ℤ`. -/
theorem prop11_2d_nivel {X Y : 𝒞} (h : X ≤ᵤ Y) (y : ℤ) : pNivel Y y ⊆ pNivel X y := by
  rw [pNivel_eq, pNivel_eq]
  exact Set.inter_subset_inter_left _ (prop11_2d h)

/-- **Prop. 11.2 d)**, cota superior común cualquiera: si `AuE` y `BuE`,
`p(E) ⊆ p(A) ∩ p(B)`. -/
theorem prop11_2d_cotaSup {A B E : 𝒞} (hA : A ≤ᵤ E) (hB : B ≤ᵤ E) :
    pOp E ⊆ pOp A ∩ pOp B :=
  Set.subset_inter (prop11_2d hA) (prop11_2d hB)

/-- **Prop. 11.2 d)**, cota inferior común cualquiera: si `DuA` y `DuB`,
`p(A) ∪ p(B) ⊆ p(D)`. -/
theorem prop11_2d_cotaInf {A B D : 𝒞} (hA : D ≤ᵤ A) (hB : D ≤ᵤ B) :
    pOp A ∪ pOp B ⊆ pOp D :=
  Set.union_subset (prop11_2d hA) (prop11_2d hB)

/-- **Prop. 11.2 d)** con las flechas: `p(A ⇧ B) ⊆ p(A) ∩ p(B)`; si `∃ m(A,B)`,
`p(A) ∪ p(B) ⊆ p(A ⇩ B)` y `p(A ⇧ B) ⊆ p(A ⇩ B)`. -/
theorem prop11_2d_flechas [Ax2O 𝒞] (A B : 𝒞) :
    pOp (A ⇧ B) ⊆ pOp A ∩ pOp B ∧
      (mExiste A B → pOp A ∪ pOp B ⊆ pOp (A ⇩ B) ∧ pOp (A ⇧ B) ⊆ pOp (A ⇩ B)) := by
  obtain ⟨-, hA, hB⟩ := arriba_specO A B
  refine ⟨prop11_2d_cotaSup hA hB, fun hm => ?_⟩
  obtain ⟨-, hDA, hDB⟩ := abajo_specO hm
  exact ⟨prop11_2d_cotaInf hDA hDB, prop11_2d (prop15c hDA hA)⟩

/-- **Prop. 11.2 completa en el sistema mínimo**: en todo modelo del sistema mínimo (que da
`Ax2O`, y con él `⇧`), valen a), b), c) y d). -/
theorem prop11_2_minimo (hS : SistemaMinimo 𝒞) :
    ∃ _ : Ax2O 𝒞,
      (∀ A B : 𝒞, (B ∈ pOp A ↔ A ∈ pOp B) ∧
        (B ∈ pOp A → ¬ A ≅ₜ B ∧ ¬ A ≤ᵤ B ∧ ¬ B ≤ᵤ A)) ∧
      (∀ A B C D : 𝒞, B ∈ pOp A → C ≤ᵤ B → D ≤ᵤ A → C ∈ pOp D) ∧
      (∀ A C : 𝒞, A ≅ₜ C → pOp A = pOp C) ∧
      (∀ X Y : 𝒞, X ≤ᵤ Y → pOp Y ⊆ pOp X) ∧
      (∀ A B : 𝒞, pOp (A ⇧ B) ⊆ pOp A ∩ pOp B ∧
        (mExiste A B → pOp A ∪ pOp B ⊆ pOp (A ⇩ B) ∧ pOp (A ⇧ B) ⊆ pOp (A ⇩ B))) := by
  obtain ⟨-, -, ⟨i2, -, -⟩⟩ := axiomas_derivados hS
  exact ⟨i2, fun A B => ⟨prop11_2a_simetria, prop11_2a⟩, fun _ _ _ _ => prop11_2b,
    fun _ _ => prop11_2c, fun _ _ => prop11_2d, prop11_2d_flechas⟩

/-- **Niveles negativos**: d) y c) por niveles valen en cualquier nivel `y < 0` (sin suponer
`δ ≥ 0` en ningún objeto). -/
theorem prop11_2_niveles_negativos {X Y A C : 𝒞} (y : ℤ) (_hy : y < 0)
    (hXY : X ≤ᵤ Y) (hAC : A ≅ₜ C) :
    pNivel Y y ⊆ pNivel X y ∧ pNivel A y = pNivel C y :=
  ⟨prop11_2d_nivel hXY y, prop11_2c_nivel hAC y⟩

end EstructuraConglomerado

end Dimz
