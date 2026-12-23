import Dimz.SistemaOpcion1

/-!
# Puente general: órdenes graduados y el sistema de la opción 1

Objetivo: trabajar el modelo del sistema completo con
el retículo de subespacios conmensurables. Este archivo es la parte abstracta; el modelo concreto
está en `Dimz/ModeloAfin.lean`.

* `RedGraduada P`: un semirretículo superior `P` con un grado `δr : P → ℤ` estrictamente
  monótono, con pasos intermedios, un paso hacia abajo, una regla de «cubrimiento» y una regla de
  «salida» (agregar una dirección nueva fuera de un objeto dado).
* De ahí sale una `EstructuraConglomerado` con `t A B ⟺ A ≤ B ∧ δB = δA + 1`, en la que:
  `≅` es la igualdad (`cong_iff`), vale `Ax1`, y `A u B ⟺ A ≤ B` (`u_iff`). Además vale
  `Ax3Orden`, y por lo tanto `Ax3O` en cuanto valga `Ax2O`.
* `RedAfin P`: agrega ínfimos condicionados y un «ínfimo ideal» `μ` con la ley modular. Con eso
  valen `Ax2O`, `ModularO` y `AxDireccion` (`sistema_opcion1`).
-/

set_option linter.style.show false
set_option linter.deprecated false

namespace Dimz

/-- **Orden graduado** sobre un semirretículo superior. -/
class RedGraduada (P : Type*) [SemilatticeSup P] where
  /-- El grado (la dimensión). -/
  δr : P → ℤ
  no_vacio : Nonempty P
  /-- El grado es estrictamente monótono. -/
  mono : ∀ A B : P, A < B → δr A < δr B
  /-- Entre `A ≤ B` de grados distintos hay un objeto un grado más arriba de `A`. -/
  intermedio : ∀ A B : P, A ≤ B → δr A < δr B → ∃ C, A ≤ C ∧ C ≤ B ∧ δr C = δr A + 1
  /-- Todo objeto tiene un objeto debajo con un grado menos. -/
  abajo : ∀ A : P, ∃ C, C ≤ A ∧ δr C = δr A - 1
  /-- Cubrimiento: si `B` cubre a `B'` y `C' ≤ B'`, hay `C` que cubre a `C'` dentro de `B`
  y fuera de `B'`. -/
  cubre : ∀ B' B C' : P, B' ≤ B → δr B = δr B' + 1 → C' ≤ B' →
    ∃ C, C' ≤ C ∧ C ≤ B ∧ δr C = δr C' + 1 ∧ ¬ C ≤ B'
  /-- Salida: dado `D ≤ E`, se puede subir `D` un grado en una dirección nueva respecto de `E`. -/
  fuera : ∀ E D : P, D ≤ E → ∃ D', D ≤ D' ∧ δr D' = δr D + 1 ∧ ∀ X, X ≤ E → X ≤ D' → X ≤ D

/-- **Orden graduado afín**: ínfimos cuando hay cota inferior común y un «ínfimo ideal» `μ`
(el nivel del ínfimo, exista o no) con la ley modular. -/
class RedAfin (P : Type*) [SemilatticeSup P] extends RedGraduada P where
  inf_cond : ∀ A B D : P, D ≤ A → D ≤ B → ∃ I, I ≤ A ∧ I ≤ B ∧ ∀ X, X ≤ A → X ≤ B → X ≤ I
  /-- El ínfimo ideal. -/
  μ : P → P → ℤ
  μ_sup : ∀ A B : P, δr (A ⊔ B) = δr A + δr B - μ A B
  μ_inf : ∀ A B I : P, I ≤ A → I ≤ B → (∀ X, X ≤ A → X ≤ B → X ≤ I) → μ A B = δr I
  μ_mono : ∀ A B C D : P, C ≤ A → D ≤ B → μ C D ≤ μ A B
  μ_estricto : ∀ A B C D : P, C ≤ A → D ≤ B → (∃ E, E ≤ A ∧ E ≤ B) →
    ¬ (∃ E, E ≤ C ∧ E ≤ D) → μ C D < μ A B
  μ_par : ∀ A B : P, ¬ (∃ E, E ≤ A ∧ E ≤ B) → ∃ C D, C ≤ A ∧ D ≤ B ∧
    δr C = μ A B + 1 ∧ δr D = μ A B + 1 ∧ ¬ (∃ E, E ≤ C ∧ E ≤ D) ∧ δr (C ⊔ D) = μ A B + 2

namespace RedGraduada

variable {P : Type*} [SemilatticeSup P] [RedGraduada P]

theorem delta_le {A B : P} (h : A ≤ B) : δr A ≤ δr B := by
  rcases h.lt_or_eq with h | h
  · exact (mono A B h).le
  · rw [h]

theorem eq_of_le_delta {A B : P} (h : A ≤ B) (hδ : δr A = δr B) : A = B := by
  rcases h.lt_or_eq with h | h
  · exact absurd hδ (mono A B h).ne
  · exact h

/-- Entre `A ≤ B` se alcanza todo nivel intermedio. -/
theorem existe_entre {A B : P} (h : A ≤ B) {k : ℤ} (hk : δr A ≤ k) (hkB : k ≤ δr B) :
    ∃ C, A ≤ C ∧ C ≤ B ∧ δr C = k := by
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hk)
  have key : ∀ m : ℕ, δr A + m ≤ δr B → ∃ C, A ≤ C ∧ C ≤ B ∧ δr C = δr A + m := by
    intro m
    induction m with
    | zero => intro _; exact ⟨A, le_rfl, h, by simp⟩
    | succ m ih =>
      intro hm
      push_cast at hm
      obtain ⟨C, hAC, hCB, hC⟩ := ih (by omega)
      obtain ⟨C', hCC', hC'B, hC'⟩ := intermedio C B hCB (by omega)
      exact ⟨C', hAC.trans hCC', hC'B, by push_cast; omega⟩
  obtain ⟨C, h1, h2, h3⟩ := key n (by omega)
  exact ⟨C, h1, h2, by omega⟩

/-- Debajo de `A` se alcanza todo nivel inferior. -/
theorem abajo_todo (A : P) {z : ℤ} (hz : z ≤ δr A) : ∃ C, C ≤ A ∧ δr C = z := by
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hz)
  have key : ∀ m : ℕ, ∃ C, C ≤ A ∧ δr C = δr A - m := by
    intro m
    induction m with
    | zero => exact ⟨A, le_rfl, by simp⟩
    | succ m ih =>
      obtain ⟨C, hCA, hC⟩ := ih
      obtain ⟨C', hC'C, hC'⟩ := abajo C
      exact ⟨C', hC'C.trans hCA, by push_cast; omega⟩
  obtain ⟨C, h1, h2⟩ := key n
  exact ⟨C, h1, by omega⟩

/-- La estructura de conglomerado de un orden graduado: `AtB ⟺ A ≤ B ∧ δB = δA + 1`. -/
instance (priority := 100) toEstructura : EstructuraConglomerado P where
  δ := δr
  no_vacio := no_vacio
  t A B := A ≤ B ∧ δr B = δr A + 1
  D0 _ _ h := h.2
  D1 A := by
    refine ⟨?_, ?_⟩
    · obtain ⟨D, hAD, hD, -⟩ := fuera A A le_rfl
      exact ⟨D, hD, hAD, hD⟩
    · obtain ⟨C, hCA, hC⟩ := abajo A
      exact ⟨C, hC, hCA, by omega⟩
  D2 A := by
    refine ⟨?_, ?_⟩
    · obtain ⟨C, hCA, hC⟩ := abajo A
      obtain ⟨D₁, -, hD₁, h₁⟩ := fuera A C hCA
      obtain ⟨D₂, -, hD₂, h₂⟩ := fuera (A ⊔ D₁) D₁ le_sup_right
      refine ⟨D₂, by omega, fun ⟨hAD₂, _⟩ => ?_⟩
      have hAD₁ : A ≤ D₁ := h₂ A le_sup_left hAD₂
      have := delta_le (h₁ A le_rfl hAD₁)
      omega
    · obtain ⟨C, hCA, hC⟩ := abajo A
      obtain ⟨C₂, hC₂C, hC₂⟩ := abajo C
      obtain ⟨C'', -, hC'', h''⟩ := fuera A C₂ (hC₂C.trans hCA)
      refine ⟨C'', by omega, fun ⟨hC''A, _⟩ => ?_⟩
      have := delta_le (h'' C'' hC''A le_rfl)
      omega

open Conglomerado EstructuraConglomerado

theorem delta_eq (A : P) : δ A = δr A := rfl

theorem t_iff (A B : P) : t A B ↔ A ≤ B ∧ δr B = δr A + 1 := Iff.rfl

/-- En un orden graduado, la semicongruencia ya es la igualdad. -/
theorem eq_of_semicong {A A' : P} (h : A ≺ₜ A') : A = A' := by
  obtain ⟨hδ, hB⟩ := h
  obtain ⟨C₁, hC₁A, hC₁⟩ := abajo A
  obtain ⟨C₂, hC₂C₁, hC₂⟩ := abajo C₁
  obtain ⟨C₃, -, hC₃A, hC₃, hn⟩ := cubre C₁ A C₂ hC₁A (by omega) hC₂C₁
  have h1 := (hB C₁ (by rw [delta_eq, delta_eq]; omega) ⟨hC₁A, by omega⟩).1
  have h3 := (hB C₃ (by rw [delta_eq, delta_eq]; omega) ⟨hC₃A, by omega⟩).1
  have hlt : C₁ < C₁ ⊔ C₃ :=
    lt_of_le_of_ne le_sup_left (fun he => hn (le_sup_right.trans he.symm.le))
  have hle : C₁ ⊔ C₃ ≤ A := sup_le hC₁A hC₃A
  have h4 := mono _ _ hlt
  have h5 := delta_le hle
  have heq : C₁ ⊔ C₃ = A := eq_of_le_delta hle (by omega)
  have hAA' : A ≤ A' := heq ▸ sup_le h1 h3
  exact eq_of_le_delta hAA' hδ

/-- `≅` es la igualdad. -/
theorem cong_iff {A B : P} : A ≅ₜ B ↔ A = B :=
  ⟨fun h => eq_of_semicong ((obs2_1 A B).1 h).1, fun h => h ▸ cong_refl A⟩

/-- Vale el Axioma 1. -/
instance (priority := 100) toAx1 : Ax1 P where
  ax1 _ _ _ _ _ hBC hAB := by rw [eq_of_semicong hAB]; exact hBC

/-- **`u` es el orden**: `A u B ⟺ A ≤ B`. -/
theorem u_iff {A B : P} : A ≤ᵤ B ↔ A ≤ B := by
  constructor
  · rintro ⟨hle, D, -, hDA, hDB, hDt⟩
    have hA : D (δ A) = A := cong_iff.1 hDA
    have hB : D (δ B) = B := cong_iff.1 hDB
    have key : ∀ k : ℕ, (k : ℤ) ≤ δ B - δ A → A ≤ D (δ A + k) := by
      intro k
      induction k with
      | zero => intro _; simp [hA]
      | succ n ih =>
        intro hn
        push_cast at hn
        have := (hDt (δ A + n) (by omega) (by omega)).1
        rw [show δ A + ((n + 1 : ℕ) : ℤ) = δ A + n + 1 by push_cast; ring]
        exact (ih (by omega)).trans this
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hle)
    have := key k (by omega)
    rwa [show δ A + (k : ℤ) = δ B by omega, hB] at this
  · intro h
    obtain ⟨n, hn⟩ : ∃ n : ℕ, δr B - δr A = n :=
      Int.eq_ofNat_of_zero_le (sub_nonneg.2 (delta_le h))
    induction n generalizing A with
    | zero =>
      rw [eq_of_le_delta h (by push_cast at hn; omega)]
      exact prop15a B
    | succ n ih =>
      obtain ⟨A', hAA', hA'B, hA'⟩ := intermedio A B h (by push_cast at hn; omega)
      exact prop15c (prop13a ⟨hAA', hA'⟩) (ih hA'B (by push_cast at hn ⊢; omega))

/-- `m(A,B)` existe exactamente cuando hay cota inferior común. -/
theorem mExiste_iff {A B : P} : mExiste A B ↔ ∃ E, E ≤ A ∧ E ≤ B := by
  constructor
  · rintro ⟨C, hC⟩
    obtain ⟨h1, h2⟩ := mem_orbInf2.1 hC
    exact ⟨C, u_iff.1 h1, u_iff.1 h2⟩
  · rintro ⟨C, h1, h2⟩
    exact ⟨C, mem_orbInf2.2 ⟨u_iff.2 h1, u_iff.2 h2⟩⟩

/-- `M(A,B)` (por el orden) es el grado del supremo. -/
theorem MValO_eq (A B : P) : MValO A B = δr (A ⊔ B) := by
  have hE : A ⊔ B ∈ orbSup2 A B := mem_orbSup2.2 ⟨u_iff.2 le_sup_left, u_iff.2 le_sup_right⟩
  refine le_antisymm (MValO_le (u_iff.2 le_sup_left) (u_iff.2 le_sup_right)) ?_
  obtain ⟨C, hC, hδ⟩ := (MValO_isLeast ⟨_, hE⟩).1
  obtain ⟨hA, hB⟩ := mem_orbSup2.1 hC
  rw [← hδ]
  exact delta_le (sup_le (u_iff.1 hA) (u_iff.1 hB))

/-- Si `I` es ínfimo de `A` y `B`, `m(A,B) = δ I`. -/
theorem mVal_eq {A B I : P} (hIA : I ≤ A) (hIB : I ≤ B) (hI : ∀ X, X ≤ A → X ≤ B → X ≤ I) :
    mVal A B = δr I := by
  obtain ⟨hex, hle⟩ := le_mVal (u_iff.2 hIA) (u_iff.2 hIB)
  refine le_antisymm ?_ hle
  obtain ⟨D, hD, hA, hB⟩ := prop22a hex
  rw [← hD]
  exact delta_le (hI D (u_iff.1 hA) (u_iff.1 hB))

/-! ## Axioma 3 en forma de orden -/

theorem ax3a_lema : ∀ n : ℕ, ∀ A B : P, A ≤ B → δr B - δr A = n → ∀ z, z < δr B →
    ∃ C, δr C = z ∧ C ≤ B ∧ A ⊔ C = B := by
  intro n
  induction n with
  | zero =>
    intro A B hAB hn z hz
    obtain rfl := eq_of_le_delta hAB (by push_cast at hn; omega)
    obtain ⟨C, hCA, hC⟩ := abajo_todo A hz.le
    exact ⟨C, hC, hCA, sup_eq_left.2 hCA⟩
  | succ n ih =>
    intro A B hAB hn z hz
    push_cast at hn
    obtain ⟨B', hAB', hB'B, hB'⟩ := existe_entre hAB (k := δr B - 1) (by omega) (by omega)
    obtain ⟨C', hC', hC'B', hsup⟩ := ih A B' hAB' (by omega) (z - 1) (by omega)
    obtain ⟨C, hC'C, hCB, hC, hn'⟩ := cubre B' B C' hB'B (by omega) hC'B'
    refine ⟨C, by omega, hCB, ?_⟩
    have hle : A ⊔ C ≤ B := sup_le hAB hCB
    have hB'le : B' ≤ A ⊔ C := by rw [← hsup]; exact sup_le_sup_left hC'C A
    have hne : B' ≠ A ⊔ C := fun he => hn' (le_sup_right.trans he.symm.le)
    have h1 := mono _ _ (lt_of_le_of_ne hB'le hne)
    have h2 := delta_le hle
    exact eq_of_le_delta hle (by omega)

theorem ax3b_lema (A B : P) :
    ∀ n : ℕ, ∃ D, δr D = δr A + n ∧ A ≤ D ∧ ∀ X, X ≤ B → X ≤ D → X ≤ A := by
  intro n
  induction n with
  | zero => exact ⟨A, by simp, le_rfl, fun _ _ h => h⟩
  | succ n ih =>
    obtain ⟨D, hD, hAD, hX⟩ := ih
    obtain ⟨D', hDD', hD', hX'⟩ := fuera (B ⊔ D) D le_sup_right
    refine ⟨D', by push_cast; omega, hAD.trans hDD', fun X hXB hXD' => ?_⟩
    exact hX X hXB (hX' X (hXB.trans le_sup_left) hXD')

instance (priority := 100) toAx3Orden : Ax3Orden P where
  ax3a A B _ hAB z hz := by
    rw [u_iff] at hAB
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 (delta_le hAB))
    obtain ⟨C, hC, hCB, hsup⟩ := ax3a_lema n A B hAB hn z hz
    refine ⟨C, hC, u_iff.2 hCB, fun X hAX hCX => ?_⟩
    rw [u_iff] at hAX hCX ⊢
    rw [← hsup]; exact sup_le hAX hCX
  ax3b A B _ _ w hw := by
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hw.le)
    obtain ⟨D, hD, hAD, hX⟩ := ax3b_lema A B n
    refine ⟨D, by rw [delta_eq]; rw [delta_eq] at hn; omega, u_iff.2 hAD, fun X hXB hXD => ?_⟩
    rw [u_iff] at hXB hXD ⊢
    exact hX X hXB hXD

/-! ## Órdenes afines: Ax2O, modular y dirección -/

section Afin

variable {P : Type*} [SemilatticeSup P] [RedAfin P]

instance (priority := 100) toAx2O : Ax2O P where
  cota A B := ⟨A ⊔ B, mem_orbSup2.2 ⟨u_iff.2 le_sup_left, u_iff.2 le_sup_right⟩⟩
  ax2a A B hex := by
    obtain ⟨E, hEA, hEB⟩ := mExiste_iff.1 hex
    obtain ⟨I, hIA, hIB, hI⟩ := RedAfin.inf_cond A B E hEA hEB
    refine ⟨I, (mVal_eq hIA hIB hI).symm, fun z _ => ?_⟩
    ext C
    simp only [uInf2, uInf, Set.mem_inter_iff, Set.mem_setOf_eq, u_iff]
    constructor
    · rintro ⟨⟨hz, hA⟩, -, hB⟩; exact ⟨hz, hI C hA hB⟩
    · rintro ⟨hz, h⟩; exact ⟨⟨hz, h.trans hIA⟩, hz, h.trans hIB⟩
  ax2b A B := by
    refine ⟨A ⊔ B, (MValO_eq A B).symm, fun z _ => ?_⟩
    ext C
    simp only [uSup2, uSup, Set.mem_inter_iff, Set.mem_setOf_eq, u_iff]
    constructor
    · rintro ⟨⟨hz, hA⟩, -, hB⟩; exact ⟨hz, sup_le hA hB⟩
    · rintro ⟨hz, h⟩; exact ⟨⟨hz, le_sup_left.trans h⟩, hz, le_sup_right.trans h⟩

instance (priority := 100) toAx3O : Ax3O P := ax3O_iff_orden.2 inferInstance

instance (priority := 100) toModularO : ModularO P where
  modular A B hex := by
    obtain ⟨E, hEA, hEB⟩ := mExiste_iff.1 hex
    obtain ⟨I, hIA, hIB, hI⟩ := RedAfin.inf_cond A B E hEA hEB
    rw [MValO_eq, RedAfin.μ_sup, RedAfin.μ_inf A B I hIA hIB hI, mVal_eq hIA hIB hI]
    rfl

/-- En un par paralelo disjunto, el ínfimo ideal está un nivel debajo. -/
theorem paralelo_disjunto {C D : P} (hP : ParaleloO C D) (hn : ¬ ∃ E, E ≤ C ∧ E ≤ D) :
    RedAfin.μ C D = δr C - 1 := by
  obtain ⟨hδ, hc | ⟨-, hM⟩⟩ := hP
  · exact absurd ⟨C, le_rfl, (cong_iff.1 hc).le⟩ hn
  · have := RedAfin.μ_sup C D
    rw [MValO_eq, delta_eq] at hM
    rw [delta_eq, delta_eq] at hδ
    omega

theorem par_paralelo {A B : P} (hn : ¬ ∃ E, E ≤ A ∧ E ≤ B) :
    RedAfin.μ A B + 1 ∈ dirSet A B := by
  obtain ⟨C, D, hCA, hDB, hC, hD, hn', hsup⟩ := RedAfin.μ_par A B hn
  refine ⟨C, D, u_iff.2 hCA, u_iff.2 hDB, ⟨?_, Or.inr ⟨fun h => hn' (mExiste_iff.1 h), ?_⟩⟩, hC⟩
  · rw [delta_eq, delta_eq]; omega
  · rw [MValO_eq, delta_eq]; omega

instance (priority := 100) toAxDireccion : AxDireccion P where
  existe A B := by
    by_cases hex : mExiste A B
    · exact ⟨_, mVal_mem_dirSet hex⟩
    · exact ⟨_, par_paralelo (fun h => hex (mExiste_iff.2 h))⟩
  con_m A B hex := by
    obtain ⟨E, hEA, hEB⟩ := mExiste_iff.1 hex
    obtain ⟨I, hIA, hIB, hI⟩ := RedAfin.inf_cond A B E hEA hEB
    refine le_antisymm (csSup_le ⟨_, mVal_mem_dirSet hex⟩ fun z hz => ?_) (mVal_le_dComun hex)
    obtain ⟨C, D, hCA, hDB, hP, rfl⟩ := hz
    rw [u_iff] at hCA hDB
    by_cases hn : ∃ X, X ≤ C ∧ X ≤ D
    · obtain ⟨-, hc | ⟨hm, -⟩⟩ := hP
      · obtain rfl := cong_iff.1 hc
        exact (le_mVal (u_iff.2 hCA) (u_iff.2 hDB)).2
      · exact absurd (mExiste_iff.2 hn) hm
    · have h1 := paralelo_disjunto hP hn
      have h2 := RedAfin.μ_estricto A B C D hCA hDB ⟨E, hEA, hEB⟩ hn
      rw [RedAfin.μ_inf A B I hIA hIB hI] at h2
      rw [mVal_eq hIA hIB hI, delta_eq]; omega
  sin_m A B hex := by
    have hn : ¬ ∃ E, E ≤ A ∧ E ≤ B := fun h => hex (mExiste_iff.2 h)
    have hd : dComun A B = RedAfin.μ A B + 1 := by
      unfold dComun
      refine IsGreatest.csSup_eq ⟨par_paralelo hn, fun z hz => ?_⟩
      obtain ⟨C, D, hCA, hDB, hP, rfl⟩ := hz
      rw [u_iff] at hCA hDB
      by_cases hcd : ∃ X, X ≤ C ∧ X ≤ D
      · obtain ⟨X, hXC, hXD⟩ := hcd
        exact absurd ⟨X, hXC.trans hCA, hXD.trans hDB⟩ hn
      · have h1 := paralelo_disjunto hP hcd
        have h2 := RedAfin.μ_mono A B C D hCA hDB
        rw [delta_eq]; omega
    rw [MValO_eq, RedAfin.μ_sup, hd, delta_eq, delta_eq]; ring

/-- **Todo orden graduado afín es modelo del sistema completo de la opción 1.** -/
theorem sistema_opcion1 : Ax1 P ∧ Ax2O P ∧ Ax3O P ∧ ModularO P ∧ AxDireccion P :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩

end Afin

end RedGraduada

end Dimz
