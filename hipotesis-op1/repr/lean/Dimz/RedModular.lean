import Dimz.OpcionBase

/-!
# Retículos graduados modulares: modelos sin paralelas

Objetivo: «Estudiar si los modelos sin
paralelas son solo los de exponentes».

Este archivo es el **puente general** en el caso sin paralelas. Adapta la clase `RedGraduada` de
dimz-inicio (`dimz/lean/RedGraduada.lean`, mismos cinco campos de orden y las mismas pruebas de
`D1`, `D2`, `≅ = igualdad`, `Ax1`, `u = ≤` y de los lemas de Ax3) a un **retículo** (hay ínfimos
siempre), y cambia el «ínfimo ideal» por la ley modular del grado:

  `δ(A ⊔ B) + δ(A ⊓ B) = δA + δB`.

Resultado (`sistema_sin_paralelas`): todo `RedModular` es modelo del sistema completo de la
opción 1 (`Ax1`, `Ax2O`, `Ax3O`, `ModularO`, `AxDireccion`) y en él **toda pareja tiene `m`**.

Las pruebas de `Ax3O` se hacen directo (sin `Ax3Orden`, que no está en la base mínima), con
`A ⇧ C = A ⊔ C` (`arriba_eq`) y `B ⇩ D = B ⊓ D` (`abajo_eq`).
-/

set_option linter.style.show false

namespace Dimz

/-- **Retículo graduado modular** (sin extremos, con pasos de a uno, cubrimientos y salidas). -/
class RedModular (P : Type*) [Lattice P] where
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
  /-- Ley modular del grado (Grassmann). -/
  modular : ∀ A B : P, δr (A ⊔ B) + δr (A ⊓ B) = δr A + δr B

namespace RedModular

variable {P : Type*} [Lattice P] [RedModular P]

theorem delta_le {A B : P} (h : A ≤ B) : δr A ≤ δr B := by
  rcases h.lt_or_eq with h | h
  · exact (mono A B h).le
  · rw [h]

theorem eq_of_le_delta {A B : P} (h : A ≤ B) (hδ : δr A = δr B) : A = B := by
  rcases h.lt_or_eq with h | h
  · exact absurd hδ (mono A B h).ne
  · exact h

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

/-- La estructura de conglomerado: `AtB ⟺ A ≤ B ∧ δB = δA + 1`. -/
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

/-- La semicongruencia ya es la igualdad. -/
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

instance (priority := 100) toAx1 : Ax1 P where
  ax1 _ _ _ _ _ hBC hAB := by rw [eq_of_semicong hAB]; exact hBC

/-- **`u` es el orden**. -/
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

/-- **Sin paralelas**: toda pareja tiene `m` (el ínfimo es cota inferior común). -/
theorem mExiste_siempre (A B : P) : mExiste A B :=
  ⟨A ⊓ B, mem_orbInf2.2 ⟨u_iff.2 inf_le_left, u_iff.2 inf_le_right⟩⟩

/-- `m(A,B) = δ(A ⊓ B)`. -/
theorem mVal_eq (A B : P) : mVal A B = δr (A ⊓ B) := by
  obtain ⟨hex, hle⟩ := le_mVal (u_iff.2 (inf_le_left : A ⊓ B ≤ A)) (u_iff.2 inf_le_right)
  refine le_antisymm ?_ hle
  obtain ⟨D, hD, hA, hB⟩ := prop22a hex
  rw [← hD]
  exact delta_le (le_inf (u_iff.1 hA) (u_iff.1 hB))

/-- `M(A,B)` (por el orden) es `δ(A ⊔ B)`. -/
theorem MValO_eq (A B : P) : MValO A B = δr (A ⊔ B) := by
  have hE : A ⊔ B ∈ orbSup2 A B := mem_orbSup2.2 ⟨u_iff.2 le_sup_left, u_iff.2 le_sup_right⟩
  refine le_antisymm (MValO_le (u_iff.2 le_sup_left) (u_iff.2 le_sup_right)) ?_
  obtain ⟨C, hC, hδ⟩ := (MValO_isLeast ⟨_, hE⟩).1
  obtain ⟨hA, hB⟩ := mem_orbSup2.1 hC
  rw [← hδ]
  exact delta_le (sup_le (u_iff.1 hA) (u_iff.1 hB))

/-! ## Ax2O -/

instance (priority := 100) toAx2O : Ax2O P where
  cota A B := ⟨A ⊔ B, mem_orbSup2.2 ⟨u_iff.2 le_sup_left, u_iff.2 le_sup_right⟩⟩
  ax2a A B _ := by
    refine ⟨A ⊓ B, (mVal_eq A B).symm, fun z _ => ?_⟩
    ext C
    rw [mem_uInf2]
    show _ ↔ δ C = z ∧ C ≤ᵤ A ⊓ B
    rw [u_iff, u_iff, u_iff, le_inf_iff]
  ax2b A B := by
    refine ⟨A ⊔ B, (MValO_eq A B).symm, fun z _ => ?_⟩
    ext C
    rw [mem_uSup2]
    show _ ↔ δ C = z ∧ A ⊔ B ≤ᵤ C
    rw [u_iff, u_iff, u_iff, sup_le_iff]

/-- `A ⇧ C = A ⊔ C`. -/
theorem arriba_eq (A C : P) : A ⇧ C = A ⊔ C := by
  obtain ⟨h1, h2, h3⟩ := arriba_specO A C
  have hle : A ⊔ C ≤ A ⇧ C := sup_le (u_iff.1 h2) (u_iff.1 h3)
  refine (eq_of_le_delta hle ?_).symm
  rw [← delta_eq (A ⇧ C), h1, MValO_eq]

/-- `B ⇩ D = B ⊓ D`. -/
theorem abajo_eq (B D : P) : B ⇩ D = B ⊓ D := by
  obtain ⟨h1, h2, h3⟩ := abajo_specO (mExiste_siempre B D)
  have hle : B ⇩ D ≤ B ⊓ D := le_inf (u_iff.1 h2) (u_iff.1 h3)
  refine eq_of_le_delta hle ?_
  rw [← delta_eq (B ⇩ D), h1, mVal_eq]

/-! ## Ax3O -/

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

instance (priority := 100) toAx3O : Ax3O P where
  ax3a A B _ hAB z hz := by
    rw [u_iff] at hAB
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 (delta_le hAB))
    obtain ⟨C, hC, -, hsup⟩ := ax3a_lema n A B hAB hn z hz
    exact ⟨C, hC, cong_iff.2 (by rw [arriba_eq, hsup])⟩
  ax3b A B _ hAB w hw := by
    rw [u_iff] at hAB
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hw.le)
    obtain ⟨D, hD, hAD, hX⟩ := ax3b_lema A B n
    refine ⟨D, by rw [delta_eq]; rw [delta_eq] at hn; omega, mExiste_siempre B D, ?_⟩
    rw [cong_iff, abajo_eq]
    exact le_antisymm (le_inf hAB hAD) (hX _ inf_le_left inf_le_right)

/-! ## Axioma modular y axioma de dirección -/

instance (priority := 100) toModularO : ModularO P where
  modular A B _ := by
    rw [MValO_eq, mVal_eq, delta_eq, delta_eq]
    have := modular A B
    omega

/-- `m(A,B)` es nivel de una dirección común (`C = D = A ⊓ B`). -/
theorem mVal_mem_dirSet (A B : P) : mVal A B ∈ dirSet A B :=
  ⟨A ⊓ B, A ⊓ B, u_iff.2 inf_le_left, u_iff.2 inf_le_right, paraleloO_refl _,
    (mVal_eq A B).symm⟩

theorem dComun_eq (A B : P) : dComun A B = mVal A B := by
  unfold dComun
  refine IsGreatest.csSup_eq ⟨mVal_mem_dirSet A B, fun z hz => ?_⟩
  obtain ⟨C, D, hCA, hDB, ⟨-, hc | ⟨hm, -⟩⟩, rfl⟩ := hz
  · obtain rfl := cong_iff.1 hc
    rw [mVal_eq, delta_eq]
    exact delta_le (le_inf (u_iff.1 hCA) (u_iff.1 hDB))
  · exact absurd (mExiste_siempre C D) hm

instance (priority := 100) toAxDireccion : AxDireccion P where
  existe A B := ⟨_, mVal_mem_dirSet A B⟩
  con_m A B _ := dComun_eq A B
  sin_m A B h := absurd (mExiste_siempre A B) h

/-- **Todo retículo graduado modular es modelo sin paralelas del sistema completo.** -/
theorem sistema_sin_paralelas :
    (Ax1 P ∧ Ax2O P ∧ Ax3O P ∧ ModularO P ∧ AxDireccion P) ∧ ∀ A B : P, mExiste A B :=
  ⟨⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩,
    mExiste_siempre⟩

end RedModular

end Dimz
