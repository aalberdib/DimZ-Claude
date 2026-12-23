import Dimz.Direccion
import Secciones.S17_19

/-!
# Tres resultados de las secciones 10 a 12 en todo modelo del sistema mínimo

* `coatomo_sobre`: todo `X` por debajo de `A` está debajo de un predecesor inmediato de `A`.
* `lema_corte`: si `L u A` y `δL < δA`, hay `B ∈ t_*(A)` con `L ⋢ B` y `∃ m(L,B)`.
* `tInf_infinito`: `|t_*(A)|_c ≥ ℵ₀` para todo `A` (haya o no pares sin `m`).
* `clase_sin_m`, `clase_completa`: `(A)_C` contiene `B ≇ A` si y solo si no `CuA`.
* `prop91b`: una función sobreyectiva que preserva y refleja `t` preserva y refleja `≅` y `u`.

Ningún enunciado supone niveles no negativos.
-/

namespace Dimz

namespace EstructuraConglomerado

open Conglomerado

variable {𝒞 : Type*} [EstructuraConglomerado 𝒞]

set_option warn.classDefReducibility false in
attribute [local instance] congSetoid

/-! ## Predecesores inmediatos -/

/-- Si `X u A` y `δX < δA`, hay `Y` con `X u Y` y `Y t A`. -/
theorem coatomo_sobre {X A : 𝒞} (hXA : X ≤ᵤ A) (hlt : δ X < δ A) :
    ∃ Y : 𝒞, δ Y = δ A - 1 ∧ X ≤ᵤ Y ∧ t Y A := by
  obtain ⟨hle, D, hDδ, hDX, hDA, hDt⟩ := hXA
  refine ⟨D (δ A - 1), hDδ _ (by omega) (by omega), ?_, ?_⟩
  · have hY : δ (D (δ A - 1)) = δ A - 1 := hDδ _ (by omega) (by omega)
    refine ⟨by omega, D, fun i h1 h2 => hDδ i h1 (by omega), hDX, ?_,
      fun i h1 h2 => hDt i h1 (by omega)⟩
    rw [hY]; exact cong_refl _
  · have h := hDt (δ A - 1) (by omega) (by omega)
    rw [show δ A - 1 + 1 = δ A by ring] at h
    exact hDA.t_izq h

/-- Si `X ≤ E`, `δE = δX + 1`, `C ≤ E` y no `CuX`, entonces `X ↑ C ≅ E`. -/
theorem arriba_cubre [Ax2O 𝒞] {X C E : 𝒞} (hXE : X ≤ᵤ E) (hδ : δ E = δ X + 1) (hCE : C ≤ᵤ E)
    (hCX : ¬ C ≤ᵤ X) : X ⇧ C ≅ₜ E := by
  have h1 : X ⇧ C ≤ᵤ E := prop34aO hXE hCE
  have h2 := obs3_1 h1
  have h3 := obs3_1 (prop29bO X C).1
  refine cong_of_le_nivel h1 ?_
  by_contra hne
  have hX : X ≅ₜ X ⇧ C := cong_of_le_nivel (prop29bO X C).1 (by omega)
  exact hCX (le_of_le_cong (prop29bO X C).2 hX.symm)

/-! ## Lema de corte -/

/-- **Lema de corte.** Si `L u A` y `δL < δA`, hay un predecesor inmediato `B` de `A` que no
contiene a `L` y que tiene una cota inferior común con `L`. Usa Ax3.a y el axioma de
dirección. -/
theorem lema_corte [Ax2O 𝒞] [Ax3O 𝒞] [AxDireccion 𝒞] {L A : 𝒞} (hLA : L ≤ᵤ A)
    (hlt : δ L < δ A) :
    ∃ B : 𝒞, δ B = δ A - 1 ∧ t B A ∧ ¬ L ≤ᵤ B ∧ mExiste L B := by
  obtain ⟨F, hFδ, hAF⟩ := Ax3O.ax3a L A hlt hLA (δ A - 2) (by omega)
  have hFA : F ≤ᵤ A := le_of_le_cong (prop29bO L F).2 hAF.symm
  -- Paso 1: un `F₂ ≤ A` de nivel `< δA` con `A u L ↑ F₂` y `∃ m(L, F₂)`.
  have paso : ∃ F₂ : 𝒞, F₂ ≤ᵤ A ∧ δ F₂ < δ A ∧ A ≤ᵤ L ⇧ F₂ ∧ mExiste L F₂ := by
    by_cases hm : mExiste L F
    · exact ⟨F, hFA, by omega, prop13b hAF, hm⟩
    · obtain ⟨X, Y, hXL, hYF, hXY, hXd⟩ := dComun_mem (AxDireccion.existe L F)
      have hδLF : δ (L ⇧ F) = δ A := hAF.1.symm
      have hsin := AxDireccion.sin_m L F hm
      rw [← (arriba_specO L F).1, hδLF] at hsin
      -- `X ⊑ L`, `Y ⊑ F`, `X ∥ Y`, `δX = d(L,F) = δL − 1`.
      have hmXF : ¬ mExiste F X := fun h => by
        obtain ⟨N, -, hNF, hNX⟩ := prop22aO h
        exact hm (prop22cO (prop15c hNX hXL) hNF)
      have hmem : δ X ∈ dirSet F X :=
        ⟨Y, X, hYF, prop15a X, paraleloO_symm hXY, hXY.1.symm⟩
      have hd1 : δ X ≤ dComun F X := le_csSup (bddAbove_dirSet F X) hmem
      have hd2 : dComun F X ≤ min (δ F) (δ X) := dComun_le ⟨_, hmem⟩
      have hsin2 := AxDireccion.sin_m F X hmXF
      have hδF2 : δ (F ⇧ X) = δ F + 1 := by
        rw [(arriba_specO F X).1, hsin2]
        have : dComun F X = δ X := le_antisymm (le_trans hd2 (min_le_right _ _)) hd1
        omega
      have hXA : X ≤ᵤ A := prop15c hXL hLA
      refine ⟨F ⇧ X, prop34aO hFA hXA, by omega, ?_, ?_⟩
      · have h1 : L ⇧ F ≤ᵤ L ⇧ (F ⇧ X) :=
          prop34aO (prop29bO L _).1 (prop15c (prop29bO F X).1 (prop29bO L _).2)
        exact le_of_cong_le hAF h1
      · exact prop22cO hXL (prop29bO F X).2
  obtain ⟨F₂, hF₂A, hF₂lt, hAL, hm₂⟩ := paso
  obtain ⟨B, hBδ, hF₂B, hBA⟩ := coatomo_sobre hF₂A hF₂lt
  refine ⟨B, hBδ, hBA, fun hLB => ?_, ?_⟩
  · have h := obs3_1 (prop15c hAL (prop34aO hLB hF₂B))
    omega
  · obtain ⟨N, -, hNL, hNF⟩ := prop22aO hm₂
    exact prop22cO hNL (prop15c hNF hF₂B)

/-! ## Proposición 113 en general -/

/-- **Proposición 113 en todo modelo** (con o sin pares sin `m`): `t_*(A)` tiene infinitas
clases de congruencia. Prueba: una cota inferior común `L_n` de `B_0, …, B_{n-1}` que baja
en cada paso, con `B_n` dado por el lema de corte. -/
theorem tInf_infinito [Ax2O 𝒞] [Ax3O 𝒞] [AxDireccion 𝒞] (A : 𝒞) :
    ∃ f : ℕ → 𝒞, (∀ n, f n ∈ tInf A) ∧ ∀ i j, f i ≅ₜ f j → i = j := by
  have hstep : ∀ L : 𝒞, ∃ B : 𝒞, δ L < δ A ∧ L ≤ᵤ A →
      δ B = δ A - 1 ∧ t B A ∧ ¬ L ≤ᵤ B ∧ mExiste L B := by
    intro L
    by_cases h : δ L < δ A ∧ L ≤ᵤ A
    · obtain ⟨B, hB⟩ := lema_corte h.2 h.1
      exact ⟨B, fun _ => hB⟩
    · exact ⟨L, fun h' => absurd h' h⟩
  choose nxt hnxt using hstep
  obtain ⟨L₀, hL₀, hL₀A⟩ := prop16b A (z := δ A - 1) (by omega)
  let Ls : ℕ → 𝒞 := fun n => Nat.rec L₀ (fun _ L => L ⇩ nxt L) n
  have hLs_succ : ∀ n, Ls (n + 1) = Ls n ⇩ nxt (Ls n) := fun _ => rfl
  have inv : ∀ n, δ (Ls n) < δ A ∧ Ls n ≤ᵤ A := by
    intro n
    induction n with
    | zero => exact ⟨show δ L₀ < δ A by omega, hL₀A⟩
    | succ n ih =>
      rw [hLs_succ]
      have hle := (prop30bO (hnxt (Ls n) ih).2.2.2).1
      exact ⟨lt_of_le_of_lt (obs3_1 hle) ih.1, prop15c hle ih.2⟩
  have spec : ∀ n, δ (nxt (Ls n)) = δ A - 1 ∧ t (nxt (Ls n)) A ∧ ¬ Ls n ≤ᵤ nxt (Ls n) ∧
      mExiste (Ls n) (nxt (Ls n)) := fun n => hnxt _ (inv n)
  have mono : ∀ n j, Ls (n + j) ≤ᵤ Ls n := by
    intro n j
    induction j with
    | zero => exact prop15a _
    | succ j ih =>
      rw [← add_assoc, hLs_succ]
      exact prop15c (prop30bO (spec _).2.2.2).1 ih
  have below : ∀ k m, k < m → Ls m ≤ᵤ nxt (Ls k) := by
    intro k m hkm
    obtain ⟨j, rfl⟩ : ∃ j, m = (k + 1) + j := ⟨m - (k + 1), by omega⟩
    refine prop15c (mono (k + 1) j) ?_
    rw [hLs_succ]
    exact (prop30bO (spec k).2.2.2).2
  have key : ∀ k m, k < m → ¬ nxt (Ls k) ≅ₜ nxt (Ls m) := fun k m hkm h =>
    (spec m).2.2.1 (le_of_le_cong (below k m hkm) h)
  refine ⟨fun n => nxt (Ls n), fun n => ⟨(spec n).1, (spec n).2.1⟩, fun i j h => ?_⟩
  rcases lt_trichotomy i j with hij | hij | hij
  · exact absurd h (key i j hij)
  · exact hij
  · exact absurd h.symm (key j i hij)

/-- Forma conjuntista: la imagen de `t_*(A)` en el cociente por `≅` es infinita. -/
theorem tInf_infinito_cociente [Ax2O 𝒞] [Ax3O 𝒞] [AxDireccion 𝒞] (A : 𝒞) :
    (Quotient.mk (congSetoid (𝒞 := 𝒞)) '' tInf A).Infinite := by
  obtain ⟨f, hf, hinj⟩ := tInf_infinito A
  refine Set.infinite_of_injective_forall_mem
    (f := fun n => Quotient.mk (congSetoid (𝒞 := 𝒞)) (f n)) (fun i j h => ?_) fun n => ?_
  · exact hinj i j (Quotient.exact h)
  · exact ⟨f n, hf n, rfl⟩

/-! ## Clases `(A)_C` sin `m(A,C)` -/

/-- **Proposición 73 sin `m`.** Si no existe `m(A,C)`, hay `B ∈ (A)_C` con `B ≇ A`. -/
theorem clase_sin_m [Ax2O 𝒞] [Ax3O 𝒞] [AxDireccion 𝒞] {A C : 𝒞}
    (hm : ¬ mExiste A C) : ∃ B ∈ claseE A C, ¬ B ≅ₜ A := by
  obtain ⟨hEδ, hAE, hCE⟩ := arriba_specO A C
  set E := A ⇧ C with hE
  have hCA : ¬ C ≤ᵤ A := fun h => hm (prop22cO h (prop15a C))
  have hlt : δ A < δ E := by
    rcases (obs3_1 hAE).lt_or_eq with h | h
    · exact h
    · exact absurd (le_of_le_cong hCE (cong_of_le_nivel hAE h).symm) hCA
  -- `F ∈ (A)_C` en cuanto `F ↑ C ≅ E`.
  have miembro : ∀ F : 𝒞, δ F = δ A → F ⇧ C ≅ₜ E → F ∈ claseE A C := fun F h1 h2 => ⟨h1, h2⟩
  rcases (show δ E = δ A + 1 ∨ δ A + 1 < δ E by omega) with hcub | hgr
  · -- `E` cubre a `A`: el lema de corte aplicado a `C u E`.
    have hClt : δ C < δ E := by
      rcases (obs3_1 hCE).lt_or_eq with h | h
      · exact h
      · exact absurd (prop22cO (prop15a A) (le_of_le_cong hAE (cong_of_le_nivel hCE h).symm)) hm
    obtain ⟨B, hBδ, hBE, hCB, hmCB⟩ := lema_corte hCE hClt
    have hBA : ¬ B ≅ₜ A := fun h => by
      obtain ⟨N, -, hNC, hNB⟩ := prop22aO hmCB
      exact hm (prop22cO (le_of_le_cong hNB h) hNC)
    exact ⟨B, miembro B (by omega) (arriba_cubre (prop13a hBE) (by omega) hCE hCB), hBA⟩
  · -- `δE > δA + 1`: se usa un `Q ⊑ C` paralelo a una parte de `A`.
    obtain ⟨X, Q, hXA, hQC, hXQ, hXd⟩ := dComun_mem (AxDireccion.existe A C)
    have hdle : dComun A C ≤ min (δ A) (δ C) := dComun_le (AxDireccion.existe A C)
    have hQδ : δ Q = dComun A C := by rw [← hXQ.1, hXd]
    have hmQA : ¬ mExiste Q A := fun h => by
      obtain ⟨N, -, hNQ, hNA⟩ := prop22aO h
      exact hm (prop22cO hNA (prop15c hNQ hQC))
    have hmem : δ Q ∈ dirSet Q A := ⟨Q, X, prop15a Q, hXA, paraleloO_symm hXQ, rfl⟩
    have hd1 : δ Q ≤ dComun Q A := le_csSup (bddAbove_dirSet Q A) hmem
    have hd2 : dComun Q A ≤ min (δ Q) (δ A) := dComun_le ⟨_, hmem⟩
    have hQA : δ (Q ⇧ A) = δ A + 1 := by
      rw [(arriba_specO Q A).1, AxDireccion.sin_m Q A hmQA]
      have : dComun Q A = δ Q := le_antisymm (le_trans hd2 (min_le_left _ _)) hd1
      omega
    have hQE : Q ≤ᵤ E := prop15c hQC hCE
    obtain ⟨F, hFδ, hEF⟩ := Ax3O.ax3a Q E (by omega) hQE (δ A) hlt
    have hFE : F ≤ᵤ E := le_of_le_cong (prop29bO Q F).2 hEF.symm
    have hFA : ¬ F ≅ₜ A := fun h => by
      have := (hEF.trans (arribaO_cong_der h)).1
      omega
    refine ⟨F, miembro F hFδ (prop15b (prop34aO hFE hCE) ?_), hFA⟩
    exact le_of_cong_le hEF
      (prop34aO (prop15c hQC (prop29bO F C).2) (prop29bO F C).1)

/-- **Clases `(A)_C`, caso completo.** `(A)_C` contiene un `B ≇ A` si y solo si no `CuA`
(con o sin `m(A,C)`). -/
theorem clase_completa [Ax2O 𝒞] [Ax3O 𝒞] [AxDireccion 𝒞] (A C : 𝒞) :
    (∃ B ∈ claseE A C, ¬ B ≅ₜ A) ↔ ¬ C ≤ᵤ A := by
  constructor
  · rintro ⟨B, hB, hBA⟩ hCA
    have h1 : B ∈ wInf A C (δ A) := by rw [← prop74d hCA]; exact hB
    rw [(prop79d A C).1 hCA] at h1
    exact hBA h1
  · intro hCA
    by_cases hm : mExiste A C
    · exact prop73_corregida hm hCA
    · exact clase_sin_m hm

end EstructuraConglomerado

end Dimz

/-! ## Proposición 91.b -/

namespace Dimz

namespace EstructuraConglomerado

open Conglomerado

variable {𝒞 𝒜 : Type*} [EstructuraConglomerado 𝒞] [EstructuraConglomerado 𝒜]

/-- **Proposición 91.b, congruencia.** Si `φ : 𝒞 → 𝒜` es sobreyectiva y `AtB ⟺ φA t' φB`,
entonces `A ≅ B ⟺ φA ≅ φB`. No usa axiomas de conglomerado. -/
theorem prop91b_cong (φ : 𝒞 → 𝒜) (hs : Function.Surjective φ)
    (ht : ∀ A B : 𝒞, t A B ↔ t (φ A) (φ B)) (A B : 𝒞) : A ≅ₜ B ↔ φ A ≅ₜ φ B := by
  rw [cong_iff_sin_nivel, cong_iff_sin_nivel]
  constructor
  · rintro ⟨-, h⟩
    obtain ⟨C, -, hCA⟩ := (D1 A).2
    have hCB := (h C).1 hCA
    refine ⟨?_, fun X => ?_⟩
    · have h1 := D0 _ _ ((ht C A).1 hCA)
      have h2 := D0 _ _ ((ht C B).1 hCB)
      omega
    · obtain ⟨Z, rfl⟩ := hs X
      rw [← ht, ← ht]
      exact h Z
  · rintro ⟨-, h⟩
    have h' : ∀ Z : 𝒞, t Z A ↔ t Z B := fun Z => by rw [ht, ht]; exact h (φ Z)
    obtain ⟨C, -, hCA⟩ := (D1 A).2
    have h1 := D0 _ _ hCA
    have h2 := D0 _ _ ((h' C).1 hCA)
    exact ⟨by omega, h'⟩

/-- **Proposición 91.b, relación `u`.** Con las mismas hipótesis, `AuB ⟺ φA u' φB`. -/
theorem prop91b_u (φ : 𝒞 → 𝒜) (hs : Function.Surjective φ)
    (ht : ∀ A B : 𝒞, t A B ↔ t (φ A) (φ B)) (A B : 𝒞) : A ≤ᵤ B ↔ φ A ≤ᵤ φ B := by
  constructor
  · rintro ⟨hle, D, hDδ, hDA, hDB, hDt⟩
    have hcad : ∀ n : ℕ, δ A + n ≤ δ B → φ (D (δ A)) ≤ᵤ φ (D (δ A + n)) := by
      intro n
      induction n with
      | zero => intro _; simpa using prop15a _
      | succ n ih =>
        intro hn
        have hs' := hDt (δ A + n) (by omega) (by push_cast at hn; omega)
        have := prop15c (ih (by push_cast at hn; omega)) (prop13a ((ht _ _).1 hs'))
        simpa [add_assoc] using this
    have hA := (prop91b_cong φ hs ht _ _).1 hDA
    have hB := (prop91b_cong φ hs ht _ _).1 hDB
    have h := hcad (δ B - δ A).toNat (by omega)
    rw [show δ A + ((δ B - δ A).toNat : ℤ) = δ B by omega] at h
    exact prop14b (prop14a h hA) hB
  · rintro ⟨hle, E, hEδ, hEA, hEB, hEt⟩
    choose P hP using fun j => hs (E j)
    have hPt : ∀ j, δ (φ A) ≤ j → j < δ (φ B) → t (P j) (P (j + 1)) := fun j h1 h2 => by
      rw [ht, hP, hP]; exact hEt j h1 h2
    have hA : P (δ (φ A)) ≅ₜ A := (prop91b_cong φ hs ht _ _).2 (by rw [hP]; exact hEA)
    have hB : P (δ (φ B)) ≅ₜ B := (prop91b_cong φ hs ht _ _).2 (by rw [hP]; exact hEB)
    have hcad : ∀ n : ℕ, δ (φ A) + n ≤ δ (φ B) → A ≤ᵤ P (δ (φ A) + n) := by
      intro n
      induction n with
      | zero => intro _; simpa using prop13b hA.symm
      | succ n ih =>
        intro hn
        have hs' := hPt (δ (φ A) + n) (by omega) (by push_cast at hn; omega)
        have := prop15c (ih (by push_cast at hn; omega)) (prop13a hs')
        simpa [add_assoc] using this
    have h := hcad (δ (φ B) - δ (φ A)).toNat (by omega)
    rw [show δ (φ A) + ((δ (φ B) - δ (φ A)).toNat : ℤ) = δ (φ B) by omega] at h
    exact prop14b h hB

end EstructuraConglomerado

end Dimz
