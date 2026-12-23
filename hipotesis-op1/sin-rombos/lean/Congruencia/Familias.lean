import Dimz.Ax45

/-!
# Familias finitas: asociatividad, ínfimo iterado y fórmulas de cadena (opción 1)

Las familias se indexan por `A : ℕ → 𝒞` y se consideran los índices `0, …, n` (equivale a
`Fin (n+1) → 𝒞`). Se definen

* el supremo iterado `supIt A`: `S 0 = A 0`, `S (k+1) = S k ⇧ A (k+1)`;
* el ínfimo iterado `infIt A`: `I 0 = A 0`, `I (k+1) = I k ⇩ A (k+1)`.

Resultados:

* asociatividad del supremo (Ax2O) y del ínfimo con cota inferior común;
* condición de asociatividad general: los ínfimos parciales existen ⟺ hay cota inferior común;
* `S n` e `I n` son el supremo y el ínfimo de la familia;
* fórmula de cadena con el ínfimo ideal `μ`, sin hipótesis sobre la familia
  (Ax2O, Ax4 modular, Ax5 dirección);
* fórmula de cadena del ínfimo iterado y teorema de incidencia, con cota inferior común
  (Ax2O, Ax4 modular).
-/

namespace Dimz

namespace Congruencia

open Conglomerado EstructuraConglomerado

variable {𝒞 : Type*} [EstructuraConglomerado 𝒞]

/-! ## Asociatividad para tres objetos -/

/-- **Asociatividad del supremo**: `(A ⇧ B) ⇧ C ≅ A ⇧ (B ⇧ C)`. Usa solo Ax2O. -/
theorem sup_assoc [Ax2O 𝒞] (A B C : 𝒞) : (A ⇧ B) ⇧ C ≅ₜ A ⇧ (B ⇧ C) := by
  obtain ⟨hA1, hB1⟩ := prop29bO A B
  obtain ⟨hAB1, hC1⟩ := prop29bO (A ⇧ B) C
  obtain ⟨hB2, hC2⟩ := prop29bO B C
  obtain ⟨hA2, hBC2⟩ := prop29bO A (B ⇧ C)
  refine prop15b ?_ ?_
  · exact prop34aO (prop34aO hA2 (prop15c hB2 hBC2)) (prop15c hC2 hBC2)
  · exact prop34aO (prop15c hA1 hAB1) (prop34aO (prop15c hB1 hAB1) hC1)

/-- **Asociatividad del ínfimo con cota inferior común**: si `L ≤ᵤ A, B, C`, existen todos los
ínfimos parciales y `(A ⇩ B) ⇩ C ≅ A ⇩ (B ⇩ C)`. Usa Ax2O (solo su parte a). -/
theorem inf_assoc [Ax2OriginalO 𝒞] {A B C L : 𝒞} (hA : L ≤ᵤ A) (hB : L ≤ᵤ B) (hC : L ≤ᵤ C) :
    mExiste A B ∧ mExiste (A ⇩ B) C ∧ mExiste B C ∧ mExiste A (B ⇩ C) ∧
      (A ⇩ B) ⇩ C ≅ₜ A ⇩ (B ⇩ C) := by
  have hAB : mExiste A B := prop22cO hA hB
  have hBC : mExiste B C := prop22cO hB hC
  have hLAB : L ≤ᵤ A ⇩ B := prop34bO hAB hA hB
  have hLBC : L ≤ᵤ B ⇩ C := prop34bO hBC hB hC
  have hABC : mExiste (A ⇩ B) C := prop22cO hLAB hC
  have hABC' : mExiste A (B ⇩ C) := prop22cO hA hLBC
  refine ⟨hAB, hABC, hBC, hABC', prop15b ?_ ?_⟩
  · obtain ⟨h1, h2⟩ := prop30bO hABC
    obtain ⟨h3, h4⟩ := prop30bO hAB
    exact prop34bO hABC' (prop15c h1 h3) (prop34bO hBC (prop15c h1 h4) h2)
  · obtain ⟨h1, h2⟩ := prop30bO hABC'
    obtain ⟨h3, h4⟩ := prop30bO hBC
    exact prop34bO hABC (prop34bO hAB h1 (prop15c h2 h3)) (prop15c h2 h4)

/-! ## Supremo e ínfimo iterados -/

/-- Supremo iterado: `S 0 = A 0`, `S (k+1) = S k ⇧ A (k+1)`. -/
noncomputable def supIt [Ax2O 𝒞] (A : ℕ → 𝒞) : ℕ → 𝒞
  | 0 => A 0
  | k + 1 => supIt A k ⇧ A (k + 1)

/-- Ínfimo iterado: `I 0 = A 0`, `I (k+1) = I k ⇩ A (k+1)` (el ínfimo de la definición se
toma solo cuando existe `m`). -/
noncomputable def infIt (A : ℕ → 𝒞) : ℕ → 𝒞
  | 0 => A 0
  | k + 1 => infIt A k ⇩ A (k + 1)

/-- Cada `A i` (`i ≤ k`) está debajo de `S k`. -/
theorem le_supIt [Ax2O 𝒞] (A : ℕ → 𝒞) : ∀ k i, i ≤ k → A i ≤ᵤ supIt A k := by
  intro k
  induction k with
  | zero => intro i hi; rw [Nat.le_zero.1 hi]; exact prop15a _
  | succ k ih =>
    intro i hi
    obtain ⟨h1, h2⟩ := prop29bO (supIt A k) (A (k + 1))
    rcases Nat.lt_or_ge i (k + 1) with h | h
    · exact prop15c (ih i (by omega)) h1
    · rw [show i = k + 1 by omega]; exact h2

/-- `S k` está debajo de toda cota superior común de `A 0, …, A k`. -/
theorem supIt_le [Ax2O 𝒞] (A : ℕ → 𝒞) {X : 𝒞} :
    ∀ k, (∀ i ≤ k, A i ≤ᵤ X) → supIt A k ≤ᵤ X := by
  intro k
  induction k with
  | zero => intro h; exact h 0 le_rfl
  | succ k ih =>
    intro h
    exact prop34aO (ih fun i hi => h i (by omega)) (h (k + 1) le_rfl)

/-- `S n` es el supremo de la familia: `S n ≤ᵤ X ⟺ A i ≤ᵤ X` para todo `i ≤ n`. -/
theorem supIt_le_iff [Ax2O 𝒞] (A : ℕ → 𝒞) (n : ℕ) (X : 𝒞) :
    supIt A n ≤ᵤ X ↔ ∀ i ≤ n, A i ≤ᵤ X :=
  ⟨fun h i hi => prop15c (le_supIt A n i hi) h, supIt_le A n⟩

/-- Con una cota inferior común `L` de `A 0, …, A k`, existen los ínfimos parciales, `I k` está
debajo de cada `A i` y `L ≤ᵤ I k`. -/
theorem infIt_spec [Ax2OriginalO 𝒞] (A : ℕ → 𝒞) {L : 𝒞} :
    ∀ k, (∀ i ≤ k, L ≤ᵤ A i) →
      (∀ j < k, mExiste (infIt A j) (A (j + 1))) ∧ (∀ i ≤ k, infIt A k ≤ᵤ A i) ∧
        L ≤ᵤ infIt A k := by
  intro k
  induction k with
  | zero =>
    intro h
    refine ⟨fun j hj => absurd hj (Nat.not_lt_zero _), fun i hi => ?_, h 0 le_rfl⟩
    rw [Nat.le_zero.1 hi]; exact prop15a _
  | succ k ih =>
    intro h
    obtain ⟨hm, hle, hL⟩ := ih fun i hi => h i (by omega)
    have hLk1 := h (k + 1) le_rfl
    have hmk : mExiste (infIt A k) (A (k + 1)) := prop22cO hL hLk1
    obtain ⟨h1, h2⟩ := prop30bO hmk
    refine ⟨fun j hj => ?_, fun i hi => ?_, prop34bO hmk hL hLk1⟩
    · rcases Nat.lt_or_ge j k with hjk | hjk
      · exact hm j hjk
      · rw [show j = k by omega]; exact hmk
    · rcases Nat.lt_or_ge i (k + 1) with hik | hik
      · exact prop15c h1 (hle i (by omega))
      · rw [show i = k + 1 by omega]; exact h2

/-- Si existen los ínfimos parciales hasta `k`, entonces `I k ≤ᵤ A i` para todo `i ≤ k`. -/
theorem infIt_le [Ax2OriginalO 𝒞] (A : ℕ → 𝒞) :
    ∀ k, (∀ j < k, mExiste (infIt A j) (A (j + 1))) → ∀ i ≤ k, infIt A k ≤ᵤ A i := by
  intro k
  induction k with
  | zero => intro _ i hi; rw [Nat.le_zero.1 hi]; exact prop15a _
  | succ k ih =>
    intro hm i hi
    have hmk := hm k (by omega)
    obtain ⟨h1, h2⟩ := prop30bO hmk
    rcases Nat.lt_or_ge i (k + 1) with hik | hik
    · exact prop15c h1 (ih (fun j hj => hm j (by omega)) i (by omega))
    · rw [show i = k + 1 by omega]; exact h2

/-- **Condición de asociatividad general.** Para la familia `A 0, …, A n`: todos los ínfimos
parciales `m(I k, A (k+1))` (`k < n`) existen si y solo si la familia tiene una cota inferior
común. Usa Ax2O (parte a). -/
theorem cag_iff_cota [Ax2OriginalO 𝒞] (A : ℕ → 𝒞) (n : ℕ) :
    (∀ k < n, mExiste (infIt A k) (A (k + 1))) ↔ ∃ L : 𝒞, ∀ i ≤ n, L ≤ᵤ A i := by
  constructor
  · intro hm
    exact ⟨infIt A n, infIt_le A n hm⟩
  · rintro ⟨L, hL⟩
    exact (infIt_spec A n hL).1

/-- Con cota inferior común, `I n` es el ínfimo de la familia:
`X ≤ᵤ I n ⟺ X ≤ᵤ A i` para todo `i ≤ n`. -/
theorem le_infIt_iff [Ax2OriginalO 𝒞] (A : ℕ → 𝒞) {n : ℕ} (hc : ∃ L : 𝒞, ∀ i ≤ n, L ≤ᵤ A i)
    (X : 𝒞) : X ≤ᵤ infIt A n ↔ ∀ i ≤ n, X ≤ᵤ A i := by
  obtain ⟨L, hL⟩ := hc
  refine ⟨fun h i hi => prop15c h ((infIt_spec A n hL).2.1 i hi),
    fun h => (infIt_spec A n h).2.2⟩

/-! ## Fórmulas de cadena -/

/-- **Fórmula de cadena con `μ`**, sin hipótesis sobre la familia:
`δ(S n) = Σ_{i ≤ n} δ(A i) − Σ_{k < n} μ(S k, A (k+1))`, donde `μ` es el ínfimo ideal.
Usa Ax2O, Ax4 (modular) y Ax5 (dirección), es decir, el sistema mínimo. -/
theorem cadena_sup_mu [Ax2O 𝒞] [ModularO 𝒞] [AxDireccion 𝒞] (A : ℕ → 𝒞) (n : ℕ) :
    δ (supIt A n) = ∑ i ∈ Finset.range (n + 1), δ (A i) -
      ∑ k ∈ Finset.range n, infimoIdeal (supIt A k) (A (k + 1)) := by
  induction n with
  | zero => simp [supIt]
  | succ n ih =>
    rw [Finset.sum_range_succ (fun i => δ (A i)) (n + 1),
      Finset.sum_range_succ (fun k => infimoIdeal (supIt A k) (A (k + 1))) n]
    show δ (supIt A n ⇧ A (n + 1)) = _
    rw [(arriba_specO _ _).1, MValO_formula_mu]
    linarith

/-- Paso modular del ínfimo iterado: si existe `m(X,Y)`, `δ(X ⇩ Y) = δX + δY − δ(X ⇧ Y)`. -/
theorem paso_modular [Ax2O 𝒞] [ModularO 𝒞] {X Y : 𝒞} (h : mExiste X Y) :
    δ (X ⇩ Y) = δ X + δ Y - δ (X ⇧ Y) := by
  rw [formula_modularO h]; ring

/-- **Fórmula de cadena del ínfimo iterado** con cota inferior común:
`δ(I n) = Σ_{i ≤ n} δ(A i) − Σ_{k < n} δ(I k ⇧ A (k+1))`. Usa Ax2O y Ax4 (modular). -/
theorem cadena_inf [Ax2O 𝒞] [ModularO 𝒞] (A : ℕ → 𝒞) (n : ℕ)
    (hc : ∃ L : 𝒞, ∀ i ≤ n, L ≤ᵤ A i) :
    δ (infIt A n) = ∑ i ∈ Finset.range (n + 1), δ (A i) -
      ∑ k ∈ Finset.range n, δ (infIt A k ⇧ A (k + 1)) := by
  have hm := (cag_iff_cota A n).2 hc
  clear hc
  induction n with
  | zero => simp [infIt]
  | succ n ih =>
    have ih' := ih fun k hk => hm k (by omega)
    rw [Finset.sum_range_succ (fun i => δ (A i)) (n + 1),
      Finset.sum_range_succ (fun k => δ (infIt A k ⇧ A (k + 1))) n]
    show δ (infIt A n ⇩ A (n + 1)) = _
    rw [paso_modular (hm n (by omega))]
    linarith

/-- **Fórmula de cadena del supremo con cota inferior común** (sin Ax5): los ínfimos
`S k ⇩ A (k+1)` existen y `δ(S n) = Σ_{i ≤ n} δ(A i) − Σ_{k < n} δ(S k ⇩ A (k+1))`.
Usa Ax2O y Ax4 (modular). -/
theorem cadena_sup_cota [Ax2O 𝒞] [ModularO 𝒞] (A : ℕ → 𝒞) (n : ℕ)
    (hc : ∃ L : 𝒞, ∀ i ≤ n, L ≤ᵤ A i) :
    (∀ k < n, mExiste (supIt A k) (A (k + 1))) ∧
      δ (supIt A n) = ∑ i ∈ Finset.range (n + 1), δ (A i) -
        ∑ k ∈ Finset.range n, δ (supIt A k ⇩ A (k + 1)) := by
  obtain ⟨L, hL⟩ := hc
  have hm : ∀ k < n, mExiste (supIt A k) (A (k + 1)) := fun k hk =>
    prop22cO (prop15c (hL 0 (by omega)) (le_supIt A k 0 (by omega))) (hL (k + 1) (by omega))
  refine ⟨hm, ?_⟩
  clear hL
  induction n with
  | zero => simp [supIt]
  | succ n ih =>
    have ih' := ih fun k hk => hm k (by omega)
    rw [Finset.sum_range_succ (fun i => δ (A i)) (n + 1),
      Finset.sum_range_succ (fun k => δ (supIt A k ⇩ A (k + 1))) n]
    show δ (supIt A n ⇧ A (n + 1)) = _
    rw [formula_modularO (hm n (by omega))]
    linarith

/-- **Teorema de incidencia.** Con cota inferior común:
`δ(S n) − δ(I n) = Σ_{k < n} (δ(I k ⇧ A (k+1)) − δ(S k ⇩ A (k+1)))`.
Usa Ax2O y Ax4 (modular). -/
theorem incidencia [Ax2O 𝒞] [ModularO 𝒞] (A : ℕ → 𝒞) (n : ℕ)
    (hc : ∃ L : 𝒞, ∀ i ≤ n, L ≤ᵤ A i) :
    δ (supIt A n) - δ (infIt A n) =
      ∑ k ∈ Finset.range n, (δ (infIt A k ⇧ A (k + 1)) - δ (supIt A k ⇩ A (k + 1))) := by
  rw [(cadena_sup_cota A n hc).2, cadena_inf A n hc, Finset.sum_sub_distrib]
  ring

/-- Forma de la incidencia con `μ` (añadiendo Ax5): con cota inferior común,
`μ(S k, A (k+1)) = δ(S k ⇩ A (k+1))`, de modo que las dos fórmulas de cadena del supremo
coinciden. -/
theorem mu_eq_inf_cadena [AxDireccion 𝒞] [Ax2O 𝒞] (A : ℕ → 𝒞) (n : ℕ)
    (hc : ∃ L : 𝒞, ∀ i ≤ n, L ≤ᵤ A i) :
    ∀ k < n, infimoIdeal (supIt A k) (A (k + 1)) = δ (supIt A k ⇩ A (k + 1)) := by
  obtain ⟨L, hL⟩ := hc
  intro k hk
  have hm : mExiste (supIt A k) (A (k + 1)) :=
    prop22cO (prop15c (hL 0 (by omega)) (le_supIt A k 0 (by omega))) (hL (k + 1) (by omega))
  rw [infimoIdeal_de_m hm, (abajo_specO hm).1]

end Congruencia

end Dimz
