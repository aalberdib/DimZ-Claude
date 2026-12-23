import Orden.Lineal

/-!
# Todos los contraejemplos y modelos valen en todo nivel, también negativo

* En `ℤ³` (Canedo) la traslación `tr k (a, b, c) = (a + k, b, c)` es un automorfismo del orden con
  `v (tr k x) = v x + k`. Lleva pares pivotales a pares pivotales y pivotes a pivotes, así que cada
  contraejemplo de `Orden/Contraejemplos.lean` aparece sobre fondos de **cualquier** nivel `k ∈ ℤ`.
* En `Lin K` el pivote infinito y el orden fuerte se construyen sobre el fondo `S n`, de nivel `n`
  arbitrario en `ℤ`.
* `ax4_con_minimo c`: el ejemplo de rayo con mínimo vale con cualquier mínimo `c ∈ ℚ`.
-/

set_option linter.unusedSectionVars false

namespace Orden

open Resto Resto.Valuado

/-! ## Traslación en `ℤ³` -/

/-- Traslación de la primera coordenada por `k`. -/
def tr (k : ℤ) (x : Z3) : Z3 := (x.1 + k, x.2.1, x.2.2)

theorem tr_le_iff (k : ℤ) (x y : Z3) : tr k x ≤ tr k y ↔ x ≤ y := by
  obtain ⟨a, b, c⟩ := x; obtain ⟨d, e, f⟩ := y
  simp only [tr, le_Z3]; omega

theorem tr_sup (k : ℤ) (x y : Z3) : tr k (x ⊔ y) = tr k x ⊔ tr k y := by
  obtain ⟨a, b, c⟩ := x; obtain ⟨d, e, f⟩ := y
  simp only [tr, Prod.mk_sup_mk, Prod.mk.injEq, and_true]
  exact (max_add_add_right a d k).symm

theorem tr_inf (k : ℤ) (x y : Z3) : tr k (x ⊓ y) = tr k x ⊓ tr k y := by
  obtain ⟨a, b, c⟩ := x; obtain ⟨d, e, f⟩ := y
  simp only [tr, Prod.mk_inf_mk, Prod.mk.injEq, and_true]
  exact (min_add_add_right a d k).symm

theorem v_tr (k : ℤ) (x : Z3) : v (tr k x) = v x + k := by
  obtain ⟨a, b, c⟩ := x; simp only [tr, v_Z3]; ring

theorem tr_inj (k : ℤ) : Function.Injective (tr k) := by
  rintro ⟨a, b, c⟩ ⟨d, e, f⟩ h
  simp only [tr, Prod.mk.injEq] at h ⊢; omega

theorem tr_surj (k : ℤ) (y : Z3) : ∃ x, tr k x = y :=
  ⟨tr (-k) y, by obtain ⟨a, b, c⟩ := y; simp [tr]⟩

theorem parPivotal_tr (k : ℤ) {A R : Z3} : ParPivotal (tr k A) (tr k R) ↔ ParPivotal A R := by
  simp only [ParPivotal, ← tr_sup, v_tr]; omega

theorem mem_pivDer_tr (k : ℤ) {A R B : Z3} :
    tr k B ∈ PivDer (tr k A) (tr k R) ↔ B ∈ PivDer A R := by
  simp only [PivDer, Set.mem_ofPred_eq, tr_le_iff, ← tr_sup, v_tr]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, by omega, by omega⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, by omega, by omega⟩

theorem pivDer_tr (k : ℤ) (A R : Z3) : PivDer (tr k A) (tr k R) = tr k '' PivDer A R := by
  ext y
  obtain ⟨x, rfl⟩ := tr_surj k y
  rw [mem_pivDer_tr, (tr_inj k).mem_set_image]

theorem acotada1_tr (k : ℤ) {A B C : Z3} :
    Acotada1 (tr k A) (tr k B) (tr k C) ↔ Acotada1 A B C := by
  simp only [Acotada1, (tr_inj k).ne_iff, ← tr_inf, v_tr]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩; exact ⟨h1, h2, h3, by omega, by omega, by omega⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩; exact ⟨h1, h2, h3, by omega, by omega, by omega⟩

/-! ## Contraejemplos en todo nivel -/

/-- **«No vacuidad» falla sobre fondos de todo nivel `k`**: `A = tr k (0,1,0)` tiene nivel `k + 1`
y el 1-pivote derecho de `(A, tr k (2,0,0))` es un solo punto. -/
theorem no_vacuidad_todo_nivel (k : ℤ) :
    v (tr k (0, 1, 0)) = k + 1 ∧ v (tr k (0, 1, 0) ⊓ tr k (2, 0, 0)) = k ∧
    ParPivotal (tr k (0, 1, 0)) (tr k (2, 0, 0)) ∧
      PivDer (tr k (0, 1, 0)) (tr k (2, 0, 0)) = {tr k (1, 0, 0)} ∧
      ¬ ∃ B ∈ PivDer (tr k (0, 1, 0)) (tr k (2, 0, 0)),
        ∃ C ∈ PivDer (tr k (0, 1, 0)) (tr k (2, 0, 0)), B ≠ C := by
  obtain ⟨hp, hS, -⟩ := no_vacuidad_falla
  have hS' : PivDer (tr k (0, 1, 0)) (tr k (2, 0, 0)) = {tr k (1, 0, 0)} := by
    rw [pivDer_tr, hS, Set.image_singleton]
  refine ⟨by rw [v_tr]; linarith [show v ((0, 1, 0) : Z3) = 1 from by decide],
    by rw [← tr_inf, v_tr]; linarith [show v (((0, 1, 0) : Z3) ⊓ (2, 0, 0)) = 0 from by decide], (parPivotal_tr k).2 hp, hS', ?_⟩
  rintro ⟨B, hB, C, hC, hne⟩
  rw [hS'] at hB hC
  exact hne (hB.trans hC.symm)

/-- **Pivote de dos puntos en todo nivel**: todo rayo con Ax4 (a) es constante en él. -/
theorem pivote_dos_todo_nivel (k : ℤ) (r : Z3 → Set Z3)
    (hr : EsRayo (PivDer (tr k (0, 0, 1)) (tr k (1, 1, 0))) r)
    (h4 : Ax4a (PivDer (tr k (0, 0, 1)) (tr k (1, 1, 0))) r) :
    v (tr k (0, 0, 1) ⊓ tr k (1, 1, 0)) = k ∧ r (tr k (1, 0, 0)) = r (tr k (0, 1, 0)) := by
  obtain ⟨hp, hS⟩ := pivote_dos_puntos
  refine ⟨by rw [← tr_inf, v_tr]; linarith [show v (((0, 0, 1) : Z3) ⊓ (1, 1, 0)) = 0 from by decide], ?_⟩
  have hmem : ∀ D, D ∈ PivDer (tr k (0, 0, 1)) (tr k (1, 1, 0)) ↔
      D = tr k (1, 0, 0) ∨ D = tr k (0, 1, 0) := by
    intro D
    obtain ⟨x, rfl⟩ := tr_surj k D
    rw [mem_pivDer_tr, hS, (tr_inj k).eq_iff, (tr_inj k).eq_iff]
  exact rayo_trivial_dos hr ((hmem _).2 (Or.inl rfl)) ((hmem _).2 (Or.inr rfl))
    (fun D hD => (hmem D).1 hD) h4

/-- **II.3 de la versión con rayos falla en todo nivel `k`**: tres puntos de nivel `k` sin pivote común. -/
theorem II3_todo_nivel (k : ℤ) :
    let A := tr k (1, 0, -1); let B := tr k (0, 1, -1); let C := tr k (1, 1, -2)
    v A = k ∧ v B = k ∧ v C = k ∧ A ≠ B ∧ A ≠ C ∧ B ≠ C ∧ v (A ⊔ B ⊔ C) = k + 1 ∧
      ¬ ∃ P R : Z3, ParPivotal P R ∧ A ∈ PivDer P R ∧ B ∈ PivDer P R ∧ C ∈ PivDer P R := by
  intro A B C
  have hsup : v (A ⊔ B ⊔ C) = k + 1 := by
    have h0 : v (((1, 0, -1) : Z3) ⊔ (0, 1, -1) ⊔ (1, 1, -2)) = 1 := by decide
    simp only [A, B, C, ← tr_sup, v_tr]; linarith
  refine ⟨by simp only [A, v_tr]; linarith [show v ((1, 0, -1) : Z3) = 0 from by decide],
    by simp only [B, v_tr]; linarith [show v ((0, 1, -1) : Z3) = 0 from by decide],
    by simp only [C, v_tr]; linarith [show v ((1, 1, -2) : Z3) = 0 from by decide], (tr_inj k).ne (by decide), (tr_inj k).ne (by decide),
    (tr_inj k).ne (by decide), hsup, ?_⟩
  rintro ⟨P, R, hp, hA, hB, hC⟩
  have hle : P ⊓ R ≤ A ⊓ B ⊓ C :=
    le_inf (le_inf ((mem_pivDer_iff hp).1 hA).1 ((mem_pivDer_iff hp).1 hB).1)
      ((mem_pivDer_iff hp).1 hC).1
  have h1 := v_mono hle
  have h2 := v_fondo hp
  have h3 := hA.2.1
  have e : v (A ⊓ B ⊓ C) = k - 2 := by
    simp only [A, B, C, ← tr_inf, v_tr]
    linarith [show v (((1, 0, -1) : Z3) ⊓ (0, 1, -1) ⊓ (1, 1, -2)) = -2 from by decide]
  have e' : v A = k := by simp only [A, v_tr]; linarith [show v ((1, 0, -1) : Z3) = 0 from by decide]
  omega

/-- **La Prop. II.3 de la versión con rayos falla para toda elección de rayos, con testigos en todo nivel.** -/
theorem II3_falla_todo_nivel (ρ : Rayos Z3) (k : ℤ) :
    ∃ A B C : Z3, v A = k ∧ A ≠ B ∧ A ≠ C ∧ B ≠ C ∧ v B = v A ∧ v C = v A ∧
      v (A ⊔ B ⊔ C) = v A + 1 ∧ ¬ (Entre ρ A B C ∨ Entre ρ B A C ∨ Entre ρ C A B) := by
  obtain ⟨hvA, hvB, hvC, hAB, hAC, hBC, hv, hno⟩ := II3_todo_nivel k
  refine ⟨_, _, _, hvA, hAB, hAC, hBC, by rw [hvA, hvB], by rw [hvA, hvC],
    by rw [hv, hvA], ?_⟩
  rintro (⟨P, R, hp, h1, h2, h3, -⟩ | ⟨P, R, hp, h1, h2, h3, -⟩ | ⟨P, R, hp, h1, h2, h3, -⟩)
  · exact hno ⟨P, R, hp, h1, h2, h3⟩
  · exact hno ⟨P, R, hp, h2, h1, h3⟩
  · exact hno ⟨P, R, hp, h2, h3, h1⟩

/-- **El paso de la prueba de II.2 falla en todo nivel.** -/
theorem II2_paso_todo_nivel (k : ℤ) :
    v (tr k (1, -1, 1)) = k + 1 ∧
    ParPivotal (tr k (1, -1, 1)) (tr k (1, 0, 0) ⊔ tr k (0, 1, 0)) ∧
      tr k (0, 1, 0) ∉ PivDer (tr k (1, -1, 1)) (tr k (1, 0, 0) ⊔ tr k (0, 1, 0)) := by
  obtain ⟨hp, hn⟩ := II2_paso_falla
  rw [← tr_sup]
  exact ⟨by rw [v_tr]; linarith [show v ((1, -1, 1) : Z3) = 1 from by decide],
    (parPivotal_tr k).2 hp, fun h => hn ((mem_pivDer_tr k).1 h)⟩

/-- **Con rayos constantes valen Ax4 y Ax5 de la versión con rayos y falla II.2, con testigos en todo nivel.** -/
theorem constante_no_II2_todo_nivel (k : ℤ) :
    v (tr k (0, 1, 0)) = k + 1 ∧ ¬ HilbertII2 (ρ₀ : Rayos Z3) := by
  obtain ⟨hp, hB, hC, -, -⟩ := ejemplo_Z3
  exact ⟨by rw [v_tr]; linarith [show v ((0, 1, 0) : Z3) = 1 from by decide], constante_no_II2 ((parPivotal_tr k).2 hp)
    ((mem_pivDer_tr k).2 hB) ((mem_pivDer_tr k).2 hC) ((tr_inj k).ne (by decide))⟩

/-- **Ax4 (a), (b) con mínimo, con cualquier mínimo `c ∈ ℚ` (también negativo).** -/
theorem ax4_con_minimo (c : ℚ) :
    let S : Set ℚ := Set.Ici c
    EsRayo S (rayoArriba S) ∧ Ax4a S (rayoArriba S) ∧ Ax4b S (rayoArriba S) ∧
      ¬ ∃ B, EntreR S (rayoArriba S) c (c + 1) B := by
  intro S
  have hS0 : c ∈ S := Set.mem_Ici.2 le_rfl
  have hS1 : c + 1 ∈ S := Set.mem_Ici.2 (by linarith)
  refine ⟨rayoArriba_es ℚ S, ?_, ?_, ?_⟩
  · intro B hB C hC h
    rw [menor_arriba_iff hB hC] at h
    have hm : (B + C) / 2 ∈ S := Set.mem_Ici.2 (by
      have := Set.mem_Ici.1 hB; have := Set.mem_Ici.1 hC; linarith)
    exact ⟨(B + C) / 2, hm, (menor_arriba_iff hB hm).2 (by linarith),
      (menor_arriba_iff hm hC).2 (by linarith)⟩
  · intro B hB C hC h
    refine ⟨C + 1, ⟨Set.mem_Ici.2 (by have := Set.mem_Ici.1 hC; linarith), by linarith⟩, ?_⟩
    intro e; linarith
  · rintro ⟨B, -, h1, hB, hne, h2, h3⟩
    rcases lt_trichotomy (c + 1) B with h | h | h
    · obtain ⟨h4, -⟩ := h2 ((menor_arriba_iff hS1 hB).2 h)
      exact absurd ((menor_arriba_iff hS1 hS0).1 h4) (by linarith)
    · exact hne (by rw [h])
    · obtain ⟨h4, -⟩ := h3 ((menor_arriba_iff hB hS1).2 h)
      have := (menor_arriba_iff hB hS0).1 h4
      have := Set.mem_Ici.1 hB
      linarith

end Orden
