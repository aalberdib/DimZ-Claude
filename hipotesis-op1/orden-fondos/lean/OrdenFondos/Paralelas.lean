import OrdenFondos.Sistema
import OrdenFondos.RaizDos
import SinRombos.Modelos
import Ax1Orden.Duplicado
import OrdenFinal.Transferencia

/-!
# Modelos con paralelas: `Afin K` y `DosH K`

`Afin K` y `DosH K` tienen pares sin `m`. Sobre cada fondo su geometría es la de `Lin K`, así que las
mismas elecciones de órdenes sirven:

* `inmersion_compatible`, `inmersion_coherente_iff`: si el cociente de un modelo se sumerge en
  `Lin K` como conjunto cerrado hacia arriba, con el nivel, `sepMixta σ` da en él una separación
  compatible para toda `σ`, y es coherente si y solo si `σ` es constante en los objetos del modelo.
* `afin_mixta`, `dosH_mixta`: el caso de `Afin K` y `DosH K`.
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace OrdenFondos

open Orden OrdenFinal Resto Resto.Valuado Dimz Dimz.Sato Hilbert Hilbert.Puente Ax1Orden

section General

variable {K : Type*} [Field K] {P : Type*} [EstructuraO P] [Hilbert.ModularO P] (j : P → Lin K)
  (hle : ∀ x y, j x ≤ j y ↔ x ≤ y) (hv : ∀ x, v (j x) = EstructuraO.δ x)
  (hup : ∀ x y, j x ≤ y → ∃ z, j z = y)

/-- La inmersión de los objetos sobre `L`. -/
def jL (L : P) : Arriba L → Lin K := fun x => j x.1

include hle in
theorem jL_le (L : P) (x y : Arriba L) : jL j L x ≤ jL j L y ↔ x ≤ y :=
  (hle _ _).trans Arriba.le_iff.symm

include hv in
theorem jL_v (L : P) (x : Arriba L) : v (jL j L x) = v x := hv x.1

include hle hup in
theorem jL_up (L : P) (x : Arriba L) (y : Lin K) (h : jL j L x ≤ y) : ∃ z, jL j L z = y := by
  obtain ⟨z, rfl⟩ := hup x.1 y h
  exact ⟨⟨z, x.2.trans ((hle _ _).1 h)⟩, rfl⟩

include hle hup in
theorem jL_sup (L : P) (x y : Arriba L) : jL j L (x ⊔ y) = jL j L x ⊔ jL j L y := by
  have h := jL_le j hle L
  obtain ⟨z, hz⟩ := jL_up j hle hup L x (jL j L x ⊔ jL j L y) le_sup_left
  apply le_antisymm
  · rw [← hz, h]
    exact sup_le ((h _ _).1 (hz ▸ le_sup_left)) ((h _ _).1 (hz ▸ le_sup_right))
  · exact sup_le ((h _ _).2 le_sup_left) ((h _ _).2 le_sup_right)

include hle hup in
theorem jL_inf (L : P) (x y : Arriba L) : jL j L (x ⊓ y) = jL j L x ⊓ jL j L y := by
  have h := jL_le j hle L
  have h0 : jL j L (x ⊓ y) ≤ jL j L x ⊓ jL j L y :=
    le_inf ((h _ _).2 inf_le_left) ((h _ _).2 inf_le_right)
  obtain ⟨z, hz⟩ := jL_up j hle hup L _ _ h0
  apply le_antisymm h0
  rw [← hz, h]
  exact le_inf ((h _ _).1 (hz ▸ inf_le_left)) ((h _ _).1 (hz ▸ inf_le_right))

/-- La separación mixta leída en el modelo. -/
def sepModelo (σ : Lin K → OrdenDe K) (a b c d : P) : Prop := sepMixta σ (j a) (j b) (j c) (j d)

include hle hv hup

theorem inmersion_compatible (σ : Lin K → OrdenDe K) :
    AxO1S (sepModelo j σ) ∧ AxO2S (sepModelo j σ) :=
  ⟨fun L => AxO1_restr (jL j L) (jL_le j hle L) (jL_v j hv L) (jL_up j hle hup L)
      (sepMixta_compatible σ).1,
    fun L => AxO2_restr (jL j L) (jL_le j hle L) (jL_v j hv L) (jL_sup j hle hup L)
      (jL_inf j hle hup L) (sepMixta_compatible σ).2⟩

theorem sepEn_jL (σ : Lin K → OrdenDe K) (L : P) {o ℓ a b c d : Arriba L} :
    SepEn (enArr (sepModelo j σ)) o ℓ a b c d ↔
      SepEn (sepMixta σ) (jL j L o) (jL j L ℓ) (jL j L a) (jL j L b) (jL j L c) (jL j L d) := by
  unfold SepEn
  simp only [ptos_r (jL j L) (jL_le j hle L) (jL_v j hv L)]
  rfl

theorem inmersion_coherente_iff (σ : Lin K → OrdenDe K) :
    CoherenteS (sepModelo j σ) ↔ ∀ x y : P, σ (j x) = σ (j y) := by
  constructor
  · intro hc
    have paso1 : ∀ (x : P) (Z : Lin K), Pto (j x) Z → σ (j x) = σ Z := by
      intro x Z hZ
      refine OrdenDe.ext_neg fun t => ?_
      obtain ⟨Q, ℓ, A, B, C, D, hP, hℓ, hℓP, hZP, hZℓ, hA, hB, hC, hD, hw⟩ := testigo hZ t
      obtain ⟨h1, h2⟩ := hw σ
      rw [← h1, ← h2]
      -- todo está sobre `j x`: se baja al modelo
      have up := fun (Y : Lin K) (h : j x ≤ Y) => jL_up j hle hup x ⟨x, le_rfl⟩ Y h
      obtain ⟨Z', rfl⟩ := up Z hZ.1
      obtain ⟨Q', rfl⟩ := up Q hP.1
      obtain ⟨ℓ', rfl⟩ := up ℓ hℓ.1
      obtain ⟨A', rfl⟩ := up A hA.1.1
      obtain ⟨B', rfl⟩ := up B hB.1.1
      obtain ⟨C', rfl⟩ := up C hC.1.1
      obtain ⟨D', rfl⟩ := up D hD.1.1
      have e := jL_le j hle x
      have w := jL_v j hv x
      let o' : Arriba x := ⟨x, le_rfl⟩
      have ho : j x = jL j x o' := rfl
      rw [ho] at hZ hP hℓ hA hB hC hD ⊢
      have := coherente_iff_en ((inmersion_compatible j hle hv hup σ).1 x) (hc x)
        ((pla_r _ e w).1 hP) ((rec_r _ e w).1 hℓ) ((e _ _).1 hℓP) ((pto_r _ e w).1 hZ)
        ((e _ _).1 hZP) (fun h => hZℓ ((e _ _).2 h)) ((ptos_r _ e w).1 hA) ((ptos_r _ e w).1 hB)
        ((ptos_r _ e w).1 hC) ((ptos_r _ e w).1 hD)
      rw [sepEn_jL j hle hv hup, sepEn_jL j hle hv hup] at this
      simpa only [jL_sup j hle hup] using this
    have cad : ∀ (n : ℕ) (x : P) (Y : Lin K), j x ≤ Y → v Y = v (j x) + n → σ (j x) = σ Y := by
      intro n
      induction n with
      | zero => intro x Y hxY hY; rw [eq_of_le_v hxY (by simp [hY])]
      | succ n ih =>
        intro x Y hxY hY
        have hlt : j x < Y :=
          lt_of_le_of_ne hxY (fun e => by rw [← e] at hY; push_cast at hY; omega)
        obtain ⟨Z, hZ, hZY⟩ := lin_escalonado _ _ hlt
        obtain ⟨z, rfl⟩ := hup x Z hZ.1
        exact (paso1 x _ hZ).trans (ih z Y hZY (by rw [hY, hZ.2]; push_cast; ring))
    intro x y
    have a1 := v_mono (le_sup_left : j x ≤ j x ⊔ j y)
    have a2 := v_mono (le_sup_right : j y ≤ j x ⊔ j y)
    exact (cad (v (j x ⊔ j y) - v (j x)).toNat x (j x ⊔ j y) le_sup_left (by omega)).trans
      (cad (v (j x ⊔ j y) - v (j y)).toNat y (j x ⊔ j y) le_sup_right (by omega)).symm
  · intro h L o Q ℓ Z hP hℓ hℓP hZ hZP hZℓ a b c d hs
    have e := jL_le j hle L
    have w := jL_v j hv L
    have hP' := (pla_r _ e w).2 hP
    have hℓ' := (rec_r _ e w).2 hℓ
    have hZ' := (pto_r _ e w).2 hZ
    have hZP' := (e _ _).2 hZP
    rw [sepEn_jL j hle hv hup] at hs ⊢
    rw [sepEn_sepMixta σ hℓ'] at hs
    rw [sepEn_sepMixta σ (rec_subir hP' hZ' hZP')]
    have hσ : σ (jL j L Z) = σ (jL j L o) := h _ _
    rw [hσ]
    simp only [jL_sup j hle hup]
    exact sepOrd_coherente _ _ _ _ _ hP' hℓ' ((e _ _).2 hℓP) hZ' hZP'
      (fun h => hZℓ ((e _ _).1 h)) _ _ _ _ hs

theorem inmersion (σ : Lin K → OrdenDe K) :
    (AxO1S (sepModelo j σ) ∧ AxO2S (sepModelo j σ)) ∧
    (CoherenteS (sepModelo j σ) ↔ ∀ x y : P, σ (j x) = σ (j y)) :=
  ⟨inmersion_compatible j hle hv hup σ, inmersion_coherente_iff j hle hv hup σ⟩

end General

/-! ## `Afin K` y `DosH K` -/

section Modelos

open Dimz.Conglomerado Dimz.EstructuraConglomerado

set_option warn.classDefReducibility false in
attribute [local instance] EstructuraConglomerado.congSetoid

variable {K : Type*} [Field K]

/-- El cociente de `Afin K` dentro de `Lin K`. -/
noncomputable def jAfin : ClaseO (Afin K) → Lin K :=
  Quotient.lift (fun A : Afin K => (⟨A.1, A.2.1⟩ : Lin K))
    (fun A B h => by rw [RedGraduada.cong_iff.1 h])

/-- **`Afin K`** (modelo con paralelas): un orden arbitrario en cada fondo da una separación
compatible, coherente si y solo si el orden es el mismo en todos los fondos. -/
theorem afin_mixta (σ : Lin K → OrdenDe K) :
    (AxO1S (sepModelo (jAfin (K := K)) σ) ∧ AxO2S (sepModelo (jAfin (K := K)) σ)) ∧
    (CoherenteS (sepModelo (jAfin (K := K)) σ) ↔
      ∀ x y : ClaseO (Afin K), σ (jAfin x) = σ (jAfin y)) := by
  refine inmersion _ ?_ ?_ ?_ σ
  · intro x y
    induction x using Quotient.inductionOn with
    | h A =>
    induction y using Quotient.inductionOn with
    | h B =>
      change A ≤ B ↔ Dimz.EstructuraConglomerado.U A B
      exact (RedGraduada.u_iff (A := A) (B := B)).symm
  · intro x
    induction x using Quotient.inductionOn with
    | h A => rfl
  · intro x Y h
    induction x using Quotient.inductionOn with
    | h A => exact ⟨⟦⟨Y.1, afin_arriba A.2 Y.2 h⟩⟧, rfl⟩

/-- El cociente de `DosH K` dentro de `Lin K`. -/
noncomputable def jDosH : ClaseO (DosH K) → Lin K :=
  Quotient.lift (fun A : DosH K => (⟨A.1, A.2.1⟩ : Lin K))
    (fun A B h => by rw [RedGraduada.cong_iff.1 h])

/-- **`DosH K`**: lo mismo que en `Afin K`. -/
theorem dosH_mixta (σ : Lin K → OrdenDe K) :
    (AxO1S (sepModelo (jDosH (K := K)) σ) ∧ AxO2S (sepModelo (jDosH (K := K)) σ)) ∧
    (CoherenteS (sepModelo (jDosH (K := K)) σ) ↔
      ∀ x y : ClaseO (DosH K), σ (jDosH x) = σ (jDosH y)) := by
  refine inmersion _ ?_ ?_ ?_ σ
  · intro x y
    induction x using Quotient.inductionOn with
    | h A =>
    induction y using Quotient.inductionOn with
    | h B =>
      change A ≤ B ↔ Dimz.EstructuraConglomerado.U A B
      exact (RedGraduada.u_iff (A := A) (B := B)).symm
  · intro x
    induction x using Quotient.inductionOn with
    | h A => rfl
  · intro x Y h
    induction x using Quotient.inductionOn with
    | h A => exact ⟨⟦⟨Y.1, dosH_arriba A.2 Y.2 h⟩⟧, rfl⟩

end Modelos

end OrdenFondos
