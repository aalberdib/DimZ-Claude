import HilbertIIIV.Traslaciones

/-!
# Veblen–Young, mitad algebraica (etapa 2): homotecias de centro `O`

Marco de `Traslaciones.lean`: plano desarguesiano `π` con recta impropia `h`, sobre un fondo `o`
de cualquier nivel. Se fija un punto afín `O`.

* `desargues_centro`: Desargues con centro afín `O` (dos pares de lados paralelos ⟹ el tercero).
* `hm O A B X`: la homotecia de centro `O` que lleva `A` a `B` (con `B` en la recta `OA`),
  aplicada a `X` fuera de `OA`.
* `Hm`: la homotecia total; queda determinada por cualquier par, se compone y conserva
  direcciones (es una dilatación).

No se agrega ningún axioma.
-/

set_option linter.unusedSectionVars false

namespace HilbertIIIV

open Resto Resto.Valuado Orden

variable {α : Type*} [Lattice α] [Valuado α]

variable {o π h : α}

namespace Carta

/-- Dos rectas distintas por `O` solo comparten `O`. -/
theorem por_O (H : Carta o π h) {O P Q Y : α} (hO : Afin o π h O) (hP : Afin o π h P)
    (hQ : Afin o π h Q) (hOP : O ≠ P) (hOQ : O ≠ Q) (hQl : ¬ Q ≤ O ⊔ P) (hY : Pto o Y)
    (h1 : Y ≤ O ⊔ P) (h2 : Y ≤ O ⊔ Q) : Y = O := by
  have r1 := recta_afin H.pla H.rh H.hle hO hP hOP
  have r2 := recta_afin H.pla H.rh H.hle hO hQ hOQ
  exact H.unico r1.1 r2.1 r1.2.1 r2.2.1 (fun e => hQl (e ▸ le_sup_right)) hO.1 le_sup_left
    le_sup_left hY h1 h2

/-! ## Desargues con centro afín -/

/-- **Desargues afín con centro `O`.** Triángulos `ABC`, `A'B'C'` en perspectiva desde el punto
afín `O`, con `AB ∥ A'B'` y `AC ∥ A'C'`. Entonces `BC ∥ B'C'`. -/
theorem desargues_centro (H : Carta o π h) {O A B C A' B' C' : α} (hO : Afin o π h O)
    (hA : Afin o π h A) (hB : Afin o π h B) (hC : Afin o π h C)
    (hA' : Afin o π h A') (hB' : Afin o π h B') (hC' : Afin o π h C')
    (hOA : O ≠ A) (hOB : O ≠ B) (hOC : O ≠ C) (hOA' : O ≠ A') (hOB' : O ≠ B') (hOC' : O ≠ C')
    (hAA : A ≠ A') (hBB : B ≠ B') (hCC : C ≠ C')
    (hAl : A' ≤ O ⊔ A) (hBl : B' ≤ O ⊔ B) (hCl : C' ≤ O ⊔ C)
    (hAB : A ≠ B) (hCAB : ¬ C ≤ A ⊔ B)
    (hBOA : ¬ B ≤ O ⊔ A) (hCOA : ¬ C ≤ O ⊔ A) (hCOB : ¬ C ≤ O ⊔ B)
    (pAB : (A ⊔ B) ⊓ h = (A' ⊔ B') ⊓ h) (pAC : (A ⊔ C) ⊓ h = (A' ⊔ C') ⊓ h) :
    (B ⊔ C) ⊓ h = (B' ⊔ C') ⊓ h := by
  have hAC : A ≠ C := fun e => hCAB (e ▸ le_sup_left)
  have hBC : B ≠ C := fun e => hCAB (e ▸ le_sup_right)
  have hA'B' : A' ≠ B' := fun e => hOA' (H.por_O hO hA hB hOA hOB hBOA hA'.1 hAl (e ▸ hBl)).symm
  have hA'C' : A' ≠ C' := fun e => hOA' (H.por_O hO hA hC hOA hOC hCOA hA'.1 hAl (e ▸ hCl)).symm
  have hB'C' : B' ≠ C' := fun e => hOB' (H.por_O hO hB hC hOB hOC hCOB hB'.1 hBl (e ▸ hCl)).symm
  have rAB := recta_afin H.pla H.rh H.hle hA hB hAB
  have rAC := recta_afin H.pla H.rh H.hle hA hC hAC
  have rBC := recta_afin H.pla H.rh H.hle hB hC hBC
  have rAB' := recta_afin H.pla H.rh H.hle hA' hB' hA'B'
  have rAC' := recta_afin H.pla H.rh H.hle hA' hC' hA'C'
  have rBC' := recta_afin H.pla H.rh H.hle hB' hC' hB'C'
  have lado {P Q P' : α} (hP : Afin o π h P) (hQ : Afin o π h Q) (hP' : Afin o π h P')
      (hPQ : P ≠ Q) (hOP : O ≠ P) (hPP : P ≠ P') (hQl : ¬ Q ≤ O ⊔ P) (hP'l : P' ≤ O ⊔ P)
      (hP'Q : P' ≤ P ⊔ Q) : False := by
    have rPQ := recta_afin H.pla H.rh H.hle hP hQ hPQ
    have rOP := recta_afin H.pla H.rh H.hle hO hP hOP
    exact hPP (H.unico rPQ.1 rOP.1 rPQ.2.1 rOP.2.1 (fun e => hQl (e ▸ le_sup_right)) hP.1
      le_sup_left le_sup_right hP'.1 hP'Q hP'l).symm
  have l1 : A ⊔ B ≠ A' ⊔ B' := fun e => lado hA hB hA' hAB hOA hAA hBOA hAl (e ▸ le_sup_left)
  have l2 : A ⊔ C ≠ A' ⊔ C' := fun e => lado hA hC hA' hAC hOA hAA hCOA hAl (e ▸ le_sup_left)
  have l3 : B ⊔ C ≠ B' ⊔ C' := fun e => lado hB hC hB' hBC hOB hBB hCOB hBl (e ▸ le_sup_left)
  have hC'AB : ¬ C' ≤ A' ⊔ B' := by
    intro hc
    have e : A' ⊔ C' = A' ⊔ B' := sup_eq_rec rAB'.1 hA'.1 hC'.1 le_sup_left hc hA'C'
    exact hCAB (H.misma_dir hA hB hC hAB hAC (by rw [pAB, pAC, e]))
  obtain ⟨ℓ, hℓ, hℓπ, hX, hY, hZ⟩ := H.des O A B C A' B' C' hO.1 hA.1 hB.1 hC.1 hA'.1 hB'.1
    hC'.1 hO.2.1 hA.2.1 hB.2.1 hC.2.1 hA'.2.1 hB'.2.1 hC'.2.1 hOA hOB hOC hOA' hOB'
    hOC' hAA hBB hCC hAB hCAB hA'B' hC'AB hAl hBl hCl l1 l2 l3
  have ex : (A ⊔ B) ⊓ (A' ⊔ B') = (A ⊔ B) ⊓ h :=
    corte_eq H.pla rAB.1 rAB'.1 rAB.2.1 rAB'.2.1 l1 rAB.2.2.2.1 inf_le_left
      (pAB ▸ inf_le_left)
  have ey : (A ⊔ C) ⊓ (A' ⊔ C') = (A ⊔ C) ⊓ h :=
    corte_eq H.pla rAC.1 rAC'.1 rAC.2.1 rAC'.2.1 l2 rAC.2.2.2.1 inf_le_left
      (pAC ▸ inf_le_left)
  rw [ex] at hX
  rw [ey] at hY
  have hxy : (A ⊔ B) ⊓ h ≠ (A ⊔ C) ⊓ h := fun e => hCAB (H.misma_dir hA hB hC hAB hAC e)
  have eℓ : ℓ = h := by
    have e1 := sup_eq_rec hℓ rAB.2.2.2.1 rAC.2.2.2.1 hX hY hxy
    have e2 := sup_eq_rec H.rh rAB.2.2.2.1 rAC.2.2.2.1 inf_le_right inf_le_right hxy
    exact e1.symm.trans e2
  rw [eℓ] at hZ
  have hZp : Pto o ((B ⊔ C) ⊓ (B' ⊔ C')) := corte H.pla rBC.1 rBC'.1 rBC.2.1 rBC'.2.1 l3
  have e1 := corte_eq H.pla rBC.1 H.rh rBC.2.1 H.hle rBC.2.2.1 hZp inf_le_left hZ
  have e2 := corte_eq H.pla rBC'.1 H.rh rBC'.2.1 H.hle rBC'.2.2.1 hZp inf_le_right hZ
  rw [e1, e2]

/-! ## La homotecia por un par -/

/-- `hm h O A B X`: la homotecia de centro `O` que lleva `A` a `B`, aplicada a `X` fuera de
`OA`: el corte de `OX` con la paralela a `AX` por `B`. -/
def hm (h O A B X : α) : α := (O ⊔ X) ⊓ (B ⊔ (A ⊔ X) ⊓ h)

theorem hm_spec (H : Carta o π h) {O A B X : α} (hO : Afin o π h O) (hA : Afin o π h A)
    (hB : Afin o π h B) (hX : Afin o π h X) (hOA : O ≠ A) (hOB : O ≠ B) (hBl : B ≤ O ⊔ A)
    (hXl : ¬ X ≤ O ⊔ A) :
    Afin o π h (hm h O A B X) ∧ hm h O A B X ≤ O ⊔ X ∧ hm h O A B X ≤ B ⊔ (A ⊔ X) ⊓ h ∧
      hm h O A B X ≠ O ∧ ¬ hm h O A B X ≤ O ⊔ A ∧ (B ⊔ hm h O A B X) ⊓ h = (A ⊔ X) ⊓ h := by
  have hAX : A ≠ X := fun e => hXl (e ▸ le_sup_right)
  have hOX : O ≠ X := fun e => hXl (e ▸ le_sup_left)
  have he := H.dir hA hX hAX
  have pB := H.por_dir hB he inf_le_right
  have rOX := recta_afin H.pla H.rh H.hle hO hX hOX
  have rOA := recta_afin H.pla H.rh H.hle hO hA hOA
  have eOB : O ⊔ B = O ⊔ A := sup_eq_rec rOA.1 hO.1 hB.1 le_sup_left hBl hOB
  -- `B ⊔ e` no pasa por `O`
  have hOBe : ¬ O ≤ B ⊔ (A ⊔ X) ⊓ h := by
    intro hh
    have e1 : B ⊔ (A ⊔ X) ⊓ h = O ⊔ B :=
      (sup_eq_rec pB.2.1 hO.1 hB.1 hh le_sup_left hOB).symm
    have hel : (A ⊔ X) ⊓ h ≤ O ⊔ A := eOB ▸ e1 ▸ le_sup_right
    have : A ⊔ (A ⊔ X) ⊓ h ≤ O ⊔ A := sup_le le_sup_right hel
    rw [H.linea_dir hA hX hAX] at this
    exact hXl (le_sup_right.trans this)
  have hne : O ⊔ X ≠ B ⊔ (A ⊔ X) ⊓ h := fun e => hOBe (e ▸ le_sup_left)
  have hY : Pto o (hm h O A B X) := corte H.pla rOX.1 pB.2.1 rOX.2.1 pB.2.2.1 hne
  have h1 : hm h O A B X ≤ O ⊔ X := inf_le_left
  have h2 : hm h O A B X ≤ B ⊔ (A ⊔ X) ⊓ h := inf_le_right
  have hYO : hm h O A B X ≠ O := fun e => hOBe (e ▸ h2)
  have hYh : ¬ hm h O A B X ≤ h := by
    intro hYh
    have e1 := H.unico rOX.1 H.rh rOX.2.1 H.hle rOX.2.2.1 rOX.2.2.2.1 inf_le_left inf_le_right
      hY h1 hYh
    have e2 := H.unico pB.2.1 H.rh pB.2.2.1 H.hle pB.2.2.2.1 he le_sup_right inf_le_right hY h2 hYh
    have e3 : (X ⊔ O) ⊓ h = (X ⊔ A) ⊓ h := by rw [sup_comm X O, sup_comm X A, ← e1, ← e2]
    have hA' : A ≤ X ⊔ O := H.misma_dir hX hO hA (Ne.symm hOX) (Ne.symm hAX) e3
    have rXO := recta_afin H.pla H.rh H.hle hX hO (Ne.symm hOX)
    have : O ⊔ A = X ⊔ O := rec_eq rOA.1 rXO.1 (sup_le le_sup_right hA')
    exact hXl (this ▸ le_sup_left)
  have hYa : Afin o π h (hm h O A B X) := ⟨hY, inf_le_left.trans rOX.2.1, hYh⟩
  have hYl : ¬ hm h O A B X ≤ O ⊔ A := fun hh =>
    hYO (H.por_O hO hA hX hOA hOX hXl hY hh h1)
  have hBY : B ≠ hm h O A B X := fun e => hYl (e ▸ hBl)
  exact ⟨hYa, h1, h2, hYO, hYl, H.dir_eq hB hYa hBY he inf_le_right h2⟩

theorem hm_unico (H : Carta o π h) {O A B X Z : α} (hO : Afin o π h O) (hA : Afin o π h A)
    (hB : Afin o π h B) (hX : Afin o π h X) (hOA : O ≠ A) (hOB : O ≠ B) (hBl : B ≤ O ⊔ A)
    (hXl : ¬ X ≤ O ⊔ A) (hZ : Pto o Z) (h1 : Z ≤ O ⊔ X) (h2 : Z ≤ B ⊔ (A ⊔ X) ⊓ h) :
    Z = hm h O A B X := by
  have hAX : A ≠ X := fun e => hXl (e ▸ le_sup_right)
  have hOX : O ≠ X := fun e => hXl (e ▸ le_sup_left)
  have he := H.dir hA hX hAX
  have pB := H.por_dir hB he inf_le_right
  have rOX := recta_afin H.pla H.rh H.hle hO hX hOX
  obtain ⟨hY, k1, k2, -⟩ := H.hm_spec hO hA hB hX hOA hOB hBl hXl
  have hne : O ⊔ X ≠ B ⊔ (A ⊔ X) ⊓ h := by
    intro e
    have : hm h O A B X = O ⊔ X := by unfold hm; rw [← e, inf_idem]
    have hv := hY.1.2
    rw [this, rOX.1.2] at hv; omega
  exact H.unico rOX.1 pB.2.1 rOX.2.1 pB.2.2.1 hne hY.1 k1 k2 hZ h1 h2

/-- Si `A ≠ B`, la homotecia mueve todo punto fuera de `OA`. -/
theorem hm_ne (H : Carta o π h) {O A B P : α} (hO : Afin o π h O) (hA : Afin o π h A)
    (hB : Afin o π h B) (hP : Afin o π h P) (hOA : O ≠ A) (hBl : B ≤ O ⊔ A) (hAB : A ≠ B)
    (hPl : ¬ P ≤ O ⊔ A) : P ≠ hm h O A B P := by
  intro e
  have h2 : hm h O A B P ≤ B ⊔ (A ⊔ P) ⊓ h := inf_le_right
  have hAP : A ≠ P := fun e' => hPl (e' ▸ le_sup_right)
  have hPe : P ≤ B ⊔ (A ⊔ P) ⊓ h := by
    calc P = hm h O A B P := e
      _ ≤ _ := h2
  have := H.par_simetrica hP hB (H.dir hA hP hAP) inf_le_right hPe
  rw [H.linea_dir' hA hP hAP] at this
  have := H.unico (recta_afin H.pla H.rh H.hle hA hP hAP).1
    (recta_afin H.pla H.rh H.hle hO hA hOA).1 (recta_afin H.pla H.rh H.hle hA hP hAP).2.1
    (recta_afin H.pla H.rh H.hle hO hA hOA).2.1 (fun e' => hPl (e' ▸ le_sup_right)) hA.1
    le_sup_left le_sup_right hB.1 this hBl
  exact hAB this.symm

/-- **La homotecia queda determinada por cualquier par** (posición general). -/
theorem hm_cambio (H : Carta o π h) {O A B X Y : α} (hO : Afin o π h O) (hA : Afin o π h A)
    (hB : Afin o π h B) (hX : Afin o π h X) (hY : Afin o π h Y) (hOA : O ≠ A) (hOB : O ≠ B)
    (hBl : B ≤ O ⊔ A) (hAB : A ≠ B) (hXl : ¬ X ≤ O ⊔ A) (hYl : ¬ Y ≤ O ⊔ A)
    (hYX : ¬ Y ≤ O ⊔ X) (hYAX : ¬ Y ≤ A ⊔ X) :
    hm h O X (hm h O A B X) Y = hm h O A B Y := by
  have hAX : A ≠ X := fun e => hXl (e ▸ le_sup_right)
  have hOX : O ≠ X := fun e => hXl (e ▸ le_sup_left)
  have hOY : O ≠ Y := fun e => hYl (e ▸ le_sup_left)
  obtain ⟨hX', x1, x2, hX'O, hX'l, dX⟩ := H.hm_spec hO hA hB hX hOA hOB hBl hXl
  obtain ⟨hY', y1, y2, hY'O, hY'l, dY⟩ := H.hm_spec hO hA hB hY hOA hOB hBl hYl
  set X' := hm h O A B X
  set Y' := hm h O A B Y
  -- vértices distintos de sus imágenes
  have dist {P P' : α} (hP : Afin o π h P) (hPl : ¬ P ≤ O ⊔ A) (h2 : P' ≤ B ⊔ (A ⊔ P) ⊓ h) :
      P ≠ P' := by
    intro e
    have hAP : A ≠ P := fun e' => hPl (e' ▸ le_sup_right)
    have hPe : P ≤ B ⊔ (A ⊔ P) ⊓ h := e ▸ h2
    have := H.par_simetrica hP hB (H.dir hA hP hAP) inf_le_right hPe
    rw [H.linea_dir' hA hP hAP] at this
    have := H.unico (recta_afin H.pla H.rh H.hle hA hP hAP).1
      (recta_afin H.pla H.rh H.hle hO hA hOA).1 (recta_afin H.pla H.rh H.hle hA hP hAP).2.1
      (recta_afin H.pla H.rh H.hle hO hA hOA).2.1 (fun e' => hPl (e' ▸ le_sup_right)) hA.1
      le_sup_left le_sup_right hB.1 this hBl
    exact hAB this.symm
  have hXX := dist hX hXl x2
  have hYY := dist hY hYl y2
  have hXOA : ¬ X ≤ O ⊔ A := hXl
  have par : (X ⊔ Y) ⊓ h = (X' ⊔ Y') ⊓ h :=
    H.desargues_centro hO hA hX hY hB hX' hY' hOA hOX hOY hOB (Ne.symm hX'O) (Ne.symm hY'O)
      hAB hXX hYY hBl x1 y1 hAX hYAX hXOA hYl hYX dX.symm dY.symm
  have hX'Y' : X' ≠ Y' := fun e => hX'O (H.por_O hO hX hY hOX hOY hYX hX'.1 x1 (e ▸ y1))
  have hXY : X ≠ Y := fun e => hYX (e ▸ le_sup_right)
  have k : Y' ≤ X' ⊔ (X ⊔ Y) ⊓ h := by rw [par, H.linea_dir hX' hY' hX'Y']; exact le_sup_right
  exact (H.hm_unico hO hX hX' hY hOX (Ne.symm hX'O) x1 hYX hY'.1 y1 k).symm

/-- Dos pares equivalentes dan la misma homotecia. -/
theorem hm_dos_pares (H : Carta o π h) {O A B X Y : α} (hO : Afin o π h O) (hA : Afin o π h A)
    (hB : Afin o π h B) (hX : Afin o π h X) (hY : Afin o π h Y) (hOA : O ≠ A) (hOB : O ≠ B)
    (hBl : B ≤ O ⊔ A) (hAB : A ≠ B) (hXl : ¬ X ≤ O ⊔ A) (hYl : ¬ Y ≤ O ⊔ A)
    (hYX : ¬ Y ≤ O ⊔ X) : hm h O X (hm h O A B X) Y = hm h O A B Y := by
  by_cases hYAX : Y ≤ A ⊔ X
  swap
  · exact H.hm_cambio hO hA hB hX hY hOA hOB hBl hAB hXl hYl hYX hYAX
  -- `A, X, Y` alineados: los dos cortes son con la misma recta por `B` y `X'`
  have hAX : A ≠ X := fun e => hXl (e ▸ le_sup_right)
  have hAY : A ≠ Y := fun e => hYl (e ▸ le_sup_right)
  have hXY : X ≠ Y := fun e => hYX (e ▸ le_sup_right)
  have rAX := recta_afin H.pla H.rh H.hle hA hX hAX
  have eAY : A ⊔ Y = A ⊔ X := sup_eq_rec rAX.1 hA.1 hY.1 le_sup_left hYAX hAY
  have eXY : X ⊔ Y = A ⊔ X := sup_eq_rec rAX.1 hX.1 hY.1 le_sup_right hYAX hXY
  obtain ⟨hX', -, x2, -⟩ := H.hm_spec hO hA hB hX hOA hOB hBl hXl
  have he := H.dir hA hX hAX
  have e : hm h O A B X ⊔ (A ⊔ X) ⊓ h = B ⊔ (A ⊔ X) ⊓ h :=
    rec_eq (H.por_dir hX' he inf_le_right).2.1 (H.por_dir hB he inf_le_right).2.1
      (sup_le x2 le_sup_right)
  show (O ⊔ Y) ⊓ (hm h O A B X ⊔ (X ⊔ Y) ⊓ h) = (O ⊔ Y) ⊓ (B ⊔ (A ⊔ Y) ⊓ h)
  rw [eXY, eAY, e]

/-- Una tercera recta por `O`: un punto afín fuera de dos rectas dadas por `O`. -/
theorem libre_por_O (H : Carta o π h) {O A B : α} (hO : Afin o π h O) (hA : Afin o π h A)
    (hB : Afin o π h B) (hOA : O ≠ A) (hOB : O ≠ B) :
    ∃ W, Afin o π h W ∧ O ≠ W ∧ ¬ W ≤ O ⊔ A ∧ ¬ W ≤ O ⊔ B := by
  obtain ⟨d, hd, hdh, d1, d2⟩ := H.otro H.rh H.hle ((O ⊔ A) ⊓ h) ((O ⊔ B) ⊓ h)
  have p := H.por_dir hO hd hdh
  obtain ⟨W, hW, hWl, w1, w2⟩ := H.otro p.2.1 p.2.2.1 O d
  have hWh : ¬ W ≤ h := fun hh =>
    w2 (H.unico p.2.1 H.rh p.2.2.1 H.hle p.2.2.2.1 hd le_sup_right hdh hW hWl hh)
  have hWa : Afin o π h W := ⟨hW, hWl.trans p.2.2.1, hWh⟩
  have dW := H.dir_eq hO hWa (Ne.symm w1) hd hdh hWl
  have k {C : α} (hC : Afin o π h C) (hOC : O ≠ C) (hdC : d ≠ (O ⊔ C) ⊓ h) : ¬ W ≤ O ⊔ C := by
    intro hh
    have rOC := recta_afin H.pla H.rh H.hle hO hC hOC
    have : O ⊔ W = O ⊔ C := sup_eq_rec rOC.1 hO.1 hW le_sup_left hh (Ne.symm w1)
    exact hdC (by rw [← dW, this])
  exact ⟨W, hWa, Ne.symm w1, k hA hOA d1, k hB hOB d2⟩

/-- `hm O X X' O = O`. -/
theorem hm_centro (H : Carta o π h) {O A B X : α} (hO : Afin o π h O) (hA : Afin o π h A)
    (hB : Afin o π h B) (hX : Afin o π h X) (hOA : O ≠ A) (hOB : O ≠ B) (hBl : B ≤ O ⊔ A)
    (hXl : ¬ X ≤ O ⊔ A) : hm h O X (hm h O A B X) O = O := by
  obtain ⟨hX', x1, -, hX'O, -⟩ := H.hm_spec hO hA hB hX hOA hOB hBl hXl
  have hOX : O ≠ X := fun e => hXl (e ▸ le_sup_left)
  have hd := H.dir hX hO (Ne.symm hOX)
  have p := H.por_dir hX' hd inf_le_right
  have rOX := recta_afin H.pla H.rh H.hle hO hX hOX
  have e : hm h O A B X ⊔ (X ⊔ O) ⊓ h = O ⊔ X := by
    refine rec_eq p.2.1 rOX.1 (sup_le x1 ?_)
    rw [sup_comm X O]; exact inf_le_left
  show (O ⊔ O) ⊓ (hm h O A B X ⊔ (X ⊔ O) ⊓ h) = O
  rw [sup_idem, e]; exact inf_eq_left.2 le_sup_left

/-- `hm` vuelve: la homotecia `X ↦ X'` lleva `W` a `W'`. -/
theorem hm_simetrico (H : Carta o π h) {O A B X : α} (hO : Afin o π h O) (hA : Afin o π h A)
    (hB : Afin o π h B) (hX : Afin o π h X) (hOA : O ≠ A) (hOB : O ≠ B) (hBl : B ≤ O ⊔ A)
    (hXl : ¬ X ≤ O ⊔ A) : hm h O X (hm h O A B X) A = B := by
  obtain ⟨hX', x1, x2, hX'O, hX'l, -⟩ := H.hm_spec hO hA hB hX hOA hOB hBl hXl
  have hOX : O ≠ X := fun e => hXl (e ▸ le_sup_left)
  have hAX : A ≠ X := fun e => hXl (e ▸ le_sup_right)
  have hAl : ¬ A ≤ O ⊔ X := fun hh => hXl (recta_simetrica hO.1 hA.1 hX.1 hOA hOX hh)
  have k : B ≤ hm h O A B X ⊔ (X ⊔ A) ⊓ h := by
    rw [sup_comm X A]; exact H.par_simetrica hX' hB (H.dir hA hX hAX) inf_le_right x2
  exact (H.hm_unico hO hX hX' hA hOX (Ne.symm hX'O) x1 hAl hB.1 hBl k).symm

end Carta

open Classical in
/-- **La homotecia de centro `O` que lleva `A` a `B`**, en todo punto afín. -/
noncomputable def Hm (o π h O A B Y : α) : α :=
  if A = B then Y else if Y ≤ O ⊔ A then
    Carta.hm h O (aux o π h O A) (Carta.hm h O A B (aux o π h O A)) Y
  else Carta.hm h O A B Y

namespace Carta

variable {O A B : α}

theorem Hm_igual (A Y : α) : Hm o π h O A A Y = Y := by simp [Hm]

theorem Hm_fuera {Y : α} (hAB : A ≠ B) (hY : ¬ Y ≤ O ⊔ A) : Hm o π h O A B Y = hm h O A B Y := by
  simp [Hm, hAB, hY]

theorem Hm_sobre {Y : α} (hAB : A ≠ B) (hY : Y ≤ O ⊔ A) :
    Hm o π h O A B Y = hm h O (aux o π h O A) (hm h O A B (aux o π h O A)) Y := by
  simp [Hm, hAB, hY]

/-- Hipótesis de una homotecia de centro `O`: `A, B ≠ O` y `B ∈ OA`. -/
structure Hom (o π h O A B : α) : Prop where
  hO : Afin o π h O
  hA : Afin o π h A
  hB : Afin o π h B
  hOA : O ≠ A
  hOB : O ≠ B
  hBl : B ≤ O ⊔ A

theorem Hm_O (H : Carta o π h) (K : Hom o π h O A B) : Hm o π h O A B O = O := by
  by_cases hAB : A = B
  · subst hAB; exact Hm_igual A O
  rw [Hm_sobre hAB le_sup_left]
  obtain ⟨hZ, hZl⟩ := H.aux_spec K.hO K.hA K.hOA
  exact H.hm_centro K.hO K.hA K.hB hZ K.hOA K.hOB K.hBl hZl

/-- **La homotecia se calcula con cualquier punto `W` fuera de `OA`.** -/
theorem Hm_rep (H : Carta o π h) (K : Hom o π h O A B) {W Y : α} (hW : Afin o π h W)
    (hY : Afin o π h Y) (hAB : A ≠ B) (hWl : ¬ W ≤ O ⊔ A) (hYW : ¬ Y ≤ O ⊔ W) :
    Hm o π h O A B Y = hm h O W (hm h O A B W) Y := by
  obtain ⟨hO, hA, hB, hOA, hOB, hBl⟩ := K
  by_cases hYl : Y ≤ O ⊔ A
  swap
  · rw [Hm_fuera hAB hYl]; exact (H.hm_dos_pares hO hA hB hW hY hOA hOB hBl hAB hWl hYl hYW).symm
  rw [Hm_sobre hAB hYl]
  obtain ⟨hZ, hZl⟩ := H.aux_spec hO hA hOA
  set Z := aux o π h O A
  have hOY : O ≠ Y := fun e => hYW (e ▸ le_sup_left)
  have hOZ : O ≠ Z := fun e => hZl (e ▸ le_sup_left)
  have hOW : O ≠ W := fun e => hWl (e ▸ le_sup_left)
  have rOA := recta_afin H.pla H.rh H.hle hO hA hOA
  have rOZ := recta_afin H.pla H.rh H.hle hO hZ hOZ
  have rOW := recta_afin H.pla H.rh H.hle hO hW hOW
  have rOY := recta_afin H.pla H.rh H.hle hO hY hOY
  have hYZ : ¬ Y ≤ O ⊔ Z := fun hh => hOY (H.por_O hO hA hZ hOA hOZ hZl hY.1 hYl hh).symm
  obtain ⟨hZ', z1, -, hZ'O, -⟩ := H.hm_spec hO hA hB hZ hOA hOB hBl hZl
  obtain ⟨hW', v1, -, hW'O, -⟩ := H.hm_spec hO hA hB hW hOA hOB hBl hWl
  by_cases hWZ : W ≤ O ⊔ Z
  swap
  · have a := H.hm_dos_pares hO hA hB hZ hW hOA hOB hBl hAB hZl hWl hWZ
    have c := H.hm_dos_pares hO hZ hZ' hW hY hOZ (Ne.symm hZ'O) z1
      (H.hm_ne hO hA hB hZ hOA hBl hAB hZl) hWZ hYZ hYW
    rw [← c, a]
  have eOW : O ⊔ W = O ⊔ Z := sup_eq_rec rOZ.1 hO.1 hW.1 le_sup_left hWZ hOW
  have eOY : O ⊔ Y = O ⊔ A := sup_eq_rec rOA.1 hO.1 hY.1 le_sup_left hYl hOY
  obtain ⟨W2, hW2, hOW2, w1, w2⟩ := H.libre_por_O hO hA hZ hOA hOZ
  have w3 : ¬ W2 ≤ O ⊔ W := eOW ▸ w2
  have hYW2 : ¬ Y ≤ O ⊔ W2 := fun hh =>
    w1 (eOY ▸ recta_simetrica hO.1 hY.1 hW2.1 hOY hOW2 hh)
  have a := H.hm_dos_pares hO hA hB hZ hW2 hOA hOB hBl hAB hZl w1 w2
  have b := H.hm_dos_pares hO hA hB hW hW2 hOA hOB hBl hAB hWl w1 w3
  have c := H.hm_dos_pares hO hZ hZ' hW2 hY hOZ (Ne.symm hZ'O) z1
    (H.hm_ne hO hA hB hZ hOA hBl hAB hZl) w2 hYZ hYW2
  have e := H.hm_dos_pares hO hW hW' hW2 hY hOW (Ne.symm hW'O) v1
    (H.hm_ne hO hA hB hW hOA hBl hAB hWl) w3 hYW hYW2
  rw [← c, a, ← b, e]

theorem Hm_spec (H : Carta o π h) (K : Hom o π h O A B) {X : α} (hX : Afin o π h X)
    (hOX : O ≠ X) : Afin o π h (Hm o π h O A B X) ∧ Hm o π h O A B X ≠ O ∧
      Hm o π h O A B X ≤ O ⊔ X := by
  by_cases hAB : A = B
  · subst hAB; rw [Hm_igual]; exact ⟨hX, Ne.symm hOX, le_sup_right⟩
  obtain ⟨hO, hA, hB, hOA, hOB, hBl⟩ := K
  have rOA := recta_afin H.pla H.rh H.hle hO hA hOA
  have rOX := recta_afin H.pla H.rh H.hle hO hX hOX
  by_cases hXl : X ≤ O ⊔ A
  swap
  · rw [Hm_fuera hAB hXl]
    obtain ⟨hX', x1, -, hX'O, -⟩ := H.hm_spec hO hA hB hX hOA hOB hBl hXl
    exact ⟨hX', hX'O, x1⟩
  have eOX : O ⊔ X = O ⊔ A := sup_eq_rec rOA.1 hO.1 hX.1 le_sup_left hXl hOX
  obtain ⟨W, hW, hW0⟩ := H.libre1 rOA.1
  have hL : ¬ W ≤ O ⊔ A ∧ ¬ W ≤ O ⊔ X := ⟨hW0, eOX ▸ hW0⟩
  have hOW : O ≠ W := fun e => hL.1 (e ▸ le_sup_left)
  have hXW : ¬ X ≤ O ⊔ W := fun hh => hL.2 (recta_simetrica hO.1 hX.1 hW.1 hOX hOW hh)
  rw [H.Hm_rep ⟨hO, hA, hB, hOA, hOB, hBl⟩ hW hX hAB hL.1 hXW]
  obtain ⟨hW', w1, -, hW'O, -⟩ := H.hm_spec hO hA hB hW hOA hOB hBl hL.1
  obtain ⟨hX', x1, -, hX'O, -⟩ := H.hm_spec hO hW hW' hX hOW (Ne.symm hW'O) w1 hXW
  exact ⟨hX', hX'O, x1⟩

theorem Hm_A (H : Carta o π h) (K : Hom o π h O A B) : Hm o π h O A B A = B := by
  by_cases hAB : A = B
  · subst hAB; exact Hm_igual A A
  obtain ⟨hO, hA, hB, hOA, hOB, hBl⟩ := K
  have rOA := recta_afin H.pla H.rh H.hle hO hA hOA
  obtain ⟨W, hW, hL⟩ := H.libre1 rOA.1
  have hOW : O ≠ W := fun e => hL (e ▸ le_sup_left)
  have hAW : ¬ A ≤ O ⊔ W := fun hh => hL (recta_simetrica hO.1 hA.1 hW.1 hOA hOW hh)
  rw [H.Hm_rep ⟨hO, hA, hB, hOA, hOB, hBl⟩ hW hA hAB hL hAW]
  exact H.hm_simetrico hO hA hB hW hOA hOB hBl hL

/-- **La homotecia queda determinada por cualquier par** `X ↦ Hm X` (con `X ≠ O`). -/
theorem Hm_cambio (H : Carta o π h) (K : Hom o π h O A B) {X Y : α} (hX : Afin o π h X)
    (hY : Afin o π h Y) (hOX : O ≠ X) :
    Hm o π h O X (Hm o π h O A B X) Y = Hm o π h O A B Y := by
  by_cases hAB : A = B
  · subst hAB; rw [Hm_igual, Hm_igual, Hm_igual]
  obtain ⟨hX', hX'O, hX'l⟩ := H.Hm_spec K hX hOX
  have K' : Hom o π h O X (Hm o π h O A B X) := ⟨K.hO, hX, hX', hOX, Ne.symm hX'O, hX'l⟩
  by_cases hOY : O = Y
  · subst hOY; rw [H.Hm_O K, H.Hm_O K']
  obtain ⟨hO, hA, hB, hOA, hOB, hBl⟩ := K
  have rOA := recta_afin H.pla H.rh H.hle hO hA hOA
  have rOX := recta_afin H.pla H.rh H.hle hO hX hOX
  have rOY := recta_afin H.pla H.rh H.hle hO hY hOY
  have K0 : Hom o π h O A B := ⟨hO, hA, hB, hOA, hOB, hBl⟩
  by_cases hXl : X ≤ O ⊔ A
  swap
  · -- `X` fuera de `OA`
    have eX : Hm o π h O A B X = hm h O A B X := Hm_fuera hAB hXl
    have hXX : X ≠ Hm o π h O A B X := eX ▸ H.hm_ne hO hA hB hX hOA hBl hAB hXl
    by_cases hYX : Y ≤ O ⊔ X
    · have hAX : ¬ A ≤ O ⊔ X := fun hh => hXl (recta_simetrica hO.1 hA.1 hX.1 hOA hOX hh)
      have hYl : ¬ Y ≤ O ⊔ A := fun hh => hOY (H.por_O hO hA hX hOA hOX hXl hY.1 hh hYX).symm
      rw [H.Hm_rep K' hA hY hXX hAX hYl, eX, H.hm_simetrico hO hA hB hX hOA hOB hBl hXl,
        Hm_fuera hAB hYl]
    · rw [H.Hm_rep K0 hX hY hAB hXl hYX, ← eX, Hm_fuera hXX hYX]
  have eOX : O ⊔ X = O ⊔ A := sup_eq_rec rOA.1 hO.1 hX.1 le_sup_left hXl hOX
  by_cases hYl : Y ≤ O ⊔ A
  swap
  · -- `X` en `OA`, `Y` fuera: se calcula con `Y`
    have hXY : ¬ X ≤ O ⊔ Y := fun hh => hYl (eOX ▸ recta_simetrica hO.1 hX.1 hY.1 hOX hOY hh)
    obtain ⟨hY', y1, -, hY'O, -⟩ := H.hm_spec hO hA hB hY hOA hOB hBl hYl
    have hYY := H.hm_ne hO hA hB hY hOA hBl hAB hYl
    have eX : Hm o π h O A B X = hm h O Y (hm h O A B Y) X := H.Hm_rep K0 hY hX hAB hYl hXY
    have hXX : X ≠ Hm o π h O A B X := by
      rw [eX]; exact H.hm_ne hO hY hY' hX hOY y1 hYY hXY
    rw [Hm_fuera hXX (eOX ▸ hYl), Hm_fuera hAB hYl, eX]
    exact H.hm_simetrico hO hY hY' hX hOY (Ne.symm hY'O) y1 hXY
  have eOY : O ⊔ Y = O ⊔ A := sup_eq_rec rOA.1 hO.1 hY.1 le_sup_left hYl hOY
  obtain ⟨W, hW, w1⟩ := H.libre1 rOA.1
  have w2 : ¬ W ≤ O ⊔ X := eOX ▸ w1
  have w3 : ¬ W ≤ O ⊔ Y := eOY ▸ w1
  have hOW : O ≠ W := fun e => w1 (e ▸ le_sup_left)
  have hXW : ¬ X ≤ O ⊔ W := fun hh => w2 (recta_simetrica hO.1 hX.1 hW.1 hOX hOW hh)
  have hYW : ¬ Y ≤ O ⊔ W := fun hh => w3 (recta_simetrica hO.1 hY.1 hW.1 hOY hOW hh)
  obtain ⟨hW', v1, -, hW'O, -⟩ := H.hm_spec hO hA hB hW hOA hOB hBl w1
  have eX : Hm o π h O A B X = hm h O W (hm h O A B W) X := H.Hm_rep K0 hW hX hAB w1 hXW
  have hXX : X ≠ Hm o π h O A B X := by
    rw [eX]; exact H.hm_ne hO hW hW' hX hOW v1 (H.hm_ne hO hA hB hW hOA hBl hAB w1) hXW
  have eW : hm h O X (Hm o π h O A B X) W = hm h O A B W := by
    rw [eX]; exact H.hm_simetrico hO hW hW' hX hOW (Ne.symm hW'O) v1 hXW
  rw [H.Hm_rep K0 hW hY hAB w1 hYW, H.Hm_rep K' hW hY hXX w2 hYW, eW]

theorem Hm_afin (H : Carta o π h) (K : Hom o π h O A B) {X : α} (hX : Afin o π h X) :
    Afin o π h (Hm o π h O A B X) := by
  by_cases hOX : O = X
  · subst hOX; rw [H.Hm_O K]; exact K.hO
  exact (H.Hm_spec K hX hOX).1

/-- Composición fuera de la recta `OA`. -/
theorem Hm_comp_fuera (H : Carta o π h) (K1 : Hom o π h O A B) {C : α}
    (K2 : Hom o π h O B C) (K3 : Hom o π h O A C) {Y : α} (hY : Afin o π h Y)
    (hYl : ¬ Y ≤ O ⊔ A) : Hm o π h O B C (Hm o π h O A B Y) = Hm o π h O A C Y := by
  by_cases hAB : A = B
  · subst hAB; rw [Hm_igual]
  by_cases hBC : B = C
  · subst hBC; rw [Hm_igual]
  obtain ⟨hO, hA, hB, hOA, hOB, hBl⟩ := K1
  have rOA := recta_afin H.pla H.rh H.hle hO hA hOA
  have eOB : O ⊔ B = O ⊔ A := sup_eq_rec rOA.1 hO.1 hB.1 le_sup_left hBl hOB
  obtain ⟨hY1, y1, -, hY1O, hY1l, dY1⟩ := H.hm_spec hO hA hB hY hOA hOB hBl hYl
  have hOY : O ≠ Y := fun e => hYl (e ▸ le_sup_left)
  have hAY : A ≠ Y := fun e => hYl (e ▸ le_sup_right)
  have rOY := recta_afin H.pla H.rh H.hle hO hY hOY
  have eOY : O ⊔ hm h O A B Y = O ⊔ Y := sup_eq_rec rOY.1 hO.1 hY1.1 le_sup_left y1 (Ne.symm hY1O)
  rw [Hm_fuera hAB hYl, Hm_fuera hBC (eOB ▸ hY1l)]
  show (O ⊔ hm h O A B Y) ⊓ (C ⊔ (B ⊔ hm h O A B Y) ⊓ h) = _
  rw [eOY, dY1]
  by_cases hAC : A = C
  · subst hAC
    rw [Hm_igual, H.linea_dir hA hY hAY]
    have rAY := recta_afin H.pla H.rh H.hle hA hY hAY
    exact corte_eq H.pla rOY.1 rAY.1 rOY.2.1 rAY.2.1
      (fun e => hYl (recta_simetrica hO.1 hA.1 hY.1 hOA hOY (by rw [e]; exact le_sup_left))) hY.1 le_sup_right le_sup_right
  · rw [Hm_fuera hAC hYl]; rfl

/-- **Composición de homotecias de centro `O`**: `Hm B C ∘ Hm A B = Hm A C`. -/
theorem Hm_comp (H : Carta o π h) (K1 : Hom o π h O A B) {C : α} (K2 : Hom o π h O B C)
    {Y : α} (hY : Afin o π h Y) : Hm o π h O B C (Hm o π h O A B Y) = Hm o π h O A C Y := by
  have rOA := recta_afin H.pla H.rh H.hle K1.hO K1.hA K1.hOA
  have eOB : O ⊔ B = O ⊔ A := sup_eq_rec rOA.1 K1.hO.1 K1.hB.1 le_sup_left K1.hBl K1.hOB
  have K3 : Hom o π h O A C := ⟨K1.hO, K1.hA, K2.hB, K1.hOA, K2.hOB, eOB ▸ K2.hBl⟩
  by_cases hYl : Y ≤ O ⊔ A
  swap
  · exact H.Hm_comp_fuera K1 K2 K3 hY hYl
  by_cases hOY : O = Y
  · subst hOY; rw [H.Hm_O K1, H.Hm_O K2, H.Hm_O K3]
  obtain ⟨W, hW, hL⟩ := H.libre1 rOA.1
  have hOW : O ≠ W := fun e => hL (e ▸ le_sup_left)
  obtain ⟨hW1, hW1O, hW1l⟩ := H.Hm_spec K1 hW hOW
  have KW1 : Hom o π h O W (Hm o π h O A B W) := ⟨K1.hO, hW, hW1, hOW, Ne.symm hW1O, hW1l⟩
  obtain ⟨hW2, hW2O, hW2l⟩ := H.Hm_spec K2 hW1 (Ne.symm hW1O)
  have KW2 : Hom o π h O (Hm o π h O A B W) (Hm o π h O B C (Hm o π h O A B W)) :=
    ⟨K1.hO, hW1, hW2, Ne.symm hW1O, Ne.symm hW2O, hW2l⟩
  have rOW := recta_afin H.pla H.rh H.hle K1.hO hW hOW
  have eOW1 : O ⊔ Hm o π h O A B W = O ⊔ W := sup_eq_rec rOW.1 K1.hO.1 hW1.1 le_sup_left hW1l
    (Ne.symm hW1O)
  have KW3 : Hom o π h O W (Hm o π h O B C (Hm o π h O A B W)) :=
    ⟨K1.hO, hW, hW2, hOW, Ne.symm hW2O, eOW1 ▸ hW2l⟩
  have hYW : ¬ Y ≤ O ⊔ W := fun hh =>
    hOY (H.por_O K1.hO K1.hA hW K1.hOA hOW hL hY.1 hYl hh).symm
  have eW : Hm o π h O B C (Hm o π h O A B W) = Hm o π h O A C W := H.Hm_comp_fuera K1 K2 K3 hW hL
  have hZ := H.Hm_afin K1 hY
  rw [← H.Hm_cambio K2 hW1 hZ (Ne.symm hW1O), ← H.Hm_cambio K1 hW hY hOW,
    ← H.Hm_cambio K3 hW hY hOW, ← eW]
  exact H.Hm_comp_fuera KW1 KW2 KW3 hY hYW

theorem Hom.inv (H : Carta o π h) (K : Hom o π h O A B) : Hom o π h O B A := by
  have rOA := recta_afin H.pla H.rh H.hle K.hO K.hA K.hOA
  have e : O ⊔ B = O ⊔ A := sup_eq_rec rOA.1 K.hO.1 K.hB.1 le_sup_left K.hBl K.hOB
  exact ⟨K.hO, K.hB, K.hA, K.hOB, K.hOA, e ▸ le_sup_right⟩

theorem Hm_inv (H : Carta o π h) (K : Hom o π h O A B) {Y : α} (hY : Afin o π h Y) :
    Hm o π h O B A (Hm o π h O A B Y) = Y := by
  rw [H.Hm_comp K (K.inv H) hY, Hm_igual]

theorem Hm_inj (H : Carta o π h) (K : Hom o π h O A B) {X Y : α} (hX : Afin o π h X)
    (hY : Afin o π h Y) (e : Hm o π h O A B X = Hm o π h O A B Y) : X = Y := by
  rw [← H.Hm_inv K hX, e, H.Hm_inv K hY]

/-- **La homotecia es una dilatación**: conserva las direcciones. -/
theorem Hm_dil (H : Carta o π h) (K : Hom o π h O A B) {X Y : α} (hX : Afin o π h X)
    (hY : Afin o π h Y) (hXY : X ≠ Y) :
    Hm o π h O A B Y ≤ Hm o π h O A B X ⊔ (X ⊔ Y) ⊓ h := by
  by_cases hOX : O = X
  · subst hOX
    rw [H.Hm_O K, H.linea_dir K.hO hY hXY]
    exact (H.Hm_spec K hY hXY).2.2
  obtain ⟨hX', hX'O, hX'l⟩ := H.Hm_spec K hX hOX
  have rOX := recta_afin H.pla H.rh H.hle K.hO hX hOX
  have hdXO := H.dir hX K.hO (Ne.symm hOX)
  have eX' : Hm o π h O A B X ⊔ (X ⊔ O) ⊓ h = O ⊔ X :=
    rec_eq (H.por_dir hX' hdXO inf_le_right).2.1 rOX.1
      (sup_le hX'l (by rw [sup_comm X O]; exact inf_le_left))
  by_cases hOY : O = Y
  · subst hOY; rw [H.Hm_O K, eX']; exact le_sup_left
  have K' : Hom o π h O X (Hm o π h O A B X) := ⟨K.hO, hX, hX', hOX, Ne.symm hX'O, hX'l⟩
  rw [← H.Hm_cambio K hX hY hOX]
  by_cases hXX : X = Hm o π h O A B X
  · rw [← hXX, Hm_igual, H.linea_dir hX hY hXY]; exact le_sup_right
  by_cases hYl : Y ≤ O ⊔ X
  · have eXY : X ⊔ Y = O ⊔ X := sup_eq_rec rOX.1 hX.1 hY.1 le_sup_right hYl hXY
    have : (X ⊔ Y) ⊓ h = (X ⊔ O) ⊓ h := by rw [eXY, sup_comm O X]
    rw [this, eX']
    have rOY := recta_afin H.pla H.rh H.hle K.hO hY hOY
    have eOY : O ⊔ Y = O ⊔ X := sup_eq_rec rOX.1 K.hO.1 hY.1 le_sup_left hYl hOY
    exact eOY ▸ (H.Hm_spec K' hY hOY).2.2
  rw [Hm_fuera hXX hYl]
  exact (H.hm_spec K.hO hX hX' hY hOX (Ne.symm hX'O) hX'l hYl).2.2.1

/-- **La homotecia lleva paralelogramos a paralelogramos.** -/
theorem Hm_tr (H : Carta o π h) (K : Hom o π h O A B) {P Q Y : α} (hP : Afin o π h P)
    (hQ : Afin o π h Q) (hY : Afin o π h Y) (hPQ : P ≠ Q) (hYl : ¬ Y ≤ P ⊔ Q) :
    Hm o π h O A B (tr h P Q Y) =
      tr h (Hm o π h O A B P) (Hm o π h O A B Q) (Hm o π h O A B Y) := by
  obtain ⟨hS, -, -, hSY, hSQ, -, dYS, dQS⟩ := H.tr_spec hP hQ hY hPQ hYl
  set S := tr h P Q Y
  have hPY : P ≠ Y := fun e => hYl (e ▸ le_sup_left)
  set f := Hm o π h O A B
  have fP := H.Hm_afin K hP
  have fQ := H.Hm_afin K hQ
  have fY := H.Hm_afin K hY
  have fS := H.Hm_afin K hS
  have nPQ : f P ≠ f Q := fun e => hPQ (H.Hm_inj K hP hQ e)
  have nPY : f P ≠ f Y := fun e => hPY (H.Hm_inj K hP hY e)
  have dPQ := H.dir hP hQ hPQ
  have dPY := H.dir hP hY hPY
  have e1 : (f P ⊔ f Q) ⊓ h = (P ⊔ Q) ⊓ h :=
    H.dir_eq fP fQ nPQ dPQ inf_le_right (H.Hm_dil K hP hQ hPQ)
  have e2 : (f P ⊔ f Y) ⊓ h = (P ⊔ Y) ⊓ h :=
    H.dir_eq fP fY nPY dPY inf_le_right (H.Hm_dil K hP hY hPY)
  have hYl' : ¬ f Y ≤ f P ⊔ f Q := by
    intro hh
    have e3 : f P ⊔ f Y = f P ⊔ f Q :=
      sup_eq_rec (recta_afin H.pla H.rh H.hle fP fQ nPQ).1 fP.1 fY.1 le_sup_left hh nPY
    apply hYl
    apply H.misma_dir hP hQ hY hPQ hPY
    rw [← e1, ← e2, e3]
  have k1 : f S ≤ f Y ⊔ (f P ⊔ f Q) ⊓ h := by
    rw [e1, ← dYS]; exact H.Hm_dil K hY hS (Ne.symm hSY)
  have k2 : f S ≤ f Q ⊔ (f P ⊔ f Y) ⊓ h := by
    rw [e2, ← dQS]; exact H.Hm_dil K hQ hS (Ne.symm hSQ)
  exact H.tr_unico fP fQ fY nPQ hYl' fS.1 k1 k2

/-- **La homotecia es aditiva** (respecto de la suma con origen `O`). -/
theorem Hm_suma (H : Carta o π h) (K : Hom o π h O A B) {X Y : α} (hX : Afin o π h X)
    (hY : Afin o π h Y) :
    Hm o π h O A B (suma o π h O X Y) =
      suma o π h O (Hm o π h O A B X) (Hm o π h O A B Y) := by
  by_cases hOX : O = X
  · subst hOX; rw [cero_suma, H.Hm_O K, cero_suma]
  by_cases hOY : O = Y
  · subst hOY; rw [H.suma_cero K.hO hX, H.Hm_O K, H.suma_cero K.hO (H.Hm_afin K hX)]
  obtain ⟨fX, fXO, fXl⟩ := H.Hm_spec K hX hOX
  obtain ⟨fY, fYO, fYl⟩ := H.Hm_spec K hY hOY
  have rOX := recta_afin H.pla H.rh H.hle K.hO hX hOX
  have eOfX : O ⊔ (Hm o π h O A B X) = O ⊔ X := sup_eq_rec rOX.1 K.hO.1 fX.1 le_sup_left fXl (Ne.symm fXO)
  by_cases hYl : Y ≤ O ⊔ X
  swap
  · have hfYl : ¬ (Hm o π h O A B Y) ≤ O ⊔ (Hm o π h O A B X) := by
      rw [eOfX]; intro hh
      exact fYO (H.por_O K.hO hX hY hOX hOY hYl fY.1 hh fYl)
    unfold suma
    rw [T_fuera hOX hYl, H.Hm_tr K K.hO hX hY hOX hYl, H.Hm_O K, T_fuera (Ne.symm fXO) hfYl]
  -- `Y` en la recta `OX`: paralelogramo por un punto `W` fuera
  obtain ⟨W, hW, hL⟩ := H.libre1 rOX.1
  have hOW : O ≠ W := fun e => hL (e ▸ le_sup_left)
  have hd := H.dir K.hO hX hOX
  have eOd : O ⊔ (O ⊔ X) ⊓ h = O ⊔ X := H.linea_dir K.hO hX hOX
  have off {P Z : α} (hP : Afin o π h P) (hPl : ¬ P ≤ O ⊔ X) (hZ : Afin o π h Z)
      (hZl : Z ≤ O ⊔ X) : ¬ Z ≤ P ⊔ (O ⊔ X) ⊓ h := by
    intro hh
    have := H.paralelas_corte K.hO hP hd inf_le_right (by rw [eOd]; exact hPl) hZ.1
      (by rw [eOd]; exact hZl) hh
    exact hZ.2.2 (this ▸ inf_le_right)
  obtain ⟨hW', -, -, hW'W, -, -, dWW, -⟩ := H.tr_spec K.hO hX hW hOX hL
  have eWW := H.linea_tr K.hO hX hW hOX hL
  have hYWW : ¬ Y ≤ W ⊔ tr h O X W := by rw [eWW]; exact off hW hL hY hYl
  have eT : suma o π h O X Y = tr h W (tr h O X W) Y := by
    unfold suma; exact H.T_rep K.hO hX hW hY hOX hL (off hW hL hY hYl)
  have fW := (H.Hm_spec K hW hOW)
  have hfWl : ¬ (Hm o π h O A B W) ≤ O ⊔ (Hm o π h O A B X) := by
    rw [eOfX]; intro hh
    exact fW.2.1 (H.por_O K.hO hX hW hOX hOW hL fW.1.1 hh fW.2.2)
  have hfY : (Hm o π h O A B Y) ≤ O ⊔ (Hm o π h O A B X) := by
    rw [eOfX]
    have rOY := recta_afin H.pla H.rh H.hle K.hO hY hOY
    have : O ⊔ Y = O ⊔ X := sup_eq_rec rOX.1 K.hO.1 hY.1 le_sup_left hYl hOY
    exact this ▸ fYl
  have hd' := H.dir K.hO fX (Ne.symm fXO)
  have eOd' : (O ⊔ (Hm o π h O A B X)) ⊓ h = (O ⊔ X) ⊓ h := by rw [eOfX]
  have hfYoff : ¬ (Hm o π h O A B Y) ≤ (Hm o π h O A B W) ⊔ (O ⊔ (Hm o π h O A B X)) ⊓ h := by
    rw [eOd']; exact off fW.1 (eOfX ▸ hfWl) fY (eOfX ▸ hfY)
  rw [eT, H.Hm_tr K hW hW' hY (Ne.symm hW'W) hYWW, H.Hm_tr K K.hO hX hW hOX hL, H.Hm_O K]
  unfold suma
  rw [H.T_rep K.hO fX fW.1 fY (Ne.symm fXO) hfWl hfYoff]

end Carta

end HilbertIIIV
