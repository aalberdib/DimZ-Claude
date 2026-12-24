import EspacioKn.Total

/-!
# El anillo de coordenadas no depende del origen, de la unidad ni de la recta

Con la estructura vectorial de origen `O`, la suma de origen `O'` es `X − O' + Y`
(`sumaE_origen`), y la homotecia de centro `O'` que lleva `E'` a `O' + a • (E' − O')` es
`X ↦ O' + a • (X − O')` (`mulE_origen`). Por eso `a ↦ O' + a • (E' − O')` es un isomorfismo del
anillo de la recta `O ⊔ E` en el de cualquier otra recta afín `O' ⊔ E'` de la ventana.
-/

set_option linter.unusedSectionVars false

namespace HilbertIIIV

open Resto Resto.Valuado Orden

variable {α : Type*} [Lattice α] [Valuado α]

namespace EspAf

variable {o Ω I O E : α} {S : EspAf o Ω I} {C : Carta.Coord o Ω I O E}

/-- Traslaciones: `X +_{O'} Y = (X − O') + Y`. -/
theorem sumaE_origen (O' X Y : Vc S C) :
    sumaE o Ω I O'.1 X.1 Y.1 = ((X - O') + Y).1 := by
  by_cases hOX : O' = X
  · subst hOX
    rw [sub_self, zero_add]; exact S.cero_sumaE O'.2 Y.2
  have hOX' : O'.1 ≠ X.1 := fun e => hOX (Subtype.ext e)
  by_cases hY : Y.1 ≤ O'.1 ⊔ X.1
  · -- `O', X, Y` alineados: hay un plano con `O`
    obtain ⟨π, hπ, hπΩ, c, o', x⟩ := S.plano3 C.hO O'.2 X.2
    have y := hY.trans (sup_le o' x)
    have H := S.carta hπ hπΩ C.hO c
    have kO := baja (π := π) C.hO c
    have kO' := baja (π := π) O'.2 o'
    have kX := baja (π := π) X.2 x
    have kY := baja (π := π) Y.2 y
    -- `D = X − O'` en la carta
    have hD : (X - O').1 = T o π (π ⊓ I) O'.1 O X.1 := by
      let _ := H.grupo kO
      let Xp : Carta.Pts o π (π ⊓ I) := ⟨X.1, kX⟩
      let Op : Carta.Pts o π (π ⊓ I) := ⟨O'.1, kO'⟩
      have h1 := H.resta_val kO Op Xp
      set D' : Carta.Pts o π (π ⊓ I) := Xp - Op with hD'
      have h2 : D' + Op = Xp := sub_add_cancel Xp Op
      let D : Vc S C := ⟨D'.1, subeA hπΩ D'.2⟩
      have h4 : D + O' = X := by
        apply Subtype.ext
        rw [Vc_add, S.sumaE_eq C.hO D.2 O'.2 hπ hπΩ c D'.2.2.1 o']
        exact congrArg Subtype.val h2
      rw [← h1, ← h4, add_sub_cancel_right]
    have hDπ : (X - O').1 ≤ π := by
      rw [hD]
      by_cases e : O'.1 = O
      · rw [e, Carta.T_igual]; exact x
      · exact (H.T_spec kO' kO kX e).1.2.1
    rw [Vc_add, S.sumaE_eq C.hO (X - O').2 Y.2 hπ hπΩ c hDπ y,
      S.sumaE_eq O'.2 X.2 Y.2 hπ hπΩ o' x y, hD, suma, suma, H.T_conm kO' kO kX,
      H.T_cambio kO' kX kO kY]
  · -- paralelogramo
    have hOY : O' ≠ Y := fun e => hY (e ▸ le_sup_left)
    rw [S.sumaE_tr O'.2 X.2 Y.2 hOX' hY]
    set P : Vc S C := (X - O') + Y with hP
    have hYP : Y ≠ P := by
      intro e
      have : X - O' = 0 := by simpa [hP] using e.symm
      exact hOX (sub_eq_zero.1 this).symm
    have hXP : X ≠ P := by
      intro e
      have h1 : Y - O' = 0 := by
        have : P - X = Y - O' := by rw [hP]; abel
        rw [← this, ← e, sub_self]
      exact hOY (sub_eq_zero.1 h1).symm
    have e1 : P - Y = X - O' := by rw [hP]; abel
    have e2 : P - X = Y - O' := by rw [hP]; abel
    have d1 := (dir_resta hYP).2
    have d2 := (dir_resta hXP).2
    rw [e1, (dir_resta hOX).2] at d1
    rw [e2, (dir_resta hOY).2] at d2
    exact (S.tr_unico O'.2 X.2 Y.2 hOX' hY P.2.1
      (S.en_dir Y.2 P.2 (fun e => hYP (Subtype.ext e)) d1.symm)
      (S.en_dir X.2 P.2 (fun e => hXP (Subtype.ext e)) d2.symm)).symm

variable (S C) in
/-- Un punto afín, como vector de `V`. -/
def pt {X : α} (hX : Afin o Ω I X) : Vc S C := ⟨X, hX⟩

open Classical in
/-- `X ↦ O' + a • (X − O')`, como función en los objetos. -/
private noncomputable def homo (O' : Vc S C) (a : Kc S C) (X : α) : α :=
  if hX : Afin o Ω I X then (O' + a • (S.pt C hX - O')).1 else X

private theorem homo_de (O' : Vc S C) (a : Kc S C) (X : Vc S C) :
    homo O' a X.1 = (O' + a • (X - O')).1 := by
  unfold homo; rw [dite_eq_left X.2]; rfl

/-- Homotecias: con centro `O'` y unidad `E'`, multiplicar por `O' + a • (E' − O')` es
`X ↦ O' + a • (X − O')`. -/
theorem mulE_origen (O' E' X : Vc S C) (hOE : O' ≠ E') (a : Kc S C) :
    mulE o Ω I O'.1 E'.1 (O' + a • (E' - O')).1 X.1 = (O' + a • (X - O')).1 := by
  have C' : Carta.Coord o Ω I O'.1 E'.1 := ⟨O'.2, E'.2, fun e => hOE (Subtype.ext e)⟩
  obtain ⟨π, hπ, hπΩ, c, e, x⟩ := S.plano3 O'.2 E'.2 X.2
  have H := S.carta hπ hπΩ O'.2 c
  have D := bajaC (π := π) C' c e
  have ha : Carta.EnL o Ω I O'.1 E'.1 (O' + a • (E' - O')).1 :=
    ⟨(O' + a • (E' - O')).2, (rectasE hOE).2 ⟨a, rfl⟩⟩
  -- `homo` conserva las rectas por `O'`
  have tz (Y : Vc S C) : (O' + a • (Y - O')).1 ≤ O'.1 ⊔ Y.1 := by
    by_cases h : O' = Y
    · subst h; rw [sub_self, smul_zero, add_zero]; exact le_sup_left
    · exact (rectasE h).2 ⟨a, rfl⟩
  have hen : Carta.Endo o π (π ⊓ I) O'.1 (homo O' a) := by
    refine ⟨fun Y hY => ?_, fun Y Z hY hZ => ?_, fun Y hY => ?_⟩
    · obtain ⟨Y', rfl⟩ : ∃ Y' : Vc S C, Y'.1 = Y := ⟨S.pt C (subeA hπΩ hY), rfl⟩
      rw [homo_de]
      exact baja (O' + a • (Y' - O')).2 ((tz Y').trans (sup_le c hY.2.1))
    · obtain ⟨Y', rfl⟩ : ∃ Y' : Vc S C, Y'.1 = Y := ⟨S.pt C (subeA hπΩ hY), rfl⟩
      obtain ⟨Z', rfl⟩ : ∃ Z' : Vc S C, Z'.1 = Z := ⟨S.pt C (subeA hπΩ hZ), rfl⟩
      have hs : suma o π (π ⊓ I) O'.1 Y'.1 Z'.1 = ((Y' - O') + Z').1 := by
        rw [← sumaE_origen O' Y' Z', S.sumaE_eq O'.2 Y'.2 Z'.2 hπ hπΩ c hY.2.1 hZ.2.1]
      rw [hs, homo_de, homo_de O' a Y', homo_de O' a Z',
        ← S.sumaE_eq O'.2 (O' + a • (Y' - O')).2 (O' + a • (Z' - O')).2 hπ hπΩ c
          ((tz Y').trans (sup_le c hY.2.1)) ((tz Z').trans (sup_le c hZ.2.1)), sumaE_origen]
      congr 1
      have : (Y' - O') + Z' - O' = (Y' - O') + (Z' - O') := by abel
      rw [this, smul_add]; abel
    · exact (homo_de O' a (S.pt C (subeA hπΩ hY))).le.trans (tz _)
  rw [S.mulE_eq C' ha X.2 hπ hπΩ c e x, ← homo_de O' a X]
  refine H.uniq D.hO D.hE D.hOE (H.mul_endo D (bajaL ha c e)) hen ?_ (baja X.2 x)
  rw [H.mul_uno D (bajaL ha c e), homo_de]

/-- **La ventana tiene un solo anillo de coordenadas.** Para toda otra recta afín `O' ⊔ E'` de la
ventana, `a ↦ O' + a • (E' − O')` es un isomorfismo de anillos. -/
theorem anillo_unico (S : EspAf o Ω I) (C : Carta.Coord o Ω I O E) {O' E' : α}
    (C' : Carta.Coord o Ω I O' E') :
    ∃ φ : Kc S C ≃+* Kc S C', ∀ a,
      (φ a).1 = (S.pt C C'.hO + a • (S.pt C C'.hE - S.pt C C'.hO)).1 := by
  let P : Vc S C := S.pt C C'.hO
  let Q : Vc S C := S.pt C C'.hE
  have hPQ : P ≠ Q := fun e => C'.hOE (congrArg Subtype.val e)
  have hv : Q - P ≠ 0 := fun e => hPQ (sub_eq_zero.1 e).symm
  let f : Kc S C → Kc S C' := fun a =>
    ⟨(P + a • (Q - P)).1, (P + a • (Q - P)).2, (rectasE hPQ).2 ⟨a, rfl⟩⟩
  have fv (a : Kc S C) : (f a).1 = (P + a • (Q - P)).1 := rfl
  have hinj : Function.Injective f := by
    intro a b h
    have h1 : P + a • (Q - P) = P + b • (Q - P) :=
      Subtype.ext (show (f a).1 = (f b).1 from congrArg Subtype.val h)
    exact smul_left_injective _ hv (add_left_cancel h1)
  have hsur : Function.Surjective f := by
    intro b
    obtain ⟨a, ha⟩ := (rectasE (S := S) (C := C) (Z := ⟨b.1, b.2.1⟩) hPQ).1 b.2.2
    exact ⟨a, Subtype.ext (show (P + a • (Q - P)).1 = b.1 by rw [← ha])⟩
  refine ⟨{ Equiv.ofBijective f ⟨hinj, hsur⟩ with map_mul' := ?_, map_add' := ?_ }, fv⟩
  · intro a b
    show f (a * b) = f a * f b
    apply Subtype.ext
    have e := mulE_origen P Q (P + b • (Q - P)) hPQ a
    rw [add_sub_cancel_left, ← mul_smul] at e
    rw [S.Kc_mulE C']
    exact e.symm
  · intro a b
    show f (a + b) = f a + f b
    apply Subtype.ext
    have e := sumaE_origen P (P + a • (Q - P)) (P + b • (Q - P))
    have e2 : P + a • (Q - P) - P + (P + b • (Q - P)) = P + (a + b) • (Q - P) := by
      rw [add_smul]; abel
    rw [e2] at e
    rw [S.Kc_addE C']
    exact e.symm

end EspAf

end HilbertIIIV
