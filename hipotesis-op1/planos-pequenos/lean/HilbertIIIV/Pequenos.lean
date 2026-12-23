import HilbertIIIV.Plano

/-!
# Planos pequeños: el anillo de coordenadas con tres puntos por recta

Con las versiones de `Traslaciones`, `Homotecias` y `Anillo` de esta carpeta, `Carta` solo pide
que cada recta del plano tenga **tres** puntos, así que los planos de orden 2, 3, 4 y 5 quedan
incluidos. Todo es relativo a un fondo `o` de cualquier nivel.

* `puntos_de_ventana`: en una ventana generada, `TresPuntos` ya da tres puntos en cada recta.
* `anillo_en_ventana_tres`, `plano_K2_en_ventana_tres`: el anillo de división y el plano `K²` en
  ventanas de altura ≥ 4, **sin ninguna hipótesis sobre el número de puntos** fuera de `TresPuntos`.
* `desPl_orden2`: el plano de orden 2 cumple Desargues sin suponerlo (sus triángulos en
  perspectiva son siempre degenerados: la configuración de Fano).
* `conm_de_finita`, `orden_potencia_primo`: si la recta tiene finitos puntos afines, el anillo es
  un cuerpo conmutativo (Wedderburn) y su número de elementos es potencia de un primo.

No se agrega ningún axioma.
-/

set_option linter.unusedSectionVars false

namespace HilbertIIIV

open Resto Resto.Valuado Orden

variable {α : Type*} [Lattice α] [Valuado α]

variable {o π h : α}

/-! ## El anillo, con sus operaciones a la vista -/

/-- Los puntos afines de `O ⊔ E` son un anillo de división **con cero `O`, uno `E`, la suma por
traslaciones y el producto por homotecias**. (Decir solo «existe un anillo de división en ese
conjunto» sería casi vacío para una recta finita.) -/
def EsAnillo (o π h O E : α) : Prop :=
  ∃ R : DivisionRing (Carta.Lin o π h O E), (R.zero).1 = O ∧ (R.one).1 = E ∧
    (∀ a b, (R.add a b).1 = suma o π h O a.1 b.1) ∧ ∀ a b, (R.mul a b).1 = mul o π h O E a.1 b.1

theorem Carta.esAnillo (H : Carta o π h) {O E : α} (C : Carta.Coord o π h O E) :
    EsAnillo o π h O E := ⟨H.anillo C, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-! ## En ventanas -/

/-- En una ventana generada con `TresPuntos`, toda recta tiene al menos tres puntos. -/
theorem puntos_de_ventana {Ω : α} (hg : Generada o Ω) (h3 : TresPuntos o Ω) (hπΩ : π ≤ Ω) :
    Puntos o π 3 := by
  classical
  intro ℓ hℓ hℓπ
  have hgℓ := generada_sub hg hℓ.1 (hℓπ.trans hπΩ)
  have hℓo : ℓ ≠ o := fun e => by have := hℓ.2; rw [e] at this; omega
  obtain ⟨a, ha, haℓ, -⟩ := hgℓ o le_rfl hℓ.1 hℓo.symm
  have haℓ' : a ≠ ℓ := fun e => by have := hℓ.2; rw [← e, ha.2] at this; omega
  obtain ⟨b, hb, hbℓ, hba⟩ := hgℓ a ha.1 haℓ haℓ'
  have hab : a ≠ b := fun e => hba (e ▸ le_rfl)
  obtain ⟨c, hc, hcab, hca, hcb⟩ := h3 a b ha hb (haℓ.trans (hℓπ.trans hπΩ))
    (hbℓ.trans (hℓπ.trans hπΩ)) hab
  refine ⟨{a, b, c}, ?_, ?_⟩
  · rw [Finset.card_eq_three.2 ⟨a, b, c, hab, Ne.symm hca, Ne.symm hcb, rfl⟩]
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with e | e | e <;> rw [e]
    exacts [⟨ha, haℓ⟩, ⟨hb, hbℓ⟩, ⟨hc, hcab.trans (sup_le haℓ hbℓ)⟩]

/-- La carta de un plano de una ventana de altura ≥ 4, sin pedir nada más. -/
theorem carta_en_ventana {Ω : α} (hg : Generada o Ω) (h3 : TresPuntos o Ω)
    (h4 : v o + 4 ≤ v Ω) (hπ : Pla o π) (hπΩ : π ≤ Ω) (hh : Rec o h) (hhπ : h ≤ π)
    (hA : ∃ P, Afin o π h P) : Carta o π h :=
  .de_tres hπ hh hhπ (desPl_de_ventana hg h3 h4 hπ hπΩ) hA (puntos_de_ventana hg h3 hπΩ)

/-- **Anillo de coordenadas en todo nivel y todo orden.** En una ventana generada de altura ≥ 4
con tres puntos por recta, cada recta afín de cada plano es un anillo de división. Incluye los
planos de orden 2, 3, 4 y 5. -/
theorem anillo_en_ventana_tres {Ω : α} (hg : Generada o Ω) (h3 : TresPuntos o Ω)
    (h4 : v o + 4 ≤ v Ω) (hπ : Pla o π) (hπΩ : π ≤ Ω) (hh : Rec o h) (hhπ : h ≤ π)
    {O E : α} (C : Carta.Coord o π h O E) : EsAnillo o π h O E :=
  (carta_en_ventana hg h3 h4 hπ hπΩ hh hhπ ⟨O, C.hO⟩).esAnillo C

/-- **El plano es `K²`, en todo nivel y todo orden** (sin los 8 puntos por recta). -/
theorem plano_K2_en_ventana_tres {Ω : α} (hg : Generada o Ω) (h3 : TresPuntos o Ω)
    (h4 : v o + 4 ≤ v Ω) (hπ : Pla o π) (hπΩ : π ≤ Ω) (hh : Rec o h) (hhπ : h ≤ π)
    {O E : α} (C : Carta.Coord o π h O E) :
    ∃ H : Carta o π h,
      letI := H.anillo C; letI := H.grupo C.hO; letI := H.modulo C;
      ∃ E' : Carta.Pts o π h, ¬ E'.1 ≤ O ⊔ E ∧
        ∃ Φ : Carta.Pts o π h ≃ₗ[Carta.Lin o π h O E] (Fin 2 → Carta.Lin o π h O E),
          Φ ⟨E, C.hE⟩ = Pi.single 0 1 ∧ Φ E' = Pi.single 1 1 ∧
          ∀ X P Z : Carta.Pts o π h, X ≠ P →
            (Z.1 ≤ X.1 ⊔ P.1 ↔ ∃ a : Carta.Lin o π h O E, Φ Z = Φ X + a • (Φ P - Φ X)) :=
  ⟨carta_en_ventana hg h3 h4 hπ hπΩ hh hhπ ⟨O, C.hO⟩,
    (carta_en_ventana hg h3 h4 hπ hπΩ hh hhπ ⟨O, C.hO⟩).plano_K2 C⟩

/-! ## El plano de orden 2 no necesita la hipótesis de Desargues -/

/-- Toda recta de `π` tiene a lo sumo tres puntos (orden ≤ 2). -/
def ALoSumoTres (o π : α) : Prop :=
  ∀ ℓ, Rec o ℓ → ℓ ≤ π → ∀ a b c d, Pto o a → Pto o b → Pto o c → Pto o d → a ≤ ℓ → b ≤ ℓ →
    c ≤ ℓ → d ≤ ℓ → a ≠ b → a ≠ c → b ≠ c → d = a ∨ d = b ∨ d = c

/-- **En un plano de orden 2, Desargues vale siempre**: si `PQR` y `P'Q'R'` están en perspectiva
desde `O`, entonces `P', Q', R'` están alineados, y no hay configuración no degenerada. -/
theorem desPl_orden2 (hπ : Pla o π) (h2 : ALoSumoTres o π) : DesPl o π := by
  intro O P Q R P' Q' R' hO hP hQ hR hP' hQ' hR' hOπ hPπ hQπ hRπ hP'π hQ'π hR'π
    hOP hOQ hOR hOP' hOQ' hOR' hPP hQQ hRR hPQ hRPQ hPQ' hRPQ' hPl hQl hRl l1 l2 l3
  exfalso
  have uni {L M X Y : α} (hL : Rec o L) (hM : Rec o M) (hne : L ≠ M) (hX : Pto o X) (hXL : X ≤ L)
      (hXM : X ≤ M) (hY : Pto o Y) (hYL : Y ≤ L) (hYM : Y ≤ M) : Y = X := by
    by_contra hYX
    exact hne ((sup_eq_rec hL hY hX hYL hXL hYX).symm.trans (sup_eq_rec hM hY hX hYM hXM hYX))
  -- en una recta `OX = {O, X, X'}`, el corte con otra recta que no pasa por `O` ni por `X` es `X'`
  have tercero {X X' L : α} (hX : Pto o X) (hX' : Pto o X') (hXπ : X ≤ π) (hOX : O ≠ X)
      (hOX' : O ≠ X') (hXX : X ≠ X') (hXl : X' ≤ O ⊔ X) (hL : Rec o L) (hLπ : L ≤ π)
      (hOL : ¬ O ≤ L) (hXL : ¬ X ≤ L) : X' ≤ L := by
    have r := (pto_inf hO hX hOX).2
    have hne : O ⊔ X ≠ L := fun e => hOL (e ▸ le_sup_left)
    have hZ := corte hπ r hL (sup_le hOπ hXπ) hLπ hne
    rcases h2 _ r (sup_le hOπ hXπ) O X X' _ hO hX hX' hZ le_sup_left le_sup_right hXl inf_le_left
      hOX hOX' hXX with e | e | e
    · exact absurd (e ▸ inf_le_right) hOL
    · exact absurd (e ▸ inf_le_right) hXL
    · exact e ▸ inf_le_right
  -- si `O` está en `XY`, los puntos de `OX` y de `OY` coinciden
  have hPR : P ≠ R := fun e => hRPQ (e ▸ le_sup_left)
  have hQR : Q ≠ R := fun e => hRPQ (e ▸ le_sup_right)
  have rPQ := (pto_inf hP hQ hPQ).2
  have rPR := (pto_inf hP hR hPR).2
  have rQR := (pto_inf hQ hR hQR).2
  have rPQ' := (pto_inf hP' hQ' hPQ').2
  have col {X X' Y Y' : α} (hX : Pto o X) (hX' : Pto o X') (hY : Pto o Y) (hY' : Pto o Y')
      (hOX : O ≠ X) (hOX' : O ≠ X') (hOY : O ≠ Y) (hOY' : O ≠ Y') (hXY : X ≠ Y)
      (hXl : X' ≤ O ⊔ X) (hYl : Y' ≤ O ⊔ Y) (hne : X ⊔ Y ≠ X' ⊔ Y') (hXY' : X' ≠ Y') :
      ¬ O ≤ X ⊔ Y := by
    intro hh
    have r := (pto_inf hX hY hXY).2
    have e1 : O ⊔ X = X ⊔ Y := sup_eq_rec r hO hX hh le_sup_left hOX
    have e2 : O ⊔ Y = X ⊔ Y := sup_eq_rec r hO hY hh le_sup_right hOY
    exact hne (sup_eq_rec r hX' hY' (e1 ▸ hXl) (e2 ▸ hYl) hXY').symm
  have hPR' : P' ≠ R' := fun e => hRPQ' (e ▸ le_sup_left)
  have hQR' : Q' ≠ R' := fun e => hRPQ' (e ▸ le_sup_right)
  have oPQ := col hP hP' hQ hQ' hOP hOP' hOQ hOQ' hPQ hPl hQl l1 hPQ'
  have oPR := col hP hP' hR hR' hOP hOP' hOR hOR' hPR hPl hRl l2 hPR'
  have oQR := col hQ hQ' hR hR' hOQ hOQ' hOR hOR' hQR hQl hRl l3 hQR'
  have hPQR : ¬ P ≤ Q ⊔ R := by
    intro hh
    have : P ⊔ Q = Q ⊔ R := sup_eq_rec rQR hP hQ hh le_sup_left hPQ
    exact hRPQ (this ▸ le_sup_right)
  have hQPR : ¬ Q ≤ P ⊔ R := by
    intro hh
    have : P ⊔ Q = P ⊔ R := sup_eq_rec rPR hP hQ le_sup_left hh hPQ
    exact hRPQ (this ▸ le_sup_right)
  -- `P' ∈ QR`, `Q' ∈ PR`
  have kP : P' ≤ Q ⊔ R := tercero hP hP' hPπ hOP hOP' hPP hPl rQR (sup_le hQπ hRπ) oQR hPQR
  have kQ : Q' ≤ P ⊔ R := tercero hQ hQ' hQπ hOQ hOQ' hQQ hQl rPR (sup_le hPπ hRπ) oPR hQPR
  -- `P'Q'` no pasa por `O` ni por `R`, luego pasa por `R'`
  have nO : ¬ O ≤ P' ⊔ Q' := by
    intro hh
    have rOP := (pto_inf hO hP hOP).2
    have rOQ := (pto_inf hO hQ hOQ).2
    have e1 : O ⊔ P' = P' ⊔ Q' := sup_eq_rec rPQ' hO hP' hh le_sup_left hOP'
    have e2 : O ⊔ Q' = P' ⊔ Q' := sup_eq_rec rPQ' hO hQ' hh le_sup_right hOQ'
    have e3 : O ⊔ P' = O ⊔ P := sup_eq_rec rOP hO hP' le_sup_left hPl hOP'
    have e4 : O ⊔ Q' = O ⊔ Q := sup_eq_rec rOQ hO hQ' le_sup_left hQl hOQ'
    have e5 : O ⊔ P = O ⊔ Q := e3.symm.trans (e1.trans (e2.symm.trans e4))
    have : P ⊔ Q = O ⊔ P := sup_eq_rec rOP hP hQ le_sup_right (e5 ▸ le_sup_right) hPQ
    exact oPQ (this ▸ le_sup_left)
  have hRP' : R ≠ P' := by
    intro e
    have rOP := (pto_inf hO hP hOP).2
    have : P ⊔ R = O ⊔ P := sup_eq_rec rOP hP hR le_sup_right (e ▸ hPl) hPR
    exact oPR (this ▸ le_sup_left)
  have hRQ' : R ≠ Q' := by
    intro e
    have rOQ := (pto_inf hO hQ hOQ).2
    have : Q ⊔ R = O ⊔ Q := sup_eq_rec rOQ hQ hR le_sup_right (e ▸ hQl) hQR
    exact oQR (this ▸ le_sup_left)
  have nR : ¬ R ≤ P' ⊔ Q' := by
    intro hh
    have e1 : R ⊔ P' = P' ⊔ Q' := sup_eq_rec rPQ' hR hP' hh le_sup_left hRP'
    have e2 : R ⊔ P' = Q ⊔ R := sup_eq_rec rQR hR hP' le_sup_right kP hRP'
    have e3 : R ⊔ Q' = P' ⊔ Q' := sup_eq_rec rPQ' hR hQ' hh le_sup_right hRQ'
    have e4 : R ⊔ Q' = P ⊔ R := sup_eq_rec rPR hR hQ' le_sup_right kQ hRQ'
    have : Q ⊔ R = P ⊔ R := e2.symm.trans (e1.trans (e3.symm.trans e4))
    exact hPQR (this ▸ le_sup_left)
  exact hRPQ' (tercero hR hR' hRπ hOR hOR' hRR hRl rPQ' (sup_le hP'π hQ'π) nO nR)

/-- **Plano de orden 2 suelto**: con exactamente tres puntos por recta, el anillo existe sin
suponer Desargues ni ventana alrededor. -/
theorem anillo_orden2 (hπ : Pla o π) (hh : Rec o h) (hhπ : h ≤ π) (h3 : Puntos o π 3)
    (h2 : ALoSumoTres o π) {O E : α} (C : Carta.Coord o π h O E) :
    EsAnillo o π h O E :=
  (Carta.de_tres hπ hh hhπ (desPl_orden2 hπ h2) ⟨O, C.hO⟩ h3).esAnillo C

/-! ## Rectas finitas: el anillo es un cuerpo conmutativo -/

namespace Carta

variable {O E : α}

/-- **Wedderburn en coordenadas**: si la recta tiene finitos puntos afines, el producto es
conmutativo. -/
theorem conm_de_finita (H : Carta o π h) (C : Coord o π h O E) [Finite (Lin o π h O E)] :
    letI := H.anillo C; ∀ a b : Lin o π h O E, a * b = b * a := by
  letI := H.anillo C
  intro a b
  exact (littleWedderburn (Lin o π h O E)).mul_comm a b

/-- El número de puntos afines de una recta finita (el orden del plano) es potencia de un primo.
Entre los pequeños: 2, 3, 4 y 5 sí; 6 no. -/
theorem orden_potencia_primo (H : Carta o π h) (C : Coord o π h O E) [Finite (Lin o π h O E)] :
    IsPrimePow (Nat.card (Lin o π h O E)) := by
  letI := H.anillo C
  letI := littleWedderburn (Lin o π h O E)
  letI := Fintype.ofFinite (Lin o π h O E)
  rw [Nat.card_eq_fintype_card]
  exact FiniteField.isPrimePow_card _

end Carta

end HilbertIIIV
