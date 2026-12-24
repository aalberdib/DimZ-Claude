import AnillosFondos.Global
import SinRombos.Modelos
import HilbertIIIV.PequenosLin

/-!
# Los modelos `Lin K`, `Afin K` y `DosH K`: un solo anillo, `K`

En los tres modelos toda ventana `[o, Ω]`, sobre un fondo de cualquier nivel, es el retículo de
subespacios de `K^N` (`lin_coord`, `afin_coord`, `dosH_coord`), y los tres son gruesos. `Afin K` y
`DosH K` no son retículos: hay fondos sin cota inferior común, y aun así el anillo es el mismo.
-/

namespace AnillosFondos

open Module Resto Resto.Valuado HilbertIIIV Orden Dimz Dimz.Sato

universe u

variable {K : Type u} [Field K]

/-- Toda ventana de `Lin K` es el retículo de subespacios de `K^N`, con `N` su altura. -/
theorem lin_coord {o Ω : Sato.Lin K} (h : o ≤ Ω) {N : ℕ}
    (hN : RedModular.δr Ω = RedModular.δr o + N) : Coord K N o Ω := by
  obtain ⟨a, b, -, ho, hΩ⟩ := ventana2 o.2 Ω.2
  let U' : Submodule K Ω.1 := o.1.comap Ω.1.subtype
  have fin : FiniteDimensional K (Ω.1 ⧸ U') := by
    have : FiniteDimensional K (Wd K a b) := inferInstance
    have : FiniteDimensional K (Ω.1 ⊓ Wd K a b : Submodule K (ℤ →₀ K)) :=
      Submodule.finiteDimensional_of_le inf_le_right
    refine Module.Finite.of_surjective
      (U'.mkQ.comp (Submodule.inclusion (inf_le_left : Ω.1 ⊓ Wd K a b ≤ Ω.1))) fun q => ?_
    obtain ⟨⟨w, hw⟩, rfl⟩ := U'.mkQ_surjective q
    have hw' := hw
    rw [← decomp hΩ] at hw'
    obtain ⟨s, hs, d, hd, rfl⟩ := Submodule.mem_sup.1 hw'
    refine ⟨⟨d, hd⟩, ?_⟩
    refine (Submodule.Quotient.eq U').2 ?_
    show d - (s + d) ∈ o.1
    rw [sub_add_cancel_right]
    exact Submodule.neg_mem _ (ho.2.1 hs)
  have c : Coord K (finrank K (Ω.1 ⧸ U')) o.1 Ω.1 := intervalo_cociente h
  let e : Set.Icc o Ω ≃o Set.Icc o.1 Ω.1 :=
    { toFun := fun x => ⟨x.1.1, x.2.1, x.2.2⟩
      invFun := fun x => ⟨⟨x.1, a, b, ho.1, ho.2.1.trans x.2.1, x.2.2.trans hΩ.2.2⟩, x.2.1, x.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  have c := c.trans_iso e
  have := c.altura_eq RedModular.intermedio
  have : finrank K (Ω.1 ⧸ U') = N := by
    have h1 : RedModular.δr Ω = RedModular.δr o + (finrank K (Ω.1 ⧸ U') : ℤ) := this
    omega
  rwa [this] at c

theorem grueso_lin : Grueso (P := Sato.Lin K) RedModular.δr := by
  intro o a b ha hb hab
  exact lin_tresPuntos o (a ⊔ b) a b ha hb le_sup_left le_sup_right hab

theorem afin_coord {o Ω : Sato.Afin K} (h : o ≤ Ω) {N : ℕ}
    (hN : RedGraduada.δr Ω = RedGraduada.δr o + N) : Coord K N o Ω := by
  have c : Coord K N (SinRombos.afinALin o) (SinRombos.afinALin Ω) := lin_coord h hN
  exact c.trans_iso
    { toFun := fun x => ⟨SinRombos.afinALin x.1, x.2.1, x.2.2⟩
      invFun := fun x => ⟨⟨x.1.1, SinRombos.esAfin_of_le x.2.1⟩, x.2.1, x.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }

theorem grueso_afin : Grueso (P := Sato.Afin K) RedGraduada.δr := by
  intro o a b ha hb hab
  obtain ⟨c, hc, h1, h2, h3⟩ := grueso_lin (SinRombos.afinALin o) (SinRombos.afinALin a)
    (SinRombos.afinALin b) ha hb (fun e => hab (Subtype.ext (congrArg (fun x => x.1) e)))
  exact ⟨⟨c.1, SinRombos.esAfin_of_le hc.1⟩, hc, h1,
    fun e => h2 (Subtype.ext (congrArg (fun x => x.1) e)),
    fun e => h3 (Subtype.ext (congrArg (fun x => x.1) e))⟩

theorem dosH_coord {o Ω : DosH K} (h : o ≤ Ω) {N : ℕ}
    (hN : RedGraduada.δr Ω = RedGraduada.δr o + N) : Coord K N o Ω := by
  have c : Coord K N (SinRombos.dosHALin o) (SinRombos.dosHALin Ω) := lin_coord h hN
  exact c.trans_iso
    { toFun := fun x => ⟨SinRombos.dosHALin x.1, x.2.1, x.2.2⟩
      invFun := fun x => ⟨⟨x.1.1, SinRombos.esDosH_of_le x.2.1⟩, x.2.1, x.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }

theorem grueso_dosH : Grueso (P := DosH K) RedGraduada.δr := by
  intro o a b ha hb hab
  obtain ⟨c, hc, h1, h2, h3⟩ := grueso_lin (SinRombos.dosHALin o) (SinRombos.dosHALin a)
    (SinRombos.dosHALin b) ha hb (fun e => hab (Subtype.ext (congrArg (fun x => x.1) e)))
  exact ⟨⟨c.1, SinRombos.esDosH_of_le hc.1⟩, hc, h1,
    fun e => h2 (Subtype.ext (congrArg (fun x => x.1) e)),
    fun e => h3 (Subtype.ext (congrArg (fun x => x.1) e))⟩

/-! ## La hipótesis, leída en el cociente por congruencia -/

section Clase

open Dimz.Conglomerado Dimz.EstructuraConglomerado Hilbert.Puente

set_option warn.classDefReducibility false in
attribute [local instance] EstructuraConglomerado.congSetoid

/-- Si en un modelo `u` es el orden `≤`, ser grueso se lee igual en el cociente. -/
theorem grueso_clase {P : Type u} [SemilatticeSup P] [EstructuraConglomerado P] [Ax2O P] [Ax3O P]
    (hu : ∀ A B : P, A ≤ᵤ B ↔ A ≤ B) (h : Grueso (P := P) δ) :
    Grueso (P := ClaseO P) Hilbert.EstructuraO.δ := by
  intro o a b ha hb hab
  induction o using Quotient.inductionOn with
  | h O =>
  induction a using Quotient.inductionOn with
  | h A =>
  induction b using Quotient.inductionOn with
  | h B =>
    have hAB : A ≠ B := fun e => hab (e ▸ rfl)
    obtain ⟨C, hC, h1, h2, h3⟩ := h O A B ⟨(hu _ _).1 ha.1, ha.2⟩ ⟨(hu _ _).1 hb.1, hb.2⟩ hAB
    have ne {X : P} (hX : C ≠ X) : (⟦C⟧ : ClaseO P) ≠ ⟦X⟧ := fun e => by
      have h4 : C ≅ₜ X := Quotient.exact e
      exact hX (le_antisymm ((hu _ _).1 (prop13b h4)) ((hu _ _).1 (prop13b h4.symm)))
    refine ⟨⟦C⟧, ⟨(hu _ _).2 hC.1, hC.2⟩, ?_, ne h2, ne h3⟩
    have h5 := @le_sup_left (ClaseO P) _ ⟦A⟧ ⟦B⟧
    have h6 := @le_sup_right (ClaseO P) _ ⟦A⟧ ⟦B⟧
    exact (hu _ _).2 (h1.trans (sup_le ((hu A (A ⇧ B)).1 h5) ((hu B (A ⇧ B)).1 h6)))

theorem grueso_clase_lin : Grueso (P := ClaseO (Sato.Lin K)) Hilbert.EstructuraO.δ :=
  grueso_clase (fun _ _ => RedModular.u_iff) grueso_lin

theorem grueso_clase_afin : Grueso (P := ClaseO (Sato.Afin K)) Hilbert.EstructuraO.δ :=
  grueso_clase (fun _ _ => RedGraduada.u_iff) grueso_afin

theorem grueso_clase_dosH : Grueso (P := ClaseO (DosH K)) Hilbert.EstructuraO.δ :=
  grueso_clase (fun _ _ => RedGraduada.u_iff) grueso_dosH

end Clase

end AnillosFondos
