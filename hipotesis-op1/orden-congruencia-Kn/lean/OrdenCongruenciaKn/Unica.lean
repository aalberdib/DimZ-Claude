import OrdenCongruenciaKn.Orden
import OrdenFinal.Proyectividad

/-!
# El orden de `K` determina la separación de toda la ventana

* `sep_igual_de_X`: dos separaciones de una recta que coinciden en las cuaternas con un punto fijo `x`
  coinciden.
* `separacion_unica`: dos separaciones con AxO1 y AxO2 que dan los mismos positivos en la recta
  `O ⊔ E` coinciden en todas las rectas de la ventana, también en las de `I`.
-/

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace HilbertIIIV

open Resto Resto.Valuado Orden Congruencia

theorem sep_igual_de_X {P : Type*} {L : Set P} {T T' : P → P → P → P → Prop} (hs : Sep L T)
    (hs' : Sep L T') {x : P} (hx : x ∈ L) (h : ∀ a b c, T a b c x ↔ T' a b c x) {a b c d : P}
    (H : T a b c d) : T' a b c d := by
  obtain ⟨ha, hb, hc, hd⟩ := hs.mem H
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := hs.dist H
  by_cases xd : x = d
  · subst xd; exact (h _ _ _).1 H
  by_cases xc : x = c
  · subst xc; exact hs'.simD ((h _ _ _).1 (hs.simD H))
  by_cases xb : x = b
  · subst xb; exact hs'.simC ((h _ _ _).1 (hs.simC H))
  by_cases xa : x = a
  · subst xa; exact hs'.simC (hs'.simD ((h _ _ _).1 (hs.simD (hs.simC H))))
  rcases Sep.sep_parte hs H hx xa xb xc with k | k
  · have n1 := Lados.dos_lados hs k H
    have k' := (h _ _ _).1 k
    have n2 : ¬ T' a b x d := fun m => n1 (hs.simD ((h _ _ _).2 (hs'.simD m)))
    exact Lados.cambia_lado hs' (hs'.simD k') n2 hd d3.symm d5.symm
  · have n1 := Lados.dos_lados hs (hs.simD k) (hs.simD H)
    have k' := (h _ _ _).1 (hs.simD k)
    have n2 : ¬ T' a b x c := fun m => n1 (hs.simD ((h _ _ _).2 (hs'.simD m)))
    exact hs'.simD (Lados.cambia_lado hs' (hs'.simD k') n2 hc d2.symm d4.symm)

variable {α : Type*} [Lattice α] [Valuado α]
variable {R R' : α → α → α → α → Prop} {o Ω I O E : α}

namespace EspAf

variable (S : EspAf o Ω I) (C : Carta.Coord o Ω I O E)

/-- «Entre», escrito solo con los positivos de la recta `O ⊔ E`. -/
theorem entre_pos (h1 : AxO1 R) (h2 : AxO2 R) (A B D : Vc S C) : EntreV R S C A B D ↔
    A ≠ D ∧ ∃ t : Kc S C, PosV R S C t ∧ PosV R S C (1 - t) ∧ B = A + t • (D - A) := by
  obtain ⟨lo, hs, hp, he⟩ := orden_espacio S C h1 h2
  rw [he]
  unfold Ent
  simp only [← hp, sub_pos]

/-- **El orden de `K` determina la separación en toda la ventana.** -/
theorem separacion_unica (h1 : AxO1 R) (h2 : AxO2 R) (h1' : AxO1 R') (h2' : AxO2 R')
    (hp : ∀ r : Kc S C, PosV R S C r ↔ PosV R' S C r) {ℓ : α} (hℓ : Rec o ℓ) (hℓΩ : ℓ ≤ Ω)
    (a b c d : α) : SepEn R o ℓ a b c d ↔ SepEn R' o ℓ a b c d := by
  have hent : ∀ A B D : Vc S C, EntreV R S C A B D ↔ EntreV R' S C A B D := fun A B D => by
    rw [S.entre_pos C h1 h2, S.entre_pos C h1' h2']; simp only [hp]
  -- rectas que no están en `I`
  have afin : ∀ {m : α}, Rec o m → m ≤ Ω → ¬ m ≤ I → ∀ a b c d,
      (SepEn R o m a b c d ↔ SepEn R' o m a b c d) := by
    intro m hm hmΩ hmI a b c d
    have hx : m ⊓ I ∈ Ptos o m := by
      refine ⟨⟨le_inf hm.1 S.oI, ?_⟩, inf_le_left⟩
      have := S.v_inf hmΩ hmI
      have := hm.2
      omega
    have aX : ∀ {Y : α}, Y ∈ Ptos o m → Y ≠ m ⊓ I → Afin o Ω I Y := fun hY hne =>
      ⟨hY.1, hY.2.trans hmΩ, fun h => hne (pto_eq hY.1 hx.1 (le_inf hY.2 h))⟩
    have key : ∀ {R R' : α → α → α → α → Prop}, AxO1 R →
        (∀ A B D : Vc S C, EntreV R S C A B D → EntreV R' S C A B D) → ∀ a b c,
        SepEn R o m a b c (m ⊓ I) → SepEn R' o m a b c (m ⊓ I) := by
      intro R R' h1 hent a b c h
      obtain ⟨d1, d2, d3, d4, d5, d6⟩ := (h1 o m hm).dist h
      obtain ⟨-, ha, hb, hc, -⟩ := id h
      have e : a ⊔ b = m := sup_eq_rec hm ha.1 hb.1 ha.2 hb.2 d1
      have := hent (S.pt C (aX ha d3)) (S.pt C (aX hc d6)) (S.pt C (aX hb d5)) (by
        show SepEn R o (a ⊔ b) a b c ((a ⊔ b) ⊓ I)
        rw [e]; exact h)
      have h' : SepEn R' o (a ⊔ b) a b c ((a ⊔ b) ⊓ I) := this
      rwa [e] at h'
    have iff3 : ∀ a b c, SepEn R o m a b c (m ⊓ I) ↔ SepEn R' o m a b c (m ⊓ I) := fun a b c =>
      ⟨key h1 (fun A B D => (hent A B D).1) a b c, key h1' (fun A B D => (hent A B D).2) a b c⟩
    exact ⟨sep_igual_de_X (h1 o m hm) (h1' o m hm) hx iff3,
      sep_igual_de_X (h1' o m hm) (h1 o m hm) hx (fun a b c => (iff3 a b c).symm)⟩
  by_cases hℓI : ℓ ≤ I
  swap
  · exact afin hℓ hℓΩ hℓI a b c d
  -- rectas de `I`: se proyectan desde `O`
  have pers : ∀ {R R' : α → α → α → α → Prop}, AxO1 R → AxO2 R → AxO2 R' →
      (∀ {m : α}, Rec o m → m ≤ Ω → ¬ m ≤ I → ∀ a b c d,
        (SepEn R o m a b c d ↔ SepEn R' o m a b c d)) →
      SepEn R o ℓ a b c d → SepEn R' o ℓ a b c d := by
    intro R R' h1 h2 h2' afin h
    obtain ⟨-, ha, hb, hc, hd⟩ := id h
    have hab := ((h1 o ℓ hℓ).dist h).1
    have hO := C.hO
    have hOℓ : ¬ O ≤ ℓ := fun h => hO.2.2 (h.trans hℓI)
    have hπ := plano_recta_punto hℓ hO.1 hOℓ
    obtain ⟨Q, hQ, hQl, hQO, eQ⟩ := S.tercero hO ha.1 (ha.2.trans hℓI)
    have hQb : Q ≠ b := fun e => hQ.2.2 (e ▸ hb.2.trans hℓI)
    have hm := (pto_inf hQ.1 hb.1 hQb).2
    have hQπ : Q ≤ ℓ ⊔ O := hQl.trans (sup_le le_sup_right (ha.2.trans le_sup_left))
    have hmπ : Q ⊔ b ≤ ℓ ⊔ O := sup_le hQπ (hb.2.trans le_sup_left)
    have hOm : ¬ O ≤ Q ⊔ b := by
      intro h
      have e1 : O ⊔ Q = Q ⊔ b := sup_eq_rec hm hO.1 hQ.1 h le_sup_left hQO.symm
      have h3 : a ≤ Q ⊔ b := by rw [← e1, eQ]; exact le_sup_right
      have e2 : a ⊔ b = Q ⊔ b := sup_eq_rec hm ha.1 hb.1 h3 le_sup_right hab
      have : Q ≤ ℓ := le_sup_left.trans (e2.ge.trans (sup_le ha.2 hb.2))
      exact hQ.2.2 (this.trans hℓI)
    have hmI : ¬ Q ⊔ b ≤ I := fun h => hQ.2.2 (le_sup_left.trans h)
    have hmΩ : Q ⊔ b ≤ Ω := sup_le hQ.2.1 (hb.2.trans hℓΩ)
    have p1 := OrdenFinal.persp_iff h2 hπ hℓ hm le_sup_left hmπ hO.1 le_sup_right hOℓ hOm ha hb hc hd
    have p2 := OrdenFinal.persp_iff h2' hπ hℓ hm le_sup_left hmπ hO.1 le_sup_right hOℓ hOm ha hb hc hd
    exact p2.2 ((afin hm hmΩ hmI _ _ _ _).1 (p1.1 h))
  exact ⟨pers h1 h2 h2' (fun h h' h'' => afin h h' h''),
    pers h1' h2' h2 (fun h h' h'' a b c d => (afin h h' h'' a b c d).symm)⟩

end EspAf

end HilbertIIIV
