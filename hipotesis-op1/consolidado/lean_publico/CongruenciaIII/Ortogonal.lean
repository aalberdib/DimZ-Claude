import CongruenciaIII.Carta
import HilbertIIIV.Ortogonalidad

/-!
# El dato que queda: la ortogonalidad en la recta impropia

El dato mínimo es una *ortogonalidad*: una involución `ι` sin puntos fijos de los
puntos de la recta impropia `h`. Aquí se prueba que toda congruencia con III.1–III.5 da una
(`ortogonalidad_de_III`), que sus perpendiculares son las de `ι`, y que `ι` determina la
congruencia (`iota_determina`). Todo en cualquier nivel.
-/

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace Congruencia

open HilbertIIIV Resto Resto.Valuado Orden HilbertIIIV.Carta

variable {α : Type*} [Lattice α] [Valuado α]
variable {S : α → α → α → α → Prop} {o π h O E : α}
variable (H : Carta o π h) (C : Coord o π h O E)

/-- Dirección del vector `n`: el punto impropio de la recta `O ⊔ n`. -/
def dirV (o π h O : α) (n : Pts o π h) : α := (O ⊔ n.1) ⊓ h

include H C in
/-- Toda dirección es la de algún vector. -/
theorem existe_vector (h1 : AxO1 S) {X : α} (hX : Pto o X) (hXh : X ≤ h) :
    ∃ n : Pts o π h, n.1 ≠ O ∧ dirV o π h O n = X := by
  have pO := H.por_dir C.hO hX hXh
  have pE := H.por_dir C.hE hX hXh
  have rL := C.recta H
  obtain ⟨W, hW, hL⟩ := libre_de_infinitas H.pla H.rh H.hle H.punto (infinitas_orden H h1)
    [O ⊔ E, E ⊔ X] (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨H.no_plano rL, H.no_plano pE.2.1⟩)
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hL
  have hEW : E ≠ W := fun e => hL.1 (e ▸ le_sup_right)
  have rEW := recta_afin H.pla H.rh H.hle C.hE hW hEW
  have hO' : ¬ O ≤ E ⊔ W := fun hh => hL.1 (by
    have := sup_eq_rec rEW.1 C.hO.1 C.hE.1 hh le_sup_left C.hOE
    rw [this]; exact le_sup_right)
  have hne : O ⊔ X ≠ E ⊔ W := fun e => hO' (e ▸ le_sup_left)
  have pR := corte H.pla pO.2.1 rEW.1 pO.2.2.1 rEW.2.1 hne
  set R := (O ⊔ X) ⊓ (E ⊔ W) with hR
  have hRO : R ≠ O := fun e => hO' (e ▸ inf_le_right)
  have hRh : ¬ R ≤ h := by
    intro hh
    have e1 : R = X := pO.2.2.2.2 ▸ pto_eq pR (pO.2.2.2.2.symm ▸ hX) (le_inf inf_le_left hh)
    apply hL.2
    have hXl : X ≤ E ⊔ W := e1 ▸ inf_le_right
    rw [sup_eq_rec rEW.1 C.hE.1 hX le_sup_left hXl pE.1]; exact le_sup_right
  have hRA : Afin o π h R := ⟨pR, inf_le_left.trans pO.2.2.1, hRh⟩
  exact ⟨⟨R, hRA⟩, hRO, H.dir_eq C.hO hRA hRO.symm hX hXh inf_le_left⟩

/-- Dos vectores tienen la misma dirección si y solo si uno es múltiplo del otro. -/
theorem dirV_eq {n m : Pts o π h} (hn : n.1 ≠ O) (hm : m.1 ≠ O) :
    letI := H.anillo C; letI := H.grupo C.hO; letI := H.modulo C;
    dirV o π h O n = dirV o π h O m ↔ ∃ k : Lin o π h O E, m = k • n := by
  letI := H.anillo C; letI := H.grupo C.hO; letI := H.modulo C
  constructor
  · intro e
    obtain ⟨k, hk⟩ := (H.linea_O C hn).1 (H.misma_dir C.hO n.2 m.2 hn.symm hm.symm e)
    exact ⟨k, hk.symm⟩
  · rintro ⟨k, hk⟩
    have hle := (H.linea_O C (Y := m) hn).2 ⟨k, hk.symm⟩
    have rn := recta_afin H.pla H.rh H.hle C.hO n.2 hn.symm
    unfold dirV
    rw [sup_eq_rec rn.1 C.hO.1 m.2.1 le_sup_left hle hm.symm]

section
variable {seg : Pts o π h → Pts o π h → Pts o π h → Pts o π h → Prop}
  {ang : Pts o π h → Pts o π h → Pts o π h → Pts o π h → Pts o π h → Pts o π h → Prop}

/-- La ortogonalidad `ι` **es la de la congruencia** `ang`: `n ⟂ m` (ángulos iguales con `n` y con
`−n`) si y solo si `ι` lleva la dirección de `n` a la de `m`. -/
def EsIota (H : Carta o π h) (C : Coord o π h O E)
    (ang : Pts o π h → Pts o π h → Pts o π h → Pts o π h → Pts o π h → Pts o π h → Prop)
    (ι : α → α) : Prop :=
  letI := H.anillo C; letI := H.grupo C.hO; letI := H.modulo C;
  ∀ n m : Pts o π h, n.1 ≠ O → m.1 ≠ O →
    (Congruencia.Perp (Lin o π h O E) ang n m ↔
      HilbertIIIV.Perp h ι (O ⊔ n.1) (O ⊔ m.1))

/-- **Toda congruencia da una ortogonalidad en la recta impropia**, y sus
perpendiculares son las de `ι`. -/
theorem ortogonalidad_de_III (h1 : AxO1 S) (h2 : AxO2 S)
    (M : HilbertIII (EntreP S o π h) seg ang) :
    ∃ ι : α → α, Ortogonalidad o h ι ∧ EsIota H C ang ι := by
  classical
  letI := H.anillo C; letI := H.grupo C.hO; letI := H.modulo C
  obtain ⟨lo, hs, hp⟩ := anillo_ordenado h1 h2 H C
  have e : EntreP S o π h = Ent (Lin o π h O E) := by
    funext A B D; exact propext (entre_iff H C h1 h2 hp A B D)
  rw [e] at M
  have h3 := plano2_carta H C h1 h2
  obtain ⟨e0, f0, B⟩ := existe_marco M h3
  have nz : ∀ {n : Pts o π h}, n ≠ 0 → n.1 ≠ O := fun hn e' => hn (Subtype.ext e')
  -- toda dirección tiene una perpendicular
  have tot : ∀ X, Pto o X ∧ X ≤ h → ∃ n m : Pts o π h,
      Congruencia.Perp (Lin o π h O E) ang n m ∧ dirV o π h O n = X := by
    rintro X ⟨hX, hXh⟩
    obtain ⟨n, hn, hd⟩ := existe_vector H C h1 hX hXh
    obtain ⟨a, b, hab⟩ := h3.2 e0 f0 B.1.1 n
    have hne : ¬ (a = 0 ∧ b = 0) := by
      rintro ⟨rfl, rfl⟩; exact hn (by rw [hab]; simp; rfl)
    have := (giro M h3 B hne).1
    rw [← hab] at this
    exact ⟨n, _, this, hd⟩
  choose! N Q hNQ hN using tot
  let ι : α → α := fun X => dirV o π h O (Q X)
  -- la dirección de la perpendicular solo depende de la dirección
  have fn : ∀ {n m : Pts o π h}, Congruencia.Perp (Lin o π h O E) ang n m →
      ι (dirV o π h O n) = dirV o π h O m := by
    intro n m p
    have hn := nz p.1.ne_left
    have hX : Pto o (dirV o π h O n) ∧ dirV o π h O n ≤ h :=
      ⟨H.dir C.hO n.2 hn.symm, inf_le_right⟩
    have q := hNQ _ hX
    obtain ⟨k, hk⟩ := (dirV_eq H C (nz q.1.ne_left) hn).1 (hN _ hX)
    have hk0 : k ≠ 0 := by rintro rfl; exact p.1.ne_left (by rw [hk, zero_smul])
    have q' := Perp.smul1 M h3 q hk0
    rw [← hk] at q'
    exact (dirV_eq H C (nz q.1.ne_right) (nz p.1.ne_right)).2 (perp_unico' M h3 q' p)
  refine ⟨ι, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro X hX hXh
    exact H.dir C.hO (Q X).2 (nz (hNQ X ⟨hX, hXh⟩).1.ne_right).symm
  · intro X _ _; exact inf_le_right
  · intro X hX hXh e'
    have q := hNQ X ⟨hX, hXh⟩
    obtain ⟨k, hk⟩ := (dirV_eq H C (nz q.1.ne_left) (nz q.1.ne_right)).1
      ((hN X ⟨hX, hXh⟩).trans e'.symm)
    exact q.1.no_mult k hk
  · intro X hX hXh
    have q := hNQ X ⟨hX, hXh⟩
    have := fn (Perp.symm M h3 q)
    rw [hN X ⟨hX, hXh⟩] at this
    exact this
  · intro n m hn hm
    constructor
    · intro p; exact fn p
    · intro p
      have hX : Pto o (dirV o π h O n) ∧ dirV o π h O n ≤ h :=
        ⟨H.dir C.hO n.2 hn.symm, inf_le_right⟩
      have q := hNQ _ hX
      obtain ⟨k, hk⟩ := (dirV_eq H C (nz q.1.ne_left) hn).1 (hN _ hX)
      obtain ⟨l, hl⟩ := (dirV_eq H C (nz q.1.ne_right) hm).1 p
      have hk0 : k ≠ 0 := by rintro rfl; exact hn (by rw [hk, zero_smul]; rfl)
      have hl0 : l ≠ 0 := by rintro rfl; exact hm (by rw [hl, zero_smul]; rfl)
      rw [hk, hl]
      exact Perp.smul1 M h3 (Perp.smul2 M h3 q hl0) hk0

/-- **La ortogonalidad determina la congruencia**: si dos congruencias del plano tienen la misma
`ι`, comparan igual los segmentos y los ángulos. -/
theorem iota_determina (h1 : AxO1 S) (h2 : AxO2 S)
    {seg' : Pts o π h → Pts o π h → Pts o π h → Pts o π h → Prop}
    {ang' : Pts o π h → Pts o π h → Pts o π h → Pts o π h → Pts o π h → Pts o π h → Prop}
    (M : HilbertIII (EntreP S o π h) seg ang) (M' : HilbertIII (EntreP S o π h) seg' ang')
    {ι : α → α} (hι : EsIota H C ang ι) (hι' : EsIota H C ang' ι) :
    (∀ {A B D F : Pts o π h}, A ≠ B → D ≠ F → (seg A B D F ↔ seg' A B D F)) ∧
    ∀ {A V B A' V' B' : Pts o π h}, V ≠ A → ¬ Col (EntreP S o π h) V A B → V' ≠ A' →
      ¬ Col (EntreP S o π h) V' A' B' → (ang A V B A' V' B' ↔ ang' A V B A' V' B') := by
  letI := H.anillo C; letI := H.grupo C.hO; letI := H.modulo C
  obtain ⟨lo, hs, hp⟩ := anillo_ordenado h1 h2 H C
  have e : EntreP S o π h = Ent (Lin o π h O E) := by
    funext A B D; exact propext (entre_iff H C h1 h2 hp A B D)
  rw [e] at M M' ⊢
  refine perp_determina M M' (plano2_carta H C h1 h2) (fun n m p => ?_)
  have hn : n.1 ≠ O := fun e' => p.1.ne_left (Subtype.ext e')
  have hm : m.1 ≠ O := fun e' => p.1.ne_right (Subtype.ext e')
  exact (hι' n m hn hm).2 ((hι n m hn hm).1 p)

end

end Congruencia
