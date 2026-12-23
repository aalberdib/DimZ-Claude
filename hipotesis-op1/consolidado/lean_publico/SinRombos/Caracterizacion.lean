import SinRombos.Puntos

/-!
# Caracterización de los subretículos sin rombos

En un retículo con valuación entera que es **relativamente atómico** (`RelAtom`: si `b ≤ y < x`,
hay un punto sobre `b` debajo de `x` y fuera de `y`), un subretículo `𝓛` cuyos objetos están
sobre una cota `L` no contiene rombos si y solo si es **localmente coordenado**: toda familia
finita de `𝓛` está formada por supremos `J L S` de partes `S` de un mismo conjunto finito
independiente `P` de puntos sobre `L` (`caracterizacion`).

La parte difícil es `existe_base`: dentro de un subretículo con `D = 0` toda familia finita sobre
una base tiene una «base adaptada» de puntos independientes. La prueba es por inducción en el
tamaño de la familia: se elige `a` en la familia, se resuelve debajo de `a` (los `c ⊓ a`, base
`L`) y encima de `a` (los `c ⊔ a`, base `a`), y los puntos de arriba se bajan a puntos sobre `L`
con la ley distributiva `n`-aria (`levanta`). No se usa ningún signo de los niveles.

Todo retículo graduado modular (`RedModular`, por ejemplo `Lin K`) es relativamente atómico
(`relAtom_red`).
-/

set_option linter.unusedSectionVars false

namespace Resto.SinRombos

open Valuado Classical

variable {α : Type*} [Lattice α] [Valuado α]

/-- **Atomicidad relativa**: entre `y < x` (sobre `b`) hay un punto sobre `b` debajo de `x` y
fuera de `y`. -/
def RelAtom (α : Type*) [Lattice α] [Valuado α] : Prop :=
  ∀ b y x : α, b ≤ y → y < x → ∃ p, Punto b p ∧ p ≤ x ∧ ¬ p ≤ y

/-- Todo retículo graduado modular es relativamente atómico. -/
theorem relAtom_red (P : Type*) [Lattice P] [Dimz.RedModular P] : RelAtom P := by
  intro b y x hby hyx
  obtain ⟨C, hyC, hCx, hC⟩ := Dimz.RedModular.intermedio y x hyx.le (Dimz.RedModular.mono _ _ hyx)
  obtain ⟨p, hbp, hpC, hp, hpy⟩ := Dimz.RedModular.cubre y C b hyC hC hby
  exact ⟨p, ⟨hbp, hp⟩, hpC.trans hCx, hpy⟩

/-- **Extensión**: si `b ≤ y ≤ x`, hay puntos sobre `b` debajo de `x` que completan `y` hasta
`x`, tantos como la diferencia de niveles. -/
theorem extension (hA : RelAtom α) {b : α} :
    ∀ (n : ℕ) {y x : α}, b ≤ y → y ≤ x → v x - v y = n →
      ∃ Q : Finset α, (∀ q ∈ Q, Punto b q ∧ q ≤ x) ∧ y ⊔ J b Q = x ∧ v x = v y + Q.card := by
  intro n
  induction n with
  | zero =>
    intro y x hby hyx hn
    have hxy : y = x := eq_of_le_v hyx (by push_cast at hn; linarith)
    exact ⟨∅, by simp, by rw [J_empty, sup_eq_left.2 hby, hxy], by simp [hxy]⟩
  | succ n ih =>
    intro y x hby hyx hn
    have hne : y ≠ x := by rintro rfl; push_cast at hn; linarith
    obtain ⟨p, hp, hpx, hpy⟩ := hA b y x hby (lt_of_le_of_ne hyx hne)
    have hv := v_sup_punto_fuera hp hby hpy
    obtain ⟨Q, hQ, hJ, hvQ⟩ := ih (y := y ⊔ p) (hby.trans le_sup_left) (sup_le hyx hpx)
      (by push_cast at hn; linarith)
    have hpQ : p ∉ Q := by
      intro h
      have e : y ⊔ J b Q = x := by
        rw [← hJ, sup_assoc, sup_eq_right.2 (le_J b h)]
      have h1 := v_sup_J_le hby (T := Q) fun q hq => (hQ q hq).1
      rw [e] at h1
      linarith
    refine ⟨insert p Q, ?_, ?_, ?_⟩
    · intro q hq
      rcases Finset.mem_insert.1 hq with rfl | hq
      · exact ⟨hp, hpx⟩
      · exact hQ q hq
    · rw [J_insert b hpQ, ← sup_assoc]
      exact hJ
    · rw [Finset.card_insert_of_notMem hpQ]
      push_cast
      linarith

/-- **Ley distributiva `n`-aria** dentro de un subretículo con `D = 0`:
`⋀ (c ⊔ a) = (⋀ c) ⊔ a`. -/
theorem inf'_sup_eq {G : Sublattice α} (hG : DistribEn G) {a : α} (ha : a ∈ G) {C : Finset α}
    (hC : C.Nonempty) (hCG : ∀ c ∈ C, c ∈ G) : C.inf' hC (· ⊔ a) = C.inf' hC id ⊔ a := by
  revert hCG
  refine Finset.Nonempty.cons_induction (motive := fun C hC =>
    (∀ c ∈ C, c ∈ G) → C.inf' hC (· ⊔ a) = C.inf' hC id ⊔ a) ?_ ?_ hC
  · intro c _
    simp
  · intro c C hc hC ih hCG
    rw [Finset.inf'_cons, Finset.inf'_cons, ih fun x hx => hCG x (Finset.mem_cons_of_mem hx)]
    have hX : C.inf' hC id ∈ G := Finset.inf'_mem (G : Set α) (fun x hx y hy => G.inf_mem hx hy)
      C hC id fun x hx => hCG x (Finset.mem_cons_of_mem hx)
    have hcG := hCG c (Finset.mem_cons_self c C)
    have e := (dist_sup_iff a c (C.inf' hC id)).2 (hG a ha c hcG _ hX)
    show (c ⊔ a) ⊓ (C.inf' hC id ⊔ a) = c ⊓ C.inf' hC id ⊔ a
    rw [sup_comm c a, sup_comm (C.inf' hC id) a, e, sup_comm]
    exact hC

/-- **Bajar un punto**: un punto `q` sobre `a` se reemplaza por un punto `p` sobre `L` con
`p ⊔ a = q` que está debajo de todo `c` de la familia con `q ≤ c ⊔ a`. -/
theorem levanta (hA : RelAtom α) {G : Sublattice α} (hG : DistribEn G) {L a q : α}
    (haG : a ∈ G) (hLa : L ≤ a) (hq : Punto a q) (s : Finset α)
    (hsG : ∀ c ∈ s, c ∈ G ∧ L ≤ c) :
    ∃ p, Punto L p ∧ p ≤ q ∧ ¬ p ≤ a ∧ p ⊔ a = q ∧ ∀ c ∈ s, q ≤ c ⊔ a → p ≤ c := by
  have hqa : q ≠ a := fun h => by have := hq.2; rw [h] at this; omega
  have haq : a < q := lt_of_le_of_ne hq.1 (Ne.symm hqa)
  have key : ∃ p, Punto L p ∧ p ≤ q ∧ ¬ p ≤ a ∧ ∀ c ∈ s, q ≤ c ⊔ a → p ≤ c := by
    by_cases hC : (s.filter fun c => q ≤ c ⊔ a).Nonempty
    · have hCG : ∀ c ∈ s.filter (fun c => q ≤ c ⊔ a), c ∈ G :=
        fun c hc => (hsG c (Finset.mem_filter.1 hc).1).1
      set X := (s.filter fun c => q ≤ c ⊔ a).inf' hC id with hXdef
      have hLX : L ≤ X := Finset.le_inf' hC id fun c hc => (hsG c (Finset.mem_filter.1 hc).1).2
      have hqX : q ≤ X ⊔ a := by
        rw [hXdef, ← inf'_sup_eq hG haG hC hCG]
        exact Finset.le_inf' hC _ fun c hc => (Finset.mem_filter.1 hc).2
      have hlt : X ⊓ a < X ⊓ q := by
        refine lt_of_le_of_ne (inf_le_inf_left X hq.1) fun h => hqa ?_
        have e : (a ⊔ X) ⊓ q = a ⊔ (X ⊓ q) := modular X hq.1
        rw [inf_eq_right.2 (sup_comm X a ▸ hqX)] at e
        rw [e, ← h, sup_eq_left.2 inf_le_right]
      obtain ⟨p, hp, hpx, hpy⟩ := hA L (X ⊓ a) (X ⊓ q) (le_inf hLX hLa) hlt
      refine ⟨p, hp, hpx.trans inf_le_right, fun h => hpy (le_inf (hpx.trans inf_le_left) h),
        fun c hc hqc => ?_⟩
      exact hpx.trans (inf_le_left.trans (Finset.inf'_le id (Finset.mem_filter.2 ⟨hc, hqc⟩)))
    · obtain ⟨p, hp, hpx, hpy⟩ := hA L a q hLa haq
      exact ⟨p, hp, hpx, hpy, fun c hc hqc => absurd ⟨c, Finset.mem_filter.2 ⟨hc, hqc⟩⟩ hC⟩
  obtain ⟨p, hp, hpq, hpa, hpc⟩ := key
  refine ⟨p, hp, hpq, hpa, ?_, hpc⟩
  have hne : a ≠ p ⊔ a := fun h => hpa (h ▸ le_sup_left)
  have h1 := v_lt_of_lt_of_le (le_sup_right : a ≤ p ⊔ a) hne
  have h2 := hq.2
  have h3 := v_mono (sup_le hpq hq.1)
  exact eq_of_le_v (sup_le hpq hq.1) (by linarith)

/-- **Base adaptada.** Dentro de un subretículo `G` con `D = 0`, toda familia finita `s` sobre
una base `L ∈ G` tiene un conjunto independiente `P` de puntos sobre `L` con el mismo supremo y
tal que cada miembro de `s` es el supremo de una parte de `P`. -/
theorem existe_base (hA : RelAtom α) {G : Sublattice α} (hG : DistribEn G) :
    ∀ (n : ℕ) (L : α) (s : Finset α), s.card ≤ n → L ∈ G → (∀ c ∈ s, c ∈ G ∧ L ≤ c) →
      ∃ P : Finset α, Indep L P ∧ J L P = J L s ∧ ∀ c ∈ s, ∃ S ⊆ P, c = J L S := by
  intro n
  induction n with
  | zero =>
    intro L s hs _ _
    have : s = ∅ := Finset.card_eq_zero.1 (by omega)
    subst this
    exact ⟨∅, ⟨by simp, by simp⟩, rfl, by simp⟩
  | succ n ih =>
    intro L s hs hLG hsG
    by_cases hne : s.Nonempty
    swap
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      exact ⟨∅, ⟨by simp, by simp⟩, rfl, by simp⟩
    obtain ⟨a, ha⟩ := hne
    obtain ⟨haG, hLa⟩ := hsG a ha
    have hs0card : (s.erase a).card ≤ n := by
      have := Finset.card_erase_of_mem ha
      omega
    have hs0G : ∀ c ∈ s.erase a, c ∈ G ∧ L ≤ c := fun c hc => hsG c (Finset.mem_of_mem_erase hc)
    -- Debajo de `a`.
    obtain ⟨P1, hP1, hJ1, hc1⟩ := ih L ((s.erase a).image (· ⊓ a))
      (Finset.card_image_le.trans hs0card) hLG (by
        intro c hc
        obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hc
        exact ⟨G.inf_mem (hs0G d hd).1 haG, le_inf (hs0G d hd).2 hLa⟩)
    have hJFa : J L ((s.erase a).image (· ⊓ a)) ≤ a := J_le hLa (by
      intro c hc
      obtain ⟨d, -, rfl⟩ := Finset.mem_image.1 hc
      exact inf_le_right)
    obtain ⟨Q3, hQ3, hJ3, hv3⟩ := extension hA _ (base_le_J L _) hJFa
      (Int.toNat_of_nonneg (sub_nonneg.2 (v_mono hJFa))).symm
    have hJl : J L (P1 ∪ Q3) = a := by rw [J_union, hJ1]; exact hJ3
    have hptl : ∀ p ∈ P1 ∪ Q3, Punto L p := by
      intro p hp
      rcases Finset.mem_union.1 hp with h | h
      · exact hP1.1 p h
      · exact (hQ3 p h).1
    have hPl : Indep L (P1 ∪ Q3) := by
      refine ⟨hptl, ?_⟩
      have h1 := v_J_le hptl
      have h2 := Finset.card_union_le P1 Q3
      have h3 := hP1.2
      rw [hJ1] at h3
      rw [hJl] at h1 ⊢
      have : ((P1 ∪ Q3).card : ℤ) ≤ P1.card + Q3.card := by exact_mod_cast h2
      linarith
    -- Encima de `a`.
    obtain ⟨Q, hQ, hJQ, hcQ⟩ := ih a ((s.erase a).image (· ⊔ a))
      (Finset.card_image_le.trans hs0card) haG (by
        intro c hc
        obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hc
        exact ⟨G.sup_mem (hs0G d hd).1 haG, le_sup_right⟩)
    have hlift : ∀ q ∈ Q, ∃ p, Punto L p ∧ p ≤ q ∧ ¬ p ≤ a ∧ p ⊔ a = q ∧
        ∀ c ∈ s.erase a, q ≤ c ⊔ a → p ≤ c :=
      fun q hq => levanta hA hG haG hLa (hQ.1 q hq) (s.erase a) hs0G
    choose! ℓ hℓ using hlift
    have hinj : Set.InjOn ℓ Q := fun q hq q' hq' h => by
      rw [← (hℓ q hq).2.2.2.1, ← (hℓ q' hq').2.2.2.1, h]
    have hcard2 : (Q.image ℓ).card = Q.card := Finset.card_image_of_injOn hinj
    have hdisj : Disjoint (P1 ∪ Q3) (Q.image ℓ) := by
      rw [Finset.disjoint_left]
      intro p hp hp2
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp2
      exact (hℓ q hq).2.2.1 (hJl ▸ le_J L hp)
    have hJimg : ∀ T ⊆ Q, a ⊔ J L (T.image ℓ) = J a T := by
      intro T hT
      apply le_antisymm
      · refine sup_le (base_le_J a T) (J_le (hLa.trans (base_le_J a T)) ?_)
        intro p hp
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
        exact (hℓ q (hT hq)).2.1.trans (le_J a hq)
      · refine J_le le_sup_left ?_
        intro q hq
        rw [← (hℓ q (hT hq)).2.2.2.1]
        exact sup_le ((le_J L (Finset.mem_image_of_mem ℓ hq)).trans le_sup_right) le_sup_left
    have hJP : J L ((P1 ∪ Q3) ∪ Q.image ℓ) = J a Q := by
      rw [J_union, hJl, hJimg Q le_rfl]
    refine ⟨(P1 ∪ Q3) ∪ Q.image ℓ, ⟨?_, ?_⟩, ?_, ?_⟩
    · intro p hp
      rcases Finset.mem_union.1 hp with h | h
      · exact hptl p h
      · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 h
        exact (hℓ q hq).1
    · rw [hJP, hQ.2, Finset.card_union_of_disjoint hdisj, hcard2]
      have := hPl.2
      rw [hJl] at this
      push_cast
      linarith
    · rw [hJP, hJQ]
      apply le_antisymm
      · refine J_le (le_J L ha) ?_
        intro c hc
        obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hc
        exact sup_le (le_J L (Finset.mem_of_mem_erase hd)) (le_J L ha)
      · refine J_le (hLa.trans (base_le_J a _)) ?_
        intro c hc
        by_cases hca : c = a
        · subst hca
          exact base_le_J _ _
        · exact le_sup_left.trans
            (le_J a (Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨hca, hc⟩)))
    · intro c hc
      by_cases hca : c = a
      · subst hca
        exact ⟨P1 ∪ Q3, Finset.subset_union_left, hJl.symm⟩
      have hc0 : c ∈ s.erase a := Finset.mem_erase.2 ⟨hca, hc⟩
      obtain ⟨S1, hS1, e1⟩ := hc1 (c ⊓ a) (Finset.mem_image_of_mem _ hc0)
      obtain ⟨S2, hS2, e2⟩ := hcQ (c ⊔ a) (Finset.mem_image_of_mem _ hc0)
      refine ⟨S1 ∪ S2.image ℓ, Finset.union_subset_union
        (hS1.trans Finset.subset_union_left) (Finset.image_subset_image hS2), ?_⟩
      have hLc := (hs0G c hc0).2
      have hRc : J L (S1 ∪ S2.image ℓ) ≤ c := by
        refine J_le hLc ?_
        intro p hp
        rcases Finset.mem_union.1 hp with h | h
        · exact (le_J L h).trans (by rw [← e1]; exact inf_le_left)
        · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 h
          exact (hℓ q (hS2 hq)).2.2.2.2 c hc0 (by rw [e2]; exact le_J a hq)
      have hRsup : J L (S1 ∪ S2.image ℓ) ⊔ a = c ⊔ a := by
        have : J L (S1 ∪ S2.image ℓ) ⊔ a = a ⊔ J L (S2.image ℓ) := by
          rw [J_union, ← e1]
          apply le_antisymm
          · exact sup_le (sup_le (inf_le_right.trans le_sup_left) le_sup_right) le_sup_left
          · exact sup_le le_sup_right (le_sup_right.trans le_sup_left)
        rw [this, hJimg S2 hS2, e2]
      have hRinf : J L (S1 ∪ S2.image ℓ) ⊓ a = c ⊓ a := by
        apply le_antisymm
        · exact inf_le_inf_right a hRc
        · refine le_inf ?_ inf_le_right
          rw [e1]
          exact J_mono L Finset.subset_union_left
      have h1 := v_mod (J L (S1 ∪ S2.image ℓ)) a
      have h2 := v_mod c a
      rw [hRsup, hRinf] at h1
      exact (eq_of_le_v hRc (by linarith)).symm

/-! ## Caracterización -/

/-- Un subretículo cuyos objetos están sobre `L`, con `L` agregado. -/
def conBase (𝓛 : Sublattice α) (L : α) (hL : ∀ x ∈ 𝓛, L ≤ x) : Sublattice α where
  carrier := insert L (𝓛 : Set α)
  supClosed' := by
    rintro x (rfl | hx) y (rfl | hy)
    · exact Or.inl (sup_idem _)
    · exact Or.inr (by rwa [sup_eq_right.2 (hL y hy)])
    · exact Or.inr (by rwa [sup_eq_left.2 (hL x hx)])
    · exact Or.inr (𝓛.sup_mem hx hy)
  infClosed' := by
    rintro x (rfl | hx) y (rfl | hy)
    · exact Or.inl (inf_idem _)
    · exact Or.inl (inf_eq_left.2 (hL y hy))
    · exact Or.inl (inf_eq_right.2 (hL x hx))
    · exact Or.inr (𝓛.inf_mem hx hy)

theorem distribEn_conBase {𝓛 : Sublattice α} {L : α} (hL : ∀ x ∈ 𝓛, L ≤ x)
    (h : DistribEn 𝓛) : DistribEn (conBase 𝓛 L hL) := by
  have hle : ∀ x ∈ conBase 𝓛 L hL, L ≤ x := by
    rintro x (rfl | hx)
    · exact le_rfl
    · exact hL x hx
  rintro a ha b hb c hc
  rcases ha with rfl | ha
  · exact D_comparables c (hle b hb)
  rcases hb with rfl | hb
  · rw [← D_swap12]
    exact D_comparables c (hL a ha)
  rcases hc with rfl | hc
  · rw [← D_swap23, ← D_swap12]
    exact D_comparables b (hL a ha)
  exact h a ha b hb c hc

/-- **Caracterización de los subretículos sin rombos.** En un retículo con valuación
relativamente atómico, un subretículo `𝓛` cuyos objetos están sobre `L` (de cualquier nivel) no
contiene rombos si y solo si toda familia finita de `𝓛` está contenida en el subretículo
coordenado de un conjunto independiente de puntos sobre `L`. -/
theorem caracterizacion (hA : RelAtom α) (𝓛 : Sublattice α) {L : α} (hL : ∀ x ∈ 𝓛, L ≤ x) :
    ¬ TieneRombo 𝓛 ↔ ∀ s : Finset α, (∀ x ∈ s, x ∈ 𝓛) →
      ∃ P : Finset α, ∃ hP : Indep L P, ∀ x ∈ s, x ∈ coord L P hP := by
  constructor
  · intro h s hs
    have hG := distribEn_conBase hL ((distribEn_iff_sin_rombo 𝓛).2 h)
    obtain ⟨P, hP, -, hc⟩ := existe_base hA hG s.card L s le_rfl (Or.inl rfl)
      fun c hc => ⟨Or.inr (hs c hc), hL c (hs c hc)⟩
    exact ⟨P, hP, hc⟩
  · rintro h ⟨d, -, x, hx, y, hy, z, hz, e, -, hd⟩
    obtain ⟨P, hP, hc⟩ := h {x, y, z} (by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl <;> assumption)
    exact hd.D_pos.ne' (distribEn_coord L P hP x (hc x (by simp)) y (hc y (by simp))
      z (hc z (by simp)))

/-- **Forma global**: si además `𝓛` es finito, `𝓛` no tiene rombos si y solo si está contenido
en un subretículo coordenado. -/
theorem caracterizacion_finita (hA : RelAtom α) (𝓛 : Sublattice α) {L : α}
    (hL : ∀ x ∈ 𝓛, L ≤ x) (hfin : (𝓛 : Set α).Finite) :
    ¬ TieneRombo 𝓛 ↔ ∃ P : Finset α, ∃ hP : Indep L P, (𝓛 : Set α) ⊆ coord L P hP := by
  rw [caracterizacion hA 𝓛 hL]
  constructor
  · intro h
    obtain ⟨P, hP, hc⟩ := h hfin.toFinset fun x hx => (Set.Finite.mem_toFinset hfin).1 hx
    exact ⟨P, hP, fun x hx => hc x ((Set.Finite.mem_toFinset hfin).2 hx)⟩
  · rintro ⟨P, hP, hsub⟩ s hs
    exact ⟨P, hP, fun x hx => hsub (hs x hx)⟩

end Resto.SinRombos
