import Orden.Separacion

/-!
# Separación en una sola recta: cuándo existe

* `Sep.entre_trans`: la relación «`B` está entre `A` y `C`» de una carta es transitiva.
* `Sep.opuestos`, `Sep.lado`: con un par fijo `P, Q`, los demás puntos se reparten en dos lados
  (paridad de las separaciones).
* `sep_finito`: un conjunto **finito** con tres puntos distintos no admite separación.
* `Sep.comap`: la separación se transporta por una biyección.
* `sepO_sep`: en todo orden lineal denso sin mínimo, «exactamente uno de `C, D` está entre `A`
  y `B`» es una separación.
-/

namespace OrdenFinal

open Orden

variable {P : Type*} {L : Set P} {S : P → P → P → P → Prop}

namespace Sep'

variable (h : Sep L S)
include h

/-- **Transitividad de «entre»** (con el punto impropio `x`): si `B` está entre `A` y `C` y `C`
está entre `A` y `D`, entonces `B` está entre `A` y `D`. -/
theorem entre_trans {a b c d x : P} (h1 : S a c b x) (h2 : S a d c x) : S a d b x := by
  obtain ⟨ma, mc, mb, mx⟩ := h.mem h1
  obtain ⟨-, md, -, -⟩ := h.mem h2
  obtain ⟨hac, hab, hax, hcb, hcx, hbx⟩ := h.dist h1
  obtain ⟨had, -, -, hdc, hdx, -⟩ := h.dist h2
  have hbd : b ≠ d := by
    rintro rfl
    exact h.excl h1 h2
  rcases h.tot ma md mb mx had hab hax (Ne.symm hbd) hdx hbx with t | t | t
  · exact t
  · exact absurd t (fun h3 => h.excl h1 (h.simC (h.trans (h.simC (h.simA h2))
      (h.simC (h.simA (h.trans (h.simC h1) (h.simC (h.simA (h.simC (h.simA h3))))))))))
  · exact absurd t (fun h3 => h.excl h1 (h.simC (h.trans (h.simC (h.simA h2))
      (h.simC (h.trans (h.simA (h.simC h1)) (h.simC (h.simA (h.simC (h.simA h3)))))))))

/-- **Paridad (I)**: si `P, Q` separan a `X, Y` y a `Y, Z`, no separan a `X, Z`. -/
theorem opuestos {p q x y z : P} (h1 : S p q x y) (h2 : S p q y z) : ¬ S p q x z := by
  intro h3
  obtain ⟨mp, -, mx, my⟩ := h.mem h1
  obtain ⟨-, -, -, mz⟩ := h.mem h2
  obtain ⟨-, ne_px, ne_py, -, -, ne_xy⟩ := h.dist h1
  obtain ⟨-, -, ne_pz, -, -, ne_yz⟩ := h.dist h2
  obtain ⟨-, -, -, -, -, ne_xz⟩ := h.dist h3
  rcases h.tot mp mx my mz ne_px ne_py ne_pz ne_xy ne_xz ne_yz with t1 | t1 | t1
  · exact h.excl h1 (h.simA (h.trans (h.trans (h.simA t1) (h.simC h1)) (h.simA (h.trans
      (h.simA (h.simC (h.simA h3))) (h.simA (h.simC (h.trans (h.simC h1) (h.simA t1))))))))
  · exact h.excl h1 (h.simA (h.trans (h.simC (h.trans (h.simA (h.simC (h.trans (h.simA (h.simC h1))
      (h.simA t1)))) (h.simA (h.simC (h.simA h2))))) (h.simC t1)))
  · exact h.excl h1 (h.simA (h.simC (h.simA (h.trans (h.simA (h.simC (h.trans (h.simA (h.simC h3))
      (h.simA t1)))) (h.simC (h.simA h2))))))

/-- **Paridad (II)**: si `P, Q` separan a `X, Z` e `Y` es otro punto, separan a `X, Y` o a
`Y, Z`. -/
theorem lado {p q x y z : P} (h3 : S p q x z) (my : y ∈ L) (hyp : y ≠ p) (hyq : y ≠ q)
    (hyx : y ≠ x) : S p q x y ∨ S p q y z :=
  h.sep_parte h3 my hyp hyq hyx

end Sep'

/-- **Una recta finita con tres puntos distintos no admite separación.** -/
theorem sep_finito (hL : L.Finite) (h : Sep L S) {a b c : P} (ha : a ∈ L) (hb : b ∈ L)
    (hc : c ∈ L) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : False := by
  -- `x := a` es el punto impropio, `b` el origen; `y < z` si `y` está entre `b` y `z`.
  let T := {y : P // y ∈ L ∧ y ≠ b ∧ y ≠ a}
  have : Finite T := by
    have : Finite L := hL.to_subtype
    exact Finite.of_injective (fun y : T => (⟨y.1, y.2.1⟩ : L)) (fun y z e =>
      Subtype.ext (by simpa using congrArg Subtype.val e))
  let R : T → T → Prop := fun y z => S b z.1 y.1 a
  have : IsTrans T R := ⟨fun y z w h1 h2 => Sep'.entre_trans h h1 h2⟩
  have : Std.Irrefl R := ⟨fun y hy => (h.dist hy).2.2.2.1 rfl⟩
  have wf := Finite.wellFounded_of_trans_of_irrefl R
  obtain ⟨m, -, hm⟩ := wf.has_min Set.univ ⟨⟨c, hc, Ne.symm hbc, Ne.symm hac⟩, trivial⟩
  obtain ⟨d, hd, hda, hs⟩ := h.existe_entre hb m.2.1 ha (Ne.symm m.2.2.1) (Ne.symm hab)
    m.2.2.2
  have hdb : d ≠ b := fun e => (h.dist hs).2.1 (e ▸ rfl)
  exact hm ⟨d, hd, hdb, hda⟩ trivial hs

/-- La separación se transporta por una biyección `e : L → L'`. -/
theorem Sep.comap {Q : Type*} {L' : Set Q} {S' : Q → Q → Q → Q → Prop} (h : Sep L' S')
    (e : P → Q) (hmap : ∀ x ∈ L, e x ∈ L') (hinj : ∀ x ∈ L, ∀ y ∈ L, e x = e y → x = y)
    (hsurj : ∀ y ∈ L', ∃ x ∈ L, e x = y) :
    Sep L (fun a b c d => a ∈ L ∧ b ∈ L ∧ c ∈ L ∧ d ∈ L ∧ S' (e a) (e b) (e c) (e d)) := by
  refine ⟨fun hs => ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro a b c d ⟨ma, mb, mc, md, hs⟩
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h.dist hs
    exact ⟨fun e' => h1 (e' ▸ rfl), fun e' => h2 (e' ▸ rfl), fun e' => h3 (e' ▸ rfl),
      fun e' => h4 (e' ▸ rfl), fun e' => h5 (e' ▸ rfl), fun e' => h6 (e' ▸ rfl)⟩
  · rintro a b c d ⟨ma, mb, mc, md, hs⟩; exact ⟨mb, ma, mc, md, h.simA hs⟩
  · rintro a b c d ⟨ma, mb, mc, md, hs⟩; exact ⟨mc, md, ma, mb, h.simC hs⟩
  · rintro a b c d ⟨ma, mb, mc, md, hs⟩ ⟨-, -, -, -, hs'⟩; exact h.excl hs hs'
  · intro a b c d ma mb mc md hab hac had hbc hbd hcd
    have i := fun {x y} (mx : x ∈ L) (my : y ∈ L) (hxy : x ≠ y) =>
      (fun e' => hxy (hinj x mx y my e') : e x ≠ e y)
    rcases h.tot (hmap a ma) (hmap b mb) (hmap c mc) (hmap d md) (i ma mb hab) (i ma mc hac)
      (i ma md had) (i mb mc hbc) (i mb md hbd) (i mc md hcd) with t | t | t
    · exact Or.inl ⟨ma, mb, mc, md, t⟩
    · exact Or.inr (Or.inl ⟨ma, mc, mb, md, t⟩)
    · exact Or.inr (Or.inr ⟨ma, md, mb, mc, t⟩)
  · rintro a b c d x ⟨ma, mb, mc, md, h1⟩ ⟨-, -, -, mx, h2⟩
    exact ⟨ma, mb, md, mx, h.trans h1 h2⟩
  · intro a b c ma mb mc hab hac hbc
    have i := fun {x y} (mx : x ∈ L) (my : y ∈ L) (hxy : x ≠ y) =>
      (fun e' => hxy (hinj x mx y my e') : e x ≠ e y)
    obtain ⟨d', hd'⟩ := h.ext (hmap a ma) (hmap b mb) (hmap c mc) (i ma mb hab) (i ma mc hac)
      (i mb mc hbc)
    obtain ⟨d, md, rfl⟩ := hsurj d' (h.mem hd').2.2.2
    exact ⟨d, ma, mb, mc, md, hd'⟩

/-! ## Separación de un orden lineal denso sin mínimo -/

section Orden

variable {β : Type*} [LinearOrder β]

/-- `c` está estrictamente entre `a` y `b`. -/
def Btw (a b c : β) : Prop := (a < c ∧ c < b) ∨ (b < c ∧ c < a)

/-- `AB // CD`: los cuatro son distintos y exactamente uno de `C, D` está entre `A` y `B`. -/
def sepO (a b c d : β) : Prop :=
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ (Btw a b c ↔ ¬ Btw a b d)

theorem btw_mono {γ : Type*} [LinearOrder γ] {s : Set β} {f : β → γ} (hf : StrictMonoOn f s)
    {a b c : β} (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) : Btw a b c ↔ Btw (f a) (f b) (f c) := by
  unfold Btw
  rw [hf.lt_iff_lt ha hc, hf.lt_iff_lt hc hb, hf.lt_iff_lt hb hc, hf.lt_iff_lt hc ha]

theorem ne_mono {γ : Type*} [LinearOrder γ] {s : Set β} {f : β → γ} (hf : StrictMonoOn f s)
    {a b : β} (ha : a ∈ s) (hb : b ∈ s) : a ≠ b ↔ f a ≠ f b :=
  (hf.injOn.eq_iff ha hb).not.symm

theorem sepO_mono {γ : Type*} [LinearOrder γ] {s : Set β} {f : β → γ} (hf : StrictMonoOn f s)
    {a b c d : β} (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) (hd : d ∈ s) :
    sepO a b c d ↔ sepO (f a) (f b) (f c) (f d) := by
  unfold sepO
  rw [ne_mono hf ha hb, ne_mono hf ha hc, ne_mono hf ha hd, ne_mono hf hb hc, ne_mono hf hb hd,
    ne_mono hf hc hd, btw_mono hf ha hb hc, btw_mono hf ha hb hd]

theorem neg_iff_btw (x y z : ℚ) : (z - x) * (z - y) < 0 ↔ Btw x y z := by
  unfold Btw
  rw [mul_neg_iff]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨by linarith, by linarith⟩
    · exact Or.inr ⟨by linarith, by linarith⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨by linarith, by linarith⟩
    · exact Or.inr ⟨by linarith, by linarith⟩

theorem sepQ_iff (a b c d : ℚ) : sepQ a b c d ↔ sepO a b c d := by
  unfold sepQ sepO
  rw [← neg_iff_btw, ← neg_iff_btw]
  constructor
  · intro h
    have hA : (c - a) * (c - b) ≠ 0 := by intro e; rw [e, zero_mul] at h; exact lt_irrefl _ h
    have hB : (d - a) * (d - b) ≠ 0 := by intro e; rw [e, mul_zero] at h; exact lt_irrefl _ h
    have hc1 : c - a ≠ 0 := left_ne_zero_of_mul hA
    have hc2 : c - b ≠ 0 := right_ne_zero_of_mul hA
    have hd1 : d - a ≠ 0 := left_ne_zero_of_mul hB
    have hd2 : d - b ≠ 0 := right_ne_zero_of_mul hB
    refine ⟨?_, fun e => hc1 (by rw [e]; ring), fun e => hd1 (by rw [e]; ring),
      fun e => hc2 (by rw [e]; ring), fun e => hd2 (by rw [e]; ring), ?_, ?_⟩
    · rintro rfl; nlinarith [mul_self_nonneg ((c - a) * (d - a))]
    · rintro rfl; nlinarith [mul_self_nonneg ((c - a) * (c - b))]
    · rcases mul_neg_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨fun h3 => absurd h3 (not_lt.2 h1.le), fun _ => absurd h2 (by linarith)⟩
      · exact ⟨fun _ => not_lt.2 h2.le, fun _ => h1⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    have hA : (c - a) * (c - b) ≠ 0 :=
      mul_ne_zero (sub_ne_zero.2 (Ne.symm h2)) (sub_ne_zero.2 (Ne.symm h4))
    have hB : (d - a) * (d - b) ≠ 0 :=
      mul_ne_zero (sub_ne_zero.2 (Ne.symm h3)) (sub_ne_zero.2 (Ne.symm h5))
    rcases lt_or_gt_of_ne hA with hA' | hA'
    · have := h7.1 hA'
      exact mul_neg_of_neg_of_pos hA' (lt_of_le_of_ne (not_lt.1 this) (Ne.symm hB))
    · have : ¬ ¬ ((d - a) * (d - b) < 0) := fun hn => (not_lt.2 hA'.le) (h7.2 hn)
      exact mul_neg_of_pos_of_neg hA' (not_not.1 this)

/-- Una aplicación estrictamente monótona de un conjunto finito de un orden lineal en `ℚ`. -/
theorem existe_mono (s : Finset β) : ∃ f : β → ℚ, StrictMonoOn f s := by
  classical
  let e := s.orderIsoOfFin rfl
  refine ⟨fun x => if hx : x ∈ s then ((e.symm ⟨x, hx⟩ : ℕ) : ℚ) else 0, ?_⟩
  intro x hx y hy hxy
  simp only [Finset.mem_coe] at hx hy
  simp only [dif_pos hx, dif_pos hy, Nat.cast_lt]
  exact e.symm.strictMono (show (⟨x, hx⟩ : s) < ⟨y, hy⟩ from hxy)

theorem sepO_sep [DenselyOrdered β] [NoMinOrder β] : Sep (Set.univ : Set β) sepO := by
  classical
  have hQ : Sep (Set.univ : Set ℚ) sepO := by
    have h := sepQ_sep
    have e : sepQ = sepO := by funext a b c d; exact propext (sepQ_iff a b c d)
    rwa [e] at h
  -- todo lo que involucra a lo sumo cinco puntos se lleva a `ℚ`
  have tr : ∀ a b c d x : β, ∃ f : β → ℚ, (∀ y z w t, y ∈ ({a, b, c, d, x} : Finset β) →
      z ∈ ({a, b, c, d, x} : Finset β) → w ∈ ({a, b, c, d, x} : Finset β) →
      t ∈ ({a, b, c, d, x} : Finset β) → (sepO y z w t ↔ sepO (f y) (f z) (f w) (f t))) ∧
      ∀ y z, y ∈ ({a, b, c, d, x} : Finset β) → z ∈ ({a, b, c, d, x} : Finset β) →
        (y ≠ z ↔ f y ≠ f z) := by
    intro a b c d x
    obtain ⟨f, hf⟩ := existe_mono ({a, b, c, d, x} : Finset β)
    exact ⟨f, fun y z w t hy hz hw ht => sepO_mono hf hy hz hw ht,
      fun y z hy hz => ne_mono hf hy hz⟩
  refine ⟨fun _ => ⟨trivial, trivial, trivial, trivial⟩, fun hs => ⟨hs.1, hs.2.1, hs.2.2.1,
    hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b c d hs
    obtain ⟨f, hf, -⟩ := tr a b c d a
    rw [hf _ _ _ _ (by simp) (by simp) (by simp) (by simp)] at hs ⊢
    exact hQ.simA hs
  · intro a b c d hs
    obtain ⟨f, hf, -⟩ := tr a b c d a
    rw [hf _ _ _ _ (by simp) (by simp) (by simp) (by simp)] at hs ⊢
    exact hQ.simC hs
  · intro a b c d hs hs'
    obtain ⟨f, hf, -⟩ := tr a b c d a
    rw [hf _ _ _ _ (by simp) (by simp) (by simp) (by simp)] at hs hs'
    exact hQ.excl hs hs'
  · intro a b c d _ _ _ _ h1 h2 h3 h4 h5 h6
    obtain ⟨f, hf, hn⟩ := tr a b c d a
    rw [hf a b c d (by simp) (by simp) (by simp) (by simp), hf a c b d (by simp) (by simp)
      (by simp) (by simp), hf a d b c (by simp) (by simp) (by simp) (by simp)]
    exact hQ.tot trivial trivial trivial trivial ((hn a b (by simp) (by simp)).1 h1)
      ((hn a c (by simp) (by simp)).1 h2) ((hn a d (by simp) (by simp)).1 h3)
      ((hn b c (by simp) (by simp)).1 h4) ((hn b d (by simp) (by simp)).1 h5)
      ((hn c d (by simp) (by simp)).1 h6)
  · intro a b c d x h1 h2
    obtain ⟨f, hf, -⟩ := tr a b c d x
    rw [hf a b c d (by simp) (by simp) (by simp) (by simp)] at h1
    rw [hf a c b x (by simp) (by simp) (by simp) (by simp)] at h2
    rw [hf a b d x (by simp) (by simp) (by simp) (by simp)]
    exact hQ.trans h1 h2
  · intro a b c _ _ _ hab hac hbc
    have key : ∀ x y : β, x < y → ∀ c, x ≠ c → y ≠ c →
        ∃ d, x ≠ d ∧ y ≠ d ∧ c ≠ d ∧ (Btw x y c ↔ ¬ Btw x y d) := by
      intro x y hxy c hxc hyc
      by_cases hb : Btw x y c
      · obtain ⟨d, hd⟩ := exists_lt x
        refine ⟨d, ?_, ?_, ?_, ⟨fun _ hd' => ?_, fun h => hb⟩⟩
        · intro e; subst e; order
        · intro e; subst e; order
        · intro e; subst e; unfold Btw at hb; rcases hb with ⟨h1, -⟩ | ⟨h1, -⟩ <;> order
        · unfold Btw at hd'; rcases hd' with ⟨h1, -⟩ | ⟨h1, -⟩ <;> order
      · obtain ⟨d, hd1, hd2⟩ := exists_between hxy
        have hdb : Btw x y d := Or.inl ⟨hd1, hd2⟩
        refine ⟨d, ?_, ?_, ?_, ⟨fun h => absurd h hb, fun h => absurd hdb h⟩⟩
        · intro e; subst e; order
        · intro e; subst e; order
        · intro e; subst e; exact hb hdb
    have btw_symm : ∀ x y z : β, Btw x y z ↔ Btw y x z := fun x y z => by unfold Btw; tauto
    rcases lt_or_gt_of_ne hab with h | h
    · obtain ⟨d, h1, h2, h3, h4⟩ := key a b h c hac hbc
      exact ⟨d, hab, hac, h1, hbc, h2, h3, h4⟩
    · obtain ⟨d, h1, h2, h3, h4⟩ := key b a h c hbc hac
      refine ⟨d, hab, hac, h2, hbc, h1, h3, ?_⟩
      rw [btw_symm a b c, btw_symm a b d]; exact h4

end Orden

/-- **Todo conjunto infinito admite una separación.** Se ordena `L` como `L ×ₗ ℚ` (mismo cardinal,
orden lexicográfico sobre un buen orden de `L`), que es un orden lineal denso sin mínimo. -/
theorem sep_infinito {P : Type*} {L : Set P} (hL : L.Infinite) :
    ∃ S : P → P → P → P → Prop, Sep L S := by
  classical
  have : Infinite L := hL.to_subtype
  have hc : Cardinal.mk (L × ℚ) = Cardinal.mk L := by
    rw [Cardinal.mk_prod, Cardinal.lift_id', Cardinal.mk_eq_aleph0 ℚ, Cardinal.lift_aleph0]
    exact Cardinal.mul_eq_left (Cardinal.aleph0_le_mk L) (Cardinal.aleph0_le_mk L)
      Cardinal.aleph0_ne_zero
  obtain ⟨e⟩ : Nonempty (L ≃ L × ℚ) := Cardinal.eq.1 hc.symm
  letI : LinearOrder L := linearOrderOfSTO WellOrderingRel
  obtain ⟨x0, hx0⟩ := hL.nonempty
  let g : P → L ×ₗ ℚ := fun x => if hx : x ∈ L then toLex (e ⟨x, hx⟩) else toLex (e ⟨x0, hx0⟩)
  have hg : ∀ x (hx : x ∈ L), g x = toLex (e ⟨x, hx⟩) := fun x hx => dif_pos hx
  refine ⟨_, Sep.comap (sepO_sep (β := L ×ₗ ℚ)) g (fun _ _ => trivial) ?_ ?_⟩
  · intro x hx y hy hxy
    rw [hg x hx, hg y hy] at hxy
    exact congrArg Subtype.val (e.injective (toLex.injective hxy))
  · intro y _
    obtain ⟨⟨x, hx⟩, hxe⟩ := e.surjective (ofLex y)
    exact ⟨x, hx, by rw [hg x hx, hxe]; rfl⟩

end OrdenFinal
