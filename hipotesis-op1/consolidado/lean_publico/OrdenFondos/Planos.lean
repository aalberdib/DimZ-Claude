import OrdenFondos.Limite
import FondosInternos.Bloques

/-!
# De la geometría local a una geometría de bloques

Los planos (bloques) son los conjuntos `bl x u v`: los puntos coplanares con `x, u, v`. Con `ind`,
`sim` y `denso` se cumplen las condiciones de `GeoBloques`, así que hay modelo del sistema.
-/

namespace OrdenFondos.SinCoh

open Dimz.SinEnvolvente

namespace Local

variable {Pt : Type*} (L : Local Pt)

/-- El plano de `x, u, v`. -/
def bl (x u v : Pt) : Set Pt := {w | w = x ∨ dt (L.f x u) (L.f x v) (L.f x w) = 0}

variable {L}

theorem bl_x (x u v : Pt) : x ∈ L.bl x u v := Or.inl rfl
theorem bl_u (x u v : Pt) : u ∈ L.bl x u v := Or.inr (dt_aba _ _)
theorem bl_v (x u v : Pt) : v ∈ L.bl x u v := Or.inr (dt_baa _ _)

theorem bl_sw (x u v : Pt) : L.bl x u v = L.bl x v u := by
  ext w; exact or_congr Iff.rfl ⟨dt0_sw', dt0_sw'⟩

theorem bl_base {x u v : Pt} (h1 : x ≠ u) (h2 : x ≠ v) (h3 : u ≠ v) :
    L.bl x u v = L.bl u x v := by
  have key : ∀ {x u : Pt}, x ≠ u → x ≠ v → u ≠ v → L.bl x u v ⊆ L.bl u x v := by
    intro x u h1 h2 h3 w hw
    by_cases hwx : w = x
    · subst hwx; exact bl_u _ _ _
    by_cases hwu : w = u
    · subst hwu; exact bl_x _ _ _
    by_cases hwv : w = v
    · subst hwv; exact bl_v _ _ _
    exact Or.inr (L.sim h1 h2 (Ne.symm hwx) h3 (Ne.symm hwu) (Ne.symm hwv) (hw.resolve_left hwx))
  exact Set.Subset.antisymm (key h1 h2 h3) (key h1.symm h3 h2)

theorem bl_ex {x u v a : Pt} (h1 : x ≠ u) (h2 : x ≠ v) (h3 : u ≠ v) (ha : a ∈ L.bl x u v)
    (hax : a ≠ x) (hau : a ≠ u) : L.bl x u v = L.bl x u a := by
  have hd := ha.resolve_left hax
  have hi := L.ind h1 h2 h3
  have hj := L.ind h1 hax.symm hau.symm
  ext w
  refine or_congr Iff.rfl ⟨fun h => ?_, fun h => ?_⟩
  · exact dt_plano hi (dt_aba _ _) hd h
  · exact dt_plano hj (dt_aba _ _) (dt0_sw hd) h

/-- Tres puntos distintos de un plano lo determinan. -/
theorem bl_key {x u v a b c : Pt} (h1 : x ≠ u) (h2 : x ≠ v) (h3 : u ≠ v) (ha : a ∈ L.bl x u v)
    (hb : b ∈ L.bl x u v) (hc : c ∈ L.bl x u v) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    L.bl a b c = L.bl x u v := by
  obtain ⟨u', v', g1, g2, g3, e⟩ : ∃ u' v', a ≠ u' ∧ a ≠ v' ∧ u' ≠ v' ∧
      L.bl x u v = L.bl a u' v' := by
    by_cases hax : a = x
    · subst hax; exact ⟨u, v, h1, h2, h3, rfl⟩
    by_cases hau : a = u
    · subst hau; exact ⟨x, v, h1.symm, h3, h2, bl_base h1 h2 h3⟩
    refine ⟨x, u, hax, hau, h1, ?_⟩
    rw [bl_ex h1 h2 h3 ha hax hau, bl_sw, bl_base (Ne.symm hax) h1 hau]
  rw [e] at hb hc ⊢
  obtain ⟨v'', k1, k2, e'⟩ : ∃ v'', a ≠ v'' ∧ b ≠ v'' ∧ L.bl a u' v' = L.bl a b v'' := by
    by_cases hbu : b = u'
    · subst hbu; exact ⟨v', g2, g3, rfl⟩
    refine ⟨u', g1, hbu, ?_⟩
    rw [bl_ex g1 g2 g3 hb hab.symm hbu, bl_sw]
  rw [e'] at hc ⊢
  exact (bl_ex hab k1 k2 hc hac.symm hbc.symm).symm

theorem nn_pos {n : V} (h : n ≠ 0) : n.1 * n.1 + n.2.1 * n.2.1 + n.2.2 * n.2.2 ≠ 0 := by
  intro e
  apply h
  have a := mul_self_nonneg n.1
  have b := mul_self_nonneg n.2.1
  have c := mul_self_nonneg n.2.2
  exact v0.2 ⟨mul_self_eq_zero.1 (by linarith), mul_self_eq_zero.1 (by linarith),
    mul_self_eq_zero.1 (by linarith)⟩

theorem dt_cr (a b c : V) : dt a b c = (cr a b).1 * c.1 + (cr a b).2.1 * c.2.1 +
    (cr a b).2.2 * c.2.2 := by simp only [dt, cr]; ring

/-- La geometría de bloques. -/
def geo (L : Local Pt) (h : ∃ x y z : Pt, x ≠ y ∧ x ≠ z ∧ y ≠ z) : GeoBloques Pt where
  B := {b | ∃ x u v, x ≠ u ∧ x ≠ v ∧ u ≠ v ∧ b = L.bl x u v}
  tres x y z h1 h2 h3 := ⟨L.bl x y z, ⟨x, y, z, h1, h2, h3, rfl⟩, bl_x _ _ _, bl_u _ _ _, bl_v _ _ _⟩
  unico := by
    rintro b ⟨x, u, v, h1, h2, h3, rfl⟩ b' ⟨x', u', v', h1', h2', h3', rfl⟩ a c d hac had hcd
      ha hc hd ha' hc' hd'
    rw [← bl_key h1 h2 h3 ha hc hd hac had hcd, bl_key h1' h2' h3' ha' hc' hd' hac had hcd]
  dos := by
    rintro b ⟨x, u, v, h1, h2, h3, rfl⟩ b' ⟨x', u', v', h1', h2', h3', rfl⟩ hne a ha ha'
    have rep : ∀ {x u v : Pt}, x ≠ u → x ≠ v → u ≠ v → a ∈ L.bl x u v → ∃ s t, a ≠ s ∧ a ≠ t ∧
        s ≠ t ∧ L.bl x u v = L.bl a s t := by
      intro x u v h1 h2 h3 ha
      by_cases hax : a = x
      · subst hax; exact ⟨u, v, h1, h2, h3, rfl⟩
      by_cases hau : a = u
      · subst hau; exact ⟨x, v, h1.symm, h3, h2, bl_base h1 h2 h3⟩
      exact ⟨x, u, hax, hau, h1, (bl_key h1 h2 h3 ha (bl_x _ _ _) (bl_u _ _ _) hax hau h1).symm⟩
    obtain ⟨s, t, g1, g2, g3, e⟩ := rep h1 h2 h3 ha
    obtain ⟨s', t', g1', g2', g3', e'⟩ := rep h1' h2' h3' ha'
    rw [e, e'] at hne ⊢
    set n := cr (L.f a s) (L.f a t) with hn
    set n' := cr (L.f a s') (L.f a t') with hn'
    have hn0 : n ≠ 0 := L.ind g1 g2 g3
    have hn0' : n' ≠ 0 := L.ind g1' g2' g3'
    by_cases hc : cr n n' = 0
    · exfalso
      obtain ⟨c, hc⟩ := smul_of_cr hn0 hc
      have hc0 : c ≠ 0 := by rintro rfl; exact hn0' (by rw [hc, zero_smul])
      apply hne
      ext w
      refine or_congr Iff.rfl ?_
      rw [dt_cr, dt_cr, ← hn, ← hn', hc]
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      constructor
      · intro h; linear_combination c * h
      · intro h
        have : c * (n.1 * (L.f a w).1 + n.2.1 * (L.f a w).2.1 + n.2.2 * (L.f a w).2.2) = 0 := by
          linear_combination h
        exact (mul_eq_zero.1 this).resolve_left hc0
    · obtain ⟨y, hay, c, -, hy⟩ := L.denso a _ hc
      refine ⟨y, hay.symm, Or.inr ?_, Or.inr ?_⟩
      · rw [dt_cr, ← hn, hy]; simp only [cr, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
      · rw [dt_cr, ← hn', hy]; simp only [cr, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  grande := by
    rintro b ⟨x, u, v, h1, h2, h3, rfl⟩
    exact ⟨x, u, v, h1, h2, h3, bl_x _ _ _, bl_u _ _ _, bl_v _ _ _⟩
  propio := by
    rintro b ⟨x, u, v, h1, h2, h3, rfl⟩
    have hn := L.ind h1 h2 h3
    obtain ⟨y, hxy, c, hc, hy⟩ := L.denso x _ hn
    refine ⟨y, fun h => ?_⟩
    have h := h.resolve_left hxy.symm
    rw [dt_cr, hy] at h
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h
    exact mul_ne_zero hc (nn_pos hn) (by linear_combination h)
  hay := h

theorem bl_mem (h : ∃ x y z : Pt, x ≠ y ∧ x ≠ z ∧ y ≠ z) {x u v : Pt} (h1 : x ≠ u) (h2 : x ≠ v)
    (h3 : u ≠ v) : L.bl x u v ∈ (L.geo h).B := ⟨x, u, v, h1, h2, h3, rfl⟩

end Local

end OrdenFondos.SinCoh
