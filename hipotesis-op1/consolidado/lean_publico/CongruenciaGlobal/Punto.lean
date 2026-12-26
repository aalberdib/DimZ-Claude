import Resto.Valuacion

/-!
# Un punto que baja a todos los fondos

Sea `p` un nivel por encima de `j`. Sobre cada fondo `o ≤ j` hay un punto `ℓ o ≤ p` que no está en `j`, y se
pueden elegir todos a la vez de modo que `ℓ o' = ℓ o ⊔ o'` si `o ≤ o'` (`punto_ideal`). Como los fondos bajan
sin fin, la elección usa el lema de Zorn (un filtro maximal).
-/

set_option linter.unusedVariables false

namespace CongruenciaGlobal

open Resto Resto.Valuado

variable {α : Type*} [Lattice α] [Valuado α]

theorem punto_ideal (comp : ∀ o m y : α, o ≤ m → m ≤ y → ∃ z, o ≤ z ∧ z ≤ y ∧ m ⊓ z = o ∧ m ⊔ z = y)
    {j p : α} (hjp : j ⋖ p) :
    ∃ ℓ : α → α, (∀ o, o ≤ j → o ⋖ ℓ o ∧ ℓ o ≤ p ∧ ℓ o ⊓ j = o ∧ ℓ o ⊔ j = p) ∧
      ∀ o o', o ≤ o' → o' ≤ j → ℓ o' = ℓ o ⊔ o' := by
  let S : Set (Set α) := {F | p ∈ F ∧ (∀ x ∈ F, ∀ y ∈ F, x ⊓ y ∈ F) ∧ ∀ x ∈ F, x ≤ p ∧ x ⊔ j = p}
  have h0 : ({p} : Set α) ∈ S := by
    refine ⟨rfl, ?_, ?_⟩
    · rintro x rfl y rfl; exact inf_idem _
    · rintro x rfl; exact ⟨le_rfl, sup_eq_left.2 hjp.le⟩
  obtain ⟨F, -, hF⟩ := zorn_subset_nonempty S (fun c hc hch hne => by
    refine ⟨⋃₀ c, ⟨?_, ?_, ?_⟩, fun s hs => Set.subset_sUnion_of_mem hs⟩
    · obtain ⟨s, hs⟩ := hne; exact ⟨s, hs, (hc hs).1⟩
    · rintro x ⟨s, hs, hx⟩ y ⟨t, ht, hy⟩
      rcases hch.total hs ht with h | h
      · exact ⟨t, ht, (hc ht).2.1 x (h hx) y hy⟩
      · exact ⟨s, hs, (hc hs).2.1 x hx y (h hy)⟩
    · rintro x ⟨s, hs, hx⟩; exact (hc hs).2.2 x hx) {p} h0
  obtain ⟨hpF, hinf, hF2⟩ := hF.prop
  -- mínimo de `x ⊔ o`
  have mini : ∀ o, ∃ x ∈ F, ∀ y ∈ F, x ⊔ o ≤ y ⊔ o := by
    intro o
    obtain ⟨x, hx, hm⟩ := (measure fun x : α => (v (x ⊔ o) - v o).toNat).wf.has_min F ⟨p, hpF⟩
    refine ⟨x, hx, fun y hy => ?_⟩
    have h1 := hm _ (hinf x hx y hy)
    have h2 : ¬ (v (x ⊓ y ⊔ o) - v o).toNat < (v (x ⊔ o) - v o).toNat := h1
    have h3 : x ⊓ y ⊔ o ≤ x ⊔ o := sup_le_sup_right inf_le_left o
    have h4 := v_mono h3
    have h5 : v o ≤ v (x ⊓ y ⊔ o) := v_mono le_sup_right
    rw [← eq_of_le_v h3 (by omega)]
    exact sup_le_sup_right inf_le_right o
  choose x hx hmin using mini
  have key : ∀ o, o ≤ j → (x o ⊔ o) ⊓ j = o := by
    intro o ho
    set y := x o ⊔ o with hy
    have oy : o ≤ y := le_sup_right
    have yj : y ⊔ j = p := by rw [hy, sup_assoc, sup_eq_right.2 ho]; exact (hF2 _ (hx o)).2
    obtain ⟨z, oz, zy, z1, z2⟩ := comp o (y ⊓ j) y (le_inf oy ho) inf_le_left
    have zj : z ⊔ j = p := by
      refine le_antisymm (sup_le (zy.trans (yj ▸ le_sup_left)) hjp.le) ?_
      rw [← yj, ← z2]
      exact sup_le (sup_le (inf_le_right.trans le_sup_right) le_sup_left) le_sup_right
    have zp : z ≤ p := zj ▸ le_sup_left
    -- agregar `z` al filtro
    have good : ∀ w ∈ F, (z ⊓ w) ⊔ j = p := by
      intro w hw
      have h1 : y ≤ (w ⊓ x o) ⊔ o := hmin o _ (hinf w hw _ (hx o))
      have h2 : z = z ⊓ (w ⊓ x o) ⊔ o := by
        rw [inf_sup_assoc_of_le _ oz, inf_eq_left.2 (zy.trans h1)]
      refine le_antisymm (sup_le (inf_le_left.trans zp) hjp.le) ?_
      have h3 : z ≤ z ⊓ w ⊔ j := h2.le.trans (sup_le_sup (inf_le_inf le_rfl inf_le_left) ho)
      rw [← zj]; exact sup_le h3 le_sup_right
    let F' : Set α := F ∪ {t | ∃ w ∈ F, t = z ⊓ w}
    have hF' : F' ∈ S := by
      refine ⟨Or.inl hpF, ?_, ?_⟩
      · rintro a (ha | ⟨w, hw, rfl⟩) b (hb | ⟨w', hw', rfl⟩)
        · exact Or.inl (hinf a ha b hb)
        · exact Or.inr ⟨a ⊓ w', hinf a ha w' hw', by rw [inf_left_comm]⟩
        · exact Or.inr ⟨w ⊓ b, hinf w hw b hb, by rw [inf_assoc]⟩
        · exact Or.inr ⟨w ⊓ w', hinf w hw w' hw', (inf_inf_distrib_left z w w').symm⟩
      · rintro a (ha | ⟨w, hw, rfl⟩)
        · exact hF2 a ha
        · exact ⟨inf_le_left.trans zp, good w hw⟩
    have hz : z ∈ F := hF.le_of_ge hF' (fun a ha => Or.inl ha) (Or.inr ⟨p, hpF, (inf_eq_left.2 zp).symm⟩)
    have h1 : y ≤ z := by have := hmin o z hz; rwa [sup_eq_left.2 oz] at this
    rw [← z1]
    exact (inf_eq_left.2 (inf_le_left.trans h1)).symm
  refine ⟨fun o => x o ⊔ o, fun o ho => ?_, fun o o' h h' => ?_⟩
  · have h1 : (x o ⊔ o) ⊔ j = p := by
      rw [sup_assoc, sup_eq_right.2 ho]; exact (hF2 _ (hx o)).2
    refine ⟨?_, h1 ▸ le_sup_left, key o ho, h1⟩
    have h2 : j ⋖ j ⊔ (x o ⊔ o) := by rw [sup_comm, h1]; exact hjp
    have h3 := IsLowerModularLattice.inf_covBy_of_covBy_sup h2
    rwa [inf_comm, key o ho] at h3
  · refine le_antisymm ?_ (sup_le (sup_le ?_ (h.trans le_sup_right)) le_sup_right)
    · exact (hmin o' _ (hx o)).trans (sup_le_sup_right le_sup_left o')
    · exact le_sup_left.trans ((hmin o _ (hx o')).trans (sup_le_sup_left h _))

end CongruenciaGlobal
