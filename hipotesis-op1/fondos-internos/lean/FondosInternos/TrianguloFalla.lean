import FondosInternos.Witt

/-!
# La propiedad del triángulo falla con la configuración de cinco rectas

Si una geometría de bloques tiene cinco rectas disjuntas `p, q, r, s, s'` (diez puntos) tales que
cada una de las diez uniones de dos de ellas está en un bloque **salvo** `s ∪ s'`, y `r` no está en
el bloque de `p ∪ q`, entonces en `G.Fl × Lin ℚ` (modelo del sistema completo) la **propiedad del
triángulo falla en todo nivel** (`triangulo_falla`).

La existencia de una tal geometría (completación libre de la configuración) es una prueba en
papel; no se formaliza aquí. La geometría de Witt no la tiene.
-/

set_option linter.style.show false
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace Dimz.SinEnvolvente

open Conglomerado EstructuraConglomerado RedGraduada GeoBloques

variable {Pt : Type*} (g : GeoBloques Pt)

/-- Primer punto de la recta `i`. -/
def ia (i : Fin 5) : Fin 10 := ⟨2 * i.val, by omega⟩
/-- Segundo punto de la recta `i`. -/
def ib (i : Fin 5) : Fin 10 := ⟨2 * i.val + 1, by omega⟩

theorem ia_ne_ib (i j : Fin 5) : ia i ≠ ib j := by
  intro h; have := congrArg Fin.val h; simp only [ia, ib] at this; omega

theorem ia_ne_ia {i j : Fin 5} (h : i ≠ j) : ia i ≠ ia j := by
  intro e; apply h; ext; have := congrArg Fin.val e; simp only [ia] at this; omega

theorem ib_ne_ia (i j : Fin 5) : ib i ≠ ia j := fun h => ia_ne_ib j i h.symm

/-- Configuración de cinco rectas: `f (2i), f (2i+1)` es la recta `i` (`p, q, r, s, s'` son `0…4`). -/
structure Config5 (g : GeoBloques Pt) where
  f : Fin 10 → Pt
  iny : Function.Injective f
  cop : ∀ i j : Fin 5, i ≠ j → ¬ (i = 3 ∧ j = 4) → ¬ (i = 4 ∧ j = 3) →
    ∃ b ∈ g.B, f (ia i) ∈ b ∧ f (ib i) ∈ b ∧ f (ia j) ∈ b ∧ f (ib j) ∈ b
  no_ss : ¬ ∃ b ∈ g.B, f (ia 3) ∈ b ∧ f (ib 3) ∈ b ∧ f (ia 4) ∈ b ∧ f (ib 4) ∈ b
  r_fuera : ¬ ∃ b ∈ g.B, f (ia 0) ∈ b ∧ f (ib 0) ∈ b ∧ f (ia 1) ∈ b ∧ f (ib 1) ∈ b ∧ f (ia 2) ∈ b

variable {g} (C : Config5 g)

/-- La recta `i`. -/
noncomputable def Config5.lin (i : Fin 5) : g.Fl := g.pt (C.f (ia i)) ⊔ g.pt (C.f (ib i))

theorem Config5.ne {a b : Fin 10} (h : a ≠ b) : C.f a ≠ C.f b := fun e => h (C.iny e)

theorem Config5.rk_lin (i : Fin 5) : rk (C.lin i).1 = 2 :=
  rk_recta (C.ne (ia_ne_ib i i))

theorem Config5.rk_cop (i j : Fin 5) (hij : i ≠ j) (h1 : ¬ (i = 3 ∧ j = 4))
    (h2 : ¬ (i = 4 ∧ j = 3)) : rk (C.lin i ⊔ C.lin j).1 = 3 := by
  obtain ⟨b, hb, h1, h2, h3, h4⟩ := C.cop i j hij h1 h2
  exact rk_rectas_tres (C.ne (ia_ne_ib i i)) (C.ne (ia_ne_ia hij)) (C.ne (ib_ne_ia i j))
    hb h1 h2 h3 h4

theorem Config5.rk_ss : rk (C.lin 3 ⊔ C.lin 4).1 = 4 := by
  obtain ⟨b, hb, h6, h7, h8⟩ := g.tres (C.f (ia 3)) (C.f (ib 3)) (C.f (ia 4))
    (C.ne (ia_ne_ib 3 3)) (C.ne (ia_ne_ia (by decide))) (C.ne (ib_ne_ia 3 4))
  exact rk_rectas_cuatro (C.ne (ia_ne_ib 3 3)) (C.ne (ia_ne_ia (by decide)))
    (C.ne (ib_ne_ia 3 4)) hb h6 h7 h8 (fun h9 => C.no_ss ⟨b, hb, h6, h7, h8, h9⟩)

theorem Config5.r_no_pq : ¬ C.lin 2 ≤ C.lin 0 ⊔ C.lin 1 := by
  intro h
  obtain ⟨b, hb, h0, h1, h2, h3⟩ := C.cop 0 1 (by decide) (by decide) (by decide)
  have e : C.lin 0 ⊔ C.lin 1 =
      (g.pt (C.f (ia 0)) ⊔ g.pt (C.f (ib 0)) ⊔ g.pt (C.f (ia 1))) ⊔ g.pt (C.f (ib 1)) :=
    (sup_assoc _ _ _).symm
  have hp := g.plano_eq (C.ne (ia_ne_ib 0 0)) (C.ne (ia_ne_ia (by decide)))
    (C.ne (ib_ne_ia 0 1)) hb h0 h1 h2
  rw [e, sup_pt_de_mem (hp ▸ h3), le_iff, hp] at h
  have h4 : C.f (ia 2) ∈ b :=
    h (le_sup_left (a := g.pt (C.f (ia 2))) (b := g.pt (C.f (ib 2))) (pt_le.1 le_rfl))
  exact C.r_fuera ⟨b, hb, h0, h1, h2, h3, h4⟩

theorem Config5.lin_ne : C.lin 0 ≠ C.lin 1 := fun e => by
  have h : C.f (ia 0) ∈ (C.lin 1).1 :=
    e ▸ le_sup_left (a := g.pt (C.f (ia 0))) (b := g.pt (C.f (ib 0))) (pt_le.1 le_rfl)
  rw [Config5.lin, sup_pt_pt_val (C.ne (ia_ne_ib 1 1))] at h
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  rcases h with h | h
  · exact C.ne (ia_ne_ia (by decide)) h
  · exact C.ne (ia_ne_ib 0 1) h

include C in
/-- **Con la configuración de cinco rectas, la propiedad del triángulo falla, en todo nivel.** -/
theorem triangulo_falla_nivel (n : ℤ) : ∃ p q r s s' : g.Fl × Sato.Lin ℚ,
    δ p = n + 1 ∧ δ q = n + 1 ∧ δ r = n + 1 ∧ ¬ p ≅ₜ q ∧ ¬ r ≤ᵤ p ⇧ q ∧
    Alineables n p q ∧ Alineables n p r ∧ Alineables n q r ∧
    s ∈ ptsTri n p q r ∧ s' ∈ ptsTri n p q r ∧ ¬ Alineables n s s' := by
  obtain ⟨e, he⟩ := existe_nivel (Q := Sato.Lin ℚ) (n - 1)
  let X : Fin 5 → g.Fl × Sato.Lin ℚ := fun i => (C.lin i, e)
  have d : ∀ i, δ (X i) = n + 1 := fun i => by
    show rk (C.lin i).1 + RedModular.δr e = n + 1
    rw [C.rk_lin, he]; ring
  have s2 : ∀ i j, δr (X i ⊔ X j) = rk (C.lin i ⊔ C.lin j).1 + (n - 1) := fun i j => by
    show rk (C.lin i ⊔ C.lin j).1 + RedModular.δr (e ⊔ e) = _
    rw [sup_idem, he]
  have al : ∀ i j : Fin 5, i ≠ j → ¬ (i = 3 ∧ j = 4) → ¬ (i = 4 ∧ j = 3) →
      Alineables n (X i) (X j) := fun i j h1 h2 h3 => by
    rw [alin_iff_sup, s2, C.rk_cop i j h1 h2 h3]; omega
  refine ⟨X 0, X 1, X 2, X 3, X 4, d 0, d 1, d 2, ?_, ?_,
    al 0 1 (by decide) (by decide) (by decide), al 0 2 (by decide) (by decide) (by decide),
    al 1 2 (by decide) (by decide) (by decide),
    ⟨d 3, al 3 0 (by decide) (by decide) (by decide), al 3 1 (by decide) (by decide) (by decide),
      al 3 2 (by decide) (by decide) (by decide)⟩,
    ⟨d 4, al 4 0 (by decide) (by decide) (by decide), al 4 1 (by decide) (by decide) (by decide),
      al 4 2 (by decide) (by decide) (by decide)⟩, ?_⟩
  · rw [cong_iff]; intro h; exact C.lin_ne (congrArg Prod.fst h)
  · rw [u_iff, arriba_eq']; exact fun h => C.r_no_pq h.1
  · rw [alin_iff_sup, s2, C.rk_ss]; omega

include C in
theorem triangulo_falla : ¬ TrianguloCerrado (g.Fl × Sato.Lin ℚ) := by
  intro hT
  obtain ⟨p, q, r, s, s', dp, dq, dr, hpq, hr, apq, apr, aqr, hs, hs', hss⟩ :=
    triangulo_falla_nivel C 0
  exact hss (hT 0 p q r dp dq dr hpq hr apq apr aqr s hs s' hs')

end Dimz.SinEnvolvente
