import FondosInternos.Completacion

/-!
# La configuración de diez puntos: la propiedad del triángulo no sale del sistema mínimo

Cinco rectas `p, q, r, s, s'` (puntos `2i, 2i+1`) y nueve bloques iniciales: las uniones de dos
rectas, salvo `s ∪ s'`. La completación libre (`Libre.completacion`) da una geometría de bloques con
esa configuración, y en su producto con `Lin ℚ` (modelo del sistema completo, todo nivel) fallan la
propiedad del triángulo y la del haz, y no hay envolvente modular (`triangulo_no_sale`).
-/

set_option linter.style.show false
set_option linter.style.longLine false

namespace Dimz.SinEnvolvente.Diez

open Conglomerado EstructuraConglomerado _root_.Dimz.SinEnvolvente.Libre

/-- Los nueve pares de rectas coplanares. -/
def Lp : Fin 9 → Fin 5 × Fin 5 := ![(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4)]

/-- Incidencia inicial: el punto `a` está en la recta `a / 2`. -/
def R10 (a : Fin 10) (j : Fin 9) : Prop := a.val / 2 = (Lp j).1.val ∨ a.val / 2 = (Lp j).2.val

instance : DecidableRel R10 := fun a j => by unfold R10; infer_instance

theorem hip : Hip R10 where
  h1 := by decide +kernel
  h2 := by decide +kernel
  h3 := by decide +kernel
  h4 := ⟨0, 1, 2, 3, by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem cop10 : ∀ i j : Fin 5, i ≠ j → ¬ (i = 3 ∧ j = 4) → ¬ (i = 4 ∧ j = 3) →
    ∃ jj, R10 (ia i) jj ∧ R10 (ib i) jj ∧ R10 (ia j) jj ∧ R10 (ib j) jj := by decide +kernel

theorem ss10 : ∀ jj, ¬ (R10 (ia 3) jj ∧ R10 (ib 3) jj ∧ R10 (ia 4) jj ∧ R10 (ib 4) jj) := by
  decide +kernel

theorem r10 : ∀ jj, ¬ (R10 (ia 0) jj ∧ R10 (ib 0) jj ∧ R10 (ia 1) jj ∧ R10 (ib 1) jj ∧
    R10 (ia 2) jj) := by decide +kernel

/-- **La propiedad del triángulo (y la del haz) no sale del sistema mínimo, en ningún nivel.** -/
theorem triangulo_no_sale : ∃ (P : Type) (g : GeoBloques P),
    (∀ n : ℤ, ∃ p q r s s' : g.Fl × Sato.Lin ℚ,
      δ p = n + 1 ∧ δ q = n + 1 ∧ δ r = n + 1 ∧ ¬ p ≅ₜ q ∧ ¬ r ≤ᵤ p ⇧ q ∧
      Alineables n p q ∧ Alineables n p r ∧ Alineables n q r ∧
      s ∈ ptsTri n p q r ∧ s' ∈ ptsTri n p q r ∧ ¬ Alineables n s s') ∧
    ¬ TrianguloCerrado (g.Fl × Sato.Lin ℚ) ∧ ¬ PropHaz (g.Fl × Sato.Lin ℚ) ∧
    ∀ (L : Type) [Lattice L], EnvolventeModular (g.Fl × Sato.Lin ℚ) L → False := by
  obtain ⟨P, g, f, hf, hini, hcuatro⟩ := completacion hip
  let C : Config5 g :=
    { f := f
      iny := hf
      cop := fun i j hij h1 h2 => by
        obtain ⟨jj, r1, r2, r3, r4⟩ := cop10 i j hij h1 h2
        obtain ⟨b, hb, hiff⟩ := hini jj
        exact ⟨b, hb, (hiff _).2 r1, (hiff _).2 r2, (hiff _).2 r3, (hiff _).2 r4⟩
      no_ss := by
        rintro ⟨b, hb, m1, m2, m3, m4⟩
        obtain ⟨jj, hjj⟩ := hcuatro b hb (ia 3) (ib 3) (ia 4) (ib 4) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) m1 m2 m3 m4
        exact ss10 jj ⟨(hjj _).1 m1, (hjj _).1 m2, (hjj _).1 m3, (hjj _).1 m4⟩
      r_fuera := by
        rintro ⟨b, hb, m1, m2, m3, m4, m5⟩
        obtain ⟨jj, hjj⟩ := hcuatro b hb (ia 0) (ib 0) (ia 1) (ib 1) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) m1 m2 m3 m4
        exact r10 jj ⟨(hjj _).1 m1, (hjj _).1 m2, (hjj _).1 m3, (hjj _).1 m4, (hjj _).1 m5⟩ }
  have hT := triangulo_falla C
  have hH : ¬ PropHaz (g.Fl × Sato.Lin ℚ) := fun h => hT (haz_triangulo h)
  exact ⟨P, g, triangulo_falla_nivel C, hT, hH, fun L _ E => hH E.haz⟩

end Dimz.SinEnvolvente.Diez
