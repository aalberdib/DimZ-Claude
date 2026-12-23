import Hilbert.Global

/-!
# Lectura en ventanas `[o, Ω]` con `δ o = −1`, `δ Ω = 3`

Una ventana es el intervalo de objetos entre un "fondo" `o` de nivel −1 y un "espacio" `Ω`
de nivel 3. Dentro de una ventana toda pareja tiene `m` (cota inferior común `o`), y con Ax4
la geometría resultante es proyectiva: dos rectas coplanarias siempre se cortan y dos planos
distintos siempre se cortan en una recta.
-/

namespace Hilbert

open EstructuraO

variable {P : Type*} [EstructuraO P]

/-- Ventana `[o, Ω]` con `δ o = −1` y `δ Ω = 3`. -/
structure Ventana (P : Type*) [EstructuraO P] where
  o : P
  Ω : P
  hoΩ : o ≤ Ω
  ho : δ o = -1
  hΩ : δ Ω = 3

namespace Ventana

variable (W : Ventana P)

/-- `x` está en la ventana. -/
def En (x : P) : Prop := W.o ≤ x ∧ x ≤ W.Ω

variable {W}

lemma sup_en {x y : P} (hx : W.En x) (hy : W.En y) : W.En (x ⊔ y) :=
  ⟨hx.1.trans le_sup_left, sup_le hx.2 hy.2⟩

/-- En una ventana toda pareja tiene ínfimo, y está en la ventana. -/
lemma inf_en {x y : P} (hx : W.En x) (hy : W.En y) :
    ∃ g, IsGLB {x, y} g ∧ W.En g := by
  obtain ⟨g, hg⟩ := inf_ex x y W.o hx.1 hy.1
  exact ⟨g, hg, le_glb hg hx.1 hy.1, (glb_le_left hg).trans hx.2⟩

/-- Si `x ≤ y` no se cumple, el ínfimo de `x` e `y` está estrictamente bajo `x`. -/
lemma δ_glb_lt {x y g : P} (hg : IsGLB {x, y} g) (hxy : ¬ x ≤ y) : δ g < δ x := by
  have hgx := glb_le_left hg
  rcases hgx.lt_or_eq with h | h
  · exact δ_lt h
  · exact absurd (h ▸ glb_le_right hg) hxy

/-- **I1 en la ventana**: dos puntos distintos de la ventana determinan una recta de la
ventana (`m = −1`). Usa Ax4. -/
theorem I1 [ModularO P] {a b : P} (ha : δ a = 0) (hb : δ b = 0) (hne : a ≠ b)
    (hWa : W.En a) (hWb : W.En b) : δ (a ⊔ b) = 1 ∧ W.En (a ⊔ b) := by
  obtain ⟨g, hg, hWg⟩ := inf_en hWa hWb
  have hab : ¬ a ≤ b := fun h => hne (eq_of_le_of_δ h (by omega))
  have h1 := δ_glb_lt hg hab
  have h2 := δ_mono hWg.1
  have := ModularO.modular _ _ _ hg
  have := W.ho
  exact ⟨by omega, sup_en hWa hWb⟩

/-- **I3 en la ventana**: tres puntos de la ventana no colineales están en un plano de la
ventana (su supremo). Usa Ax4. -/
theorem I3 [ModularO P] {a b c : P} (ha : δ a = 0) (hb : δ b = 0) (hc : δ c = 0)
    (hWa : W.En a) (hWb : W.En b) (hWc : W.En c) (hnc : ¬ Colineales a b c) :
    δ (a ⊔ b ⊔ c) = 2 ∧ W.En (a ⊔ b ⊔ c) := by
  have hab : a ≠ b := by
    rintro rfl
    by_cases hac : a = c
    · subst hac
      obtain ⟨r, har, hr⟩ := arriba a 1 (by omega)
      exact hnc ⟨r, hr, har, har, har⟩
    · exact hnc ⟨a ⊔ c, (I1 ha hc hac hWa hWc).1, le_sup_left, le_sup_left, le_sup_right⟩
  have hr := (I1 ha hb hab hWa hWb).1
  have hcr : ¬ c ≤ a ⊔ b := fun h => hnc ⟨a ⊔ b, hr, le_sup_left, le_sup_right, h⟩
  obtain ⟨g, hg, hWg⟩ := inf_en hWc (sup_en hWa hWb)
  have h1 := δ_glb_lt hg hcr
  have h2 := δ_mono hWg.1
  have hm := ModularO.modular _ _ _ hg
  have := W.ho
  rw [sup_comm c] at hm
  exact ⟨by omega, sup_en (sup_en hWa hWb) hWc⟩

/-- **Sin paralelas en una ventana**: dos rectas distintas de la ventana contenidas en un
mismo plano se cortan en un punto de la ventana. Usa Ax4. -/
theorem rectas_coplanarias_se_cortan [ModularO P] {r s k : P} (hr : δ r = 1) (hs : δ s = 1)
    (hrs : r ≠ s) (hk : δ k = 2) (hrk : r ≤ k) (hsk : s ≤ k) (hWr : W.En r) (hWs : W.En s) :
    ∃ g, IsGLB {r, s} g ∧ δ g = 0 ∧ W.En g := by
  obtain ⟨g, hg, hWg⟩ := inf_en hWr hWs
  have hnrs : ¬ s ≤ r := fun h => hrs (eq_of_le_of_δ h (by omega)).symm
  have hsup : r < r ⊔ s := lt_of_le_of_ne le_sup_left (fun h => hnrs (by
    calc s ≤ r ⊔ s := le_sup_right
      _ = r := h.symm))
  have h1 := δ_lt hsup
  have h2 := δ_mono (sup_le hrk hsk)
  have hm := ModularO.modular _ _ _ hg
  exact ⟨g, hg, by omega, hWg⟩

/-- **Sin planos paralelos en una ventana**: dos planos distintos de la ventana se cortan en
una recta de la ventana. Usa Ax4. -/
theorem planos_se_cortan [ModularO P] {k l : P} (hk : δ k = 2) (hl : δ l = 2) (hkl : k ≠ l)
    (hWk : W.En k) (hWl : W.En l) : ∃ g, IsGLB {k, l} g ∧ δ g = 1 ∧ W.En g := by
  obtain ⟨g, hg, hWg⟩ := inf_en hWk hWl
  have hnkl : ¬ l ≤ k := fun h => hkl (eq_of_le_of_δ h (by omega)).symm
  have hsup : k < k ⊔ l := lt_of_le_of_ne le_sup_left (fun h => hnkl (by
    calc l ≤ k ⊔ l := le_sup_right
      _ = k := h.symm))
  have h1 := δ_lt hsup
  have h2 := δ_mono (sup_le hWk.2 hWl.2)
  have := W.hΩ
  have hm := ModularO.modular _ _ _ hg
  exact ⟨g, hg, by omega, hWg⟩

/-- La ventana cumple I7 para rectas: cada recta de la ventana tiene dos puntos de la ventana. -/
def I7Rectas (W : Ventana P) : Prop :=
  ∀ r, δ r = 1 → W.En r → ∃ a b, δ a = 0 ∧ δ b = 0 ∧ a ≠ b ∧ W.En a ∧ W.En b ∧ a ≤ r ∧ b ≤ r

/-- **I6 en la ventana**, condicionado a I7 en la ventana: dos planos distintos de la ventana
con un punto común tienen otro punto común en la ventana. -/
theorem I6 [ModularO P] (hI7 : W.I7Rectas) {k l a : P} (hk : δ k = 2) (hl : δ l = 2)
    (hkl : k ≠ l) (hWk : W.En k) (hWl : W.En l) (ha : δ a = 0) (hak : a ≤ k) (hal : a ≤ l) :
    ∃ b, δ b = 0 ∧ b ≠ a ∧ W.En b ∧ b ≤ k ∧ b ≤ l := by
  obtain ⟨g, hg, hg1, hWg⟩ := planos_se_cortan hk hl hkl hWk hWl
  obtain ⟨x, y, hx, hy, hxy, hWx, hWy, hxg, hyg⟩ := hI7 g hg1 hWg
  have hxk := hxg.trans (glb_le_left hg)
  have hxl := hxg.trans (glb_le_right hg)
  have hyk := hyg.trans (glb_le_left hg)
  have hyl := hyg.trans (glb_le_right hg)
  by_cases hxa : x = a
  · subst hxa
    exact ⟨y, hy, fun h => hxy h.symm, hWy, hyk, hyl⟩
  · exact ⟨x, hx, hxa, hWx, hxk, hxl⟩

end Ventana

end Hilbert
