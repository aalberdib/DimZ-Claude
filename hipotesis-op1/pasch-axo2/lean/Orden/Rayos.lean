import Orden.Pivotes

/-!
# §4 de la versión con rayos: C-rayos, C-linealizable y el Axioma de Orden

* `EsRayo S r`: C-rayo en `S` (definición de §4, con «para todo `X`»).
* `mem_self`, `mem_iff`, `total`: todo C-rayo cumple `X ∈ r X`, `Y ∈ r X ↔ r Y ⊆ r X` y sus
  imágenes forman una cadena. Es decir, **un C-rayo es lo mismo que un preorden total**
  (`rayo_de_preorden` da la vuelta).
* `existe_rayo`: todo conjunto admite un C-rayo (buen orden de Zermelo), así que **todo
  conglomerado es C-linealizable**; la definición no impone nada.
* `rayo_constante`: el rayo constante `r X = S` es un C-rayo en el que no hay `B < C`.
* `ax4a_falla_dos`, `ax4b_falla_dos`: en un pivote de dos elementos el Axioma de Orden falla
  para cualquier rayo con `B < C`.
* `ax4_sin_minimo`: los rayos pueden cumplir Ax4 (a) y (b) y tener mínimo (`ℚ≥0`).
-/

set_option linter.unusedSectionVars false

namespace Orden

variable {β : Type*}

/-- **C-rayo** en `S` (§4): `r : S → 𝒫(S)` con (a) `Y ∈ r X → r Y ⊆ r X` y
(b) `Y ∉ r X → r X ⊊ r Y`, para todo `X, Y ∈ S`. -/
def EsRayo (S : Set β) (r : β → Set β) : Prop :=
  (∀ X ∈ S, r X ⊆ S) ∧ ∀ X ∈ S, ∀ Y ∈ S, (Y ∈ r X → r Y ⊆ r X) ∧ (Y ∉ r X → r X ⊂ r Y)

namespace EsRayo

variable {S : Set β} {r : β → Set β}

theorem mem_self (hr : EsRayo S r) {X : β} (hX : X ∈ S) : X ∈ r X := by
  by_contra h
  exact (((hr.2 X hX X hX).2 h).2) le_rfl

theorem mem_iff (hr : EsRayo S r) {X Y : β} (hX : X ∈ S) (hY : Y ∈ S) :
    Y ∈ r X ↔ r Y ⊆ r X := by
  refine ⟨(hr.2 X hX Y hY).1, fun h => ?_⟩
  by_contra hn
  exact ((hr.2 X hX Y hY).2 hn).2 h

theorem total (hr : EsRayo S r) {X Y : β} (hX : X ∈ S) (hY : Y ∈ S) :
    r X ⊆ r Y ∨ r Y ⊆ r X := by
  by_cases h : Y ∈ r X
  · exact Or.inr ((hr.2 X hX Y hY).1 h)
  · exact Or.inl ((hr.2 X hX Y hY).2 h).1

/-- El rayo queda determinado por el preorden `Y ≼ X ↔ r Y ⊆ r X`. -/
theorem eq_preorden (hr : EsRayo S r) {X : β} (hX : X ∈ S) :
    r X = {Y | Y ∈ S ∧ r Y ⊆ r X} := by
  ext Y
  constructor
  · intro hY
    have hYS := hr.1 X hX hY
    exact ⟨hYS, (hr.mem_iff hX hYS).1 hY⟩
  · rintro ⟨hYS, h⟩
    exact (hr.mem_iff hX hYS).2 h

end EsRayo

/-- Todo preorden total da un C-rayo: `r X = {Y ∈ S | Y ≼ X}`. -/
theorem rayo_de_preorden (S : Set β) (le : β → β → Prop) (hrefl : ∀ x, le x x)
    (htrans : ∀ x y z, le x y → le y z → le x z) (htot : ∀ x y, le x y ∨ le y x) :
    EsRayo S (fun X => {Y | Y ∈ S ∧ le Y X}) := by
  refine ⟨fun X _ Y hY => hY.1, fun X hX Y hY => ⟨?_, ?_⟩⟩
  · rintro ⟨-, hYX⟩ Z ⟨hZ, hZY⟩
    exact ⟨hZ, htrans _ _ _ hZY hYX⟩
  · intro hn
    have hXY : le X Y := by
      rcases htot X Y with h | h
      · exact h
      · exact absurd ⟨hY, h⟩ hn
    refine ⟨fun Z ⟨hZ, hZX⟩ => ⟨hZ, htrans _ _ _ hZX hXY⟩, fun hsub => hn (hsub ⟨hY, hrefl Y⟩)⟩

/-- **Todo conjunto admite un C-rayo** (buen orden de Zermelo, axioma de elección): la
definición de conglomerado C-linealizable se cumple siempre. -/
theorem existe_rayo (S : Set β) : ∃ r, EsRayo S r := by
  classical
  let le : β → β → Prop := fun x y => x = y ∨ WellOrderingRel x y
  refine ⟨_, rayo_de_preorden S le (fun x => Or.inl rfl) ?_ ?_⟩
  · rintro x y z (rfl | hxy) (rfl | hyz)
    · exact Or.inl rfl
    · exact Or.inr hyz
    · exact Or.inr hxy
    · exact Or.inr (_root_.trans hxy hyz)
  · intro x y
    rcases trichotomous_of WellOrderingRel x y with h | h | h
    · exact Or.inl (Or.inr h)
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inr h)

/-- El rayo constante `r X = S` es un C-rayo. -/
theorem rayo_constante (S : Set β) : EsRayo S (fun _ => S) :=
  ⟨fun _ _ => le_rfl, fun _ _ _ _ => ⟨fun _ => le_rfl, fun h => absurd ‹_› h⟩⟩

/-! ## Relaciones de §4 dentro de un pivote con rayo fijo -/

/-- `B < C` (convención de §4): `r C ⊊ r B`. -/
def Menor (r : β → Set β) (B C : β) : Prop := r C ⊂ r B

/-- `B` C-está entre `{C, D}` (clases distintas). -/
def EntreR (S : Set β) (r : β → Set β) (B C D : β) : Prop :=
  B ∈ S ∧ C ∈ S ∧ D ∈ S ∧ r C ≠ r D ∧
    (Menor r C D → Menor r C B ∧ Menor r B D) ∧ (Menor r D C → Menor r D B ∧ Menor r B C)

theorem menor_irrefl (r : β → Set β) (B : β) : ¬ Menor r B B := fun h => h.2 le_rfl

/-- En el rayo constante no hay `B < C` ni nada «entre». -/
theorem constante_sin_menor (S : Set β) (B C : β) : ¬ Menor (fun _ => S) B C :=
  fun h => h.2 le_rfl

theorem constante_sin_entre (S : Set β) (B C D : β) : ¬ EntreR S (fun _ => S) B C D :=
  fun h => h.2.2.2.1 rfl

/-- Axioma de Orden (a) sobre un pivote `S` con rayo `r`. -/
def Ax4a (S : Set β) (r : β → Set β) : Prop :=
  ∀ B ∈ S, ∀ C ∈ S, Menor r B C → ∃ D ∈ S, Menor r B D ∧ Menor r D C

/-- Axioma de Orden (b): `r(C) − {C} ≠ ∅` cuando `B < C`. -/
def Ax4b (S : Set β) (r : β → Set β) : Prop :=
  ∀ B ∈ S, ∀ C ∈ S, Menor r B C → ∃ X ∈ r C, X ≠ C

theorem ax4a_constante (S : Set β) : Ax4a S (fun _ => S) :=
  fun _ _ _ _ h => absurd h (constante_sin_menor S _ _)

theorem ax4b_constante (S : Set β) : Ax4b S (fun _ => S) :=
  fun _ _ _ _ h => absurd h (constante_sin_menor S _ _)

/-- En un pivote con a lo más dos elementos, Ax4 (a) falla en cuanto hay `B < C`. -/
theorem ax4a_falla_dos {S : Set β} {r : β → Set β} {B C : β} (hS : ∀ D ∈ S, D = B ∨ D = C)
    (hBC : Menor r B C) : ¬ ∃ D ∈ S, Menor r B D ∧ Menor r D C := by
  rintro ⟨D, hD, h1, h2⟩
  rcases hS D hD with rfl | rfl
  · exact menor_irrefl r _ h1
  · exact menor_irrefl r _ h2

/-- En un pivote con a lo más dos elementos, Ax4 (b) falla en cuanto hay `B < C`. -/
theorem ax4b_falla_dos {S : Set β} {r : β → Set β} (hr : EsRayo S r) {B C : β} (hB : B ∈ S)
    (hC : C ∈ S) (hS : ∀ D ∈ S, D = B ∨ D = C) (hBC : Menor r B C) : ¬ ∃ X ∈ r C, X ≠ C := by
  rintro ⟨X, hX, hXC⟩
  rcases hS X (hr.1 C hC hX) with rfl | rfl
  · exact hBC.2 ((hr.mem_iff hC hB).1 hX)
  · exact hXC rfl

/-! ## Ax4 (a) y (b) no impiden un extremo: el ejemplo `ℚ≥0` -/

/-- Rayo de un orden lineal: `r X = {Y ∈ S | X ≤ Y}` (con la convención de §4, `B < C ↔ B < C`). -/
def rayoArriba {γ : Type*} [LinearOrder γ] (S : Set γ) (X : γ) : Set γ := {Y | Y ∈ S ∧ X ≤ Y}

theorem rayoArriba_es (γ : Type*) [LinearOrder γ] (S : Set γ) : EsRayo S (rayoArriba S) :=
  rayo_de_preorden S (fun Y X => X ≤ Y) (fun _ => le_rfl) (fun _ _ _ h1 h2 => h2.trans h1)
    (fun x y => le_total y x)

theorem menor_arriba_iff {γ : Type*} [LinearOrder γ] {S : Set γ} {B C : γ} (hB : B ∈ S)
    (hC : C ∈ S) : Menor (rayoArriba S) B C ↔ B < C := by
  constructor
  · rintro ⟨-, h⟩
    by_contra hn
    exact h fun Y ⟨hY, hBY⟩ => ⟨hY, (not_lt.1 hn).trans hBY⟩
  · intro h
    exact ⟨fun Y ⟨hY, hCY⟩ => ⟨hY, h.le.trans hCY⟩, fun hs => absurd (hs ⟨hB, le_rfl⟩).2 (not_le.2 h)⟩

/-- `S = ℚ≥0` con el orden usual: Ax4 (a) y (b) valen, pero `0` es mínimo, así que no hay
`B` con `0` entre `1` y `B` (falla II.2 para `A = 1`, `C = 0`). -/
theorem ax4_sin_minimo :
    let S : Set ℚ := Set.Ici 0
    EsRayo S (rayoArriba S) ∧ Ax4a S (rayoArriba S) ∧ Ax4b S (rayoArriba S) ∧
      ¬ ∃ B, EntreR S (rayoArriba S) 0 1 B := by
  intro S
  have hS0 : (0 : ℚ) ∈ S := Set.mem_Ici.2 le_rfl
  refine ⟨rayoArriba_es ℚ S, ?_, ?_, ?_⟩
  · intro B hB C hC h
    rw [menor_arriba_iff hB hC] at h
    have hm : (B + C) / 2 ∈ S := Set.mem_Ici.2 (by
      have := Set.mem_Ici.1 hB; have := Set.mem_Ici.1 hC; linarith)
    refine ⟨(B + C) / 2, hm, (menor_arriba_iff hB hm).2 (by linarith),
      (menor_arriba_iff hm hC).2 (by linarith)⟩
  · intro B hB C hC h
    refine ⟨C + 1, ⟨Set.mem_Ici.2 (by have := Set.mem_Ici.1 hC; linarith), by linarith⟩, ?_⟩
    intro e; linarith
  · rintro ⟨B, -, h1, hB, hne, h2, h3⟩
    have hS1 : (1 : ℚ) ∈ S := Set.mem_Ici.2 zero_le_one
    rcases lt_trichotomy 1 B with h | h | h
    · obtain ⟨h4, -⟩ := h2 ((menor_arriba_iff hS1 hB).2 h)
      exact absurd ((menor_arriba_iff hS1 hS0).1 h4) (by norm_num)
    · exact hne (by rw [h])
    · obtain ⟨h4, -⟩ := h3 ((menor_arriba_iff hB hS1).2 h)
      have := (menor_arriba_iff hB hS0).1 h4
      have := Set.mem_Ici.1 hB
      linarith

end Orden
