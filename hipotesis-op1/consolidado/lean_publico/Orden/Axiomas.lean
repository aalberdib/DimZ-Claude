import Orden.Rayos

/-!
# §5 de la versión con rayos: el Axioma de Orden y el Axioma de Pasch en un modelo de la opción 1

Una **elección de rayos** `ρ` asigna a cada par 1-pivotal `(A, R)` una función
`ρ A R : α → Set α` (el C-rayo del pivote `[A;R⟩`). Sobre ella:

* `Entre ρ B C D`: `B` C-está entre `{C, D}` en algún par pivotal (§4, clases distintas).
* `AxOrden ρ`: Ax4 de la versión con rayos (a) y (b), para `B ≇ C` con `Δ{A,B,C}`.
* `AxPasch ρ`: Ax5 de la versión con rayos, con `φ(E) = E ↑ D`.

Resultados:

* `pasch_siempre`: en todo retículo con valuación (modelos sin paralelas: Canedo, `Lin K`) la
  conclusión de Pasch es un **teorema**: dos rectas distintas de un plano se cortan en un punto.
  No dice dónde cae el punto, así que no es el II.4 de Hilbert.
* `constante_*`: con los rayos constantes se cumplen C-linealizable, Ax4 y Ax5 (en vacío) y
  **falla II.2** en cuanto un pivote tiene dos puntos: II.2 no se deduce de Ax1–Ax5 de la versión con rayos.
* `pivote_distrib`, `distrib_sin_entre`: si el retículo es distributivo (axioma distributivo:
  Canedo, exponentes), cada pivote tiene a lo más dos puntos y, con Ax4, **nunca hay un objeto
  entre otros dos**.
* `dos_rayos_opuestos`: en un mismo pivote hay rayos que dan `B < C` y otros que dan `C < B`;
  como los rayos dependen del par `(A, R)` y no solo del pivote, la relación «sobrecargada» `<`
  puede dar las dos cosas a la vez.
-/

set_option linter.unusedSectionVars false

namespace Orden

open Resto Resto.Valuado

variable {α : Type*} [Lattice α] [Valuado α]

/-- Elección de un C-rayo por cada par 1-pivotal. -/
abbrev Rayos (α : Type*) := α → α → α → Set α

/-- `𝒞` es C-linealizable con la elección `ρ`. -/
def Linealizacion (ρ : Rayos α) : Prop := ∀ A R, ParPivotal A R → EsRayo (PivDer A R) (ρ A R)

/-- `B` C-está entre `{C, D}`. -/
def Entre (ρ : Rayos α) (B C D : α) : Prop :=
  ∃ A R, ParPivotal A R ∧ EntreR (PivDer A R) (ρ A R) B C D

/-- **[Ax4] Axioma de Orden** de la versión con rayos. -/
def AxOrden (ρ : Rayos α) : Prop :=
  ∀ A R, ParPivotal A R → ∀ B ∈ PivDer A R, ∀ C ∈ PivDer A R, Triang A B C →
    Menor (ρ A R) B C →
      (∃ D ∈ PivDer A R, Menor (ρ A R) B D ∧ Menor (ρ A R) D C) ∧ ∃ X ∈ ρ A R C, X ≠ C

/-- **[Ax5] Axioma de Pasch** de la versión con rayos (`φ(E) = E ↑ D` para el par `(D, A ↑ B)`). -/
def AxPasch (ρ : Rayos α) : Prop :=
  ∀ A B C D E : α, Triang A B C → Entre ρ D B C → Triang A B D → E ∈ PivDer D (A ⊔ B) →
    ¬ Entre ρ E A B → v ((E ⊔ D) ⊓ (A ⊔ C)) = v A

/-! ## Pasch es un teorema en todo retículo con valuación -/

theorem v_sup_lados {A B C : α} (hT : Triang A B C) :
    v (A ⊔ B) = v A + 1 ∧ v (A ⊔ C) = v A + 1 ∧ v (B ⊔ C) = v A + 1 ∧
      v (B ⊔ C ⊔ A) = v A + 2 := by
  obtain ⟨hBAC, hCAB⟩ := equiv_ternas hT
  have h1 := hCAB.2.1
  have h2 := hBAC.2.1
  have h3 := hT.2.1
  have h4 := hT.2.2
  have hvB := hT.1.2.2.2.1
  have hvC := hT.1.2.2.2.2.1
  refine ⟨by omega, by omega, by omega, by omega⟩

/-- **Pasch débil**: si `Δ{A,B,C}`, `D ≤ B ↑ C` con `D ≠ C` y `δD = δA`, y `E ≤ A ↑ B` con
`δ(D ↑ E) = δA + 1`, entonces `δ((E ↑ D) ↓ (A ↑ C)) = δA`. No usa orden ni rayos. -/
theorem pasch_debil {A B C D E : α} (hT : Triang A B C) (hD : D ≤ B ⊔ C) (hvD : v D = v A)
    (hDC : D ≠ C) (hE : E ≤ A ⊔ B) (hvDE : v (D ⊔ E) = v A + 1) :
    v ((E ⊔ D) ⊓ (A ⊔ C)) = v A := by
  obtain ⟨hAB, hAC, hBC, hP⟩ := v_sup_lados hT
  have hvC := hT.1.2.2.2.2.1
  -- las rectas `A ↑ C` y `B ↑ C` se cortan en `C`
  have eP : (A ⊔ C) ⊔ (B ⊔ C) = B ⊔ C ⊔ A := by
    apply le_antisymm
    · exact sup_le (sup_le le_sup_right (le_sup_right.trans le_sup_left)) le_sup_left
    · exact sup_le le_sup_right (le_sup_left.trans le_sup_left)
  have mC : (A ⊔ C) ⊓ (B ⊔ C) = C := by
    have h := v_mod (A ⊔ C) (B ⊔ C)
    rw [eP] at h
    exact (eq_of_le_v (le_inf le_sup_right le_sup_right) (by omega)).symm
  have hne : ¬ E ⊔ D ≤ A ⊔ C := by
    intro hle
    apply hDC
    have : D ≤ C := mC ▸ le_inf (le_sup_right.trans hle) hD
    exact eq_of_le_v this (by omega)
  have hlt : A ⊔ C < (E ⊔ D) ⊔ (A ⊔ C) :=
    lt_of_le_of_ne le_sup_right fun e => hne (e ▸ le_sup_left)
  have hle : (E ⊔ D) ⊔ (A ⊔ C) ≤ B ⊔ C ⊔ A := by
    refine sup_le (sup_le ?_ (hD.trans le_sup_left)) ?_
    · exact hE.trans (sup_le le_sup_right (le_sup_left.trans le_sup_left))
    · exact sup_le le_sup_right (le_sup_right.trans le_sup_left)
  have h1 := v_lt hlt
  have h2 := v_mono hle
  have h3 := v_mod (E ⊔ D) (A ⊔ C)
  have h4 : v (E ⊔ D) = v A + 1 := by rw [sup_comm]; exact hvDE
  omega

theorem menor_de_ne {S : Set α} {r : α → Set α} (hr : EsRayo S r) {B C : α} (hB : B ∈ S)
    (hC : C ∈ S) (hne : r B ≠ r C) : Menor r B C ∨ Menor r C B := by
  rcases hr.total hB hC with h | h
  · exact Or.inr ⟨h, fun h' => hne (le_antisymm h h')⟩
  · exact Or.inl ⟨h, fun h' => hne (le_antisymm h' h)⟩

theorem entre_datos {ρ : Rayos α} (hρ : Linealizacion ρ) {B C D : α} (h : Entre ρ D B C) :
    ∃ A R, ParPivotal A R ∧ D ∈ PivDer A R ∧ B ∈ PivDer A R ∧ C ∈ PivDer A R ∧ D ≠ C ∧
      B ≠ C := by
  obtain ⟨A, R, hp, hD, hB, hC, hne, h1, h2⟩ := h
  refine ⟨A, R, hp, hD, hB, hC, ?_, fun e => hne (e ▸ rfl)⟩
  rintro rfl
  rcases menor_de_ne (hρ A R hp) hB hC hne with h | h
  · exact menor_irrefl _ _ (h1 h).2
  · exact menor_irrefl _ _ (h2 h).1

/-- **Ax5 (Pasch) de la versión con rayos es un teorema** en todo retículo con valuación con rayos. -/
theorem pasch_siempre {ρ : Rayos α} (hρ : Linealizacion ρ) : AxPasch ρ := by
  intro A B C D E hT hEn _ hE _
  obtain ⟨P, R, hp, hD, hB, hC, hDC, hBC⟩ := entre_datos hρ hEn
  have hR : B ⊔ C = R := prop96a hp hB hC hBC
  have hvD : v D = v A := by
    rw [hD.2.1, ← hB.2.1]; exact hT.1.2.2.2.1
  have hvDE : v (D ⊔ E) = v A + 1 := by
    rw [hE.2.2]; exact (v_sup_lados hT).1
  exact pasch_debil hT (hR ▸ hD.1) hvD hDC hE.1 hvDE

/-! ## Rayos constantes: Ax4 y Ax5 se cumplen y II.2 falla -/

/-- Rayos constantes: `ρ₀ A R X = [A;R⟩`. -/
def ρ₀ : Rayos α := fun A R _ => PivDer A R

theorem constante_lineal : Linealizacion (ρ₀ : Rayos α) := fun _ _ _ => rayo_constante _

theorem constante_no_entre (B C D : α) : ¬ Entre (ρ₀ : Rayos α) B C D :=
  fun ⟨_, _, _, h⟩ => constante_sin_entre _ _ _ _ h

theorem constante_orden : AxOrden (ρ₀ : Rayos α) :=
  fun _ _ _ _ _ _ _ _ hM => absurd hM (constante_sin_menor _ _ _)

theorem constante_pasch : AxPasch (ρ₀ : Rayos α) := pasch_siempre constante_lineal

/-- II.2 de Hilbert en la forma de la versión con rayos (para dos objetos distintos de un mismo pivote). -/
def HilbertII2 (ρ : Rayos α) : Prop :=
  ∀ A C : α, A ≠ C → (∃ P R, ParPivotal P R ∧ A ∈ PivDer P R ∧ C ∈ PivDer P R) →
    ∃ B, Entre ρ C A B

/-- **II.2 no se deduce de Ax1–Ax5 de la versión con rayos**: con los rayos constantes falla en cuanto un
pivote tiene dos puntos. -/
theorem constante_no_II2 {P R A C : α} (hp : ParPivotal P R) (hA : A ∈ PivDer P R)
    (hC : C ∈ PivDer P R) (hne : A ≠ C) : ¬ HilbertII2 (ρ₀ : Rayos α) := fun h => by
  obtain ⟨B, hB⟩ := h A C hne ⟨P, R, hp, hA, hC⟩
  exact constante_no_entre _ _ _ hB

/-! ## Con el axioma distributivo el orden es trivial -/

/-- Dos puntos distintos de un pivote se cortan en el fondo. -/
theorem inf_pivote {A R B C : α} (h : ParPivotal A R) (hB : B ∈ PivDer A R)
    (hC : C ∈ PivDer A R) (hne : B ≠ C) : B ⊓ C = A ⊓ R := by
  have hBC := prop96a h hB hC hne
  obtain ⟨hoB, -, hvB⟩ := (mem_pivDer_iff h).1 hB
  obtain ⟨hoC, -, hvC⟩ := (mem_pivDer_iff h).1 hC
  have h1 := v_mod B C
  rw [hBC] at h1
  have h2 := v_fondo h
  have h3 := h.1
  exact (eq_of_le_v (le_inf hoB hoC) (by omega)).symm

/-- **En un retículo distributivo, cada 1-pivote derecho tiene a lo más dos puntos.** -/
theorem pivote_distrib (hd : ∀ a b c : α, a ⊓ (b ⊔ c) = a ⊓ b ⊔ a ⊓ c) {A R B C D : α}
    (h : ParPivotal A R) (hB : B ∈ PivDer A R) (hC : C ∈ PivDer A R) (hD : D ∈ PivDer A R)
    (hne : B ≠ C) : D = B ∨ D = C := by
  by_contra hn
  push Not at hn
  have e := hd D B C
  rw [prop96a h hB hC hne, inf_eq_left.2 hD.1, inf_pivote h hD hB hn.1,
    inf_pivote h hD hC hn.2, sup_idem] at e
  have h1 := v_fondo h
  have h2 := hD.2.1
  rw [e] at h2
  omega

theorem rayo_trivial_dos {S : Set α} {r : α → Set α} (hr : EsRayo S r) {B C : α} (hB : B ∈ S)
    (hC : C ∈ S) (hS : ∀ D ∈ S, D = B ∨ D = C) (h4 : ∀ X ∈ S, ∀ Y ∈ S, Menor r X Y →
      ∃ D ∈ S, Menor r X D ∧ Menor r D Y) : r B = r C := by
  by_contra hne
  rcases menor_de_ne hr hB hC hne with h | h
  · exact ax4a_falla_dos hS h (h4 B hB C hC h)
  · exact ax4a_falla_dos (fun D hD => (hS D hD).symm) h (h4 C hC B hB h)

/-- **Distributividad + Ax4 ⇒ ningún objeto está entre otros dos.** -/
theorem distrib_sin_entre (hd : ∀ a b c : α, a ⊓ (b ⊔ c) = a ⊓ b ⊔ a ⊓ c) {ρ : Rayos α}
    (hρ : Linealizacion ρ) (h4 : AxOrden ρ) (B C D : α) : ¬ Entre ρ B C D := by
  rintro ⟨A, R, hp, -, hC, hD, hne, -, -⟩
  have hCD : C ≠ D := fun e => hne (e ▸ rfl)
  apply hne
  refine rayo_trivial_dos (hρ A R hp) hC hD (fun X hX => pivote_distrib hd hp hC hD hX hCD) ?_
  intro X hX Y hY hXY
  have hXY' : X ≠ Y := fun e => menor_irrefl _ _ (e ▸ hXY)
  exact (h4 A R hp X hX Y hY (triang_de_pivote hp hX hY hXY') hXY).1

/-! ## Los rayos dependen del par, no del pivote -/

/-- En cualquier conjunto con dos elementos distintos hay un rayo con `B < C` y otro con `C < B`. -/
theorem dos_rayos_opuestos {β : Type*} (S : Set β) {B C : β} (hB : B ∈ S) (hC : C ∈ S)
    (hne : B ≠ C) : ∃ r₁ r₂, EsRayo S r₁ ∧ EsRayo S r₂ ∧ Menor r₁ B C ∧ Menor r₂ C B := by
  have key : ∀ {X Y : β}, X ∈ S → Y ∈ S → X ≠ Y → ∃ r, EsRayo S r ∧ Menor r X Y := by
    intro X Y hX hY hXY
    classical
    refine ⟨_, rayo_de_preorden S (fun x y => x = Y ∨ y ≠ Y) (fun x => by
        by_cases hx : x = Y
        · exact Or.inl hx
        · exact Or.inr hx) ?_ ?_, ?_⟩
    · rintro x y z (h | h) (h' | h')
      · exact Or.inl h
      · exact Or.inl h
      · exact absurd h' h
      · exact Or.inr h'
    · intro x y
      by_cases hx : x = Y
      · exact Or.inl (Or.inl hx)
      · by_cases hy : y = Y
        · exact Or.inr (Or.inl hy)
        · exact Or.inl (Or.inr hy)
    · refine ⟨fun Z ⟨hZ, h⟩ => ⟨hZ, Or.inr hXY⟩, fun hs => ?_⟩
      obtain ⟨-, h⟩ := hs ⟨hX, Or.inr hXY⟩
      rcases h with h | h
      · exact hXY h
      · exact h rfl
  obtain ⟨r₁, h₁, m₁⟩ := key hB hC hne
  obtain ⟨r₂, h₂, m₂⟩ := key hC hB hne.symm
  exact ⟨r₁, r₂, h₁, h₂, m₁, m₂⟩

end Orden
