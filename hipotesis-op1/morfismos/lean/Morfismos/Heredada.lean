import Morfismos.Basico

/-!
# La estructura heredada por la imagen de un p-morfismo

La imagen de un p-morfismo puede no admitir ninguna estructura de conglomerado: con `φ(A)` = un
objeto fijo de cada nivel, la imagen tiene un solo objeto por nivel y ninguna `t'` cumple D1 y D2 a la
vez.

* `imagen_t`: la `t'` inducida (existen representantes). Cumple D0 y D1 siempre.
* `existe_t_iff`: sobre un conjunto `X` con nivel `γ`, existe `t'` con D0, D1, D2 si y solo si todo
  nivel de `ℤ` tiene al menos dos objetos.
-/

set_option linter.style.show false

namespace Dimz.Morfismos

open Conglomerado EstructuraConglomerado

/-- D0, D1 y D2 para una relación `t` sobre un conjunto con nivel. -/
def CumpleD0 {X : Type*} (γ : X → ℤ) (t : X → X → Prop) : Prop := ∀ a b, t a b → γ b = γ a + 1
def CumpleD1 {X : Type*} (γ : X → ℤ) (t : X → X → Prop) : Prop :=
  ∀ a, (∃ b, γ b = γ a + 1 ∧ t a b) ∧ ∃ c, γ c = γ a - 1 ∧ t c a
def CumpleD2 {X : Type*} (γ : X → ℤ) (t : X → X → Prop) : Prop :=
  ∀ a, (∃ b, γ b = γ a + 1 ∧ ¬ t a b) ∧ ∃ c, γ c = γ a - 1 ∧ ¬ t c a

/-- Todo nivel tiene al menos dos objetos. -/
def DosPorNivel {X : Type*} (γ : X → ℤ) : Prop := ∀ z : ℤ, ∃ a b, γ a = z ∧ γ b = z ∧ a ≠ b

/-- **Criterio de existencia de `t'`.** -/
theorem existe_t_iff {X : Type*} [Nonempty X] (γ : X → ℤ) :
    (∃ t : X → X → Prop, CumpleD0 γ t ∧ CumpleD1 γ t ∧ CumpleD2 γ t) ↔ DosPorNivel γ := by
  classical
  constructor
  · rintro ⟨t, -, h1, h2⟩
    -- todos los niveles se alcanzan
    have nivel : ∀ z : ℤ, ∃ a, γ a = z := by
      obtain ⟨a₀⟩ := (inferInstance : Nonempty X)
      have up : ∀ n : ℕ, ∃ a, γ a = γ a₀ + n := by
        intro n
        induction n with
        | zero => exact ⟨a₀, by simp⟩
        | succ n ih =>
          obtain ⟨a, ha⟩ := ih
          obtain ⟨⟨b, hb, -⟩, -⟩ := h1 a
          exact ⟨b, by push_cast; omega⟩
      have dn : ∀ n : ℕ, ∃ a, γ a = γ a₀ - n := by
        intro n
        induction n with
        | zero => exact ⟨a₀, by simp⟩
        | succ n ih =>
          obtain ⟨a, ha⟩ := ih
          obtain ⟨-, b, hb, -⟩ := h1 a
          exact ⟨b, by push_cast; omega⟩
      intro z
      rcases le_total (γ a₀) z with h | h
      · obtain ⟨a, ha⟩ := up (z - γ a₀).toNat
        exact ⟨a, by omega⟩
      · obtain ⟨a, ha⟩ := dn (γ a₀ - z).toNat
        exact ⟨a, by omega⟩
    intro z
    obtain ⟨a, ha⟩ := nivel (z - 1)
    obtain ⟨⟨b, hb, hb'⟩, -⟩ := h1 a
    obtain ⟨⟨c, hc, hc'⟩, -⟩ := h2 a
    exact ⟨b, c, by omega, by omega, fun e => hc' (e ▸ hb')⟩
  · intro h
    choose p q hp hq hne using h
    -- un objeto distinguido `p z` en cada nivel; `t` une distinguidos con distinguidos y los
    -- demás con los demás
    refine ⟨fun a b => γ b = γ a + 1 ∧ (a = p (γ a) ↔ b = p (γ b)), fun _ _ h => h.1, ?_, ?_⟩
    · intro a
      have e1 : ∀ z, q z ≠ p (γ (q z)) := fun z e => hne z (by rw [hq] at e; exact e.symm)
      have e2 : ∀ z, p z = p (γ (p z)) := fun z => by rw [hp]
      by_cases ha : a = p (γ a)
      · exact ⟨⟨p (γ a + 1), hp _, hp _, iff_of_true ha (e2 _)⟩,
          p (γ a - 1), hp _, by rw [hp]; ring, iff_of_true (e2 _) ha⟩
      · exact ⟨⟨q (γ a + 1), hq _, hq _, iff_of_false ha (e1 _)⟩,
          q (γ a - 1), hq _, by rw [hq]; ring, iff_of_false (e1 _) ha⟩
    · intro a
      have e1 : ∀ z, q z ≠ p (γ (q z)) := fun z e => hne z (by rw [hq] at e; exact e.symm)
      have e2 : ∀ z, p z = p (γ (p z)) := fun z => by rw [hp]
      by_cases ha : a = p (γ a)
      · exact ⟨⟨q (γ a + 1), hq _, fun h => e1 _ (h.2.1 ha)⟩,
          q (γ a - 1), hq _, fun h => e1 _ (h.2.2 ha)⟩
      · exact ⟨⟨p (γ a + 1), hp _, fun h => ha (h.2.2 (e2 _))⟩,
          p (γ a - 1), hp _, fun h => ha (h.2.1 (e2 _))⟩

variable {𝒞 X : Type*} [EstructuraConglomerado 𝒞]

/-- La relación inducida en la imagen: hay representantes relacionados. -/
def imagenT (φ : 𝒞 → X) (x y : Set.range φ) : Prop := ∃ A B, φ A = x.1 ∧ φ B = y.1 ∧ t A B

/-- **Lo que sí vale**: la `t'` inducida por un p-morfismo cumple D0 y D1 en la imagen. -/
theorem heredada_D0_D1 (γ : X → ℤ) (φ : 𝒞 → X) (h : ∀ A, γ (φ A) = δ A) :
    CumpleD0 (fun x : Set.range φ => γ x.1) (imagenT φ) ∧
      CumpleD1 (fun x : Set.range φ => γ x.1) (imagenT φ) := by
  constructor
  · rintro x y ⟨A, B, hA, hB, e⟩
    show γ y.1 = γ x.1 + 1
    rw [← hA, ← hB, h, h]; exact D0 _ _ e
  · rintro ⟨x, A, rfl⟩
    obtain ⟨⟨B, hB, e⟩, C, hC, e'⟩ := D1 A
    exact ⟨⟨⟨φ B, B, rfl⟩, by show γ (φ B) = γ (φ A) + 1; rw [h, h, hB], A, B, rfl, rfl, e⟩,
      ⟨φ C, C, rfl⟩, by show γ (φ C) = γ (φ A) - 1; rw [h, h, hC], C, A, rfl, rfl, e'⟩

/-- **Condición exacta para D2** en la imagen: cada objeto de la imagen tiene, un nivel arriba y uno
abajo, un objeto de la imagen sin representantes relacionados. -/
theorem heredada_D2_iff (γ : X → ℤ) (φ : 𝒞 → X) (h : ∀ A, γ (φ A) = δ A) :
    CumpleD2 (fun x : Set.range φ => γ x.1) (imagenT φ) ↔
      ∀ A, (∃ B, δ B = δ A + 1 ∧ ∀ A' B', φ A' = φ A → φ B' = φ B → ¬ t A' B') ∧
        ∃ C, δ C = δ A - 1 ∧ ∀ A' C', φ A' = φ A → φ C' = φ C → ¬ t C' A' := by
  constructor
  · intro H A
    obtain ⟨⟨⟨_, B, rfl⟩, hB, nB⟩, ⟨_, C, rfl⟩, hC, nC⟩ := H ⟨φ A, A, rfl⟩
    refine ⟨⟨B, ?_, fun A' B' e1 e2 e => nB ⟨A', B', e1, e2, e⟩⟩,
      C, ?_, fun A' C' e1 e2 e => nC ⟨C', A', e2, e1, e⟩⟩
    · have : γ (φ B) = γ (φ A) + 1 := hB
      rwa [h, h] at this
    · have : γ (φ C) = γ (φ A) - 1 := hC
      rwa [h, h] at this
  · rintro H ⟨_, A, rfl⟩
    obtain ⟨⟨B, hB, nB⟩, C, hC, nC⟩ := H A
    exact ⟨⟨⟨φ B, B, rfl⟩, by show γ (φ B) = γ (φ A) + 1; rw [h, h, hB],
      fun ⟨A', B', e1, e2, e⟩ => nB A' B' e1 e2 e⟩,
      ⟨φ C, C, rfl⟩, by show γ (φ C) = γ (φ A) - 1; rw [h, h, hC],
      fun ⟨C', A', e1, e2, e⟩ => nC A' C' e2 e1 e⟩

/-- **La imagen puede no tener ninguna estructura**: si `φ` colapsa cada nivel en un objeto (`φ A = p (δ A)`),
ninguna relación `t'` hace de la imagen una estructura de conglomerado. -/
theorem colapso_sin_estructura (γ : X → ℤ) (p : ℤ → X) (hp : ∀ z, γ (p z) = z) :
    ¬ ∃ t' : Set.range (fun A : 𝒞 => p (δ A)) → Set.range (fun A : 𝒞 => p (δ A)) → Prop,
      CumpleD0 (fun x => γ x.1) t' ∧ CumpleD1 (fun x => γ x.1) t' ∧
        CumpleD2 (fun x => γ x.1) t' := by
  obtain ⟨A⟩ := (no_vacio : Nonempty 𝒞)
  have : Nonempty (Set.range fun A : 𝒞 => p (δ A)) := ⟨⟨_, A, rfl⟩⟩
  rw [existe_t_iff]
  intro H
  obtain ⟨⟨_, A, rfl⟩, ⟨_, B, rfl⟩, ha, hb, hne⟩ := H 0
  apply hne
  have e1 : γ (p (δ A)) = 0 := ha
  have e2 : γ (p (δ B)) = 0 := hb
  rw [hp] at e1 e2
  exact Subtype.ext (by show p (δ A) = p (δ B); rw [e1, e2])

end Dimz.Morfismos
