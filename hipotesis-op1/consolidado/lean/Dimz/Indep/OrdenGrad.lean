import Dimz.Indep.Abstracto

/-!
# Órdenes graduados como estructuras de conglomerado

Un orden parcial con rango `r : P → ℤ` estrictamente monótono, sin huecos (`inter`), con D1 y D2
para la relación de cubrimiento, y una condición de separación (`sep`), da una
`EstructuraConglomerado` con `t a b := a ≤ b ∧ r b = r a + 1`. En ella:

* `≅` es la igualdad (`cong_iff`) y por eso vale **Ax1** (instancia `ax1`);
* `≤ᵤ` es el orden `≤` (`u_iff`);
* `EsSupU`, `EsInfU`, `mExiste`, `M` y `m` se leen en el orden.

Todos los modelos de separación de la tarea de independencia, salvo el de Ax1, son de esta forma.
-/

set_option linter.style.show false
set_option linter.style.numericProjections false

namespace Dimz

open Conglomerado EstructuraConglomerado

/-- Orden parcial graduado que da una estructura de conglomerado. -/
class OrdenGrad (P : Type*) [PartialOrder P] where
  r : P → ℤ
  ne : Nonempty P
  mono : ∀ a b : P, a < b → r a < r b
  inter : ∀ a b : P, a < b → ∃ c, a ≤ c ∧ r c = r a + 1 ∧ c ≤ b
  arriba : ∀ a : P, ∃ b, a ≤ b ∧ r b = r a + 1
  abajo : ∀ a : P, ∃ c, c ≤ a ∧ r c = r a - 1
  noarriba : ∀ a : P, ∃ b, r b = r a + 1 ∧ ¬ a ≤ b
  noabajo : ∀ a : P, ∃ c, r c = r a - 1 ∧ ¬ c ≤ a
  sep : ∀ a a' : P, r a = r a' → (∀ c, c ≤ a → r c = r a - 1 → c ≤ a') → a ≤ a'

namespace OrdenGrad

variable {P : Type*} [PartialOrder P] [OrdenGrad P]

theorem r_le {a b : P} (h : a ≤ b) : r a ≤ r b := by
  rcases h.lt_or_eq with h | rfl
  · exact (mono a b h).le
  · exact le_rfl

theorem eq_of_le_r {a b : P} (h : a ≤ b) (hr : r a = r b) : a = b := by
  rcases h.lt_or_eq with h | h
  · exact absurd hr (mono a b h).ne
  · exact h

instance (priority := 100) toEstructura : EstructuraConglomerado P where
  δ := r
  no_vacio := ne
  t a b := a ≤ b ∧ r b = r a + 1
  D0 _ _ h := h.2
  D1 a := by
    obtain ⟨b, hb, hr⟩ := arriba a
    obtain ⟨c, hc, hr'⟩ := abajo a
    exact ⟨⟨b, hr, hb, hr⟩, ⟨c, hr', hc, by omega⟩⟩
  D2 a := by
    obtain ⟨b, hr, hb⟩ := noarriba a
    obtain ⟨c, hr', hc⟩ := noabajo a
    exact ⟨⟨b, hr, fun h => hb h.1⟩, ⟨c, hr', fun h => hc h.1⟩⟩

theorem delta_eq (a : P) : δ a = r a := rfl

theorem t_iff (a b : P) : t a b ↔ a ≤ b ∧ r b = r a + 1 := Iff.rfl

theorem semicong_eq {a b : P} (h : a ≺ₜ b) : a = b := by
  obtain ⟨hr, hB⟩ := h
  have hab : a ≤ b := sep a b hr fun c hc hrc => (hB c hrc ⟨hc, by
    show r a = r c + 1; omega⟩).1
  exact eq_of_le_r hab hr

theorem cong_iff (a b : P) : a ≅ₜ b ↔ a = b := by
  constructor
  · intro h; exact semicong_eq ((obs2_1 a b).1 h).1
  · rintro rfl; exact cong_refl a

/-- **Ax1** vale en todo orden graduado. -/
instance ax1 : Ax1 P where
  ax1 A B C _ _ hBC hAB := by rw [semicong_eq hAB]; exact hBC

theorem u_iff (a b : P) : a ≤ᵤ b ↔ a ≤ b := by
  constructor
  · rintro ⟨hle, D, -, hDA, hDB, hDt⟩
    rw [cong_iff] at hDA hDB
    have key : ∀ n : ℕ, δ a + n ≤ δ b → a ≤ D (δ a + n) := by
      intro n
      induction n with
      | zero => intro _; simp [hDA]
      | succ n ih =>
        intro hn
        have hstep := (hDt (δ a + n) (by omega) (by push_cast at hn; omega)).1
        rw [show δ a + ((n + 1 : ℕ) : ℤ) = δ a + n + 1 by push_cast; ring]
        exact le_trans (ih (by push_cast at hn; omega)) hstep
    have h := key (δ b - δ a).toNat (by omega)
    rwa [show δ a + ((δ b - δ a).toNat : ℤ) = δ b by omega, hDB] at h
  · intro h
    have main : ∀ n : ℕ, ∀ X Y : P, X ≤ Y → r Y - r X = n → X ≤ᵤ Y := by
      intro n
      induction n with
      | zero =>
        intro X Y hXY hd
        have : X = Y := eq_of_le_r hXY (by push_cast at hd; omega)
        subst this; exact prop15a X
      | succ n ih =>
        intro X Y hXY hd
        have hne : X ≠ Y := by
          intro e; rw [e] at hd; push_cast at hd; omega
        obtain ⟨c, hXc, hrc, hcY⟩ := inter X Y (lt_of_le_of_ne hXY hne)
        exact prop15c (prop13a ⟨hXc, hrc⟩) (ih c Y hcY (by push_cast at hd; omega))
    exact main (r b - r a).toNat a b h (by have := r_le h; omega)

theorem esSupU_iff (E A B : P) :
    EsSupU E A B ↔ A ≤ E ∧ B ≤ E ∧ ∀ X, A ≤ X → B ≤ X → E ≤ X := by
  simp only [EsSupU, u_iff]

theorem esInfU_iff (I A B : P) :
    EsInfU I A B ↔ I ≤ A ∧ I ≤ B ∧ ∀ X, X ≤ A → X ≤ B → X ≤ I := by
  simp only [EsInfU, u_iff]

theorem mExiste_iff (A B : P) : mExiste A B ↔ ∃ C, C ≤ A ∧ C ≤ B := by
  simp only [mExiste, Set.Nonempty, mem_orbInf2, u_iff]

theorem cota_iff (A B : P) : (orbSup2 A B).Nonempty ↔ ∃ C, A ≤ C ∧ B ≤ C := by
  simp only [Set.Nonempty, mem_orbSup2, u_iff]

/-- `M(A,B)` es el rango de una cota superior común de rango mínimo. -/
theorem MValO_eq_of {A B E : P} (hA : A ≤ E) (hB : B ≤ E)
    (hmin : ∀ X, A ≤ X → B ≤ X → r E ≤ r X) : MValO A B = r E := by
  refine le_antisymm (MValO_le ((u_iff _ _).2 hA) ((u_iff _ _).2 hB)) ?_
  obtain ⟨C, hC, hCe⟩ := (MValO_isLeast ⟨E, mem_orbSup2.2
    ⟨(u_iff _ _).2 hA, (u_iff _ _).2 hB⟩⟩).1
  obtain ⟨hAC, hBC⟩ := mem_orbSup2.1 hC
  rw [← hCe]; exact hmin C ((u_iff _ _).1 hAC) ((u_iff _ _).1 hBC)

/-- `m(A,B)` es el rango de una cota inferior común de rango máximo. -/
theorem mVal_eq_of {A B I : P} (hA : I ≤ A) (hB : I ≤ B)
    (hmax : ∀ X, X ≤ A → X ≤ B → r X ≤ r I) : mVal A B = r I := by
  obtain ⟨hex, hle⟩ := le_mVal ((u_iff _ _).2 hA) ((u_iff _ _).2 hB)
  refine le_antisymm ?_ hle
  obtain ⟨D, hD, hDA, hDB⟩ := prop22a hex
  rw [← hD]; exact hmax D ((u_iff _ _).1 hDA) ((u_iff _ _).1 hDB)

/-- Ax3 en forma de orden, leído en el orden. -/
theorem ax3Orden_of
    (ha : ∀ A B : P, A < B → ∀ z, z < r B → ∃ C, r C = z ∧ C ≤ B ∧ ∀ X, A ≤ X → C ≤ X → B ≤ X)
    (hb : ∀ A B : P, A < B → ∀ w, r A < w → ∃ D, r D = w ∧ A ≤ D ∧ ∀ X, X ≤ B → X ≤ D → X ≤ A) :
    Ax3Orden P where
  ax3a A B hlt hAB z hz := by
    rw [u_iff] at hAB
    have hne : A ≠ B := fun e => by rw [e] at hlt; exact lt_irrefl _ hlt
    obtain ⟨C, hC, hCB, hX⟩ := ha A B (lt_of_le_of_ne hAB hne) z hz
    refine ⟨C, hC, (u_iff _ _).2 hCB, fun X hAX hCX => ?_⟩
    rw [u_iff] at hAX hCX ⊢; exact hX X hAX hCX
  ax3b A B hlt hAB w hw := by
    rw [u_iff] at hAB
    have hne : A ≠ B := fun e => by rw [e] at hlt; exact lt_irrefl _ hlt
    obtain ⟨D, hD, hAD, hX⟩ := hb A B (lt_of_le_of_ne hAB hne) w hw
    refine ⟨D, hD, (u_iff _ _).2 hAD, fun X hXB hXD => ?_⟩
    rw [u_iff] at hXB hXD ⊢; exact hX X hXB hXD

end OrdenGrad

end Dimz
