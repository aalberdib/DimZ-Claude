import Dimz.Seccion5
import Dimz.Ejemplos

/-!
# Dimensiones en ℤ: modelos para las Secciones 3 a 5

1. **Contraejemplo del Ax2 original.** En el modelo `ZBool = ℤ × {0,1}` (de
   `Dimz/Ejemplos.lean`) se cumplen D0, D1, D2, Ax1 y el **Ax2 tal como está en el texto**,
   pero la Proposición 21.b es falsa: para `A = (0, 1)` y `B = (0, 0)` no existe `m(A,B)`,
   `M(A,B) = 1` y `u^*(A,B)_1 = ∅`. Por eso hizo falta reforzar Ax2.b. En consecuencia
   `ZBool` no cumple `Ax2` (con igualdades, equivalente al reforzado) (`ZBool_no_ax2`).
2. **Consistencia de Ax2.** En `ℤ × ℤ` con `δ(a,b) = a + b` y
   `(a,b) t (c,d)` si `(c,d)` es `(a+1,b)` o `(a,b+1)`, se cumplen D0, D1, D2, Ax1 y el
   **Ax2** (con igualdades). Ahí `u` es el orden por componentes, `≅` es la igualdad,
   `m(A,B)` corresponde al mínimo por componentes y `M(A,B)` al máximo.
-/

set_option linter.style.show false
set_option linter.style.numericProjections false

namespace Dimz

open Conglomerado EstructuraConglomerado

/-! ## 1. `ZBool`: el Ax2 original no basta para la Proposición 21.b -/

namespace ZBoolModelo

/-- Constructor con el tipo `ZBool` (evita que `(n, s)` se lea como `ℤ × Bool`). -/
def mk (n : ℤ) (s : Bool) : ZBool := (n, s)

theorem cong_eq {a b : ZBool} (h : a ≅ₜ b) : a = b := by
  have h1 : a.1 = b.1 := h.1
  have h2 := (h.2 (mk (a.1 - 1) a.2) rfl).1 ⟨by show a.1 = a.1 - 1 + 1; ring, rfl⟩
  exact Prod.ext h1 h2.2.symm

/-- En `ZBool`, `aub ⟺ a.1 ≤ b.1 ∧ a.2 = b.2`. -/
theorem u_iff (a b : ZBool) : a ≤ᵤ b ↔ a.1 ≤ b.1 ∧ a.2 = b.2 := by
  constructor
  · rintro ⟨hle, D, -, hDa, hDb, hDt⟩
    have ha : D a.1 = a := cong_eq hDa
    have hb : D b.1 = b := cong_eq hDb
    have hle' : a.1 ≤ b.1 := hle
    have key : ∀ k : ℕ, (k : ℤ) ≤ b.1 - a.1 → (D (a.1 + k)).2 = a.2 := by
      intro k
      induction k with
      | zero => intro _; simp [ha]
      | succ n ih =>
        intro hn
        have ht := hDt (a.1 + n) (by show a.1 ≤ a.1 + n; omega)
          (by show a.1 + n < b.1; push_cast at hn; omega)
        rw [show a.1 + ((n + 1 : ℕ) : ℤ) = a.1 + n + 1 by push_cast; ring, ht.2]
        exact ih (by push_cast at hn; omega)
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hle')
    have := key k (by omega)
    rw [show a.1 + (k : ℤ) = b.1 by omega, hb] at this
    exact ⟨hle', this.symm⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun i => mk i a.2, fun _ _ _ => rfl, cong_refl a, ?_, ?_⟩
    · show mk b.1 a.2 ≅ₜ b
      rw [show mk b.1 a.2 = b from Prod.ext rfl h2]
      exact cong_refl b
    · intro i _ _
      exact ⟨rfl, rfl⟩

/-- Los dos objetos del contraejemplo: `A = (0, 1)` y `B = (0, 0)`. -/
abbrev A₀ : ZBool := mk 0 true
/-- Ver `A₀`. -/
abbrev B₀ : ZBool := mk 0 false

theorem no_mExiste : ¬ mExiste A₀ B₀ := by
  rintro ⟨C, hC⟩
  rw [mem_orbInf2, u_iff, u_iff] at hC
  have := hC.1.2.symm.trans hC.2.2
  simp [mk] at this

theorem MVal_A₀B₀ : MVal A₀ B₀ = 1 := by
  rw [prop20a no_mExiste]
  rfl

theorem uSup2_vacio (z : ℤ) : uSup2 A₀ B₀ z = ∅ := by
  ext C
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hC
  obtain ⟨-, hA, hB⟩ := mem_uSup2.1 hC
  rw [u_iff] at hA hB
  have := hA.2.trans hB.2.symm
  simp [mk] at this

/-- `ZBool` cumple el **Ax2 tal como está en el texto**. -/
instance ax2Original : Ax2Original ZBool where
  ax2a A B hex := by
    obtain ⟨D, hD, hDA, -⟩ := prop22a hex
    refine ⟨D, hD, fun z _ C hC => ?_⟩
    obtain ⟨hz, hCA, hCB⟩ := mem_uInf2.1 hC
    refine ⟨hz, (u_iff C D).2 ⟨?_, ?_⟩⟩
    · have := (le_mVal hCA hCB).2
      rw [← hD] at this
      exact this
    · exact ((u_iff C A).1 hCA).2.trans ((u_iff D A).1 hDA).2.symm
  ax2b A B := by
    by_cases hs : A.2 = B.2
    · refine ⟨mk (MVal A B) A.2, rfl, fun z hz C hC => ?_⟩
      obtain ⟨hzC, hAC, hBC⟩ := mem_uSup2.1 hC
      refine ⟨hzC, (u_iff _ C).2 ⟨?_, ((u_iff A C).1 hAC).2⟩⟩
      -- `m(A,B) = min{A.1, B.1}`, así que `M(A,B) = max{A.1, B.1} ≤ z`.
      have hC0A : mk (min A.1 B.1) A.2 ≤ᵤ A := (u_iff _ _).2 ⟨min_le_left _ _, rfl⟩
      have hC0B : mk (min A.1 B.1) A.2 ≤ᵤ B := (u_iff _ _).2 ⟨min_le_right _ _, hs⟩
      obtain ⟨hex, hle⟩ := le_mVal hC0A hC0B
      have hm := mVal_le hex
      have e := min_add_max A.1 B.1
      have hz' : max A.1 B.1 ≤ z := hz
      have hMV := prop20b hex
      have hle' : min A.1 B.1 ≤ mVal A B := hle
      have hm1 : mVal A B ≤ A.1 := hm.1
      have hm2 : mVal A B ≤ B.1 := hm.2
      have hMV' : MVal A B = A.1 + B.1 - mVal A B := hMV
      show MVal A B ≤ C.1
      have : C.1 = z := hzC
      omega
    · refine ⟨mk (MVal A B) true, rfl, fun z _ C hC => ?_⟩
      obtain ⟨-, hAC, hBC⟩ := mem_uSup2.1 hC
      exact absurd (((u_iff A C).1 hAC).2.trans ((u_iff B C).1 hBC).2.symm) hs

/-- En `ZBool`, con el Ax2 original, **falla la Proposición 21.b**: `M(A₀,B₀) = 1` no es el
mínimo de los niveles `w ≥ max{δA₀, δB₀}` con `u^*(A₀,B₀)_w ≠ ∅`, porque ese conjunto es
vacío. -/
theorem prop21b_falla :
    ¬ IsLeast {w | max (δ A₀) (δ B₀) ≤ w ∧ (uSup2 A₀ B₀ w).Nonempty} (MVal A₀ B₀) := by
  rintro ⟨⟨-, hne⟩, -⟩
  rw [uSup2_vacio] at hne
  exact Set.not_nonempty_empty hne

/-- Por lo tanto `ZBool` no cumple `Ax2` (con igualdades): es una condición nueva,
no una consecuencia del Ax2 original (ni de Ax1). -/
theorem ZBool_no_ax2 : ¬ Ax2 ZBool := fun h => prop21b_falla (@prop21b _ _ h A₀ B₀)

end ZBoolModelo

/-! ## 2. `ℤ × ℤ`: modelo de D0, D1, D2, Ax1 y Ax2 -/

/-- Puntos de `ℤ × ℤ`. -/
@[ext] structure ZZ where
  /-- Primera coordenada. -/
  x : ℤ
  /-- Segunda coordenada. -/
  y : ℤ

instance : EstructuraConglomerado ZZ where
  δ p := p.x + p.y
  no_vacio := ⟨⟨0, 0⟩⟩
  t p q := (q.x = p.x + 1 ∧ q.y = p.y) ∨ (q.x = p.x ∧ q.y = p.y + 1)
  D0 p q h := by
    show q.x + q.y = p.x + p.y + 1
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  D1 p := ⟨⟨⟨p.x + 1, p.y⟩, by show p.x + 1 + p.y = p.x + p.y + 1; omega, Or.inl ⟨rfl, rfl⟩⟩,
    ⟨⟨p.x - 1, p.y⟩, by show p.x - 1 + p.y = p.x + p.y - 1; omega,
      Or.inl ⟨by show p.x = p.x - 1 + 1; omega, rfl⟩⟩⟩
  D2 p := by
    refine ⟨⟨⟨p.x + 2, p.y - 1⟩, by show p.x + 2 + (p.y - 1) = p.x + p.y + 1; omega, ?_⟩,
      ⟨⟨p.x - 2, p.y + 1⟩, by show p.x - 2 + (p.y + 1) = p.x + p.y - 1; omega, ?_⟩⟩
    · rintro (⟨h1, -⟩ | ⟨h1, -⟩) <;> dsimp only at h1 <;> omega
    · rintro (⟨-, h2⟩ | ⟨h1, -⟩) <;> dsimp only at * <;> omega

namespace ZZ

@[simp] theorem delta_mk (a b : ℤ) : δ (ZZ.mk a b) = a + b := rfl

theorem delta_eq (p : ZZ) : δ p = p.x + p.y := rfl

theorem t_iff (p q : ZZ) :
    t p q ↔ (q.x = p.x + 1 ∧ q.y = p.y) ∨ (q.x = p.x ∧ q.y = p.y + 1) := Iff.rfl

/-- En `ℤ × ℤ`, `≺` (y por tanto `≅`) es la igualdad. -/
theorem semicong_eq {p q : ZZ} (h : p ≺ₜ q) : p = q := by
  have hδ : p.x + p.y = q.x + q.y := h.1
  have h1 := h.2 ⟨p.x - 1, p.y⟩ (by simp [delta_eq]; ring)
    (Or.inl ⟨by show p.x = p.x - 1 + 1; omega, rfl⟩)
  have h2 := h.2 ⟨p.x, p.y - 1⟩ (by simp [delta_eq]; ring)
    (Or.inr ⟨rfl, by show p.y = p.y - 1 + 1; omega⟩)
  rw [t_iff] at h1 h2
  dsimp only at h1 h2
  ext <;> omega

theorem cong_eq {p q : ZZ} (h : p ≅ₜ q) : p = q := semicong_eq ((obs2_1 p q).1 h).1

instance : Ax1 ZZ where
  ax1 _ _ _ _ _ hBC hsc := by rw [semicong_eq hsc]; exact hBC

/-- Cadena explícita de `p` a `q`: primero sube la primera coordenada, luego la segunda. -/
def cadena (p q : ZZ) (i : ℤ) : ZZ :=
  if i ≤ q.x + p.y then ⟨i - p.y, p.y⟩ else ⟨q.x, i - q.x⟩

/-- En `ℤ × ℤ`, `u` es el orden por componentes. -/
theorem u_iff (p q : ZZ) : p ≤ᵤ q ↔ p.x ≤ q.x ∧ p.y ≤ q.y := by
  constructor
  · rintro ⟨hle, D, -, hDp, hDq, hDt⟩
    have hp : D (δ p) = p := cong_eq hDp
    have hq : D (δ q) = q := cong_eq hDq
    have key : ∀ k : ℕ, (k : ℤ) ≤ δ q - δ p →
        p.x ≤ (D (δ p + k)).x ∧ p.y ≤ (D (δ p + k)).y := by
      intro k
      induction k with
      | zero => intro _; simp [hp]
      | succ n ih =>
        intro hn
        push_cast at hn
        have ht := hDt (δ p + n) (by omega) (by omega)
        have ih' := ih (by omega)
        rw [show δ p + ((n + 1 : ℕ) : ℤ) = δ p + n + 1 by push_cast; ring]
        rw [t_iff] at ht
        omega
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hle)
    have := key k (by omega)
    rwa [show δ p + (k : ℤ) = δ q by omega, hq] at this
  · rintro ⟨h1, h2⟩
    refine ⟨by rw [delta_eq, delta_eq]; omega, cadena p q, ?_, ?_, ?_, ?_⟩
    · intro i _ _
      unfold cadena
      split_ifs <;> simp
    · have : cadena p q (δ p) = p := by
        unfold cadena
        simp only [delta_eq, show p.x + p.y ≤ q.x + p.y by omega, ↓reduceIte]
        ext <;> simp
      rw [this]; exact cong_refl p
    · have : cadena p q (δ q) = q := by
        unfold cadena
        rw [delta_eq]
        split_ifs with h
        · ext <;> simp <;> omega
        · ext <;> simp
      rw [this]; exact cong_refl q
    · intro i hi hi'
      rw [delta_eq] at hi hi'
      unfold cadena
      rw [t_iff]
      split_ifs <;> simp <;> omega

/-- `m(A,B)` corresponde al mínimo por componentes. -/
theorem mExiste_mVal (A B : ZZ) :
    mExiste A B ∧ mVal A B = min A.x B.x + min A.y B.y := by
  have hDA : ZZ.mk (min A.x B.x) (min A.y B.y) ≤ᵤ A :=
    (u_iff _ _).2 ⟨min_le_left _ _, min_le_left _ _⟩
  have hDB : ZZ.mk (min A.x B.x) (min A.y B.y) ≤ᵤ B :=
    (u_iff _ _).2 ⟨min_le_right _ _, min_le_right _ _⟩
  obtain ⟨hex, hle⟩ := le_mVal hDA hDB
  refine ⟨hex, le_antisymm ?_ (by simpa using hle)⟩
  obtain ⟨D', hD', hA, hB⟩ := prop22a hex
  rw [u_iff] at hA hB
  rw [← hD', delta_eq]
  have := le_min hA.1 hB.1
  have := le_min hA.2 hB.2
  omega

/-- `ℤ × ℤ` cumple el **Ax2 reforzado**. -/
instance ax2Reforzado : Ax2Reforzado ZZ where
  ax2a A B _ := by
    obtain ⟨-, hm⟩ := mExiste_mVal A B
    refine ⟨⟨min A.x B.x, min A.y B.y⟩, by rw [hm]; rfl, fun z _ C hC => ?_⟩
    obtain ⟨hz, hCA, hCB⟩ := mem_uInf2.1 hC
    rw [u_iff] at hCA hCB
    exact ⟨hz, (u_iff _ _).2 ⟨le_min hCA.1 hCB.1, le_min hCA.2 hCB.2⟩⟩
  ax2b A B := by
    obtain ⟨hex, hm⟩ := mExiste_mVal A B
    refine ⟨⟨max A.x B.x, max A.y B.y⟩, ?_, (u_iff _ _).2 ⟨le_max_left _ _, le_max_left _ _⟩,
      (u_iff _ _).2 ⟨le_max_right _ _, le_max_right _ _⟩, fun z _ C hC => ?_⟩
    · rw [prop20b hex, hm, delta_eq, delta_eq, delta_mk]
      have := min_add_max A.x B.x
      have := min_add_max A.y B.y
      dsimp only
      omega
    · obtain ⟨hz, hAC, hBC⟩ := mem_uSup2.1 hC
      rw [u_iff] at hAC hBC
      exact ⟨hz, (u_iff _ _).2 ⟨max_le hAC.1 hBC.1, max_le hAC.2 hBC.2⟩⟩

/-- `ℤ × ℤ` cumple **Ax2** (con igualdades). Junto con `Ax1 ZZ`, esto prueba que los axiomas
de las Secciones 1 a 5 son consistentes. -/
instance : Ax2 ZZ := ax2_iff_reforzado.2 ax2Reforzado

end ZZ

end Dimz
