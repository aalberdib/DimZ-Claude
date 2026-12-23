import Dimz.Modelos34

/-!
# ¿Son duales Ax2.a y Ax2.b? Una versión simétrica y más débil de Ax2

Pregunta: Ax2.a y Ax2.b parecen duales en abstracto;
¿se puede debilitar Ax2 para ganar generalidad?

## Resultado

* `m(A,B)` se define por el orden: es el **mayor** nivel con cotas inferiores comunes
  (Def. 14.a). El dual exacto sería `MSup(A,B)`: el **menor** nivel con cotas superiores
  comunes, `min δ(u^*(A,B))`. Pero `M(A,B)` se define por la **fórmula**
  `δA + δB − m(A,B)` (o `max{δA,δB} + 1`), no por el orden. Por eso Ax2.a y Ax2.b no son
  duales exactos.
* El dual exacto de Ax2.a es `Ax2Simetrico.ax2b`: *si existen cotas superiores comunes,
  hay un `E ∈ [MSup(A,B)]` con `u^*(A,B)_z ⊂ u^*(E)_z`*. Como pasa con Ax2.a, la inclusión
  ya da que `E` es la menor cota superior común (`ax2bDual_cota`), sin pedir `AuE ∧ BuE`.
* `ax2_iff_simetrico`: **Ax2 ⟺ Ax2Simetrico + dos condiciones más**:
  1. toda pareja tiene alguna cota superior común (`u^*(A,B) ≠ ∅`);
  2. la fórmula de dimensión `MSup(A,B) = M(A,B)`, que es la Prop. 40
     (`δ(A↑B) = δA + δB − δ(A↓B)`, o `max + 1` sin `m`).
  Esas dos condiciones son justo lo que Ax2.b tiene de más sobre el dual de Ax2.a.
* Las dos condiciones son independientes de `Ax2Simetrico`:
  - `ZBool` (ℤ × {0,1}) cumple `Ax2Simetrico` y falla la condición 1.
  - `Y` (dos ramas que se unen en el nivel 0, más una cadena aparte) cumple `Ax2Simetrico`;
    para `A = (−3, rama 0)` y `B = (−3, rama 1)` hay cota superior común, pero
    `MSup(A,B) = 0` y `M(A,B) = −2`: falla la condición 2 y con ella la Prop. 21.b.
-/

set_option linter.style.show false

namespace Dimz

namespace EstructuraConglomerado

open Conglomerado

variable {𝒞 : Type*} [EstructuraConglomerado 𝒞]

/-! ## El dual de `m(A,B)` -/

/-- Dual de la Definición 14.a: `MSup(A,B) = min δ(u^*(A,B))`. Solo tiene sentido cuando
hay cotas superiores comunes. -/
noncomputable def MSup (A B : 𝒞) : ℤ := sInf (deltaIm (orbSup2 A B))

theorem bddBelow_orbSup2 (A B : 𝒞) : BddBelow (deltaIm (orbSup2 A B)) := by
  refine ⟨max (δ A) (δ B), ?_⟩
  rintro _ ⟨C, hC, rfl⟩
  obtain ⟨hA, hB⟩ := mem_orbSup2.1 hC
  exact max_le hA.1 hB.1

theorem MSup_isLeast {A B : 𝒞} (h : (orbSup2 A B).Nonempty) :
    IsLeast (deltaIm (orbSup2 A B)) (MSup A B) :=
  ⟨Int.csInf_mem (h.image δ) (bddBelow_orbSup2 A B),
    fun _ hz => csInf_le (bddBelow_orbSup2 A B) hz⟩

/-- Los niveles de `u^*(A,B)` son los `w ≥ max{δA,δB}` con `u^*(A,B)_w ≠ ∅`. -/
theorem deltaIm_orbSup2 (A B : 𝒞) :
    deltaIm (orbSup2 A B) = {w | max (δ A) (δ B) ≤ w ∧ (uSup2 A B w).Nonempty} := by
  ext w
  constructor
  · rintro ⟨C, hC, rfl⟩
    obtain ⟨hA, hB⟩ := mem_orbSup2.1 hC
    exact ⟨max_le hA.1 hB.1, C, mem_uSup2.2 ⟨rfl, hA, hB⟩⟩
  · rintro ⟨-, C, hC⟩
    obtain ⟨hw, hA, hB⟩ := mem_uSup2.1 hC
    exact ⟨C, mem_orbSup2.2 ⟨hA, hB⟩, hw⟩

/-! ## Ax2 simétrico -/

/-- **Ax2 simétrico**: Ax2.a tal como está en el texto y su dual exacto (con `MSup` en lugar
de `M`, y condicionado a que existan cotas superiores comunes, como Ax2.a lo está a que
exista `m`). -/
class Ax2Simetrico (𝒞 : Type*) [EstructuraConglomerado 𝒞] : Prop where
  /-- Ax2.a (igual que en el texto). -/
  ax2a : ∀ A B : 𝒞, mExiste A B → ∃ D : 𝒞, δ D = mVal A B ∧
    ∀ z, z ≤ min (δ A) (δ B) → uInf2 A B z ⊆ uInf D z
  /-- Dual de Ax2.a. -/
  ax2b : ∀ A B : 𝒞, (orbSup2 A B).Nonempty → ∃ E : 𝒞, δ E = MSup A B ∧
    ∀ z, max (δ A) (δ B) ≤ z → uSup2 A B z ⊆ uSup E z

/-- Dual de `ax2a_cota`: el `E` del dual de Ax2.a es la menor cota superior común, sin
reforzar nada. -/
theorem ax2bDual_cota [Ax2Simetrico 𝒞] {A B : 𝒞} (h : (orbSup2 A B).Nonempty) :
    ∃ E : 𝒞, δ E = MSup A B ∧ A ≤ᵤ E ∧ B ≤ᵤ E ∧ ∀ C, A ≤ᵤ C → B ≤ᵤ C → E ≤ᵤ C := by
  obtain ⟨E, hE, hinc⟩ := Ax2Simetrico.ax2b A B h
  obtain ⟨C₀, hC₀, hδ⟩ := (MSup_isLeast h).1
  obtain ⟨hA₀, hB₀⟩ := mem_orbSup2.1 hC₀
  have hEC : E ≤ᵤ C₀ :=
    (hinc _ (max_le hA₀.1 hB₀.1) (mem_uSup2.2 ⟨rfl, hA₀, hB₀⟩)).2
  have hcong : C₀ ≅ₜ E := (prop13c.1 ⟨hE.trans hδ.symm, hEC⟩).symm
  refine ⟨E, hE, prop14b hA₀ hcong, prop14b hB₀ hcong, fun C hA hB => ?_⟩
  exact (hinc _ (max_le hA.1 hB.1) (mem_uSup2.2 ⟨rfl, hA, hB⟩)).2

/-- Con `Ax2Simetrico` la propiedad universal de `↑` (Prop. 34.a) sigue valiendo, con la
hipótesis de que existan cotas superiores comunes (como la 34.b pide que exista `m`). -/
theorem prop34a_simetrico [Ax2Simetrico 𝒞] {A B C : 𝒞} (hA : A ≤ᵤ C) (hB : B ≤ᵤ C) :
    ∃ E : 𝒞, δ E = MSup A B ∧ A ≤ᵤ E ∧ B ≤ᵤ E ∧ E ≤ᵤ C := by
  obtain ⟨E, hE, hAE, hBE, huniv⟩ := ax2bDual_cota (⟨C, mem_orbSup2.2 ⟨hA, hB⟩⟩ :
    (orbSup2 A B).Nonempty)
  exact ⟨E, hE, hAE, hBE, huniv C hA hB⟩

/-- **Descomposición de Ax2.** Ax2 (con igualdades) equivale a `Ax2Simetrico` más
(1) existencia de cotas superiores comunes y (2) la fórmula de dimensión `MSup = M`. -/
theorem ax2_iff_simetrico :
    Ax2 𝒞 ↔ Ax2Simetrico 𝒞 ∧ (∀ A B : 𝒞, (orbSup2 A B).Nonempty) ∧
      (∀ A B : 𝒞, MSup A B = MVal A B) := by
  constructor
  · intro h
    have hne : ∀ A B : 𝒞, (orbSup2 A B).Nonempty := fun A B => by
      obtain ⟨C, -, hA, hB⟩ := prop22b A B
      exact ⟨C, mem_orbSup2.2 ⟨hA, hB⟩⟩
    have hval : ∀ A B : 𝒞, MSup A B = MVal A B := fun A B => by
      have h1 := MSup_isLeast (hne A B)
      rw [deltaIm_orbSup2] at h1
      exact h1.unique (prop21b A B)
    refine ⟨⟨Ax2Original.ax2a, fun A B _ => ?_⟩, hne, hval⟩
    obtain ⟨E, hE, -, -, hinc⟩ := Ax2.ax2b_reforzado A B
    exact ⟨E, hE.trans (hval A B).symm, hinc⟩
  · rintro ⟨hs, hne, hval⟩
    refine ax2_iff_reforzado.2 ⟨hs.ax2a, fun A B => ?_⟩
    obtain ⟨E, hE, hA, hB, huniv⟩ := ax2bDual_cota (hne A B)
    refine ⟨E, hE.trans (hval A B), hA, hB, fun z _ C hC => ?_⟩
    obtain ⟨hz, hAC, hBC⟩ := mem_uSup2.1 hC
    exact ⟨hz, huniv C hAC hBC⟩

/-- Ax2 implica el simétrico. -/
theorem Ax2.toAx2Simetrico [h : Ax2 𝒞] : Ax2Simetrico 𝒞 := (ax2_iff_simetrico.1 h).1

end EstructuraConglomerado

open Conglomerado EstructuraConglomerado

/-! ## `ZBool` cumple Ax2 simétrico (y falla la existencia de cotas superiores) -/

namespace ZBoolModelo

instance ax2Simetrico : Ax2Simetrico ZBool where
  ax2a := Ax2Original.ax2a
  ax2b A B hne := by
    obtain ⟨C₀, hC₀⟩ := hne
    obtain ⟨hA₀, hB₀⟩ := mem_orbSup2.1 hC₀
    rw [u_iff] at hA₀ hB₀
    let E : ZBool := mk (max A.1 B.1) A.2
    have hEmem : E ∈ orbSup2 A B :=
      mem_orbSup2.2 ⟨(u_iff _ _).2 ⟨le_max_left _ _, rfl⟩,
        (u_iff _ _).2 ⟨le_max_right _ _, hB₀.2.trans hA₀.2.symm⟩⟩
    have hleast : IsLeast (deltaIm (orbSup2 A B)) (δ E) := by
      refine ⟨⟨E, hEmem, rfl⟩, ?_⟩
      rintro _ ⟨C, hC, rfl⟩
      obtain ⟨hA, hB⟩ := mem_orbSup2.1 hC
      exact max_le hA.1 hB.1
    refine ⟨E, (hleast.unique (MSup_isLeast ⟨E, hEmem⟩)), fun z _ C hC => ?_⟩
    obtain ⟨hz, hA, hB⟩ := mem_uSup2.1 hC
    rw [u_iff] at hA hB
    exact ⟨hz, (u_iff _ _).2 ⟨max_le hA.1 hB.1, hA.2⟩⟩

theorem sin_cota_superior : ¬ (orbSup2 A₀ B₀).Nonempty := by
  rintro ⟨C, hC⟩
  obtain ⟨z, hz⟩ := Set.mem_iUnion.1 hC
  rw [uSup2_vacio] at hz
  exact hz

end ZBoolModelo

/-! ## Modelo `Y`: dos ramas que se unen en el nivel 0, más una cadena aparte

Objetos `(n, c)` con `n ∈ ℤ` y `c ∈ {0, 1, 2}`, donde la rama `c = 1` solo existe en niveles
negativos. `t` sube un nivel dentro de la misma rama, y además `(−1, 1) t (0, 0)`: la rama 1
se une con la rama 0 en el nivel 0. La rama 2 es una cadena aparte (hace falta para D2). -/

/-- Objetos del modelo `Y`. -/
@[ext] structure Y where
  /-- Nivel. -/
  n : ℤ
  /-- Rama: 0, 1 o 2. -/
  c : ℤ
  hc : 0 ≤ c ∧ c ≤ 2
  h1 : c = 1 → n < 0

namespace Y

/-- Constructor total: si `(n, c)` no es válido, devuelve `(n, 0)`. -/
def mk' (n c : ℤ) : Y :=
  if h : (0 ≤ c ∧ c ≤ 2) ∧ (c = 1 → n < 0) then ⟨n, c, h.1, h.2⟩ else ⟨n, 0, by omega, by omega⟩

theorem mk'_n (n c : ℤ) : (mk' n c).n = n := by
  unfold mk'; split <;> rfl

theorem mk'_c {n c : ℤ} (h : (0 ≤ c ∧ c ≤ 2) ∧ (c = 1 → n < 0)) : (mk' n c).c = c := by
  unfold mk'
  split
  · rfl
  · exact absurd h ‹_›

/-- Relación `t` de `Y`. -/
def tY (p q : Y) : Prop := q.n = p.n + 1 ∧ (q.c = p.c ∨ (p.c = 1 ∧ q.c = 0 ∧ q.n = 0))

end Y

instance : EstructuraConglomerado Y where
  δ p := p.n
  no_vacio := ⟨⟨0, 0, by omega, by omega⟩⟩
  t := Y.tY
  D0 _ _ h := h.1
  D1 p := by
    refine ⟨⟨Y.mk' (p.n + 1) (if p.c = 1 ∧ p.n = -1 then 0 else p.c), Y.mk'_n _ _, ?_⟩,
      ⟨⟨p.n - 1, p.c, p.hc, fun h => by have := p.h1 h; omega⟩, rfl, ?_⟩⟩
    · have hp1 := p.hc; have hp2 := p.h1
      refine ⟨Y.mk'_n _ _, ?_⟩
      split_ifs with hcase
      · rw [Y.mk'_c (by omega), Y.mk'_n]; right; omega
      · rw [Y.mk'_c ⟨hp1, fun h => by have := hp2 h; omega⟩]; left; rfl
    · exact ⟨by show p.n = p.n - 1 + 1; omega, Or.inl rfl⟩
  D2 p := by
    have hp := p.hc
    refine ⟨⟨⟨p.n + 1, if p.c = 2 then 0 else 2, by split_ifs <;> omega,
      by split_ifs <;> omega⟩, rfl, ?_⟩,
      ⟨⟨p.n - 1, if p.c = 2 then 0 else 2, by split_ifs <;> omega,
      by split_ifs <;> omega⟩, rfl, ?_⟩⟩
    · rintro ⟨-, h⟩; dsimp only at h; split_ifs at h <;> omega
    · rintro ⟨-, h⟩; dsimp only at h; split_ifs at h <;> omega

namespace Y

theorem delta_eq (p : Y) : δ p = p.n := rfl

theorem t_iff (p q : Y) : t p q ↔ q.n = p.n + 1 ∧ (q.c = p.c ∨ (p.c = 1 ∧ q.c = 0 ∧ q.n = 0)) :=
  Iff.rfl

theorem cong_eq {a b : Y} (h : a ≅ₜ b) : a = b := by
  have hn : a.n = b.n := h.1
  have ha := a.h1
  have hpred : t (⟨a.n - 1, a.c, a.hc, fun h => by have := ha h; omega⟩ : Y) a :=
    (t_iff _ _).2 ⟨by show a.n = a.n - 1 + 1; omega, Or.inl rfl⟩
  have hb := ((h.2 _ (by show a.n - 1 = a.n - 1; rfl)).1 hpred)
  rw [t_iff] at hb
  dsimp only at hb
  have hbc : b.c = a.c := by
    rcases hb.2 with h' | ⟨h', -, h''⟩
    · exact h'
    · have := ha h'; omega
  exact Y.ext hn hbc.symm

/-- En `Y`, `p u q ⟺ p.n ≤ q.n ∧ (misma rama, o p en la rama 1 y q en la rama 0 con
q.n ≥ 0)`. -/
theorem u_iff (p q : Y) :
    p ≤ᵤ q ↔ p.n ≤ q.n ∧ (q.c = p.c ∨ (p.c = 1 ∧ q.c = 0 ∧ 0 ≤ q.n)) := by
  constructor
  · rintro ⟨hle, D, hDδ, hDp, hDq, hDt⟩
    have hp : D p.n = p := cong_eq hDp
    have hq : D q.n = q := cong_eq hDq
    have hle' : p.n ≤ q.n := hle
    let P : Y → Prop := fun x => x.c = p.c ∨ (p.c = 1 ∧ x.c = 0 ∧ 0 ≤ x.n)
    have key : ∀ k : ℕ, (k : ℤ) ≤ q.n - p.n → P (D (p.n + k)) := by
      intro k
      induction k with
      | zero => intro _; rw [Nat.cast_zero, add_zero, hp]; exact Or.inl rfl
      | succ m ih =>
        intro hm
        have ht := hDt (p.n + m) (by show p.n ≤ p.n + m; omega)
          (by show p.n + m < q.n; push_cast at hm; omega)
        rw [t_iff] at ht
        have ih' := ih (by push_cast at hm; omega)
        rw [show p.n + ((m + 1 : ℕ) : ℤ) = p.n + m + 1 by push_cast; ring]
        simp only [P] at ih' ⊢
        omega
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hle')
    have := key k (by omega)
    rw [show p.n + (k : ℤ) = q.n by omega, hq] at this
    exact ⟨hle', this⟩
  · rintro ⟨hle, hc⟩
    have hp := p.hc; have hp1 := p.h1; have hq := q.hc; have hq1 := q.h1
    -- La cadena: `mk' i c(i)` con `c(i) = p.c`, salvo al pasar de la rama 1 a la 0.
    let cI : ℤ → ℤ := fun i => if q.c = p.c then p.c else if i < 0 then 1 else 0
    have hvalid : ∀ i, p.n ≤ i → i ≤ q.n → (0 ≤ cI i ∧ cI i ≤ 2) ∧ (cI i = 1 → i < 0) := by
      intro i hi1 hi2
      simp only [cI]
      split_ifs with h1 h2 <;> omega
    refine ⟨hle, fun i => mk' i (cI i), fun i _ _ => mk'_n _ _, ?_, ?_, ?_⟩
    · have heq : mk' p.n (cI p.n) = p := by
        apply Y.ext (mk'_n _ _)
        rw [mk'_c (hvalid _ le_rfl hle)]
        simp only [cI]; split_ifs <;> omega
      show mk' p.n (cI p.n) ≅ₜ p
      rw [heq]; exact cong_refl p
    · have heq : mk' q.n (cI q.n) = q := by
        apply Y.ext (mk'_n _ _)
        rw [mk'_c (hvalid _ hle le_rfl)]
        simp only [cI]; split_ifs <;> omega
      show mk' q.n (cI q.n) ≅ₜ q
      rw [heq]; exact cong_refl q
    · intro i hi1 hi2
      have hi1' : p.n ≤ i := hi1
      have hi2' : i < q.n := hi2
      rw [t_iff, mk'_n, mk'_n, mk'_c (hvalid _ hi1' hi2'.le),
        mk'_c (hvalid _ (by omega) (by omega))]
      simp only [cI]
      split_ifs <;> simp <;> omega

/-- Constructor con prueba, para casos concretos. -/
abbrev v (n c : ℤ) (h₀ : 0 ≤ c ∧ c ≤ 2) (h₁ : c = 1 → n < 0) : Y := ⟨n, c, h₀, h₁⟩

/-- Si `A` y `B` tienen cota inferior común, hay una en el nivel `min{δA, δB}`. -/
theorem cota_inf_min {A B : Y} (hex : mExiste A B) :
    ∃ D₀ : Y, D₀.n = min A.n B.n ∧ D₀ ≤ᵤ A ∧ D₀ ≤ᵤ B := by
  obtain ⟨C₀, hC₀⟩ := hex
  obtain ⟨hCA, hCB⟩ := mem_orbInf2.1 hC₀
  rw [u_iff] at hCA hCB
  have hA := A.hc; have hA1 := A.h1; have hB := B.hc; have hB1 := B.h1
  have hC := C₀.hc; have hC1 := C₀.h1
  by_cases hAB : A.c = B.c
  · refine ⟨⟨min A.n B.n, A.c, A.hc, fun h => by have := A.h1 h; omega⟩, rfl, ?_, ?_⟩
    · exact (u_iff _ _).2 ⟨min_le_left _ _, Or.inl rfl⟩
    · exact (u_iff _ _).2 ⟨min_le_right _ _, Or.inl hAB.symm⟩
  · have hneg : min A.n B.n < 0 := by omega
    refine ⟨⟨min A.n B.n, 1, by omega, fun _ => hneg⟩, rfl, ?_, ?_⟩
    · exact (u_iff _ _).2 ⟨min_le_left _ _, by dsimp only; omega⟩
    · exact (u_iff _ _).2 ⟨min_le_right _ _, by dsimp only; omega⟩

/-- En `Y`, si existe `m(A,B)`, vale `min{δA, δB}`. -/
theorem mVal_eq_min {A B : Y} (hex : mExiste A B) : mVal A B = min A.n B.n := by
  obtain ⟨D₀, hD₀, hA, hB⟩ := cota_inf_min hex
  have h1 := (le_mVal hA hB).2
  have h2 := mVal_le hex
  have h1' : D₀.n ≤ mVal A B := h1
  have h2a : mVal A B ≤ A.n := h2.1
  have h2b : mVal A B ≤ B.n := h2.2
  omega

/-- Si `A` y `B` tienen cota superior común, tienen una menor cota superior común. -/
theorem cota_sup_min {A B : Y} (hne : (orbSup2 A B).Nonempty) :
    ∃ E : Y, A ≤ᵤ E ∧ B ≤ᵤ E ∧ ∀ C, A ≤ᵤ C → B ≤ᵤ C → E ≤ᵤ C := by
  obtain ⟨C₀, hC₀⟩ := hne
  obtain ⟨hAC, hBC⟩ := mem_orbSup2.1 hC₀
  rw [u_iff] at hAC hBC
  have hA := A.hc; have hA1 := A.h1; have hB := B.hc; have hB1 := B.h1
  have hC := C₀.hc; have hC1 := C₀.h1
  by_cases hAB : A.c = B.c
  · refine ⟨⟨max A.n B.n, A.c, A.hc, fun h => by have := A.h1 h; have := B.h1 (hAB ▸ h); omega⟩,
      (u_iff _ _).2 ⟨le_max_left _ _, Or.inl rfl⟩,
      (u_iff _ _).2 ⟨le_max_right _ _, Or.inl hAB⟩, fun C hA' hB' => ?_⟩
    rw [u_iff] at hA' hB' ⊢
    have := C.hc; have := C.h1
    dsimp only
    exact ⟨max_le hA'.1 hB'.1, by omega⟩
  · refine ⟨⟨max (max A.n B.n) 0, 0, by omega, by omega⟩,
      (u_iff _ _).2 ⟨by dsimp only; omega, by dsimp only; omega⟩,
      (u_iff _ _).2 ⟨by dsimp only; omega, by dsimp only; omega⟩, fun C hA' hB' => ?_⟩
    rw [u_iff] at hA' hB' ⊢
    have := C.hc; have := C.h1
    dsimp only
    omega

/-- `Y` cumple Ax2 simétrico. -/
instance ax2Simetrico : Ax2Simetrico Y where
  ax2a A B hex := by
    obtain ⟨D, hD, hDA, hDB⟩ := prop22a hex
    have hDn : D.n = min A.n B.n := hD.trans (mVal_eq_min hex)
    rw [u_iff] at hDA hDB
    have hA := A.hc; have hA1 := A.h1; have hB := B.hc; have hB1 := B.h1
    have hDc := D.hc; have hD1 := D.h1
    refine ⟨D, hD, fun z _ C hC => ?_⟩
    obtain ⟨hz, hCA, hCB⟩ := mem_uInf2.1 hC
    rw [u_iff] at hCA hCB
    have hCc := C.hc; have hCc1 := C.h1
    exact ⟨hz, (u_iff _ _).2 ⟨by omega, by omega⟩⟩
  ax2b A B hne := by
    obtain ⟨E, hEA, hEB, huniv⟩ := cota_sup_min hne
    have hEmem : E ∈ orbSup2 A B := mem_orbSup2.2 ⟨hEA, hEB⟩
    have hleast : IsLeast (deltaIm (orbSup2 A B)) (δ E) := by
      refine ⟨⟨E, hEmem, rfl⟩, ?_⟩
      rintro _ ⟨C, hC, rfl⟩
      obtain ⟨hCA, hCB⟩ := mem_orbSup2.1 hC
      exact (huniv C hCA hCB).1
    refine ⟨E, hleast.unique (MSup_isLeast ⟨E, hEmem⟩), fun z _ C hC => ?_⟩
    obtain ⟨hz, hCA, hCB⟩ := mem_uSup2.1 hC
    exact ⟨hz, huniv C hCA hCB⟩

/-- Los dos objetos del contraejemplo: `A = (−3, rama 0)` y `B = (−3, rama 1)`. -/
abbrev A₁ : Y := v (-3) 0 (by omega) (by omega)
/-- Ver `A₁`. -/
abbrev B₁ : Y := v (-3) 1 (by omega) (by omega)

theorem no_mExiste : ¬ mExiste A₁ B₁ := by
  rintro ⟨C, hC⟩
  rw [mem_orbInf2, u_iff, u_iff] at hC
  dsimp only [A₁, B₁, v] at hC
  omega

theorem MVal_A₁B₁ : MVal A₁ B₁ = -2 := by
  rw [prop20a no_mExiste]; rfl

/-- `A₁` y `B₁` sí tienen cota superior común: `(0, rama 0)`. -/
theorem cota_superior : (orbSup2 A₁ B₁).Nonempty :=
  ⟨v 0 0 (by omega) (by omega), mem_orbSup2.2
    ⟨(u_iff _ _).2 (by dsimp only [A₁, v]; omega), (u_iff _ _).2 (by dsimp only [B₁, v]; omega)⟩⟩

theorem MSup_A₁B₁ : MSup A₁ B₁ = 0 := by
  have h : IsLeast (deltaIm (orbSup2 A₁ B₁)) 0 := by
    refine ⟨⟨v 0 0 (by omega) (by omega), mem_orbSup2.2 ⟨(u_iff _ _).2
      (by dsimp only [A₁, v]; omega), (u_iff _ _).2 (by dsimp only [B₁, v]; omega)⟩, rfl⟩, ?_⟩
    · rintro _ ⟨C, hC, rfl⟩
      obtain ⟨hA, hB⟩ := mem_orbSup2.1 hC
      rw [u_iff] at hA hB
      dsimp only [A₁, B₁, v] at hA hB
      have := C.h1
      show 0 ≤ C.n
      omega
  exact (MSup_isLeast cota_superior).unique h

/-- En `Y` falla la fórmula de dimensión: `MSup(A₁,B₁) = 0 ≠ −2 = M(A₁,B₁)`. -/
theorem formula_falla : MSup A₁ B₁ ≠ MVal A₁ B₁ := by
  rw [MSup_A₁B₁, MVal_A₁B₁]; omega

/-- Y por eso `Y` no cumple Ax2, aunque cumple el simétrico y la pareja tiene cota superior
común: falla la Prop. 21.b. -/
theorem Y_no_ax2 : ¬ Ax2 Y := fun h =>
  formula_falla ((ax2_iff_simetrico.1 h).2.2 A₁ B₁)

end Y

/-- Las dos condiciones extra son independientes de Ax2 simétrico. -/
theorem condiciones_independientes :
    (Ax2Simetrico ZBool ∧ ¬ ∀ A B : ZBool, (orbSup2 A B).Nonempty) ∧
    (Ax2Simetrico Y ∧ (orbSup2 Y.A₁ Y.B₁).Nonempty ∧ MSup Y.A₁ Y.B₁ ≠ MVal Y.A₁ Y.B₁) :=
  ⟨⟨inferInstance, fun h => ZBoolModelo.sin_cota_superior (h _ _)⟩,
    ⟨inferInstance, Y.cota_superior, Y.formula_falla⟩⟩

end Dimz
