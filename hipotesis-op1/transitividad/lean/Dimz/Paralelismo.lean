import Dimz.Obs65
import Dimz.Ax2Debil
import Dimz.ModeloLibre

/-!
# Paralelismo fuerte (§8) frente a «m existe siempre»

Pregunta: con `mExiste_siempre`, `p(A) = ∅` para todo `A`
y la §8 queda vacía. ¿Qué hipótesis tienen la culpa y cómo se recupera el paralelismo?

## Diagnóstico

Ax2 (con igualdades) se descompone en tres partes (`ax2_iff_sinFormula`):
1. `Ax2SinFormula`: Ax2.a, toda pareja tiene cota superior común, y Ax2.b con
   `MSup(A,B)` = el **menor nivel** de las cotas superiores comunes, en lugar de la fórmula.
2. La **fórmula de la Def. 14**: `MSup(A,B) = M(A,B)`, es decir `δA + δB − m(A,B)` si existe `m`
   y `max{δA, δB} + 1` si no.

`formula_obliga_m`: `Ax2SinFormula` + `Ax3` + la fórmula ⟹ `m` existe siempre.
`Bloques`: un modelo de D0–D2, Ax1, `Ax2SinFormula` y `Ax3` (en forma de orden, `Ax3Orden`,
equivalente a `Ax3` cuando hay `↑`: `ax3_iff_orden`) **con parejas sin `m`**. Así que la
culpable es exactamente la fórmula `M = max + 1` para parejas sin `m`, y quitarla recupera
`p ≠ ∅` sin tocar Ax1, Ax2.a ni Ax3.

Lectura geométrica (corregida el 16/12): las rectas alabeadas tienen
`m = −1` y la fórmula general les da `M = 3`, que es correcto; y para dos rectas paralelas
`max + 1 = 2` también es correcto. En el espacio euclídeo de dimensión 3 la fórmula vale. Lo
que falla es otra cosa: Ax3.b (con `w ≥ δB`) y D1 obligan a tener niveles por encima de 3, y en
dimensión ≥ 4 hay parejas disjuntas que comparten solo parte de su dirección (dos planos de
ℝ⁴ con una sola dirección común). Su menor cota común es de nivel 4, pero la fórmula da 3 sin
`m` y 5 con `m = −1`. La prueba de `mExiste_siempre`, seguida con dos rectas paralelas, fabrica
justamente una pareja así (un 3-plano y un plano en ℝ⁵, con unión de nivel 5 y no 4).

## El modelo `Bloques`

Exponentes `v : (Bool × ℕ) →₀ ℤ` (dos bloques de infinitos «primos») cuyos exponentes
negativos están todos en un mismo bloque. Es un subconjunto del modelo libre, con el mismo
`t`, `u` = orden coordenada a coordenada y `≅` = igualdad. Dos objetos con negativos en
bloques distintos no tienen cota inferior común (son paralelos), pero sí cota superior común.
-/

set_option linter.style.show false

namespace Dimz

namespace EstructuraConglomerado

open Conglomerado

variable {𝒞 : Type*} [EstructuraConglomerado 𝒞]

/-! ## Ax2 sin la fórmula de dimensión -/

/-- **Ax2 sin la fórmula de la Def. 14**: Ax2.a con igualdad, toda pareja tiene cota superior
común, y Ax2.b con igualdad usando `MSup` (menor nivel de cota superior común) en lugar de
`M`. -/
class Ax2SinFormula (𝒞 : Type*) [EstructuraConglomerado 𝒞] : Prop where
  ax2a : ∀ A B : 𝒞, mExiste A B → ∃ D : 𝒞, δ D = mVal A B ∧
    ∀ z, z ≤ min (δ A) (δ B) → uInf2 A B z = uInf D z
  cota : ∀ A B : 𝒞, (orbSup2 A B).Nonempty
  ax2b : ∀ A B : 𝒞, ∃ E : 𝒞, δ E = MSup A B ∧
    ∀ z, max (δ A) (δ B) ≤ z → uSup2 A B z = uSup E z

/-- **Ax2 = Ax2SinFormula + fórmula de dimensión.** -/
theorem ax2_iff_sinFormula :
    Ax2 𝒞 ↔ Ax2SinFormula 𝒞 ∧ ∀ A B : 𝒞, MSup A B = MVal A B := by
  constructor
  · intro h
    obtain ⟨-, hne, hval⟩ := ax2_iff_simetrico.1 h
    refine ⟨⟨Ax2.ax2a, hne, fun A B => ?_⟩, hval⟩
    obtain ⟨E, hE, heq⟩ := Ax2.ax2b A B
    exact ⟨E, hE.trans (hval A B).symm, heq⟩
  · rintro ⟨h, hval⟩
    refine ⟨h.ax2a, fun A B => ?_⟩
    obtain ⟨E, hE, heq⟩ := h.ax2b A B
    exact ⟨E, hE.trans (hval A B), heq⟩

/-! ## Ax3 sin `↑` ni `↓` -/

/-- **Ax3 en forma de orden**: en a), `B` es la menor cota superior común de `A` y `C`; en b),
`A` es la mayor cota inferior común de `B` y `D`. No necesita `↑` ni `↓`. -/
class Ax3Orden (𝒞 : Type*) [EstructuraConglomerado 𝒞] : Prop where
  ax3a : ∀ A B : 𝒞, δ A < δ B → A ≤ᵤ B → ∀ z, z < δ B →
    ∃ C : 𝒞, δ C = z ∧ C ≤ᵤ B ∧ ∀ X, A ≤ᵤ X → C ≤ᵤ X → B ≤ᵤ X
  ax3b : ∀ A B : 𝒞, δ A < δ B → A ≤ᵤ B → ∀ w, δ A < w →
    ∃ D : 𝒞, δ D = w ∧ A ≤ᵤ D ∧ ∀ X, X ≤ᵤ B → X ≤ᵤ D → X ≤ᵤ A

/-- Con Ax2, `Ax3` y `Ax3Orden` son lo mismo. -/
theorem ax3_iff_orden [Ax2 𝒞] : Ax3 𝒞 ↔ Ax3Orden 𝒞 := by
  constructor
  · intro h
    refine ⟨fun A B hlt hAB z hz => ?_, fun A B hlt hAB w hw => ?_⟩
    · obtain ⟨C, hC, hcong⟩ := h.ax3a A B hlt hAB z hz
      exact ⟨C, hC, obs6_1 hcong, fun X hA hC => prop14a (prop34a hA hC) hcong.symm⟩
    · obtain ⟨D, hD, hm, hcong⟩ := h.ax3b A B hlt hAB w hw
      exact ⟨D, hD, obs6_2 hm hcong, fun X hB hD => prop14b (prop34b hm hB hD) hcong.symm⟩
  · intro h
    refine ⟨fun A B hlt hAB z hz => ?_, fun A B hlt hAB w hw => ?_⟩
    · obtain ⟨C, hC, hCB, hlub⟩ := h.ax3a A B hlt hAB z hz
      obtain ⟨hAE, hCE⟩ := prop29b A C
      exact ⟨C, hC, prop15b (hlub _ hAE hCE) (prop34a hAB hCB)⟩
    · obtain ⟨D, hD, hAD, hglb⟩ := h.ax3b A B hlt hAB w hw
      have hm := (le_mVal hAB hAD).1
      obtain ⟨-, hGB, hGD⟩ := abajo_spec hm
      exact ⟨D, hD, hm, prop15b (prop34b hm hAB hAD) (hglb _ hGB hGD)⟩

/-- **La fórmula es la culpable.** Con Ax2 sin fórmula, Ax3 y la fórmula de la Def. 14,
`m(A,B)` existe siempre (es `mExiste_siempre`). -/
theorem formula_obliga_m [Ax2SinFormula 𝒞] [Ax3Orden 𝒞]
    (hval : ∀ A B : 𝒞, MSup A B = MVal A B) (A B : 𝒞) : mExiste A B := by
  have : Ax2 𝒞 := ax2_iff_sinFormula.2 ⟨inferInstance, hval⟩
  have : Ax3 𝒞 := ax3_iff_orden.2 inferInstance
  exact mExiste_siempre A B

end EstructuraConglomerado

open Conglomerado EstructuraConglomerado
open scoped Classical
set_option linter.deprecated false

/-! ## El modelo `Bloques` -/

/-- Coordenadas: (bloque, índice). -/
abbrev Coord := Bool × ℕ

/-- Todos los exponentes negativos de `v` están en el bloque `b`. -/
def NegEn (v : Coord →₀ ℤ) (b : Bool) : Prop := ∀ k, v k < 0 → k.1 = b

/-- Objetos del modelo: exponentes con los negativos en un solo bloque. -/
structure Bloques where
  v : Coord →₀ ℤ
  ok : ∃ b, NegEn v b

namespace Bloques

open Libre

theorem negEn_of (v w : Coord →₀ ℤ) {b : Bool} (hv : NegEn v b)
    (h : ∀ k : Coord, k.1 ≠ b → v k ≤ w k) : NegEn w b := by
  intro k hk
  by_contra hne
  exact hne (hv k (lt_of_le_of_lt (h k hne) hk))

theorem negEn_mono {v w : Coord →₀ ℤ} {b : Bool} (hv : NegEn v b) (h : v ≤ w) : NegEn w b :=
  negEn_of v w hv fun k _ => Finsupp.le_def.1 h k

theorem fresco (b : Bool) (F : Finset Coord) : ∃ n : ℕ, (b, n) ∉ F := by
  obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset (F.image Prod.snd)
  exact ⟨n, fun h => hn (Finset.mem_image.2 ⟨_, h, rfl⟩)⟩

/-- Bloque de los negativos de `A` (elegido). -/
noncomputable def blk (A : Bloques) : Bool := A.ok.choose

theorem blk_spec (A : Bloques) : NegEn A.v A.blk := A.ok.choose_spec

theorem negEn_single_pos (v : Coord →₀ ℤ) {b : Bool} (hv : NegEn v b) (i : Coord) {c : ℤ}
    (hc : 0 ≤ c) : NegEn (v + Finsupp.single i c) b :=
  negEn_of _ _ hv fun k _ => by
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]; split_ifs <;> omega

theorem negEn_single_neg (v : Coord →₀ ℤ) {b : Bool} (hv : NegEn v b) (n : ℕ) (c : ℤ) :
    NegEn (v - Finsupp.single (b, n) c) b :=
  negEn_of _ _ hv fun k hk => by
    have : (b, n) ≠ k := fun h => hk (by rw [← h])
    simp [this]

noncomputable instance : EstructuraConglomerado Bloques where
  δ x := deg x.v
  no_vacio := ⟨⟨0, false, fun k hk => by simp at hk⟩⟩
  t A B := ∃ i, B.v = A.v + Finsupp.single i 1
  D0 := by
    rintro A B ⟨i, h⟩
    show deg B.v = deg A.v + 1
    rw [h, map_add, deg_single]
  D1 A := by
    refine ⟨⟨⟨A.v + Finsupp.single (false, 0) 1, A.blk,
        negEn_single_pos _ A.blk_spec _ (by norm_num)⟩, ?_, _, rfl⟩,
      ⟨⟨A.v - Finsupp.single (A.blk, 0) 1, A.blk, negEn_single_neg _ A.blk_spec 0 1⟩,
        ?_, (A.blk, 0), by simp⟩⟩
    · show deg (A.v + _) = deg A.v + 1; rw [map_add, deg_single]
    · show deg (A.v - _) = deg A.v - 1; rw [map_sub, deg_single]
  D2 A := by
    have hij : ((A.blk, 0) : Coord) ≠ (A.blk, 1) := by simp
    refine ⟨⟨⟨A.v + Finsupp.single (A.blk, 0) 2 - Finsupp.single (A.blk, 1) 1, A.blk,
        negEn_single_neg _ (negEn_single_pos _ A.blk_spec _ (by norm_num)) 1 1⟩, ?_, ?_⟩,
      ⟨⟨A.v - Finsupp.single (A.blk, 0) 2 + Finsupp.single (A.blk, 1) 1, A.blk,
        negEn_single_pos _ (negEn_single_neg _ A.blk_spec 0 2) _ (by norm_num)⟩, ?_, ?_⟩⟩
    · show deg (_ - _) = deg A.v + 1
      rw [map_sub, map_add, deg_single, deg_single]; ring
    · rintro ⟨k, hk⟩
      have := congrArg (· (A.blk, 0)) hk
      simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_sub, Pi.sub_apply,
        Finsupp.single_apply] at this
      split_ifs at this <;> omega
    · show deg (_ + _) = deg A.v - 1
      rw [map_add, map_sub, deg_single, deg_single]; ring
    · rintro ⟨k, hk⟩
      have := congrArg (· (A.blk, 0)) hk
      simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_sub, Pi.sub_apply,
        Finsupp.single_apply] at this
      split_ifs at this <;> omega

theorem delta_eq (A : Bloques) : δ A = deg A.v := rfl

theorem t_iff (A B : Bloques) : t A B ↔ ∃ i, B.v = A.v + Finsupp.single i 1 := Iff.rfl

theorem semicong_v {A B : Bloques} (h : A ≺ₜ B) : A.v = B.v := by
  obtain ⟨-, h⟩ := (semicong_iff_sin_nivel A B).1 h
  set i : Coord := (A.blk, 0)
  set j : Coord := (A.blk, 1)
  have hij : i ≠ j := by simp [i, j]
  obtain ⟨k, hk⟩ := h ⟨A.v - Finsupp.single i 1, A.blk, negEn_single_neg _ A.blk_spec 0 1⟩
    ⟨i, by simp⟩
  obtain ⟨l, hl⟩ := h ⟨A.v - Finsupp.single j 1, A.blk, negEn_single_neg _ A.blk_spec 1 1⟩
    ⟨j, by simp⟩
  dsimp only at hk hl
  have e1 := congrArg (· i) hk
  have e2 := congrArg (· i) hl
  simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_sub, Pi.sub_apply,
    Finsupp.single_apply] at e1 e2
  by_cases hki : k = i
  · subst hki; rw [hk]; simp
  · have hik : i ≠ k := fun h => hki h.symm
    simp only [if_true, hik, hij, if_false] at e1 e2
    split_ifs at e2 <;> omega

theorem cong_iff {A B : Bloques} : A ≅ₜ B ↔ A.v = B.v := by
  constructor
  · intro h; exact semicong_v ((obs2_1 A B).1 h).1
  · intro h
    refine (cong_iff_sin_nivel A B).2 ⟨by rw [delta_eq, delta_eq, h], fun C => ?_⟩
    rw [t_iff, t_iff, h]

instance : Ax1 Bloques where
  ax1 _ _ _ _ _ hBC hsc := by
    rw [t_iff] at hBC ⊢; rwa [semicong_v hsc]

theorem u_iff (A B : Bloques) : A ≤ᵤ B ↔ A.v ≤ B.v := by
  constructor
  · rintro ⟨hle, D, -, hDA, hDB, hDt⟩
    have hA : (D (δ A)).v = A.v := cong_iff.1 hDA
    have hB : (D (δ B)).v = B.v := cong_iff.1 hDB
    have key : ∀ k : ℕ, (k : ℤ) ≤ δ B - δ A → A.v ≤ (D (δ A + k)).v := by
      intro k
      induction k with
      | zero => intro _; simp [hA]
      | succ n ih =>
        intro hn
        push_cast at hn
        obtain ⟨i, hi⟩ := hDt (δ A + n) (by omega) (by omega)
        rw [show δ A + ((n + 1 : ℕ) : ℤ) = δ A + n + 1 by push_cast; ring, hi]
        refine le_trans (ih (by omega)) ?_
        rw [Finsupp.le_def]; intro j
        simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]
        split_ifs <;> omega
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hle)
    have := key k (by omega)
    rwa [show δ A + (k : ℤ) = δ B by omega, hB] at this
  · intro h
    obtain ⟨n, hn⟩ : ∃ n : ℕ, deg B.v - deg A.v = n :=
      Int.eq_ofNat_of_zero_le (sub_nonneg.2 (deg_mono h))
    induction n generalizing A with
    | zero =>
      exact prop13b (cong_iff.2 (eq_of_le_of_deg h (by push_cast at hn; omega)))
    | succ n ih =>
      have hne : A.v ≠ B.v := by intro he; rw [he] at hn; push_cast at hn; omega
      obtain ⟨i, hi⟩ : ∃ i, A.v i < B.v i := by
        by_contra hall
        push Not at hall
        exact hne (Finsupp.ext fun i => le_antisymm (Finsupp.le_def.1 h i) (hall i))
      set A' : Bloques := ⟨A.v + Finsupp.single i 1, A.blk,
        negEn_single_pos _ A.blk_spec _ (by norm_num)⟩
      have hA' : A'.v ≤ B.v := by
        rw [Finsupp.le_def]; intro j
        simp only [A', Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]
        split_ifs with hij
        · subst hij; omega
        · simpa using Finsupp.le_def.1 h j
      have hAA' : t A A' := ⟨i, rfl⟩
      refine prop15c (prop13a hAA') (ih A' hA' ?_)
      simp only [A', map_add, deg_single]; push_cast at hn ⊢; omega

/-! ### Parejas paralelas -/

/-- `−e₍false,0₎`, con su negativo en el bloque `false`. -/
noncomputable def P₀ : Bloques :=
  ⟨-Finsupp.single (false, 0) 1, false, fun k hk => by
    by_contra hne
    have : ((false, 0) : Coord) ≠ k := fun h => hne (by rw [← h])
    simp [this] at hk⟩

/-- `−e₍true,0₎`, con su negativo en el bloque `true`. -/
noncomputable def P₁ : Bloques :=
  ⟨-Finsupp.single (true, 0) 1, true, fun k hk => by
    by_contra hne
    have : ((true, 0) : Coord) ≠ k := fun h => hne (by rw [← h])
    simp [this] at hk⟩

/-- **`p ≠ ∅`**: `P₀` y `P₁` no tienen cota inferior común, así que no existe `m(P₀,P₁)`. -/
theorem paralelas : ¬ mExiste P₀ P₁ := by
  rintro ⟨X, hX⟩
  rw [mem_orbInf2, u_iff, u_iff] at hX
  have h0 := Finsupp.le_def.1 hX.1 (false, 0)
  have h1 := Finsupp.le_def.1 hX.2 (true, 0)
  simp only [P₀, P₁, Finsupp.coe_neg, Pi.neg_apply, Finsupp.single_eq_same] at h0 h1
  obtain ⟨b, hb⟩ := X.ok
  have e0 := hb (false, 0) (by omega)
  have e1 := hb (true, 0) (by omega)
  simp at e0 e1
  exact Bool.false_ne_true (e0.symm.trans e1)

/-! ### Ax2 sin fórmula -/

theorem sup_ok (A B : Bloques) : NegEn (A.v ⊔ B.v) A.blk := negEn_mono A.blk_spec le_sup_left

/-- Menor cota superior: `A ⊔ B`. -/
noncomputable def sup (A B : Bloques) : Bloques := ⟨A.v ⊔ B.v, A.blk, sup_ok A B⟩

theorem MSup_eq (A B : Bloques) : MSup A B = deg (A.v ⊔ B.v) := by
  have hE : sup A B ∈ orbSup2 A B :=
    mem_orbSup2.2 ⟨(u_iff _ _).2 le_sup_left, (u_iff _ _).2 le_sup_right⟩
  have hl := MSup_isLeast ⟨_, hE⟩
  obtain ⟨C, hC, hδ⟩ := hl.1
  obtain ⟨hA, hB⟩ := mem_orbSup2.1 hC
  rw [u_iff] at hA hB
  refine le_antisymm (hl.2 ⟨_, hE, rfl⟩) ?_
  rw [← hδ, delta_eq]
  exact deg_mono (sup_le hA hB)

instance : Ax2SinFormula Bloques where
  ax2a A B hex := by
    obtain ⟨X, hX⟩ := hex
    rw [mem_orbInf2, u_iff, u_iff] at hX
    set D : Bloques := ⟨A.v ⊓ B.v, X.blk, negEn_mono X.blk_spec (le_inf hX.1 hX.2)⟩
    have hDA : D ≤ᵤ A := (u_iff _ _).2 inf_le_left
    have hDB : D ≤ᵤ B := (u_iff _ _).2 inf_le_right
    obtain ⟨hex', hle⟩ := le_mVal hDA hDB
    refine ⟨D, le_antisymm hle ?_, fun z _ => ?_⟩
    · obtain ⟨D', hD', hA, hB⟩ := prop22a hex'
      rw [u_iff] at hA hB
      rw [← hD', delta_eq]
      exact deg_mono (le_inf hA hB)
    · ext C
      simp only [uInf2, uInf, Set.mem_inter_iff, Set.mem_setOf_eq, u_iff]
      constructor
      · rintro ⟨⟨hz, hA⟩, -, hB⟩; exact ⟨hz, le_inf hA hB⟩
      · rintro ⟨hz, h⟩
        exact ⟨⟨hz, le_trans h inf_le_left⟩, hz, le_trans h inf_le_right⟩
  cota A B := ⟨sup A B, mem_orbSup2.2 ⟨(u_iff _ _).2 le_sup_left, (u_iff _ _).2 le_sup_right⟩⟩
  ax2b A B := by
    refine ⟨sup A B, (MSup_eq A B).symm, fun z _ => ?_⟩
    ext C
    simp only [uSup2, uSup, Set.mem_inter_iff, Set.mem_setOf_eq, u_iff]
    constructor
    · rintro ⟨⟨hz, hA⟩, -, hB⟩; exact ⟨hz, sup_le hA hB⟩
    · rintro ⟨hz, h⟩
      exact ⟨⟨hz, le_trans le_sup_left h⟩, hz, le_trans le_sup_right h⟩

/-! ### Ax3 -/

instance : Ax3Orden Bloques where
  ax3a A B hlt hAB z hz := by
    obtain ⟨n, hn⟩ := fresco B.blk (A.v.support ∪ B.v.support)
    set p : Coord := (B.blk, n)
    have hp : A.v p = 0 ∧ B.v p = 0 := by
      simp only [Finset.mem_union, Finsupp.mem_support_iff, not_or, not_not] at hn
      exact hn
    set C : Bloques := ⟨B.v - Finsupp.single p (δ B - z), B.blk,
      negEn_single_neg _ B.blk_spec n _⟩
    refine ⟨C, ?_, ?_, fun X hAX hCX => ?_⟩
    · simp only [C, delta_eq, map_sub, deg_single]; ring
    · rw [u_iff, Finsupp.le_def]; intro i
      simp only [C, Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_apply]
      split_ifs <;> omega
    · rw [u_iff] at hAX hCX ⊢
      rw [Finsupp.le_def]; intro i
      by_cases hi : i = p
      · subst hi; rw [hp.2]; have := Finsupp.le_def.1 hAX p; rw [hp.1] at this; exact this
      · have := Finsupp.le_def.1 hCX i
        simpa [C, Finsupp.single_apply, hi, Ne.symm hi] using this
  ax3b A B hlt hAB w hw := by
    obtain ⟨n, hn⟩ := fresco A.blk (A.v.support ∪ B.v.support)
    set p : Coord := (A.blk, n)
    have hp : A.v p = 0 ∧ B.v p = 0 := by
      simp only [Finset.mem_union, Finsupp.mem_support_iff, not_or, not_not] at hn
      exact hn
    set D : Bloques := ⟨A.v + Finsupp.single p (w - δ A), A.blk,
      negEn_single_pos _ A.blk_spec _ (by omega)⟩
    refine ⟨D, ?_, ?_, fun X hXB hXD => ?_⟩
    · simp only [D, delta_eq, map_add, deg_single]; ring
    · rw [u_iff, Finsupp.le_def]; intro i
      simp only [D, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]
      split_ifs <;> omega
    · rw [u_iff] at hXB hXD ⊢
      rw [Finsupp.le_def]; intro i
      by_cases hi : i = p
      · subst hi; rw [hp.1]; have := Finsupp.le_def.1 hXB p; rw [hp.2] at this; exact this
      · have := Finsupp.le_def.1 hXD i
        simpa [D, Finsupp.single_apply, hi, Ne.symm hi] using this

/-- En `Bloques` la fórmula de la Def. 14 falla para alguna pareja (si valiera, `m` existiría
siempre por `formula_obliga_m`, contra `paralelas`). -/
theorem formula_falla : ¬ ∀ A B : Bloques, MSup A B = MVal A B :=
  fun h => paralelas (formula_obliga_m h P₀ P₁)

end Bloques

/-- **Paralelismo consistente.** Hay un modelo de D0–D2, Ax1, Ax2 sin la fórmula de la
Def. 14 y Ax3 (forma de orden) con una pareja sin `m`, es decir, con `p ≠ ∅`. -/
theorem consistencia_paralelismo :
    Ax1 Bloques ∧ Ax2SinFormula Bloques ∧ Ax3Orden Bloques ∧
      ∃ A B : Bloques, ¬ mExiste A B :=
  ⟨inferInstance, inferInstance, inferInstance, _, _, Bloques.paralelas⟩

end Dimz
