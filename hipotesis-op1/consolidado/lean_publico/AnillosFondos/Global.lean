import AnillosFondos.Enlace
import Resto.Absorcion
import Consolidado.Sistema

/-!
# Un solo anillo para todo el modelo

Marco: el cociente por congruencia de un modelo del sistema mínimo (`EstructuraO` con Ax4), donde
dos objetos pueden no tener cota inferior común.

`Grueso`: sobre todo fondo, de cualquier nivel, toda recta que une dos puntos tiene un tercer punto.
**Es una propiedad del modelo, no un axioma**: `AnillosFondos/ProductoLin.lean` da un modelo del
sistema mínimo donde falla.

`anillo_del_modelo`: en un modelo grueso hay un anillo de división `K`, único salvo isomorfismo, tal
que **toda** ventana generada `[o, Ω]`, sobre cualquier fondo y de cualquier altura `N`, es el retículo
de subespacios de `K^N`.

La prueba sube de un fondo `o` a un sucesor `o'` (`sube`): el sucesor es un punto sobre `o`, así que
está en una ventana grande sobre `o`, y `[o', Ω]` es una subventana de ella. Dos fondos `o₁`, `o₂` se
comparan sobre `o₁ ⊔ o₂`.
-/

namespace AnillosFondos

open Hilbert Hilbert.EstructuraO Resto Resto.Valuado HilbertIIIV Orden

universe u

section Def

variable {P : Type u} [SemilatticeSup P] (r : P → ℤ)

/-- Punto sobre el fondo `o`, con el nivel `r`. -/
def PtoN (o q : P) : Prop := o ≤ q ∧ r q = r o + 1

/-- La ventana `[o, Ω]` es generada por sus puntos. -/
def GeneradaN (o Ω : P) : Prop :=
  ∀ y, o ≤ y → y ≤ Ω → y ≠ Ω → ∃ q, PtoN r o q ∧ q ≤ Ω ∧ ¬ q ≤ y

/-- **Modelo grueso**: sobre todo fondo, toda recta que une dos puntos tiene un tercer punto. -/
def Grueso : Prop :=
  ∀ o a b, PtoN r o a → PtoN r o b → a ≠ b → ∃ c, PtoN r o c ∧ c ≤ a ⊔ b ∧ c ≠ a ∧ c ≠ b

/-- Entre dos objetos comparables hay uno un nivel más arriba del primero. -/
def SinHuecos : Prop := ∀ a b : P, a < b → ∃ c, a ≤ c ∧ c ≤ b ∧ r c = r a + 1

end Def

section Abstracto

variable {P : Type u} [EstructuraO P] [ModularO P] {D : Type u} [DivisionRing D]

/-- `x ≥ o` visto en el retículo de los objetos sobre `o`. -/
def sobre {o : P} (x : P) (h : o ≤ x) : Arriba o := ⟨x, h⟩

theorem v_sobre {o x : P} (h : o ≤ x) : v (sobre x h) = δ x := rfl

/-- Las ventanas de `P` son las del retículo de los objetos sobre una cota. -/
def isoSobre {L o Ω : P} (h : L ≤ o) (h' : L ≤ Ω) :
    Set.Icc o Ω ≃o Set.Icc (sobre o h) (sobre Ω h') where
  toFun x := ⟨sobre x.1 (h.trans x.2.1), x.2.1, x.2.2⟩
  invFun y := ⟨y.1.1, y.2.1, y.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

omit [ModularO P] in
theorem coord_sobre {L o Ω : P} (h : L ≤ o) (h' : L ≤ Ω) {N : ℕ} :
    Coord D N o Ω ↔ Coord D N (sobre o h) (sobre Ω h') :=
  ⟨.trans_iso (isoSobre h h').symm, .trans_iso (isoSobre h h')⟩

theorem pto_sobre {o q : P} (h : o ≤ q) :
    Pto (sobre o le_rfl) (sobre q h) ↔ PtoN δ o q :=
  ⟨fun k => ⟨k.1, k.2⟩, fun k => ⟨k.1, k.2⟩⟩

theorem gen_sobre {o Ω : P} (h : o ≤ Ω) :
    Generada (sobre o le_rfl) (sobre Ω h) ↔ GeneradaN δ o Ω := by
  constructor
  · intro g y hoy hy hne
    obtain ⟨q, hq, h1, h2⟩ := g (sobre y hoy) hoy hy (fun e => hne (congrArg Subtype.val e))
    exact ⟨q.1, ⟨hq.1, hq.2⟩, h1, h2⟩
  · intro g y hoy hy hne
    obtain ⟨q, hq, h1, h2⟩ := g y.1 y.2 hy (fun e => hne (Subtype.ext e))
    exact ⟨sobre q hq.1, ⟨hq.1, hq.2⟩, h1, h2⟩

theorem tres_sobre (hG : Grueso (P := P) δ) {o : P} (Ω : Arriba o) :
    TresPuntos (sobre o le_rfl) Ω := by
  intro a b ha hb _ _ hne
  obtain ⟨c, hc, h1, h2, h3⟩ := hG o a.1 b.1 ⟨ha.1, ha.2⟩ ⟨hb.1, hb.2⟩
    (fun e => hne (Subtype.ext e))
  exact ⟨sobre c hc.1, ⟨hc.1, hc.2⟩, h1, fun e => h2 (congrArg Subtype.val e),
    fun e => h3 (congrArg Subtype.val e)⟩

omit [ModularO P] in
/-- Siempre hay un punto sobre `o` fuera de `Ω` (Ax3.b). -/
theorem punto_fuera {o Ω : P} (h : o ≤ Ω) : ∃ q, PtoN δ o q ∧ ¬ q ≤ Ω := by
  rcases h.lt_or_eq with h | rfl
  · obtain ⟨d, hd, hg⟩ := ax3b o Ω h (δ o + 1) (by omega)
    refine ⟨d, ⟨glb_le_right hg, hd⟩, fun hle => ?_⟩
    have := δ_mono (le_glb hg hle le_rfl)
    omega
  · obtain ⟨q, h1, h2⟩ := arriba o (δ o + 1) (by omega)
    exact ⟨q, ⟨h1, h2⟩, fun hle => by have := δ_mono hle; omega⟩

/-- El supremo de dos ventanas generadas sobre el mismo fondo, en `P`. -/
theorem genN_sup {o Ω₁ Ω₂ : P} (o₁ : o ≤ Ω₁) (o₂ : o ≤ Ω₂) (g₁ : GeneradaN δ o Ω₁)
    (g₂ : GeneradaN δ o Ω₂) : GeneradaN δ o (Ω₁ ⊔ Ω₂) :=
  (gen_sobre (o₁.trans le_sup_left)).1 (generada_sup (α := Arriba o) (Ω₁ := sobre Ω₁ o₁)
    (Ω₂ := sobre Ω₂ o₂) o₁ o₂ ((gen_sobre o₁).2 g₁) ((gen_sobre o₂).2 g₂))

omit [ModularO P] in
theorem gen_punto {o q : P} (hq : PtoN δ o q) : GeneradaN δ o q := by
  intro y hoy hy hne
  refine ⟨q, hq, le_rfl, fun h => hne (le_antisymm hy h)⟩

/-- Toda ventana generada se agranda un nivel. -/
theorem agranda_uno {o Ω : P} (h : o ≤ Ω) (g : GeneradaN δ o Ω) :
    ∃ Ω', Ω ≤ Ω' ∧ GeneradaN δ o Ω' ∧ δ Ω' = δ Ω + 1 := by
  obtain ⟨q, hq, hn⟩ := punto_fuera h
  refine ⟨Ω ⊔ q, le_sup_left, genN_sup h hq.1 g (gen_punto hq), ?_⟩
  exact (sube_uno (α := Arriba o) (o := sobre o le_rfl) (x := sobre Ω h) (q := sobre q hq.1) h
    ((pto_sobre hq.1).2 hq) hn).1

/-- La ventana `[o, Ω]` vista desde un `j ≥ o`: `[j, j ⊔ Ω]` tiene el mismo anillo. -/
theorem desde {o Ω j : P} {N : ℕ} (c : Coord D N o Ω) (a : δ Ω = δ o + N) (hj : o ≤ j)
    (h3 : δ j + 3 ≤ δ (j ⊔ Ω)) : ∃ M : ℕ, 3 ≤ M ∧ δ (j ⊔ Ω) = δ j + M ∧ Coord D M j (j ⊔ Ω) := by
  have hoΩ : o ≤ Ω := by obtain ⟨e⟩ := c; exact (e.symm ⊥).2.1.trans (e.symm ⊥).2.2
  let J : Arriba o := sobre j hj
  let W : Arriba o := sobre Ω hoΩ
  obtain ⟨M, hM, q⟩ := ((coord_sobre le_rfl hoΩ).1 c).altura a (a := J ⊓ W) (b := W)
    (le_inf hj hoΩ) inf_le_right le_rfl
  have m := Valuado.v_mod J W
  have e1 : v J = δ j := rfl
  have e2 : v (J ⊔ W) = δ (j ⊔ Ω) := rfl
  have q' : Coord D M J (J ⊔ W) := by
    rw [inf_comm] at q
    have := Coord.traslado.1 q
    rwa [sup_comm] at this
  exact ⟨M, by omega, by omega, (coord_sobre hj (hj.trans le_sup_left)).2 q'⟩

/-- **Criterio general.** Dos ventanas `[o₁, Ω₁]`, `[o₂, Ω₂]` de anillos `D₁` y `D₂`, sobre fondos y con
alturas cualesquiera (los fondos pueden no tener cota inferior común), y un `j ≥ o₁, o₂` sobre el que
a cada una le quedan al menos tres niveles. Si sobre `j` hay un punto común, o un punto de cada una en
una recta con un tercer punto, `D₁ ≅ D₂`. -/
theorem criterio_general {D₁ D₂ : Type u} [DivisionRing D₁] [DivisionRing D₂]
    {o₁ Ω₁ o₂ Ω₂ j p₁ p₂ : P} {N₁ N₂ : ℕ} (c₁ : Coord D₁ N₁ o₁ Ω₁) (c₂ : Coord D₂ N₂ o₂ Ω₂)
    (a₁ : δ Ω₁ = δ o₁ + N₁) (a₂ : δ Ω₂ = δ o₂ + N₂) (j₁ : o₁ ≤ j) (j₂ : o₂ ≤ j)
    (k₁ : δ j + 3 ≤ δ (j ⊔ Ω₁)) (k₂ : δ j + 3 ≤ δ (j ⊔ Ω₂)) (h₁ : PtoN δ j p₁) (h₂ : PtoN δ j p₂)
    (l₁ : p₁ ≤ j ⊔ Ω₁) (l₂ : p₂ ≤ j ⊔ Ω₂)
    (h : p₁ = p₂ ∨ ∃ q, PtoN δ j q ∧ q ≤ p₁ ⊔ p₂ ∧ q ≠ p₁ ∧ q ≠ p₂) : Nonempty (D₁ ≃+* D₂) := by
  obtain ⟨M₁, m₁, b₁, q₁⟩ := desde c₁ a₁ j₁ k₁
  obtain ⟨M₂, m₂, b₂, q₂⟩ := desde c₂ a₂ j₂ k₂
  refine mismo_fondo (α := Arriba j) (o := sobre j le_rfl) (p₁ := sobre p₁ h₁.1)
    (p₂ := sobre p₂ h₂.1) ((coord_sobre le_rfl le_sup_left).1 q₁)
    ((coord_sobre le_rfl le_sup_left).1 q₂) m₁ m₂ b₁ b₂ ((pto_sobre h₁.1).2 h₁)
    ((pto_sobre h₂.1).2 h₂) l₁ l₂ ?_
  rcases h with rfl | ⟨q, hq, h1, h2, h3⟩
  · exact .inl rfl
  · exact .inr ⟨sobre q hq.1, (pto_sobre hq.1).2 hq, h1, fun e => h2 (congrArg Subtype.val e),
      fun e => h3 (congrArg Subtype.val e)⟩

/-- **Mismo techo**, en el marco general: los fondos tienen una cota inferior común `L`. -/
theorem mismo_techo_general {D₁ D₂ : Type u} [DivisionRing D₁] [DivisionRing D₂]
    {o₁ o₂ Ω H L : P} {N₁ N₂ : ℕ} (c₁ : Coord D₁ N₁ o₁ Ω) (c₂ : Coord D₂ N₂ o₂ Ω) (k₁ : 3 ≤ N₁)
    (k₂ : 3 ≤ N₂) (a₁ : δ Ω = δ o₁ + N₁) (a₂ : δ Ω = δ o₂ + N₂) (hL₁ : L ≤ o₁) (hL₂ : L ≤ o₂)
    (h₁ : o₁ ≤ H) (h₂ : o₂ ≤ H) (hH : H ≤ Ω) (vH : δ H + 1 = δ Ω) : Nonempty (D₁ ≃+* D₂) := by
  have hLH := hL₁.trans h₁
  exact mismo_techo (α := Arriba L) (o₁ := sobre o₁ hL₁) (o₂ := sobre o₂ hL₂)
    (Ω := sobre Ω (hLH.trans hH)) (H := sobre H hLH) ((coord_sobre hL₁ (hLH.trans hH)).1 c₁)
    ((coord_sobre hL₂ (hLH.trans hH)).1 c₂) k₁ k₂ a₁ a₂ h₁ h₂ hH vH

/-- En un modelo grueso, toda ventana generada está en una de altura ≥ 4 con anillo. -/
theorem agranda (hG : Grueso (P := P) δ) {o Ω : P} (h : o ≤ Ω) (g : GeneradaN δ o Ω) :
    ∃ Ω', Ω ≤ Ω' ∧ ∃ (K : Type u) (_ : DivisionRing K) (N : ℕ), 4 ≤ N ∧ δ Ω' = δ o + N ∧
      Coord K N o Ω' := by
  obtain ⟨Ω₁, l₁, g₁, d₁⟩ := agranda_uno h g
  obtain ⟨Ω₂, l₂, g₂, d₂⟩ := agranda_uno (h.trans l₁) g₁
  obtain ⟨Ω₃, l₃, g₃, d₃⟩ := agranda_uno (h.trans (l₁.trans l₂)) g₂
  obtain ⟨Ω₄, l₄, g₄, d₄⟩ := agranda_uno (h.trans (l₁.trans (l₂.trans l₃))) g₃
  have l := l₁.trans (l₂.trans (l₃.trans l₄))
  have hd := δ_mono h
  obtain ⟨N, hN⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ δ Ω₄ - δ o by omega)
  have h₄ := h.trans l
  obtain ⟨K, i, hK⟩ := coord_de_ventana (α := Arriba o) (o := sobre o le_rfl) (Ω := sobre Ω₄ h₄)
    h₄ (N := N) (by omega) (by rw [v_sobre, v_sobre]; omega) ((gen_sobre h₄).2 g₄)
    (tres_sobre hG _)
  exact ⟨Ω₄, l, K, i, N, by omega, by omega, (coord_sobre le_rfl h₄).2 hK⟩

/-- `D` es el anillo de alguna ventana de altura ≥ 3 sobre el fondo `o`. -/
def Tiene (D : Type u) [DivisionRing D] (o : P) : Prop :=
  ∃ (Ω : P) (N : ℕ), 3 ≤ N ∧ δ Ω = δ o + N ∧ Coord D N o Ω

omit [ModularO P] in
theorem coord_le {o Ω : P} {N : ℕ} (c : Coord D N o Ω) : o ≤ Ω := by
  obtain ⟨e⟩ := c; exact (e.symm ⊥).2.1.trans (e.symm ⊥).2.2

theorem coord_gen {o Ω : P} {N : ℕ} (c : Coord D N o Ω) (a : δ Ω = δ o + N) :
    GeneradaN δ o Ω :=
  (gen_sobre (coord_le c)).1 (((coord_sobre le_rfl (coord_le c)).1 c).generada a).1

/-- Todo lo que se genera sobre `o` cabe en una ventana con el mismo anillo `D`. -/
theorem Tiene.agranda (hG : Grueso (P := P) δ) {o Ω' : P} (h : Tiene D o) (ho : o ≤ Ω')
    (g : GeneradaN δ o Ω') : ∃ (Ω : P) (N : ℕ), Ω' ≤ Ω ∧ 4 ≤ N ∧ δ Ω = δ o + N ∧
      Coord D N o Ω := by
  obtain ⟨Ω₁, N₁, k₁, a₁, c₁⟩ := h
  have o₁ := coord_le c₁
  obtain ⟨Ω, l, K, i, N, k, a, c⟩ := AnillosFondos.agranda hG (o₁.trans le_sup_left)
    (genN_sup o₁ ho (coord_gen c₁ a₁) g)
  obtain ⟨M, c'⟩ := c.sub le_rfl o₁ (le_sup_left.trans l)
  obtain ⟨f⟩ := c₁.unico c' k₁
  exact ⟨Ω, N, le_sup_right.trans l, k, a, c.congr f.symm⟩

/-- **Subir un nivel no cambia el anillo.** -/
theorem Tiene.sube (hG : Grueso (P := P) δ) {o o' : P} (h : Tiene D o) (ho : PtoN δ o o') :
    Tiene D o' := by
  obtain ⟨Ω, N, l, k, a, c⟩ := h.agranda hG ho.1 (gen_punto ho)
  have hoΩ := ho.1.trans l
  obtain ⟨M, m, c'⟩ := ((coord_sobre le_rfl hoΩ).1 c).altura a (a := sobre o' ho.1)
    (b := sobre Ω hoΩ) ho.1 l le_rfl
  rw [v_sobre, v_sobre] at m
  have := ho.2
  exact ⟨Ω, M, by omega, m, (coord_sobre ho.1 hoΩ).2 c'⟩

theorem Tiene.hasta (hG : Grueso (P := P) δ) (hH : SinHuecos (P := P) δ) {j : P} :
    ∀ (n : ℕ) (o : P), Tiene D o → o ≤ j → δ j = δ o + n → Tiene D j := by
  intro n
  induction n with
  | zero =>
    intro o h l e
    rwa [← eq_of_le_of_δ l (by push_cast at e; omega)]
  | succ n ih =>
    intro o h l e
    push_cast at e
    obtain ⟨c, h1, h2, h3⟩ := hH o j (lt_of_le_of_δ l (by omega))
    exact ih c (h.sube hG ⟨h1, h3⟩) h2 (by omega)

/-- **Fondos y alturas cualesquiera.** En un modelo grueso, dos ventanas de altura ≥ 3 tienen
anillos isomorfos, aunque no tengan nada en común. -/
theorem anillos_iguales (hG : Grueso (P := P) δ) (hH : SinHuecos (P := P) δ) {D' : Type u}
    [DivisionRing D'] {o₁ o₂ : P} (h₁ : Tiene D o₁) (h₂ : Tiene D' o₂) :
    Nonempty (D ≃+* D') := by
  have up {o j : P} (l : o ≤ j) : ∃ n : ℕ, δ j = δ o + n := by
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 (δ_mono l))
    exact ⟨n, by omega⟩
  obtain ⟨n₁, e₁⟩ := up (le_sup_left : o₁ ≤ o₁ ⊔ o₂)
  obtain ⟨n₂, e₂⟩ := up (le_sup_right : o₂ ≤ o₁ ⊔ o₂)
  have j₁ := Tiene.hasta hG hH n₁ o₁ h₁ le_sup_left e₁
  obtain ⟨Ω₂, N₂, k₂, a₂, c₂⟩ := Tiene.hasta hG hH n₂ o₂ h₂ le_sup_right e₂
  obtain ⟨Ω, N, l, -, -, c⟩ := j₁.agranda hG (coord_le c₂) (coord_gen c₂ a₂)
  obtain ⟨M, c'⟩ := c.sub le_rfl (coord_le c₂) l
  obtain ⟨f⟩ := c₂.unico c' k₂
  exact ⟨f.symm⟩

theorem hay_anillo (hG : Grueso (P := P) δ) (o : P) :
    ∃ (K : Type u) (_ : DivisionRing K), Tiene K o := by
  obtain ⟨Ω, -, K, i, N, k, a, c⟩ := agranda hG (le_refl o)
    (fun y h1 h2 h3 => absurd (le_antisymm h2 h1) h3)
  exact ⟨K, i, Ω, N, by omega, a, c⟩

/-- **Un solo anillo para todo el modelo.** En un modelo grueso hay un anillo de división `K` tal
que toda ventana generada `[o, Ω]`, sobre cualquier fondo, en cualquier nivel y de cualquier altura
`N`, es el retículo de subespacios de `K^N`; y todo anillo de una ventana de altura ≥ 3 es `K`. -/
theorem anillo_del_modelo [Nonempty P] (hG : Grueso (P := P) δ) (hH : SinHuecos (P := P) δ) :
    ∃ (K : Type u) (_ : DivisionRing K),
      (∀ (o Ω : P) (N : ℕ), o ≤ Ω → δ Ω = δ o + N → GeneradaN δ o Ω → Coord K N o Ω) ∧
      ∀ (D : Type u) [DivisionRing D] (o : P), Tiene D o → Nonempty (D ≃+* K) := by
  obtain ⟨x⟩ := ‹Nonempty P›
  obtain ⟨K, i, hK⟩ := hay_anillo hG x
  refine ⟨K, i, fun o Ω N h a g => ?_, fun D _ o h => anillos_iguales hG hH h hK⟩
  obtain ⟨K', i', hK'⟩ := hay_anillo hG o
  obtain ⟨f⟩ := anillos_iguales hG hH hK' hK
  obtain ⟨Ω', N', l, -, a', c⟩ := hK'.agranda hG h g
  obtain ⟨M, m, c'⟩ := ((coord_sobre le_rfl (h.trans l)).1 c).altura a' (a := sobre o le_rfl)
    (b := sobre Ω h) le_rfl h l
  rw [v_sobre, v_sobre] at m
  obtain rfl : M = N := by omega
  exact ((coord_sobre le_rfl h).2 c').congr f

end Abstracto

/-! ## En todo modelo del sistema mínimo -/

section Modelo

open Dimz Dimz.Conglomerado Dimz.EstructuraConglomerado Hilbert.Puente

set_option warn.classDefReducibility false in
attribute [local instance] EstructuraConglomerado.congSetoid

variable {𝒞 : Type u} [EstructuraConglomerado 𝒞]

/-- En el cociente de un conglomerado no hay huecos: `u` es una cadena de pasos de a uno. -/
theorem sinHuecos_clase [Ax2O 𝒞] [Ax3O 𝒞] : SinHuecos (P := ClaseO 𝒞) EstructuraO.δ := by
  intro a b h
  have hlt := δ_lt_cociente h
  have hab := h.le
  induction a using Quotient.inductionOn with
  | h A =>
  induction b using Quotient.inductionOn with
  | h B =>
    obtain ⟨hle, E, hE, hA, hB, ht⟩ : A ≤ᵤ B := hab
    have hlt' : δ A < δ B := hlt
    have h1 : δ (E (δ A + 1)) = δ A + 1 := hE _ (by omega) (by omega)
    refine ⟨⟦E (δ A + 1)⟧, ?_, ?_, h1⟩
    · exact (prop14a (prop13a (ht (δ A) le_rfl hlt')) hA : A ≤ᵤ E (δ A + 1))
    · show E (δ A + 1) ≤ᵤ B
      refine ⟨by omega, E, fun i h2 h3 => hE i (by omega) h3, ?_, hB, fun i h2 h3 => ht i (by omega) h3⟩
      rw [h1]; exact cong_refl _

/-- **En todo modelo grueso del sistema mínimo hay un solo anillo de coordenadas**, para todos los
fondos, todos los niveles y todas las alturas. -/
theorem anillo_del_modelo_minimo [Nonempty 𝒞] (h : SistemaMinimo 𝒞) :
    ∃ (_ : Ax2O 𝒞) (_ : Ax3O 𝒞), Grueso (P := ClaseO 𝒞) EstructuraO.δ →
      ∃ (K : Type u) (_ : DivisionRing K),
        (∀ (o Ω : ClaseO 𝒞) (N : ℕ), o ≤ Ω → EstructuraO.δ Ω = EstructuraO.δ o + N →
          GeneradaN EstructuraO.δ o Ω → Coord K N o Ω) ∧
        ∀ (D : Type u) [DivisionRing D] (o : ClaseO 𝒞), Tiene D o → Nonempty (D ≃+* K) := by
  obtain ⟨-, i2, i3, i4, -⟩ := completo_iff_minimo.2 h
  have : Nonempty (ClaseO 𝒞) := ⟨⟦Classical.arbitrary 𝒞⟧⟩
  exact ⟨i2, i3, fun hG => anillo_del_modelo hG sinHuecos_clase⟩

end Modelo

end AnillosFondos
