import AnillosFondos.Modelos
import Hilbert.PlanoNoDesargues
import EspacioKn.Modelos
import Resto.Rombo

/-!
# Un modelo con dos anillos distintos sobre el mismo fondo

`Lin K₁ × Lin K₂`, con el nivel `δ₁ + δ₂`, cumple el sistema mínimo, tiene `m` para todo par y
**todas** sus ventanas son generadas. Sobre un fondo de cualquier nivel `m ∈ ℤ`, también negativo, hay
ventanas de cualquier altura con anillo `K₁` y otras con anillo `K₂` (`dos_anillos`). Las rectas que
unen un punto de unas con uno de las otras tienen solo dos puntos: el modelo no es grueso
(`no_grueso`). Por eso «tres puntos por recta» no se deduce del sistema mínimo, y sin esa propiedad
el anillo depende de la ventana, aunque el fondo sea el mismo.
-/

namespace AnillosFondos

open Module Resto Resto.Valuado HilbertIIIV Orden Dimz Dimz.Sato

universe u

/-- Un modelo graduado modular, visto como factor. -/
instance (priority := 50) acotadaDeRed {P : Type*} [Lattice P] [RedModular P] :
    Dimz.NoDesargues.RedAcotada P where
  vr := RedModular.δr
  no_vacio := RedModular.no_vacio
  mono := RedModular.mono
  intermedio := RedModular.intermedio
  cubre := RedModular.cubre
  modular := RedModular.modular

/-- En un modelo graduado modular toda ventana es generada. -/
theorem generada_red {P : Type*} [Lattice P] [RedModular P] (o Ω : P) : Generada o Ω := by
  intro y hoy hy hne
  have hlt := RedModular.mono y Ω (lt_of_le_of_ne hy hne)
  obtain ⟨B, h1, h2, h3⟩ := RedModular.intermedio y Ω hy hlt
  obtain ⟨C, c1, c2, c3, c4⟩ := RedModular.cubre y B o h1 h3 hoy
  exact ⟨C, ⟨c1, c3⟩, c2.trans h2, c4⟩

section Producto

variable {P Q : Type*} [PartialOrder P] [PartialOrder Q]

/-- La ventana `[(o, c), (Ω, c)]` del producto es `[o, Ω]`. -/
def isoIzq (o Ω : P) (c : Q) : Set.Icc (o, c) (Ω, c) ≃o Set.Icc o Ω where
  toFun x := ⟨x.1.1, x.2.1.1, x.2.2.1⟩
  invFun x := ⟨(x.1, c), ⟨x.2.1, le_rfl⟩, ⟨x.2.2, le_rfl⟩⟩
  left_inv x := Subtype.ext (Prod.ext rfl (le_antisymm x.2.1.2 x.2.2.2))
  right_inv _ := rfl
  map_rel_iff' {x y} := ⟨fun h => ⟨h, x.2.2.2.trans y.2.1.2⟩, fun h => h.1⟩

/-- La ventana `[(c, o), (c, Ω)]` del producto es `[o, Ω]`. -/
def isoDer (o Ω : Q) (c : P) : Set.Icc (c, o) (c, Ω) ≃o Set.Icc o Ω where
  toFun x := ⟨x.1.2, x.2.1.2, x.2.2.2⟩
  invFun x := ⟨(c, x.1), ⟨le_rfl, x.2.1⟩, ⟨le_rfl, x.2.2⟩⟩
  left_inv x := Subtype.ext (Prod.ext (le_antisymm x.2.1.1 x.2.2.1) rfl)
  right_inv _ := rfl
  map_rel_iff' {x y} := ⟨fun h => ⟨x.2.2.1.trans y.2.1.1, h⟩, fun h => h.2⟩

end Producto

variable (K₁ K₂ : Type u) [Field K₁] [Field K₂]

/-- El modelo: pares de subespacios conmensurables, con el nivel `δ₁ + δ₂`. -/
abbrev DosAnillos := Sato.Lin K₁ × Sato.Lin K₂

theorem dosAnillos_minimo :
    EstructuraConglomerado.SistemaMinimo (DosAnillos K₁ K₂) ∧
      ∀ A B : DosAnillos K₁ K₂, EstructuraConglomerado.mExiste A B := by
  obtain ⟨⟨h1, h2, h3, h4, h5⟩, h6⟩ :=
    RedModular.sistema_sin_paralelas (P := DosAnillos K₁ K₂)
  exact ⟨EstructuraConglomerado.completo_iff_minimo.1 ⟨h1, h2, h3, h4, h5⟩, h6⟩

/-- **Dos anillos sobre el mismo fondo.** Para todo nivel `m`, también negativo, y todas las alturas
`N₁, N₂`, hay un fondo `o` de nivel `m` y dos ventanas `[o, Ω₁]`, `[o, Ω₂]`: la primera es el retículo
de subespacios de `K₁^N₁` y la segunda el de `K₂^N₂`. -/
theorem dos_anillos (m : ℤ) (N₁ N₂ : ℕ) : ∃ o Ω₁ Ω₂ : DosAnillos K₁ K₂,
    Conglomerado.δ o = m ∧ Conglomerado.δ Ω₁ = m + N₁ ∧ Conglomerado.δ Ω₂ = m + N₂ ∧
      Coord K₁ N₁ o Ω₁ ∧ Coord K₂ N₂ o Ω₂ := by
  obtain ⟨a, A, h1, h2, h3⟩ := lin_ventanas_en_todo_nivel K₁ m N₁
  obtain ⟨b, B, h1', h2', h3'⟩ := lin_ventanas_en_todo_nivel K₂ 0 N₂
  have e2 : RedModular.δr a = m := h2
  have e3 : RedModular.δr A = m + N₁ := h3
  have e2' : RedModular.δr b = 0 := h2'
  have e3' : RedModular.δr B = 0 + N₂ := h3'
  refine ⟨(a, b), (A, b), (a, B), ?_, ?_, ?_, ?_, ?_⟩
  · show RedModular.δr a + RedModular.δr b = m; omega
  · show RedModular.δr A + RedModular.δr b = m + N₁; omega
  · show RedModular.δr a + RedModular.δr B = m + N₂; omega
  · exact (lin_coord h1 (by omega)).trans_iso (isoIzq a A b)
  · exact (lin_coord h1' (by omega)).trans_iso (isoDer b B a)

/-- Si `K₁` y `K₂` no son isomorfos, ningún anillo sirve para las dos ventanas. -/
theorem dos_anillos_distintos (hn : ¬ Nonempty (K₁ ≃+* K₂)) (m : ℤ) {N₁ N₂ : ℕ} (k₁ : 3 ≤ N₁)
    (k₂ : 3 ≤ N₂) : ∃ o Ω₁ Ω₂ : DosAnillos K₁ K₂, Conglomerado.δ o = m ∧
      Conglomerado.δ Ω₁ = m + N₁ ∧ Conglomerado.δ Ω₂ = m + N₂ ∧
      Coord K₁ N₁ o Ω₁ ∧ Coord K₂ N₂ o Ω₂ ∧
      ¬ ∃ (D : Type u) (_ : DivisionRing D) (M₁ M₂ : ℕ), Coord D M₁ o Ω₁ ∧ Coord D M₂ o Ω₂ := by
  obtain ⟨o, Ω₁, Ω₂, h0, h1, h2, c₁, c₂⟩ := dos_anillos K₁ K₂ m N₁ N₂
  refine ⟨o, Ω₁, Ω₂, h0, h1, h2, c₁, c₂, ?_⟩
  rintro ⟨D, _, M₁, M₂, d₁, d₂⟩
  obtain ⟨f⟩ := c₁.unico d₁ k₁
  obtain ⟨g⟩ := c₂.unico d₂ k₂
  exact hn ⟨f.trans g.symm⟩

/-- El modelo no es grueso: hay rectas con solo dos puntos, sobre un fondo de cualquier nivel. Esto
vale para todo par de cuerpos, también con `K₁ = K₂`. -/
theorem no_grueso (m : ℤ) : ∃ o a b : DosAnillos K₁ K₂, Conglomerado.δ o = m ∧ Pto o a ∧ Pto o b ∧
    a ≠ b ∧ ∀ c, Pto o c → c ≤ a ⊔ b → c = a ∨ c = b := by
  obtain ⟨x, X, h1, h2, h3⟩ := lin_ventanas_en_todo_nivel K₁ m 1
  obtain ⟨y, Y, h1', h2', h3'⟩ := lin_ventanas_en_todo_nivel K₂ 0 1
  have e2 : RedModular.δr x = m := h2
  have e3 : RedModular.δr X = m + (1 : ℕ) := h3
  have e2' : RedModular.δr y = 0 := h2'
  have e3' : RedModular.δr Y = 0 + (1 : ℕ) := h3'
  push_cast at e3 e3'
  refine ⟨(x, y), (X, y), (x, Y), ?_, ⟨⟨h1, le_rfl⟩, ?_⟩, ⟨⟨le_rfl, h1'⟩, ?_⟩, ?_, ?_⟩
  · show RedModular.δr x + RedModular.δr y = m; omega
  · show RedModular.δr X + RedModular.δr y = RedModular.δr x + RedModular.δr y + 1; omega
  · show RedModular.δr x + RedModular.δr Y = RedModular.δr x + RedModular.δr y + 1; omega
  · intro e
    have : X = x := congrArg Prod.fst e
    rw [this] at e3; omega
  · rintro ⟨p, q⟩ ⟨⟨p1, q1⟩, hv⟩ ⟨p2, q2⟩
    have hv' : RedModular.δr p + RedModular.δr q = RedModular.δr x + RedModular.δr y + 1 := hv
    have p1 : x ≤ p := p1
    have q1 : y ≤ q := q1
    have p2' : p ≤ X := p2.trans (sup_le le_rfl h1)
    have q2' : q ≤ Y := q2.trans (sup_le h1' le_rfl)
    have dp : RedModular.δr x ≤ RedModular.δr p := RedModular.delta_le p1
    have dq : RedModular.δr y ≤ RedModular.δr q := RedModular.delta_le q1
    by_cases hp : RedModular.δr p = RedModular.δr x
    · right
      have a1 := RedModular.eq_of_le_delta p1 hp.symm
      have a2 := RedModular.eq_of_le_delta q2' (by omega)
      rw [a1, a2]
    · left
      have a1 := RedModular.eq_of_le_delta p2' (by have := RedModular.delta_le p2'; omega)
      have a2 := RedModular.eq_of_le_delta q1 (by rw [a1] at hv'; omega)
      rw [a1, a2]

theorem no_iso_real_complex : ¬ Nonempty (ℝ ≃+* ℂ) := by
  rintro ⟨f⟩
  have h : f.symm Complex.I * f.symm Complex.I = -1 := by
    rw [← map_mul, Complex.I_mul_I, map_neg, map_one]
  nlinarith [mul_self_nonneg (f.symm Complex.I)]

/-- Ejemplo: `ℝ` y `ℂ` en un mismo modelo, sobre un fondo de nivel `-5`. -/
theorem ejemplo_real_complex : ∃ o Ω₁ Ω₂ : DosAnillos ℝ ℂ, Conglomerado.δ o = -5 ∧
    Coord ℝ 4 o Ω₁ ∧ Coord ℂ 4 o Ω₂ ∧ ¬ Nonempty (ℝ ≃+* ℂ) := by
  obtain ⟨o, Ω₁, Ω₂, h, -, -, c₁, c₂⟩ := dos_anillos ℝ ℂ (-5) 4 4
  exact ⟨o, Ω₁, Ω₂, h, c₁, c₂, no_iso_real_complex⟩

end AnillosFondos
