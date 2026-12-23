import Dimz.Lineal

/-!
# Ventanas-plano sin Desargues

Pregunta: ¿una ventana-plano generada de un modelo del sistema mínimo puede no cumplir Desargues?

Respuesta: **sí, en todo nivel.** Para cualquier plano proyectivo `Π` (puntos, rectas e incidencia,
con los axiomas de siempre) y cualquier modelo graduado modular `Q` (por ejemplo `Lin ℚ`, con niveles
negativos), el producto `Sub Π × Q` es modelo del sistema completo de la opción 1, y la ventana
`[(⊥, e), (⊤, e)]` es una ventana-plano generada isomorfa al retículo de subespacios de `Π`, en el
nivel `δ e` que se quiera (también negativo). Si la ventana cumple Desargues, `Π` lo cumple.

Como existen planos proyectivos que no cumplen Desargues (Hilbert 1899, Moulton 1902; los planos
de Hall de orden 9), Desargues plano **no sale** del sistema mínimo. Esa existencia se cita; no se
formaliza aquí.

No se agrega ningún axioma.
-/

set_option linter.style.show false
set_option linter.unusedSectionVars false

namespace Dimz.NoDesargues

open EstructuraConglomerado

/-! ## Retículos acotados graduados (los que caben en una ventana) -/

/-- Retículo con valuación entera estrictamente monótona y modular, con pasos de a uno y con
cubrimientos. No pide objetos debajo ni salidas: puede ser acotado. -/
class RedAcotada (P : Type*) [Lattice P] where
  vr : P → ℤ
  no_vacio : Nonempty P
  mono : ∀ A B : P, A < B → vr A < vr B
  intermedio : ∀ A B : P, A ≤ B → vr A < vr B → ∃ C, A ≤ C ∧ C ≤ B ∧ vr C = vr A + 1
  cubre : ∀ B' B C' : P, B' ≤ B → vr B = vr B' + 1 → C' ≤ B' →
    ∃ C, C' ≤ C ∧ C ≤ B ∧ vr C = vr C' + 1 ∧ ¬ C ≤ B'
  modular : ∀ A B : P, vr (A ⊔ B) + vr (A ⊓ B) = vr A + vr B

section Producto

variable {P Q : Type*} [Lattice P] [RedAcotada P] [Lattice Q] [RedModular Q]

theorem vr_le {a b : P} (h : a ≤ b) : RedAcotada.vr a ≤ RedAcotada.vr b := by
  rcases h.lt_or_eq with h | h
  · exact (RedAcotada.mono a b h).le
  · rw [h]

theorem vr_eq {a b : P} (h : a ≤ b) (hv : RedAcotada.vr a = RedAcotada.vr b) : a = b := by
  rcases h.lt_or_eq with h | h
  · exact absurd hv (RedAcotada.mono a b h).ne
  · exact h

/-- **El producto de un retículo acotado graduado con un modelo graduado modular es modelo.** -/
instance instProducto : RedModular (P × Q) where
  δr x := RedAcotada.vr x.1 + RedModular.δr x.2
  no_vacio := by
    obtain ⟨p⟩ := (RedAcotada.no_vacio : Nonempty P)
    obtain ⟨q⟩ := (RedModular.no_vacio : Nonempty Q)
    exact ⟨(p, q)⟩
  mono A B h := by
    rcases Prod.lt_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have := RedAcotada.mono _ _ h1
      have := RedModular.delta_le h2
      omega
    · have := vr_le h1
      have := RedModular.mono _ _ h2
      omega
  intermedio A B hAB hlt := by
    rcases hAB.2.lt_or_eq with h2 | h2
    · obtain ⟨c, h1c, hc2, hc⟩ := RedModular.intermedio _ _ hAB.2 (RedModular.mono _ _ h2)
      exact ⟨(A.1, c), ⟨le_rfl, h1c⟩, ⟨hAB.1, hc2⟩, by dsimp only; omega⟩
    · have hv : RedAcotada.vr A.1 < RedAcotada.vr B.1 := by
        rw [h2] at hlt; omega
      obtain ⟨c, h1c, hc2, hc⟩ := RedAcotada.intermedio _ _ hAB.1 hv
      exact ⟨(c, A.2), ⟨h1c, le_rfl⟩, ⟨hc2, h2.le⟩, by dsimp only; omega⟩
  abajo A := by
    obtain ⟨c, hc, hcv⟩ := RedModular.abajo A.2
    exact ⟨(A.1, c), ⟨le_rfl, hc⟩, by dsimp only; omega⟩
  cubre B' B C' hB hv hC := by
    rcases hB.2.lt_or_eq with h2 | h2
    · have h1 := vr_le hB.1
      have h2' := RedModular.mono _ _ h2
      have e1 : B'.1 = B.1 := vr_eq hB.1 (by omega)
      obtain ⟨c, hc1, hc2, hcv, hcn⟩ := RedModular.cubre B'.2 B.2 C'.2 hB.2 (by omega) hC.2
      refine ⟨(C'.1, c), ⟨le_rfl, hc1⟩, ⟨hC.1.trans e1.le, hc2⟩, by dsimp only; omega, ?_⟩
      exact fun h => hcn h.2
    · rw [h2] at hv
      obtain ⟨c, hc1, hc2, hcv, hcn⟩ := RedAcotada.cubre B'.1 B.1 C'.1 hB.1 (by omega) hC.1
      refine ⟨(c, C'.2), ⟨hc1, le_rfl⟩, ⟨hc2, hC.2.trans h2.le⟩, by dsimp only; omega, ?_⟩
      exact fun h => hcn h.1
  fuera E D hDE := by
    obtain ⟨d, hd, hdv, hdx⟩ := RedModular.fuera E.2 D.2 hDE.2
    refine ⟨(D.1, d), ⟨le_rfl, hd⟩, by dsimp only; omega, fun X hXE hXD => ⟨hXD.1, ?_⟩⟩
    exact hdx X.2 hXE.2 hXD.2
  modular A B := by
    simp only [Prod.fst_sup, Prod.snd_sup, Prod.fst_inf, Prod.snd_inf]
    have := RedAcotada.modular A.1 B.1
    have := RedModular.modular A.2 B.2
    omega

/-- El producto cumple el sistema completo de la opción 1, con `m` siempre. -/
theorem producto_sistema :
    (Ax1 (P × Q) ∧ Ax2O (P × Q) ∧ Ax3O (P × Q) ∧ ModularO (P × Q) ∧ AxDireccion (P × Q)) ∧
      ∀ A B : P × Q, EstructuraConglomerado.mExiste A B :=
  RedModular.sistema_sin_paralelas

theorem delta_prod (x : P × Q) :
    RedModular.δr x = RedAcotada.vr x.1 + RedModular.δr x.2 := rfl

/-- En todo modelo graduado modular hay objetos de cualquier nivel entero. -/
theorem existe_nivel (n : ℤ) : ∃ e : Q, RedModular.δr e = n := by
  obtain ⟨A⟩ := (RedModular.no_vacio : Nonempty Q)
  have sube : ∀ k : ℕ, ∃ X : Q, RedModular.δr X = RedModular.δr A + k := by
    intro k
    induction k with
    | zero => exact ⟨A, by simp⟩
    | succ k ih =>
      obtain ⟨X, hX⟩ := ih
      obtain ⟨X', -, hX', -⟩ := RedModular.fuera X X le_rfl
      exact ⟨X', by push_cast; omega⟩
  rcases le_or_gt n (RedModular.δr A) with h | h
  · obtain ⟨C, -, hC⟩ := RedModular.abajo_todo A h
    exact ⟨C, hC⟩
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 h.le)
    obtain ⟨X, hX⟩ := sube k
    exact ⟨X, by omega⟩

/-! ## La ventana `[(o, e), (Ω, e)]` es una copia de `[o, Ω]` -/

/-- La inclusión en la capa `e`. -/
def ι (e : Q) (x : P) : P × Q := (x, e)

@[simp] theorem ι_sup (e : Q) (x y : P) : ι e x ⊔ ι e y = ι e (x ⊔ y) := by
  simp [ι]

@[simp] theorem ι_inf (e : Q) (x y : P) : ι e x ⊓ ι e y = ι e (x ⊓ y) := by
  simp [ι]

@[simp] theorem ι_le (e : Q) (x y : P) : ι e x ≤ ι e y ↔ x ≤ y := by
  simp [ι, Prod.le_def]

@[simp] theorem ι_inj (e : Q) (x y : P) : ι e x = ι e y ↔ x = y := by
  simp [ι]

@[simp] theorem δ_ι (e : Q) (x : P) :
    RedModular.δr (ι e x) = RedAcotada.vr x + RedModular.δr e := rfl

/-- Todo objeto de la ventana `[ι e o, ι e Ω]` está en la capa `e`. -/
theorem en_capa {e : Q} {o Ω : P} {z : P × Q} (h1 : ι e o ≤ z) (h2 : z ≤ ι e Ω) :
    ∃ x, z = ι e x :=
  ⟨z.1, Prod.ext rfl (le_antisymm h2.2 h1.2)⟩

end Producto

/-! ## Puntos, rectas, ventanas generadas y Desargues (para una valuación cualquiera) -/

section Defs

variable {α : Type*} [Lattice α] (δ : α → ℤ)

/-- Punto sobre el fondo `o`. -/
def Pto (o X : α) : Prop := o ≤ X ∧ δ X = δ o + 1

/-- Recta sobre el fondo `o`. -/
def Rec (o X : α) : Prop := o ≤ X ∧ δ X = δ o + 2

/-- La ventana `[o, Ω]` es generada por sus puntos. -/
def Generada (o Ω : α) : Prop :=
  ∀ y, o ≤ y → y ≤ Ω → y ≠ Ω → ∃ q, Pto δ o q ∧ q ≤ Ω ∧ ¬ q ≤ y

/-- Configuración de Desargues no degenerada en la ventana `[o, Ω]`: triángulos `abc`, `a'b'c'`
en perspectiva desde `p`, todos los puntos distintos de `p`, vértices correspondientes distintos,
triángulos no degenerados y lados correspondientes distintos. -/
def ConfigD (o Ω p a b c a' b' c' : α) : Prop :=
  Pto δ o p ∧ Pto δ o a ∧ Pto δ o b ∧ Pto δ o c ∧ Pto δ o a' ∧ Pto δ o b' ∧ Pto δ o c' ∧
  p ≤ Ω ∧ a ≤ Ω ∧ b ≤ Ω ∧ c ≤ Ω ∧ a' ≤ Ω ∧ b' ≤ Ω ∧ c' ≤ Ω ∧
  p ≠ a ∧ p ≠ b ∧ p ≠ c ∧ p ≠ a' ∧ p ≠ b' ∧ p ≠ c' ∧ a ≠ a' ∧ b ≠ b' ∧ c ≠ c' ∧
  a ≠ b ∧ ¬ c ≤ a ⊔ b ∧ a' ≠ b' ∧ ¬ c' ≤ a' ⊔ b' ∧
  a' ≤ p ⊔ a ∧ b' ≤ p ⊔ b ∧ c' ≤ p ⊔ c ∧
  a ⊔ b ≠ a' ⊔ b' ∧ a ⊔ c ≠ a' ⊔ c' ∧ b ⊔ c ≠ b' ⊔ c'

/-- Los tres cortes de lados correspondientes están en una recta de la ventana. -/
def ColinealD (o Ω a b c a' b' c' : α) : Prop :=
  ∃ ℓ, Rec δ o ℓ ∧ ℓ ≤ Ω ∧ (a ⊔ b) ⊓ (a' ⊔ b') ≤ ℓ ∧ (a ⊔ c) ⊓ (a' ⊔ c') ≤ ℓ ∧
    (b ⊔ c) ⊓ (b' ⊔ c') ≤ ℓ

/-- **Desargues en la ventana `[o, Ω]`.** -/
def DesarguesV (o Ω : α) : Prop :=
  ∀ p a b c a' b' c', ConfigD δ o Ω p a b c a' b' c' → ColinealD δ o Ω a b c a' b' c'

end Defs

section Transporte

variable {P Q : Type*} [Lattice P] [RedAcotada P] [Lattice Q] [RedModular Q]

@[simp] theorem pto_ι (e : Q) (o x : P) :
    Pto RedModular.δr (ι e o) (ι e x) ↔ Pto RedAcotada.vr o x := by
  simp only [Pto, ι_le, δ_ι]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩

@[simp] theorem rec_ι (e : Q) (o x : P) :
    Rec RedModular.δr (ι e o) (ι e x) ↔ Rec RedAcotada.vr o x := by
  simp only [Rec, ι_le, δ_ι]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩

theorem config_ι (e : Q) (o Ω p a b c a' b' c' : P) :
    ConfigD RedModular.δr (ι e o) (ι e Ω) (ι e p) (ι e a) (ι e b) (ι e c) (ι e a') (ι e b')
      (ι e c') ↔ ConfigD RedAcotada.vr o Ω p a b c a' b' c' := by
  simp only [ConfigD, pto_ι, ι_le, ι_sup, ne_eq, ι_inj]

theorem colineal_ι (e : Q) (o Ω a b c a' b' c' : P) :
    ColinealD RedModular.δr (ι e o) (ι e Ω) (ι e a) (ι e b) (ι e c) (ι e a') (ι e b') (ι e c') ↔
      ColinealD RedAcotada.vr o Ω a b c a' b' c' := by
  constructor
  · rintro ⟨ℓ, hℓ, hℓΩ, h1, h2, h3⟩
    obtain ⟨x, rfl⟩ := en_capa hℓ.1 hℓΩ
    simp only [ι_sup, ι_inf, ι_le, rec_ι] at *
    exact ⟨x, hℓ, hℓΩ, h1, h2, h3⟩
  · rintro ⟨ℓ, hℓ, hℓΩ, h1, h2, h3⟩
    exact ⟨ι e ℓ, (rec_ι e o ℓ).2 hℓ, (ι_le e ℓ Ω).2 hℓΩ, by simpa using h1, by simpa using h2,
      by simpa using h3⟩

/-- **La ventana de la capa `e` cumple Desargues si y solo si `[o, Ω]` lo cumple.** -/
theorem desargues_ι (e : Q) (o Ω : P) :
    DesarguesV RedModular.δr (ι e o) (ι e Ω) ↔ DesarguesV RedAcotada.vr o Ω := by
  constructor
  · intro hD p a b c a' b' c' hc
    exact (colineal_ι e o Ω a b c a' b' c').1
      (hD _ _ _ _ _ _ _ ((config_ι e o Ω p a b c a' b' c').2 hc))
  · intro hD p a b c a' b' c' hc
    obtain ⟨p, rfl⟩ := en_capa hc.1.1 hc.2.2.2.2.2.2.2.1
    obtain ⟨a, rfl⟩ := en_capa hc.2.1.1 hc.2.2.2.2.2.2.2.2.1
    obtain ⟨b, rfl⟩ := en_capa hc.2.2.1.1 hc.2.2.2.2.2.2.2.2.2.1
    obtain ⟨c, rfl⟩ := en_capa hc.2.2.2.1.1 hc.2.2.2.2.2.2.2.2.2.2.1
    obtain ⟨a', rfl⟩ := en_capa hc.2.2.2.2.1.1 hc.2.2.2.2.2.2.2.2.2.2.2.1
    obtain ⟨b', rfl⟩ := en_capa hc.2.2.2.2.2.1.1 hc.2.2.2.2.2.2.2.2.2.2.2.2.1
    obtain ⟨c', rfl⟩ := en_capa hc.2.2.2.2.2.2.1.1 hc.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    exact (colineal_ι e o Ω a b c a' b' c').2
      (hD _ _ _ _ _ _ _ ((config_ι e o Ω p a b c a' b' c').1 hc))

/-- **La ventana de la capa `e` es generada si y solo si `[o, Ω]` lo es.** -/
theorem generada_ι (e : Q) (o Ω : P) :
    Generada RedModular.δr (ι e o) (ι e Ω) ↔ Generada RedAcotada.vr o Ω := by
  constructor
  · intro hG y hoy hyΩ hne
    obtain ⟨q, hq, hqΩ, hqy⟩ := hG (ι e y) ((ι_le e o y).2 hoy) ((ι_le e y Ω).2 hyΩ)
      (by simpa using hne)
    obtain ⟨x, rfl⟩ := en_capa hq.1 hqΩ
    exact ⟨x, (pto_ι e o x).1 hq, (ι_le e x Ω).1 hqΩ, by simpa using hqy⟩
  · intro hG y hoy hyΩ hne
    obtain ⟨y, rfl⟩ := en_capa hoy hyΩ
    obtain ⟨q, hq, hqΩ, hqy⟩ := hG y ((ι_le e o y).1 hoy) ((ι_le e y Ω).1 hyΩ)
      (by simpa using hne)
    exact ⟨ι e q, (pto_ι e o q).2 hq, (ι_le e q Ω).2 hqΩ, by simpa using hqy⟩

end Transporte

/-! ## El retículo de subespacios de un plano proyectivo -/

/-- **Plano proyectivo**: dos puntos distintos están en una única recta, dos rectas distintas se
cortan, toda recta tiene dos puntos distintos y deja un punto fuera, y hay alguna recta. -/
class PlanoProy (Pt Ln : Type*) where
  inc : Pt → Ln → Prop
  linea : ∀ p q : Pt, p ≠ q → Ln
  inc_linea : ∀ p q h, inc p (linea p q h) ∧ inc q (linea p q h)
  linea_unica : ∀ (p q : Pt) (l m : Ln), p ≠ q → inc p l → inc q l → inc p m → inc q m → l = m
  punto : ∀ l m : Ln, l ≠ m → Pt
  inc_punto : ∀ l m h, inc (punto l m h) l ∧ inc (punto l m h) m
  dos_puntos : ∀ l : Ln, ∃ p q : Pt, p ≠ q ∧ inc p l ∧ inc q l
  fuera : ∀ l : Ln, ∃ p : Pt, ¬ inc p l
  hay_recta : Nonempty Ln

open PlanoProy

/-- Los subespacios: vacío, puntos, rectas y el plano entero. -/
inductive Sub (Pt Ln : Type*)
  | bot
  | pt (p : Pt)
  | ln (l : Ln)
  | top

namespace Sub

variable {Pt Ln : Type*} [PlanoProy Pt Ln]

open Classical in
theorem linea_eq {p q : Pt} {l : Ln} (h : p ≠ q) (hp : inc p l) (hq : inc q l) :
    linea p q h = l :=
  linea_unica p q _ _ h (inc_linea p q h).1 (inc_linea p q h).2 hp hq

theorem punto_eq {l m : Ln} {p : Pt} (h : l ≠ m) (hl : inc p l) (hm : inc p m) :
    punto l m h = p := by
  by_contra hne
  exact h (linea_unica _ _ l m hne (inc_punto l m h).1 hl (inc_punto l m h).2 hm)

theorem otro_punto (Ln : Type*) [PlanoProy Pt Ln] (p : Pt) : ∃ q : Pt, q ≠ p := by
  obtain ⟨l⟩ := (hay_recta Pt : Nonempty Ln)
  obtain ⟨a, b, hab, -, -⟩ := dos_puntos (Pt := Pt) l
  by_cases h : a = p
  · exact ⟨b, fun e => hab (h.trans e.symm)⟩
  · exact ⟨a, h⟩

theorem punto_fuera_de (l : Ln) (r : Pt) : ∃ p, inc p l ∧ p ≠ r := by
  obtain ⟨a, b, hab, ha, hb⟩ := dos_puntos (Pt := Pt) l
  by_cases h : a = r
  · exact ⟨b, hb, fun e => hab (h.trans e.symm)⟩
  · exact ⟨a, ha, h⟩

/-- El orden: inclusión de subespacios. -/
def le : Sub Pt Ln → Sub Pt Ln → Prop
  | bot, _ => True
  | pt p, pt q => p = q
  | pt p, ln l => inc p l
  | pt _, top => True
  | ln l, ln m => l = m
  | ln _, top => True
  | top, top => True
  | _, _ => False

open Classical in
/-- La suma de subespacios. -/
noncomputable def sup : Sub Pt Ln → Sub Pt Ln → Sub Pt Ln
  | bot, x => x
  | top, _ => top
  | pt p, bot => pt p
  | ln l, bot => ln l
  | pt _, top => top
  | ln _, top => top
  | pt p, pt q => if h : p = q then pt p else ln (linea p q h)
  | pt p, ln l => if inc p l then ln l else top
  | ln l, pt p => if inc p l then ln l else top
  | ln l, ln m => if l = m then ln l else top

open Classical in
/-- La intersección de subespacios. -/
noncomputable def inf : Sub Pt Ln → Sub Pt Ln → Sub Pt Ln
  | top, x => x
  | bot, _ => bot
  | pt p, top => pt p
  | ln l, top => ln l
  | pt _, bot => bot
  | ln _, bot => bot
  | pt p, pt q => if p = q then pt p else bot
  | pt p, ln l => if inc p l then pt p else bot
  | ln l, pt p => if inc p l then pt p else bot
  | ln l, ln m => if h : l = m then ln l else pt (punto l m h)

theorem le_refl' (a : Sub Pt Ln) : le a a := by cases a <;> simp [le]

theorem le_trans' (a b c : Sub Pt Ln) : le a b → le b c → le a c := by
  cases a <;> cases b <;> cases c <;> simp [le] <;> intros <;> subst_vars <;> trivial

theorem le_antisymm' (a b : Sub Pt Ln) : le a b → le b a → a = b := by
  cases a <;> cases b <;> simp [le] <;> intros <;> subst_vars <;> rfl

theorem le_sup_left' (a b : Sub Pt Ln) : le a (sup a b) := by
  cases a <;> cases b <;> simp only [le, sup] <;> (try split_ifs) <;> simp_all
    [(inc_linea _ _ _).1]

theorem le_sup_right' (a b : Sub Pt Ln) : le b (sup a b) := by
  cases a <;> cases b <;> simp only [le, sup] <;> (try split_ifs) <;> simp_all
    [(inc_linea _ _ _).2]

theorem sup_le' (a b c : Sub Pt Ln) : le a c → le b c → le (sup a b) c := by
  cases a <;> cases b <;> cases c <;> simp only [le, sup] <;> intro h1 h2 <;> (try split_ifs) <;>
    simp_all
  all_goals first
    | exact linea_eq _ h1 h2
    | (rename_i p q _ h; exact absurd (h1.trans h2.symm) h)

theorem inf_le_left' (a b : Sub Pt Ln) : le (inf a b) a := by
  cases a <;> cases b <;> simp only [le, inf] <;> (try split_ifs) <;> simp_all
    [(inc_punto _ _ _).1]

theorem inf_le_right' (a b : Sub Pt Ln) : le (inf a b) b := by
  cases a <;> cases b <;> simp only [le, inf] <;> (try split_ifs) <;> simp_all
    [(inc_punto _ _ _).2]

theorem le_inf' (a b c : Sub Pt Ln) : le a b → le a c → le a (inf b c) := by
  cases a <;> cases b <;> cases c <;> simp only [le, inf] <;> intro h1 h2 <;> (try split_ifs) <;>
    simp_all
  all_goals first
    | exact (punto_eq _ h1 h2).symm
    | trivial
    | (subst_vars; contradiction)

noncomputable instance instLattice : Lattice (Sub Pt Ln) where
  le := le
  le_refl := le_refl'
  le_trans := le_trans'
  le_antisymm := le_antisymm'
  sup := sup
  le_sup_left := le_sup_left'
  le_sup_right := le_sup_right'
  sup_le := sup_le'
  inf := inf
  inf_le_left := inf_le_left'
  inf_le_right := inf_le_right'
  le_inf := le_inf'

theorem le_def (a b : Sub Pt Ln) : a ≤ b ↔ le a b := Iff.rfl
theorem sup_def (a b : Sub Pt Ln) : a ⊔ b = sup a b := rfl
theorem inf_def (a b : Sub Pt Ln) : a ⊓ b = inf a b := rfl

/-- La valuación: 0, 1, 2, 3. -/
def vr : Sub Pt Ln → ℤ
  | bot => 0
  | pt _ => 1
  | ln _ => 2
  | top => 3

theorem vr_nonneg (a : Sub Pt Ln) : 0 ≤ vr a := by cases a <;> simp [vr]

theorem mono' (a b : Sub Pt Ln) (h : a < b) : vr a < vr b := by
  rw [lt_iff_le_not_ge, le_def, le_def] at h
  obtain ⟨h1, h2⟩ := h
  cases a <;> cases b <;> simp_all [le, vr]

theorem modular' (a b : Sub Pt Ln) : vr (a ⊔ b) + vr (a ⊓ b) = vr a + vr b := by
  rw [sup_def, inf_def]
  cases a <;> cases b <;> simp only [sup, inf] <;> (try split_ifs) <;> simp_all [vr]

/-- Todo subespacio no contenido en `C` tiene un punto fuera de `C`. -/
theorem atomo (B C : Sub Pt Ln) (h : ¬ B ≤ C) : ∃ p : Pt, pt p ≤ B ∧ ¬ pt p ≤ C := by
  simp only [le_def] at *
  cases B with
  | bot => exact absurd trivial h
  | pt q => exact ⟨q, rfl, h⟩
  | ln l =>
    cases C with
    | bot =>
      obtain ⟨a, -, -, ha, -⟩ := dos_puntos (Pt := Pt) l
      exact ⟨a, ha, by simp [le]⟩
    | pt r =>
      obtain ⟨a, ha, har⟩ := punto_fuera_de l r
      exact ⟨a, ha, by simpa [le] using har⟩
    | ln m =>
      have hlm : l ≠ m := by simpa [le] using h
      obtain ⟨a, b, hab, ha, hb⟩ := dos_puntos (Pt := Pt) l
      by_cases ham : inc a m
      · refine ⟨b, hb, fun hbm => hlm (linea_unica a b l m hab ha hb ham hbm)⟩
      · exact ⟨a, ha, ham⟩
    | top => exact absurd trivial h
  | top =>
    cases C with
    | bot =>
      obtain ⟨l⟩ := (hay_recta Pt : Nonempty Ln)
      obtain ⟨a, -, -, -, -⟩ := dos_puntos (Pt := Pt) l
      exact ⟨a, trivial, by simp [le]⟩
    | pt r =>
      obtain ⟨a, ha⟩ := otro_punto Ln r
      exact ⟨a, trivial, by simpa [le] using ha⟩
    | ln m =>
      obtain ⟨a, ha⟩ := fuera (Pt := Pt) m
      exact ⟨a, trivial, ha⟩
    | top => exact absurd trivial h

theorem eq_of_le_vr {a b : Sub Pt Ln} (h : a ≤ b) (hv : vr a = vr b) : a = b := by
  rcases h.lt_or_eq with h | h
  · exact absurd hv (mono' a b h).ne
  · exact h

noncomputable instance instRedAcotada : RedAcotada (Sub Pt Ln) where
  vr := vr
  no_vacio := ⟨bot⟩
  mono := mono'
  intermedio A B hAB hlt := by
    rw [le_def] at hAB
    cases A <;> cases B <;> simp_all [le, vr]
    · rename_i p; exact ⟨pt p, trivial, rfl, rfl⟩
    · rename_i l
      obtain ⟨a, -, -, ha, -⟩ := dos_puntos (Pt := Pt) l
      exact ⟨pt a, trivial, ha, rfl⟩
    · obtain ⟨l⟩ := (hay_recta Pt : Nonempty Ln)
      obtain ⟨a, -, -, -, -⟩ := dos_puntos (Pt := Pt) l
      exact ⟨pt a, trivial, trivial, rfl⟩
    · rename_i p l; exact ⟨ln l, hAB, rfl, rfl⟩
    · rename_i p
      obtain ⟨q, hq⟩ := otro_punto Ln p
      exact ⟨ln (linea p q (Ne.symm hq)), (inc_linea p q _).1, trivial, rfl⟩
    · rename_i l; exact ⟨top, trivial, trivial, rfl⟩
  cubre B' B C' hB hv hC := by
    have hn : ¬ B ≤ B' := fun h => by
      have := le_antisymm hB h
      subst this; simp at hv
    obtain ⟨p, hpB, hpB'⟩ := atomo B B' hn
    refine ⟨C' ⊔ pt p, le_sup_left, sup_le (hC.trans hB) hpB, ?_, ?_⟩
    · have hm := modular' C' (pt p)
      have hpC : ¬ pt p ≤ C' := fun h => hpB' (h.trans hC)
      have hlt : C' ⊓ pt p < pt p :=
        lt_of_le_of_ne inf_le_right (fun e => hpC (e ▸ inf_le_left))
      have h1 := mono' _ _ hlt
      have h0 := vr_nonneg (C' ⊓ pt p)
      have hp1 : vr (pt p : Sub Pt Ln) = 1 := rfl
      change vr (C' ⊔ pt p) = vr C' + 1
      omega
    · exact fun h => hpB' (le_sup_right.trans h)
  modular := modular'

theorem vr_def (a : Sub Pt Ln) : RedAcotada.vr a = vr a := rfl

/-- **La ventana `[⊥, ⊤]` es una ventana-plano generada.** -/
theorem generada_plano : Generada RedAcotada.vr (bot : Sub Pt Ln) top := by
  intro y _ _ hne
  obtain ⟨p, -, hp⟩ := atomo top y (fun h => hne (le_antisymm (by
    rw [le_def]; cases y <;> simp [le]) h))
  exact ⟨pt p, ⟨by rw [le_def]; simp [le], rfl⟩, by rw [le_def]; simp [le], hp⟩

theorem sup_pt_pt {a b : Pt} {l : Ln} (h : a ≠ b) (ha : inc a l) (hb : inc b l) :
    (pt a : Sub Pt Ln) ⊔ pt b = ln l := by
  rw [sup_def]; simp only [sup, dif_neg h, linea_eq h ha hb]

theorem inf_ln_ln {l m : Ln} {x : Pt} (h : l ≠ m) (hl : inc x l) (hm : inc x m) :
    (ln l : Sub Pt Ln) ⊓ ln m = pt x := by
  rw [inf_def]; simp only [inf, dif_neg h, punto_eq h hl hm]

@[simp] theorem pt_le_ln (p : Pt) (l : Ln) : (pt p : Sub Pt Ln) ≤ ln l ↔ inc p l := Iff.rfl
@[simp] theorem pt_le_pt (p q : Pt) : (pt p : Sub Pt Ln) ≤ pt q ↔ p = q := Iff.rfl
@[simp] theorem ln_le_ln (l m : Ln) : (ln l : Sub Pt Ln) ≤ ln m ↔ l = m := Iff.rfl

theorem pto_pt (p : Pt) : Pto RedAcotada.vr (bot : Sub Pt Ln) (pt p) := ⟨trivial, rfl⟩

theorem rec_ln {ℓ : Sub Pt Ln} (h : Rec RedAcotada.vr bot ℓ) : ∃ l, ℓ = ln l := by
  obtain ⟨-, h⟩ := h
  cases ℓ <;> simp_all [vr_def, vr]

end Sub

/-! ## Desargues por incidencia -/

open Sub

variable (Pt Ln : Type*) [PlanoProy Pt Ln]

/-- **Desargues clásico en el plano `Π`**, dicho solo con incidencias: dos triángulos `abc`,
`a'b'c'` en perspectiva desde `p` (no degenerados) tienen sus tres cortes de lados
correspondientes `x`, `y`, `z` en una recta. -/
def DesarguesInc : Prop :=
  ∀ (p a b c a' b' c' x y z : Pt) (lpa lpb lpc lab lac lbc lab' lac' lbc' : Ln),
    p ≠ a → p ≠ b → p ≠ c → p ≠ a' → p ≠ b' → p ≠ c' → a ≠ a' → b ≠ b' → c ≠ c' →
    a ≠ b → a' ≠ b' →
    inc p lpa → inc a lpa → inc a' lpa → inc p lpb → inc b lpb → inc b' lpb →
    inc p lpc → inc c lpc → inc c' lpc →
    inc a lab → inc b lab → inc a lac → inc c lac → inc b lbc → inc c lbc →
    inc a' lab' → inc b' lab' → inc a' lac' → inc c' lac' → inc b' lbc' → inc c' lbc' →
    ¬ inc c lab → ¬ inc c' lab' →
    lab ≠ lab' → lac ≠ lac' → lbc ≠ lbc' →
    inc x lab → inc x lab' → inc y lac → inc y lac' → inc z lbc → inc z lbc' →
    ∃ l : Ln, inc x l ∧ inc y l ∧ inc z l

/-- **Si la ventana `[⊥, ⊤]` cumple Desargues, el plano lo cumple.** -/
theorem desargues_inc_de_ventana (h : DesarguesV RedAcotada.vr (bot : Sub Pt Ln) top) :
    DesarguesInc Pt Ln := by
  intro p a b c a' b' c' x y z lpa lpb lpc lab lac lbc lab' lac' lbc'
    hpa hpb hpc hpa' hpb' hpc' haa hbb hcc hab hab'
    ipa1 ipa2 ipa3 ipb1 ipb2 ipb3 ipc1 ipc2 ipc3
    iab1 iab2 iac1 iac2 ibc1 ibc2 iab1' iab2' iac1' iac2' ibc1' ibc2'
    hc hc' dab dac dbc ix1 ix2 iy1 iy2 iz1 iz2
  have hac : a ≠ c := fun e => hc (e ▸ iab1)
  have hbc : b ≠ c := fun e => hc (e ▸ iab2)
  have hac' : a' ≠ c' := fun e => hc' (e ▸ iab1')
  have hbc' : b' ≠ c' := fun e => hc' (e ▸ iab2')
  have e1 := sup_pt_pt (Ln := Ln) hab iab1 iab2
  have e2 := sup_pt_pt (Ln := Ln) hac iac1 iac2
  have e3 := sup_pt_pt (Ln := Ln) hbc ibc1 ibc2
  have e1' := sup_pt_pt (Ln := Ln) hab' iab1' iab2'
  have e2' := sup_pt_pt (Ln := Ln) hac' iac1' iac2'
  have e3' := sup_pt_pt (Ln := Ln) hbc' ibc1' ibc2'
  have f1 := sup_pt_pt (Ln := Ln) hpa ipa1 ipa2
  have f2 := sup_pt_pt (Ln := Ln) hpb ipb1 ipb2
  have f3 := sup_pt_pt (Ln := Ln) hpc ipc1 ipc2
  have hcfg : ConfigD RedAcotada.vr (bot : Sub Pt Ln) top (pt p) (pt a) (pt b) (pt c) (pt a')
      (pt b') (pt c') := by
    refine ⟨pto_pt p, pto_pt a, pto_pt b, pto_pt c, pto_pt a', pto_pt b', pto_pt c',
      trivial, trivial, trivial, trivial, trivial, trivial, trivial, ?_⟩
    simp only [ne_eq, Sub.pt.injEq, e1, e2, e3, e1', e2', e3', f1, f2, f3, pt_le_ln,
      Sub.ln.injEq]
    exact ⟨hpa, hpb, hpc, hpa', hpb', hpc', haa, hbb, hcc, hab, hc, hab', hc', ipa3, ipb3, ipc3,
      dab, dac, dbc⟩
  obtain ⟨ℓ, hℓ, -, h1, h2, h3⟩ := h _ _ _ _ _ _ _ hcfg
  obtain ⟨l, rfl⟩ := rec_ln hℓ
  rw [e1, e1', inf_ln_ln dab ix1 ix2] at h1
  rw [e2, e2', inf_ln_ln dac iy1 iy2] at h2
  rw [e3, e3', inf_ln_ln dbc iz1 iz2] at h3
  exact ⟨l, h1, h2, h3⟩

/-! ## El resultado -/

/-- **Ventana-plano sin Desargues, en todo nivel.** Para todo plano proyectivo `Π` y todo modelo
graduado modular `Q` (por ejemplo `Lin ℚ`), y para todo nivel `n ∈ ℤ` (también negativo):

* `Sub Π × Q` cumple el sistema completo de la opción 1 (con `m` siempre);
* hay una ventana `[o, Ω]` con `δ o = n`, `δ Ω = n + 3`, generada por sus puntos;
* si esa ventana cumple Desargues, `Π` cumple Desargues.

Por eso, si `Π` no cumple Desargues, la ventana tampoco. -/
theorem ventana_plano_sin_desargues (Q : Type*) [Lattice Q] [RedModular Q] (n : ℤ) :
    ((Ax1 (Sub Pt Ln × Q) ∧ Ax2O (Sub Pt Ln × Q) ∧ Ax3O (Sub Pt Ln × Q) ∧
        ModularO (Sub Pt Ln × Q) ∧ AxDireccion (Sub Pt Ln × Q)) ∧
      ∀ A B : Sub Pt Ln × Q, EstructuraConglomerado.mExiste A B) ∧
    ∃ o Ω : Sub Pt Ln × Q, RedModular.δr o = n ∧ RedModular.δr Ω = n + 3 ∧ o ≤ Ω ∧
      Generada RedModular.δr o Ω ∧
      (DesarguesV RedModular.δr o Ω → DesarguesInc Pt Ln) := by
  refine ⟨producto_sistema, ?_⟩
  obtain ⟨e, he⟩ := existe_nivel (Q := Q) n
  refine ⟨ι e bot, ι e top, by simp [vr_def, vr, he], by simp [vr_def, vr, he]; ring,
    (ι_le e _ _).2 (by rw [le_def]; simp [le]), (generada_ι e _ _).2 generada_plano, ?_⟩
  intro hD
  exact desargues_inc_de_ventana Pt Ln ((desargues_ι e _ _).1 hD)

/-- Lo mismo con `Q = Lin ℚ`, el modelo lineal (niveles en todo `ℤ`). -/
theorem ventana_plano_sin_desargues_lin (n : ℤ) :
    ∃ o Ω : Sub Pt Ln × Sato.Lin ℚ, RedModular.δr o = n ∧ RedModular.δr Ω = n + 3 ∧ o ≤ Ω ∧
      Generada RedModular.δr o Ω ∧ (DesarguesV RedModular.δr o Ω → DesarguesInc Pt Ln) :=
  (ventana_plano_sin_desargues Pt Ln (Sato.Lin ℚ) n).2

end Dimz.NoDesargues
