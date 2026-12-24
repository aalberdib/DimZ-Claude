import Ax3Debil.Cajas
import Hilbert.Puente

/-!
# El grupo I de Hilbert usa del Ax3 solo la parte b), y solo entre niveles consecutivos

Copia de `Hilbert/Estructura.lean` y `Hilbert/Generalizado.lean` del compendio con dos cambios: la
clase **no tiene Ax3.a** y su Ax3.b pide solo `w = δA + 1`. Todas las pruebas (GI1–GI8 y la
existencia de espacios generados en todo nivel) pasan sin otro cambio.

Al final: el puente con `EstructuraConglomerado` (`hilbert_solo_b`) y un modelo que cumple el
grupo I en todo nivel y falla Ax3.a (`cajaMas_hilbert`).
-/

namespace HilbertB

/-- Sistema de la opción 1 (sin el axioma de dirección), en el cociente. -/
class EstructuraB (P : Type*) extends SemilatticeSup P where
  δ : P → ℤ
  δ_lt : ∀ {a b : P}, a < b → δ a < δ b
  arriba : ∀ (a : P) (k : ℤ), δ a ≤ k → ∃ b, a ≤ b ∧ δ b = k
  abajo : ∀ (a : P) (k : ℤ), k ≤ δ a → ∃ b, b ≤ a ∧ δ b = k
  inf_ex : ∀ a b c : P, c ≤ a → c ≤ b → ∃ d, IsGLB {a, b} d
  ax3b : ∀ a b : P, a < b → ∃ d, δ d = δ a + 1 ∧ IsGLB {b, d} a

/-- Ax4 (modular) de la opción 1: `δ(A ⇧ B) + m(A,B) = δA + δB` cuando `m` existe. -/
class ModularO (P : Type*) [EstructuraB P] : Prop where
  modular : ∀ a b d : P, IsGLB {a, b} d →
    EstructuraB.δ (a ⊔ b) + EstructuraB.δ d = EstructuraB.δ a + EstructuraB.δ b

open EstructuraB

variable {P : Type*} [EstructuraB P]

/-! ## Lemas básicos -/

lemma δ_mono {a b : P} (h : a ≤ b) : δ a ≤ δ b := by
  rcases h.lt_or_eq with h | h
  · exact (δ_lt h).le
  · rw [h]

lemma eq_of_le_of_δ {a b : P} (h : a ≤ b) (hd : δ b ≤ δ a) : a = b := by
  rcases h.lt_or_eq with h | h
  · exact absurd (δ_lt h) (not_lt.mpr hd)
  · exact h

lemma lt_of_le_of_δ {a b : P} (h : a ≤ b) (hd : δ a < δ b) : a < b :=
  lt_of_le_of_ne h (by rintro rfl; exact lt_irrefl _ hd)

lemma glb_le_left {x y d : P} (h : IsGLB {x, y} d) : d ≤ x :=
  h.1 (Set.mem_insert _ _)

lemma glb_le_right {x y d : P} (h : IsGLB {x, y} d) : d ≤ y :=
  h.1 (Set.mem_insert_of_mem _ (Set.mem_singleton _))

lemma le_glb {x y d z : P} (h : IsGLB {x, y} d) (hx : z ≤ x) (hy : z ≤ y) : z ≤ d :=
  h.2 (by
    intro w hw
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl
    · exact hx
    · exact hy)

/-! ## Nociones de §7: punto, recta, plano, incidencia -/

/-- Tres objetos están en una recta (objeto de nivel 1 por encima de los tres). -/
def Colineales (a b c : P) : Prop := ∃ r, δ r = 1 ∧ a ≤ r ∧ b ≤ r ∧ c ≤ r

/-- Cuatro objetos están en un plano (objeto de nivel 2 por encima de los cuatro). -/
def Coplanarios (a b c d : P) : Prop := ∃ k, δ k = 2 ∧ a ≤ k ∧ b ≤ k ∧ c ≤ k ∧ d ≤ k

lemma existe_punto (x : P) : ∃ a : P, δ a = 0 := by
  rcases le_total 0 (δ x) with h | h
  · obtain ⟨a, -, ha⟩ := abajo x 0 h
    exact ⟨a, ha⟩
  · obtain ⟨a, -, ha⟩ := arriba x 0 h
    exact ⟨a, ha⟩

/-- Dos puntos distintos tienen supremo de nivel al menos 1. -/
lemma uno_le_δ_sup {a b : P} (ha : δ a = 0) (hb : δ b = 0) (hne : a ≠ b) :
    1 ≤ δ (a ⊔ b) := by
  have hlt : a < a ⊔ b := by
    refine lt_of_le_of_ne le_sup_left (fun h => hne ?_)
    have hba : b ≤ a := calc b ≤ a ⊔ b := le_sup_right
      _ = a := h.symm
    exact (eq_of_le_of_δ hba (by omega)).symm
  have := δ_lt hlt
  omega

/-- Si el supremo de dos objetos tiene nivel mayor que `δ x`, no caben ambos bajo `x`. -/
lemma no_ambos_bajo {a c x : P} (h : δ x < δ (a ⊔ c)) : ¬ (a ≤ x ∧ c ≤ x) := by
  rintro ⟨hax, hcx⟩
  have := δ_mono (sup_le hax hcx)
  omega

end HilbertB

namespace HilbertB

open EstructuraB

variable {P : Type*} [EstructuraB P]

/-! ## Puntos, rectas, planos y espacios sobre un fondo -/

/-- `p` es un punto sobre el fondo `o`. -/
def Punto (o p : P) : Prop := o ≤ p ∧ δ p = δ o + 1

/-- `r` es una recta sobre el fondo `o`. -/
def Recta (o r : P) : Prop := o ≤ r ∧ δ r = δ o + 2

/-- `π` es un plano sobre el fondo `o`. -/
def Plano (o π : P) : Prop := o ≤ π ∧ δ π = δ o + 3

/-- `Ω` es un espacio de dimensión `n` sobre el fondo `o` (la ventana `[o, Ω]`). -/
def EspacioN (o : P) (n : ℕ) (Ω : P) : Prop := o ≤ Ω ∧ δ Ω = δ o + n + 1

/-- Tres puntos sobre `o` están en una recta sobre `o`. -/
def ColSobre (o p q s : P) : Prop := ∃ r, Recta o r ∧ p ≤ r ∧ q ≤ r ∧ s ≤ r

/-- Cuatro puntos sobre `o` están en un plano sobre `o`. -/
def CopSobre (o p q s t : P) : Prop := ∃ π, Plano o π ∧ p ≤ π ∧ q ≤ π ∧ s ≤ π ∧ t ≤ π

/-- La ventana `[o, x]` es **generada por sus puntos**: todo `y` de la ventana distinto de `x`
deja fuera algún punto de la ventana. -/
def Separa (o x : P) : Prop :=
  ∀ y, o ≤ y → y ≤ x → y ≠ x → ∃ q, Punto o q ∧ q ≤ x ∧ ¬ q ≤ y

/-! ## Lemas de nivel -/

/-- Si `p` es un punto sobre `o` fuera de `x ≥ o`, el ínfimo de `x` y `p` es `o`. -/
theorem glb_punto {o p x g : P} (hp : Punto o p) (hox : o ≤ x) (hpx : ¬ p ≤ x)
    (hg : IsGLB {x, p} g) : g = o := by
  have hog : o ≤ g := le_glb hg hox hp.1
  have hgp : g ≤ p := glb_le_right hg
  have hne : g ≠ p := by
    rintro rfl
    exact hpx (glb_le_left hg)
  have hlt : δ g < δ p := δ_lt (lt_of_le_of_ne hgp hne)
  have hmo := δ_mono hog
  exact (eq_of_le_of_δ hog (by rw [hp.2] at hlt; omega)).symm

/-- **Nivel de la unión con un punto nuevo** (Ax4): `δ(x ⇧ p) = δx + 1`. -/
theorem δ_sup_punto [ModularO P] {o p x : P} (hp : Punto o p) (hox : o ≤ x)
    (hpx : ¬ p ≤ x) : δ (x ⊔ p) = δ x + 1 := by
  obtain ⟨g, hg⟩ := inf_ex x p o hox hp.1
  have hgo := glb_punto hp hox hpx hg
  have hm := ModularO.modular x p g hg
  rw [hgo, hp.2] at hm
  omega

theorem punto_ne_le {o p q : P} (hp : Punto o p) (hq : Punto o q) (hne : p ≠ q) : ¬ q ≤ p :=
  fun h => hne (eq_of_le_of_δ h (by rw [hp.2, hq.2])).symm

/-! ## GI1–GI5: valen sobre cualquier fondo -/

/-- **GI1** (existencia). Dos puntos distintos sobre `o` están en la recta `p ⇧ q` sobre `o`. -/
theorem GI1 [ModularO P] {o p q : P} (hp : Punto o p) (hq : Punto o q) (hne : p ≠ q) :
    Recta o (p ⊔ q) ∧ p ≤ p ⊔ q ∧ q ≤ p ⊔ q := by
  refine ⟨⟨hp.1.trans le_sup_left, ?_⟩, le_sup_left, le_sup_right⟩
  rw [δ_sup_punto hq hp.1 (punto_ne_le hp hq hne), hp.2]
  ring

/-- **GI2** (unicidad). Una recta sobre `o` que contiene dos puntos distintos es `p ⇧ q`. -/
theorem GI2 [ModularO P] {o p q r : P} (hp : Punto o p) (hq : Punto o q) (hne : p ≠ q)
    (hr : Recta o r) (hpr : p ≤ r) (hqr : q ≤ r) : r = p ⊔ q :=
  (eq_of_le_of_δ (sup_le hpr hqr) (by rw [(GI1 hp hq hne).1.2, hr.2])).symm

/-- Tres puntos no colineales sobre `o` son distintos dos a dos (basta `p ≠ q`). -/
theorem ne_of_noCol [ModularO P] {o p q s : P} (hp : Punto o p) (hs : Punto o s)
    (h : ¬ ColSobre o p q s) : p ≠ q := by
  rintro rfl
  by_cases hps : p = s
  · subst hps
    obtain ⟨b, hpb, hb⟩ := arriba p (δ p + 1) (by omega)
    exact h ⟨b, ⟨hp.1.trans hpb, by rw [hb, hp.2]; ring⟩, hpb, hpb, hpb⟩
  · obtain ⟨hr, h1, h2⟩ := GI1 hp hs hps
    exact h ⟨p ⊔ s, hr, h1, h1, h2⟩

/-- **GI3** (existencia). Tres puntos no colineales sobre `o` están en el plano `p ⇧ q ⇧ s`. -/
theorem GI3 [ModularO P] {o p q s : P} (hp : Punto o p) (hq : Punto o q) (hs : Punto o s)
    (h : ¬ ColSobre o p q s) :
    Plano o (p ⊔ q ⊔ s) ∧ p ≤ p ⊔ q ⊔ s ∧ q ≤ p ⊔ q ⊔ s ∧ s ≤ p ⊔ q ⊔ s := by
  have hne := ne_of_noCol hp hs h
  obtain ⟨hr, h1, h2⟩ := GI1 hp hq hne
  have hsr : ¬ s ≤ p ⊔ q := fun hs' => h ⟨p ⊔ q, hr, h1, h2, hs'⟩
  refine ⟨⟨hr.1.trans le_sup_left, ?_⟩, h1.trans le_sup_left, h2.trans le_sup_left,
    le_sup_right⟩
  rw [δ_sup_punto hs hr.1 hsr, hr.2]
  ring

/-- **GI4** (unicidad). Un plano sobre `o` con tres puntos no colineales es `p ⇧ q ⇧ s`. -/
theorem GI4 [ModularO P] {o p q s π : P} (hp : Punto o p) (hq : Punto o q) (hs : Punto o s)
    (h : ¬ ColSobre o p q s) (hπ : Plano o π) (hpπ : p ≤ π) (hqπ : q ≤ π) (hsπ : s ≤ π) :
    π = p ⊔ q ⊔ s :=
  (eq_of_le_of_δ (sup_le (sup_le hpπ hqπ) hsπ) (by rw [(GI3 hp hq hs h).1.2, hπ.2])).symm

/-- **GI5.** Si dos puntos distintos de una recta están en un plano, la recta está en el plano. -/
theorem GI5 [ModularO P] {o p q r π : P} (hp : Punto o p) (hq : Punto o q) (hne : p ≠ q)
    (hr : Recta o r) (hpr : p ≤ r) (hqr : q ≤ r) (hpπ : p ≤ π) (hqπ : q ≤ π) : r ≤ π := by
  rw [GI2 hp hq hne hr hpr hqr]
  exact sup_le hpπ hqπ

/-! ## GI6 en forma de recta: vale en todo espacio de dimensión 3 -/

/-- **GI6 (forma de recta).** En un espacio de dimensión 3 sobre `o`, dos planos distintos con
un punto común comparten una recta sobre `o` que contiene ese punto. -/
theorem GI6_recta [ModularO P] {o Ω π σ p : P} (hΩ : EspacioN o 3 Ω) (hπ : Plano o π)
    (hσ : Plano o σ) (hπΩ : π ≤ Ω) (hσΩ : σ ≤ Ω) (hne : π ≠ σ) (hpπ : p ≤ π) (hpσ : p ≤ σ) :
    ∃ r, Recta o r ∧ r ≤ π ∧ r ≤ σ ∧ p ≤ r := by
  obtain ⟨g, hg⟩ := inf_ex π σ o hπ.1 hσ.1
  have hm := ModularO.modular π σ g hg
  have hσπ : ¬ σ ≤ π := fun h => hne (eq_of_le_of_δ h (by rw [hπ.2, hσ.2])).symm
  have hlt : π < π ⊔ σ := lt_of_le_of_ne le_sup_left (fun h => hσπ (h ▸ le_sup_right))
  have h1 := δ_lt hlt
  have h2 := δ_mono (sup_le hπΩ hσΩ)
  rw [hΩ.2] at h2
  rw [hπ.2] at h1
  have hsup : δ (π ⊔ σ) = δ o + 4 := by push_cast at h2; omega
  rw [hsup, hπ.2, hσ.2] at hm
  exact ⟨g, ⟨le_glb hg hπ.1 hσ.1, by omega⟩, glb_le_left hg, glb_le_right hg,
    le_glb hg hpπ hpσ⟩

/-! ## Ventanas generadas -/

theorem separa_fondo (o : P) : Separa o o := by
  intro y hoy hyo hne
  exact absurd (le_antisymm hyo hoy) hne

theorem separa_punto {o p : P} (hp : Punto o p) : Separa o p := by
  intro y _ hyp hne
  refine ⟨p, hp, le_rfl, fun h => hne (le_antisymm hyp h)⟩

/-- Agregar un punto a una ventana generada da una ventana generada. -/
theorem separa_sup {o a b : P} (ha : Separa o a) (hoa : o ≤ a) (hb : Punto o b) :
    Separa o (a ⊔ b) := by
  intro y hoy hy hne
  by_cases hby : b ≤ y
  · have hay : ¬ a ≤ y := fun hay => hne (le_antisymm hy (sup_le hay hby))
    obtain ⟨g, hg⟩ := inf_ex y a o hoy hoa
    have hga : g ≤ a := glb_le_right hg
    have hgne : g ≠ a := by
      rintro rfl
      exact hay (glb_le_left hg)
    obtain ⟨q, hq, hqa, hqg⟩ := ha g (le_glb hg hoy hoa) hga hgne
    exact ⟨q, hq, hqa.trans le_sup_left, fun hqy => hqg (le_glb hg hqy hqa)⟩
  · exact ⟨b, hb, le_sup_right, hby⟩

/-- **Herencia.** Si `[o, Ω]` es generada, toda subventana `[o, x]` es generada (usa Ax4). -/
theorem sep_hered_aux [ModularO P] {o Ω : P} (hΩ : Separa o Ω) :
    ∀ n : ℕ, ∀ x, o ≤ x → x ≤ Ω → δ Ω - δ x = n → Separa o x := by
  intro n
  induction n with
  | zero =>
    intro x _ hxΩ hn
    have : x = Ω := eq_of_le_of_δ hxΩ (by push_cast at hn; omega)
    subst this
    exact hΩ
  | succ n ih =>
    intro x hox hxΩ hn y hoy hyx hyne
    have hxne : x ≠ Ω := by
      rintro rfl
      push_cast at hn
      omega
    obtain ⟨r, hr, hrΩ, hrx⟩ := hΩ x hox hxΩ hxne
    have hδx' : δ (x ⊔ r) = δ x + 1 := δ_sup_punto hr hox hrx
    have hsep' := ih (x ⊔ r) (hox.trans le_sup_left) (sup_le hxΩ hrΩ)
      (by push_cast at hn; omega)
    have hry : ¬ r ≤ y := fun h => hrx (h.trans hyx)
    have hδy' : δ (y ⊔ r) = δ y + 1 := δ_sup_punto hr hoy hry
    have hylt : δ y < δ x := δ_lt (lt_of_le_of_ne hyx hyne)
    have hy'ne : y ⊔ r ≠ x ⊔ r := by
      intro h
      have := congrArg δ h
      omega
    obtain ⟨q, hq, hqx', hqy'⟩ :=
      hsep' (y ⊔ r) (hoy.trans le_sup_left) (sup_le_sup_right hyx r) hy'ne
    have hqy : ¬ q ≤ y := fun h => hqy' (h.trans le_sup_left)
    by_cases hqx : q ≤ x
    · exact ⟨q, hq, hqx, hqy⟩
    · have hqr : q ≠ r := by
        rintro rfl
        exact hqy' le_sup_right
      have hrq : ¬ r ≤ q := punto_ne_le hq hr hqr
      have hδl : δ (q ⊔ r) = δ o + 2 := by
        rw [δ_sup_punto hr hq.1 hrq, hq.2]
        ring
      have hlx : (q ⊔ r) ⊔ x = x ⊔ r :=
        le_antisymm (sup_le (sup_le hqx' le_sup_right) le_sup_left)
          (sup_le le_sup_right (le_sup_right.trans le_sup_left))
      obtain ⟨g, hg⟩ := inf_ex (q ⊔ r) x o (hq.1.trans le_sup_left) hox
      have hmod := ModularO.modular (q ⊔ r) x g hg
      rw [hlx, hδx', hδl] at hmod
      have hog : o ≤ g := le_glb hg (hq.1.trans le_sup_left) hox
      have hgP : Punto o g := ⟨hog, by omega⟩
      refine ⟨g, hgP, glb_le_right hg, ?_⟩
      intro hgy
      have hrg : ¬ r ≤ g := fun h => hrx (h.trans (glb_le_right hg))
      have hgr_le : g ⊔ r ≤ q ⊔ r := sup_le (glb_le_left hg) le_sup_right
      have hδgr : δ (g ⊔ r) = δ o + 2 := by
        rw [δ_sup_punto hr hog hrg, hgP.2]
        ring
      have heq : g ⊔ r = q ⊔ r := eq_of_le_of_δ hgr_le (by omega)
      apply hqy'
      calc q ≤ q ⊔ r := le_sup_left
        _ = g ⊔ r := heq.symm
        _ ≤ y ⊔ r := sup_le_sup_right hgy r

theorem sep_hered [ModularO P] {o Ω x : P} (hΩ : Separa o Ω) (hox : o ≤ x) (hxΩ : x ≤ Ω) :
    Separa o x := by
  have h := δ_mono hxΩ
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 h)
  exact sep_hered_aux hΩ n x hox hxΩ hn

/-! ## GI7, GI6 clásico y GI8 en espacios generados -/

/-- **GI7 (rectas).** En una ventana generada, toda recta tiene dos puntos distintos. -/
theorem GI7_recta [ModularO P] {o Ω r : P} (hΩ : Separa o Ω) (hr : Recta o r) (hrΩ : r ≤ Ω) :
    ∃ p q, Punto o p ∧ Punto o q ∧ p ≠ q ∧ p ≤ r ∧ q ≤ r := by
  have hs := sep_hered hΩ hr.1 hrΩ
  obtain ⟨p, hp, hpr, -⟩ := hs o le_rfl hr.1 (by rintro rfl; have := hr.2; omega)
  obtain ⟨q, hq, hqr, hqp⟩ := hs p hp.1 hpr (by rintro rfl; have := hr.2; have := hp.2; omega)
  exact ⟨p, q, hp, hq, fun h => hqp (h ▸ le_rfl), hpr, hqr⟩

/-- **GI7 (planos).** En una ventana generada, todo plano tiene tres puntos no colineales. -/
theorem GI7_plano [ModularO P] {o Ω π : P} (hΩ : Separa o Ω) (hπ : Plano o π) (hπΩ : π ≤ Ω) :
    ∃ p q s, Punto o p ∧ Punto o q ∧ Punto o s ∧ ¬ ColSobre o p q s ∧
      p ≤ π ∧ q ≤ π ∧ s ≤ π := by
  have hs := sep_hered hΩ hπ.1 hπΩ
  obtain ⟨p, hp, hpπ, -⟩ := hs o le_rfl hπ.1 (by rintro rfl; have := hπ.2; omega)
  obtain ⟨q, hq, hqπ, hqp⟩ :=
    hs p hp.1 hpπ (by rintro rfl; have := hπ.2; have := hp.2; omega)
  have hne : p ≠ q := fun h => hqp (h ▸ le_rfl)
  obtain ⟨hr, h1, h2⟩ := GI1 hp hq hne
  obtain ⟨s, hsP, hsπ, hsr⟩ := hs (p ⊔ q) hr.1 (sup_le hpπ hqπ)
    (by intro h; have := congrArg δ h; rw [hr.2, hπ.2] at this; omega)
  refine ⟨p, q, s, hp, hq, hsP, ?_, hpπ, hqπ, hsπ⟩
  rintro ⟨r, hr', hpr, hqr, hsr'⟩
  rw [GI2 hp hq hne hr' hpr hqr] at hsr'
  exact hsr hsr'

/-- **GI6 (clásico).** En un espacio generado de dimensión 3, dos planos distintos con un punto
común tienen otro punto común. -/
theorem GI6 [ModularO P] {o Ω π σ p : P} (hΩ : EspacioN o 3 Ω) (hsep : Separa o Ω)
    (hπ : Plano o π) (hσ : Plano o σ) (hπΩ : π ≤ Ω) (hσΩ : σ ≤ Ω) (hne : π ≠ σ)
    (hp : Punto o p) (hpπ : p ≤ π) (hpσ : p ≤ σ) :
    ∃ q, Punto o q ∧ q ≠ p ∧ q ≤ π ∧ q ≤ σ := by
  obtain ⟨r, hr, hrπ, hrσ, hpr⟩ := GI6_recta hΩ hπ hσ hπΩ hσΩ hne hpπ hpσ
  have hs := sep_hered hsep hr.1 (hrπ.trans hπΩ)
  obtain ⟨q, hq, hqr, hqp⟩ := hs p hp.1 hpr (by rintro rfl; have := hr.2; have := hp.2; omega)
  exact ⟨q, hq, fun h => hqp (h ▸ le_rfl), hqr.trans hrπ, hqr.trans hrσ⟩

/-- **GI8.** Un espacio generado de dimensión 3 tiene cuatro puntos no coplanares. -/
theorem GI8 [ModularO P] {o Ω : P} (hΩ : EspacioN o 3 Ω) (hsep : Separa o Ω) :
    ∃ p q s t, Punto o p ∧ Punto o q ∧ Punto o s ∧ Punto o t ∧ ¬ CopSobre o p q s t ∧
      p ≤ Ω ∧ q ≤ Ω ∧ s ≤ Ω ∧ t ≤ Ω := by
  obtain ⟨p, hp, hpΩ, -⟩ := hsep o le_rfl hΩ.1 (by rintro rfl; have := hΩ.2; omega)
  obtain ⟨q, hq, hqΩ, hqp⟩ :=
    hsep p hp.1 hpΩ (by rintro rfl; have := hΩ.2; have := hp.2; push_cast at *; omega)
  have hne : p ≠ q := fun h => hqp (h ▸ le_rfl)
  obtain ⟨hr, h1, h2⟩ := GI1 hp hq hne
  obtain ⟨s, hs, hsΩ, hsr⟩ := hsep (p ⊔ q) hr.1 (sup_le hpΩ hqΩ)
    (by intro h; have := congrArg δ h; rw [hr.2, hΩ.2] at this; push_cast at this; omega)
  have hnc : ¬ ColSobre o p q s := by
    rintro ⟨r, hr', hpr, hqr, hsr'⟩
    rw [GI2 hp hq hne hr' hpr hqr] at hsr'
    exact hsr hsr'
  obtain ⟨hπ, -, -, -⟩ := GI3 hp hq hs hnc
  obtain ⟨t, ht, htΩ, htπ⟩ := hsep (p ⊔ q ⊔ s) hπ.1 (sup_le (sup_le hpΩ hqΩ) hsΩ)
    (by intro h; have := congrArg δ h; rw [hπ.2, hΩ.2] at this; push_cast at this; omega)
  refine ⟨p, q, s, t, hp, hq, hs, ht, ?_, hpΩ, hqΩ, hsΩ, htΩ⟩
  rintro ⟨π, hπ', hpπ, hqπ, hsπ, htπ'⟩
  rw [GI4 hp hq hs hnc hπ' hpπ hqπ hsπ] at htπ'
  exact htπ htπ'

/-! ## Existencia de espacios generados de toda dimensión sobre todo fondo (Ax3.b) -/

/-- **Existencia (por Ax3.b).** Sobre cualquier fondo `o`, de cualquier nivel, hay un espacio
generado de cada dimensión `n`, junto con `n + 1` puntos que lo generan. -/
theorem existe_espacio [ModularO P] (o : P) (n : ℕ) :
    ∃ Ω, EspacioN o n Ω ∧ Separa o Ω := by
  -- Primero: ventanas generadas de altura `k` (nivel `δ o + k`).
  have key : ∀ k : ℕ, ∃ Ω, o ≤ Ω ∧ δ Ω = δ o + k ∧ Separa o Ω := by
    intro k
    induction k with
    | zero => exact ⟨o, le_rfl, by simp, separa_fondo o⟩
    | succ k ih =>
      obtain ⟨Ω, hoΩ, hδ, hsep⟩ := ih
      -- un punto nuevo sobre `o` fuera de `Ω`
      have hnuevo : ∃ p, Punto o p ∧ ¬ p ≤ Ω := by
        rcases hoΩ.lt_or_eq with hlt | heq
        · obtain ⟨d, hd, hglb⟩ := ax3b o Ω hlt
          refine ⟨d, ⟨glb_le_right hglb, hd⟩, fun hdΩ => ?_⟩
          have : IsGLB {Ω, d} d := by
            refine ⟨?_, fun c hc => hc (Set.mem_insert_of_mem _ rfl)⟩
            rintro x (rfl | rfl)
            · exact hdΩ
            · exact le_rfl
          have := hglb.unique this
          rw [← this] at hd
          omega
        · subst heq
          obtain ⟨p, hop, hp⟩ := arriba o (δ o + 1) (by omega)
          refine ⟨p, ⟨hop, hp⟩, fun h => ?_⟩
          have := δ_mono h
          omega
      obtain ⟨p, hp, hpΩ⟩ := hnuevo
      refine ⟨Ω ⊔ p, hoΩ.trans le_sup_left, ?_, separa_sup hsep hoΩ hp⟩
      rw [δ_sup_punto hp hoΩ hpΩ, hδ]
      push_cast
      ring
  obtain ⟨Ω, h1, h2, h3⟩ := key (n + 1)
  exact ⟨Ω, ⟨h1, by rw [h2]; push_cast; ring⟩, h3⟩

/-- **Todos los niveles.** Para cada entero `d` hay un fondo de nivel `d`. Junto con
`existe_espacio`, hay espacios de Hilbert con puntos de cualquier nivel entero. -/
theorem existe_fondo [Nonempty P] (d : ℤ) : ∃ o : P, δ o = d := by
  obtain ⟨a⟩ := ‹Nonempty P›
  rcases le_total (δ a) d with h | h
  · obtain ⟨b, -, hb⟩ := arriba a d h
    exact ⟨b, hb⟩
  · obtain ⟨b, -, hb⟩ := abajo a d h
    exact ⟨b, hb⟩

/-- **Grupo I completo en todo nivel.** Para todo entero `d` hay un fondo `o` de nivel `d` y un
espacio generado `Ω` de dimensión 3 sobre `o` donde valen GI1–GI8 (los enunciados de arriba
aplicados a `o` y `Ω`). -/
theorem espacio_hilbert_en_todo_nivel [ModularO P] [Nonempty P] (d : ℤ) :
    ∃ o Ω : P, δ o = d ∧ EspacioN o 3 Ω ∧ Separa o Ω := by
  obtain ⟨o, ho⟩ := existe_fondo (P := P) d
  obtain ⟨Ω, hΩ, hs⟩ := existe_espacio o 3
  exact ⟨o, Ω, ho, hΩ, hs⟩

end HilbertB


/-! ## Puente -/

namespace HilbertB

open Dimz Dimz.Conglomerado Dimz.EstructuraConglomerado Hilbert.Puente

set_option warn.classDefReducibility false in
attribute [local instance] EstructuraConglomerado.congSetoid

/-- El cociente de una estructura con Ax2 y Ax3.b entre niveles consecutivos. -/
@[reducible] noncomputable def estructuraB (𝒞 : Type*) [EstructuraConglomerado 𝒞] [Ax2O 𝒞]
    (h : Ax3bUno 𝒞) : EstructuraB (ClaseO 𝒞) where
  __ := semilatticeSup
  δ := δC
  δ_lt := δ_lt_cociente
  arriba a k hk := by
    induction a using Quotient.inductionOn with
    | h A =>
      obtain ⟨B, hB, hAB⟩ := prop16a A hk
      exact ⟨⟦B⟧, hAB, hB⟩
  abajo a k hk := by
    induction a using Quotient.inductionOn with
    | h A =>
      obtain ⟨C, hC, hCA⟩ := prop16b A hk
      exact ⟨⟦C⟧, hCA, hC⟩
  inf_ex a b c hca hcb := by
    induction a using Quotient.inductionOn with
    | h A =>
    induction b using Quotient.inductionOn with
    | h B =>
    induction c using Quotient.inductionOn with
    | h C =>
      exact ⟨_, isGLB_abajo (prop22c hca hcb)⟩
  ax3b a b hab := by
    induction a using Quotient.inductionOn with
    | h A =>
    induction b using Quotient.inductionOn with
    | h B =>
      obtain ⟨D, hD, hAD, hX⟩ := h A B (δ_lt_cociente hab) hab.le
      refine ⟨⟦D⟧, hD, ?_, ?_⟩
      · rintro x (rfl | rfl)
        · exact hab.le
        · exact hAD
      · intro x hx
        have h1 := hx (Set.mem_insert _ _)
        have h2 := hx (Set.mem_insert_of_mem _ (Set.mem_singleton _))
        induction x using Quotient.inductionOn with
        | h X => exact hX X h1 h2

/-- **Grupo I de Hilbert con Ax2, Ax4 y Ax3.b entre niveles consecutivos** (sin Ax3.a ni Ax5):
para todo entero `d` hay un fondo de nivel `d` y un espacio generado de dimensión 3 sobre él. -/
theorem hilbert_solo_b {𝒞 : Type*} [EstructuraConglomerado 𝒞] [Nonempty 𝒞] [Ax2O 𝒞]
    [Dimz.EstructuraConglomerado.ModularO 𝒞] (h : Ax3bUno 𝒞) (d : ℤ) :
    letI := estructuraB 𝒞 h
    ∃ o Ω : ClaseO 𝒞, EstructuraB.δ o = d ∧ EspacioN o 3 Ω ∧ Separa o Ω := by
  letI := estructuraB 𝒞 h
  have : ModularO (ClaseO 𝒞) := ⟨fun a b d hd => by
    induction a using Quotient.inductionOn with
    | h A =>
    induction b using Quotient.inductionOn with
    | h B =>
      have hm : mExiste A B := by
        induction d using Quotient.inductionOn with
        | h D => exact prop22c (hd.1 (Set.mem_insert _ _)) (hd.1 (Set.mem_insert_of_mem _ rfl))
      have hdeq : d = ⟦A ⇩ B⟧ := hd.unique (isGLB_abajo hm)
      subst hdeq
      show δ (A ⇧ B) + δ (A ⇩ B) = δ A + δ B
      rw [(arriba_specO A B).1, (abajo_specO hm).1, EstructuraConglomerado.ModularO.modular A B hm]
      ring⟩
  have : Nonempty (ClaseO 𝒞) := ⟨⟦Classical.arbitrary 𝒞⟧⟩
  exact espacio_hilbert_en_todo_nivel d

/-- `CajaMas k` cumple el grupo I de Hilbert en todo nivel y falla Ax3.a. -/
theorem cajaMas_hilbert (k : ℕ) (d : ℤ) : ¬ Ax3aUno (CajaMas k) ∧ ∃ h : Ax3bUno (CajaMas k),
    letI := estructuraB (CajaMas k) h
    ∃ o Ω : ClaseO (CajaMas k), EstructuraB.δ o = d ∧ EspacioN o 3 Ω ∧ Separa o Ω := by
  have h : Ax3bUno (CajaMas k) := fun A B hlt hAB => cajaMas_b k A B hlt hAB _ (by omega)
  have : Nonempty (CajaMas k) := OrdenGrad.ne
  exact ⟨cajaMas_falla k, h, hilbert_solo_b h d⟩

end HilbertB
