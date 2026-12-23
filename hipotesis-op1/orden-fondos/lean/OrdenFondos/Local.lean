import OrdenFinal.Proyectividad

/-!
# (O1) y (O2) son condiciones locales: se piden en cada fondo por separado

Marco: retículo con valuación, fondos de cualquier nivel `v o ∈ ℤ`.

* `O1Fondo`, `O2Fondo`: (O1) y (O2) sobre un solo fondo. `axO1_iff`, `axO2_iff`.
* `porFondo T`: la relación que sobre cada fondo `o` usa la relación `T o`.
* `sepEn_porFondo`: dos puntos distintos determinan su fondo, así que sobre `o` solo se ve `T o`.
* `compatible_porFondo`: **si cada `T o` es compatible sobre su propio fondo `o`, `porFondo T` es
  una separación compatible.** Las elecciones en fondos distintos no interfieren.
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace OrdenFondos

open Orden OrdenFinal Resto Resto.Valuado

variable {α : Type*} [Lattice α] [Valuado α]

/-- (O1) sobre el fondo `o`. -/
def O1Fondo (S : α → α → α → α → Prop) (o : α) : Prop :=
  ∀ ℓ : α, Rec o ℓ → Sep (Ptos o ℓ) (SepEn S o ℓ)

/-- (O2) sobre el fondo `o`. -/
def O2Fondo (S : α → α → α → α → Prop) (o : α) : Prop :=
  ∀ P ℓ m Z : α, Pla o P → Rec o ℓ → Rec o m → ℓ ≤ P → m ≤ P → Pto o Z → Z ≤ P → ¬ Z ≤ ℓ →
    ¬ Z ≤ m → ∀ a b c d, SepEn S o ℓ a b c d →
      SepEn S o m ((Z ⊔ a) ⊓ m) ((Z ⊔ b) ⊓ m) ((Z ⊔ c) ⊓ m) ((Z ⊔ d) ⊓ m)

theorem axO1_iff {S : α → α → α → α → Prop} : AxO1 S ↔ ∀ o, O1Fondo S o := Iff.rfl

theorem axO2_iff {S : α → α → α → α → Prop} : AxO2 S ↔ ∀ o, O2Fondo S o := Iff.rfl

/-- La relación que sobre cada fondo `o` usa `T o`. -/
def porFondo (T : α → α → α → α → α → Prop) (a b c d : α) : Prop :=
  ∃ o, Pto o a ∧ Pto o b ∧ a ≠ b ∧ T o a b c d

/-- **Sobre el fondo `o`, `porFondo T` es `T o`** (en pares distintos). -/
theorem sepEn_porFondo {T : α → α → α → α → α → Prop} {o ℓ a b c d : α} :
    SepEn (porFondo T) o ℓ a b c d ↔ a ≠ b ∧ SepEn (T o) o ℓ a b c d := by
  constructor
  · rintro ⟨⟨o', ha', hb', hne, ht⟩, ha, hb, hc, hd⟩
    have : o' = o := (pto_inf ha' hb' hne).1.symm.trans (pto_inf ha.1 hb.1 hne).1
    subst this
    exact ⟨hne, ht, ha, hb, hc, hd⟩
  · rintro ⟨hne, ht, ha, hb, hc, hd⟩
    exact ⟨⟨o, ha.1, hb.1, hne, ht⟩, ha, hb, hc, hd⟩

/-- Si `T o` cumple (O1) sobre `o`, la condición `a ≠ b` sobra. -/
theorem sepEn_porFondo_eq {T : α → α → α → α → α → Prop} {o ℓ : α} (h : O1Fondo (T o) o)
    (hℓ : Rec o ℓ) : SepEn (porFondo T) o ℓ = SepEn (T o) o ℓ := by
  funext a b c d
  exact propext ⟨fun hs => (sepEn_porFondo.1 hs).2,
    fun hs => sepEn_porFondo.2 ⟨((h ℓ hℓ).dist hs).1, hs⟩⟩

/-- **Las condiciones (O1) y (O2) no relacionan fondos distintos**: cualquier familia de
separaciones, una por fondo y cada una compatible sobre el suyo, da una separación compatible. -/
theorem compatible_porFondo {T : α → α → α → α → α → Prop} (h1 : ∀ o, O1Fondo (T o) o)
    (h2 : ∀ o, O2Fondo (T o) o) : AxO1 (porFondo T) ∧ AxO2 (porFondo T) := by
  constructor
  · intro o ℓ hℓ
    rw [sepEn_porFondo_eq (h1 o) hℓ]; exact h1 o ℓ hℓ
  · intro o P ℓ m Z hP hℓ hm hℓP hmP hZ hZP hZℓ hZm a b c d hs
    rw [sepEn_porFondo_eq (h1 o) hℓ] at hs
    rw [sepEn_porFondo_eq (h1 o) hm]
    exact h2 o P ℓ m Z hP hℓ hm hℓP hmP hZ hZP hZℓ hZm a b c d hs

/-- Mezcla de una familia de separaciones compatibles con una elección `σ` por fondo. -/
def mezcla {ι : Type*} (S : ι → α → α → α → α → Prop) (σ : α → ι) : α → α → α → α → Prop :=
  porFondo fun o => S (σ o)

/-- **Toda elección, fondo por fondo, entre separaciones compatibles es compatible.** -/
theorem mezcla_compatible {ι : Type*} {S : ι → α → α → α → α → Prop} (h1 : ∀ i, AxO1 (S i))
    (h2 : ∀ i, AxO2 (S i)) (σ : α → ι) : AxO1 (mezcla S σ) ∧ AxO2 (mezcla S σ) :=
  compatible_porFondo (fun o => h1 (σ o) o) (fun o => h2 (σ o) o)

theorem sepEn_mezcla {ι : Type*} {S : ι → α → α → α → α → Prop} (h1 : ∀ i, AxO1 (S i))
    (σ : α → ι) {o ℓ : α} (hℓ : Rec o ℓ) : SepEn (mezcla S σ) o ℓ = SepEn (S (σ o)) o ℓ :=
  sepEn_porFondo_eq (T := fun o => S (σ o)) (h1 (σ o) o) hℓ

end OrdenFondos
