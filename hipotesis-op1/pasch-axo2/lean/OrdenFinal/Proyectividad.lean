import OrdenFinal.Rectas

/-!
# Perspectividades y el argumento de los cuadrados

* `proy_pto`, `proy_vuelta`: la proyección `X ↦ (Z ⊔ X) ⊓ m` lleva puntos de `ℓ` a puntos de `m`,
  y proyectar de vuelta desde el mismo centro devuelve el punto.
* `persp_iff`: con AxO1 y AxO2 la perspectividad **conserva y refleja** la separación.
* `proyectividad_iff`: lo mismo para la composición de dos perspectividades `ℓ → m → ℓ`.
* `cuadrado`: si una biyección `g` de una recta conserva y refleja la separación y fija `P, Q`,
  entonces `P, Q` no separan a `X` de `g (g X)`. Es el germen de «los cuadrados son positivos».
-/

set_option linter.unusedSectionVars false

namespace OrdenFinal

open Orden Resto Resto.Valuado

section Persp

variable {α : Type*} [Lattice α] [Valuado α] {o P ℓ m Z : α}

/-- La proyección lleva puntos de `ℓ` a puntos de `m`. -/
theorem proy_pto (hP : Pla o P) (hℓ : Rec o ℓ) (hm : Rec o m) (hℓP : ℓ ≤ P) (hmP : m ≤ P)
    (hZ : Pto o Z) (hZP : Z ≤ P) (hZℓ : ¬ Z ≤ ℓ) (hZm : ¬ Z ≤ m) {X : α} (hX : X ∈ Ptos o ℓ) :
    (Z ⊔ X) ⊓ m ∈ Ptos o m := by
  have hne : Z ≠ X := fun e => hZℓ (e ▸ hX.2)
  have hr := (pto_inf hZ hX.1 hne).2
  have hrP : Z ⊔ X ≤ P := sup_le hZP (hX.2.trans hℓP)
  have hrm : Z ⊔ X ≠ m := fun e => hZm (e ▸ le_sup_left)
  exact ⟨corte hP hr hm hrP hmP hrm, inf_le_right⟩

/-- Proyectar de vuelta desde el mismo centro devuelve el punto. -/
theorem proy_vuelta (hP : Pla o P) (hℓ : Rec o ℓ) (hm : Rec o m) (hℓP : ℓ ≤ P) (hmP : m ≤ P)
    (hZ : Pto o Z) (hZP : Z ≤ P) (hZℓ : ¬ Z ≤ ℓ) (hZm : ¬ Z ≤ m) {X : α} (hX : X ∈ Ptos o ℓ) :
    (Z ⊔ ((Z ⊔ X) ⊓ m)) ⊓ ℓ = X := by
  have hne : Z ≠ X := fun e => hZℓ (e ▸ hX.2)
  have hr := (pto_inf hZ hX.1 hne).2
  have hY := proy_pto hP hℓ hm hℓP hmP hZ hZP hZℓ hZm hX
  have hYZ : Z ≠ (Z ⊔ X) ⊓ m := fun e => hZm (e ▸ inf_le_right)
  have e1 : Z ⊔ ((Z ⊔ X) ⊓ m) = Z ⊔ X :=
    sup_eq_rec hr hZ hY.1 le_sup_left inf_le_left hYZ
  rw [e1]
  exact proy_fija hP hℓ hℓP hZ hZP hZℓ hX.1 hX.2

/-- **Una perspectividad conserva y refleja la separación** (AxO1 y AxO2). -/
theorem persp_iff {S : α → α → α → α → Prop} (h2 : AxO2 S) (hP : Pla o P) (hℓ : Rec o ℓ)
    (hm : Rec o m) (hℓP : ℓ ≤ P) (hmP : m ≤ P) (hZ : Pto o Z) (hZP : Z ≤ P) (hZℓ : ¬ Z ≤ ℓ)
    (hZm : ¬ Z ≤ m) {a b c d : α} (ha : a ∈ Ptos o ℓ) (hb : b ∈ Ptos o ℓ) (hc : c ∈ Ptos o ℓ)
    (hd : d ∈ Ptos o ℓ) :
    SepEn S o ℓ a b c d ↔
      SepEn S o m ((Z ⊔ a) ⊓ m) ((Z ⊔ b) ⊓ m) ((Z ⊔ c) ⊓ m) ((Z ⊔ d) ⊓ m) := by
  constructor
  · exact h2 o P ℓ m Z hP hℓ hm hℓP hmP hZ hZP hZℓ hZm a b c d
  · intro hs
    have := h2 o P m ℓ Z hP hm hℓ hmP hℓP hZ hZP hZm hZℓ _ _ _ _ hs
    rwa [proy_vuelta hP hℓ hm hℓP hmP hZ hZP hZℓ hZm ha,
      proy_vuelta hP hℓ hm hℓP hmP hZ hZP hZℓ hZm hb,
      proy_vuelta hP hℓ hm hℓP hmP hZ hZP hZℓ hZm hc,
      proy_vuelta hP hℓ hm hℓP hmP hZ hZP hZℓ hZm hd] at this

/-- Composición de dos perspectividades `ℓ → m → ℓ` (centros `Z₁` y `Z₂`). -/
def proyec (Z₁ Z₂ m ℓ X : α) : α := (Z₂ ⊔ ((Z₁ ⊔ X) ⊓ m)) ⊓ ℓ

/-- **Una proyectividad `ℓ → m → ℓ` conserva y refleja la separación.** -/
theorem proyectividad_iff {S : α → α → α → α → Prop} {Z₁ Z₂ : α} (h2 : AxO2 S) (hP : Pla o P)
    (hℓ : Rec o ℓ) (hm : Rec o m) (hℓP : ℓ ≤ P) (hmP : m ≤ P) (hZ₁ : Pto o Z₁) (hZ₁P : Z₁ ≤ P)
    (hZ₁ℓ : ¬ Z₁ ≤ ℓ) (hZ₁m : ¬ Z₁ ≤ m) (hZ₂ : Pto o Z₂) (hZ₂P : Z₂ ≤ P) (hZ₂ℓ : ¬ Z₂ ≤ ℓ)
    (hZ₂m : ¬ Z₂ ≤ m) {a b c d : α} (ha : a ∈ Ptos o ℓ) (hb : b ∈ Ptos o ℓ) (hc : c ∈ Ptos o ℓ)
    (hd : d ∈ Ptos o ℓ) :
    SepEn S o ℓ a b c d ↔ SepEn S o ℓ (proyec Z₁ Z₂ m ℓ a) (proyec Z₁ Z₂ m ℓ b)
      (proyec Z₁ Z₂ m ℓ c) (proyec Z₁ Z₂ m ℓ d) := by
  have p := fun {X} (hX : X ∈ Ptos o ℓ) => proy_pto hP hℓ hm hℓP hmP hZ₁ hZ₁P hZ₁ℓ hZ₁m hX
  rw [persp_iff h2 hP hℓ hm hℓP hmP hZ₁ hZ₁P hZ₁ℓ hZ₁m ha hb hc hd,
    persp_iff h2 hP hm hℓ hmP hℓP hZ₂ hZ₂P hZ₂m hZ₂ℓ (p ha) (p hb) (p hc) (p hd)]
  rfl

theorem proyec_pto {Z₁ Z₂ : α} (hP : Pla o P)
    (hℓ : Rec o ℓ) (hm : Rec o m) (hℓP : ℓ ≤ P) (hmP : m ≤ P) (hZ₁ : Pto o Z₁) (hZ₁P : Z₁ ≤ P)
    (hZ₁ℓ : ¬ Z₁ ≤ ℓ) (hZ₁m : ¬ Z₁ ≤ m) (hZ₂ : Pto o Z₂) (hZ₂P : Z₂ ≤ P) (hZ₂ℓ : ¬ Z₂ ≤ ℓ)
    (hZ₂m : ¬ Z₂ ≤ m) {X : α} (hX : X ∈ Ptos o ℓ) : proyec Z₁ Z₂ m ℓ X ∈ Ptos o ℓ :=
  proy_pto hP hm hℓ hmP hℓP hZ₂ hZ₂P hZ₂m hZ₂ℓ (proy_pto hP hℓ hm hℓP hmP hZ₁ hZ₁P hZ₁ℓ hZ₁m hX)

end Persp

/-- **Argumento de los cuadrados.** Si `g` conserva y refleja la separación de la recta `L`, fija
`p` y `q`, y `x, g x, g (g x)` son distintos entre sí y de `p, q`, entonces `p, q` **no** separan
a `x` de `g (g x)`. -/
theorem cuadrado {T : Type*} {L : Set T} {S : T → T → T → T → Prop} (h : Sep L S) (g : T → T)
    {p q x : T} (hg : S p q x (g x) ↔ S (g p) (g q) (g x) (g (g x))) (gp : g p = p)
    (gq : g q = q) (my : g x ∈ L) (hyp : g x ≠ p) (hyq : g x ≠ q) (hyx : g x ≠ x) :
    ¬ S p q x (g (g x)) := by
  rw [gp, gq] at hg
  intro h3
  by_cases h1 : S p q x (g x)
  · exact Sep'.opuestos h h1 (hg.1 h1) h3
  · rcases Sep'.lado h h3 my hyp hyq hyx with h4 | h4
    · exact h1 h4
    · exact h1 (hg.2 h4)

end OrdenFinal
