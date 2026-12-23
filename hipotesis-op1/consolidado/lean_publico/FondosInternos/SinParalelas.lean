import FondosInternos.Envolvente

/-!
# Sin paralelas, el modelo es su propia envolvente modular

Si toda pareja tiene `m` (modelo sin paralelas), el cociente `𝒞/≅` con `⇧` y `⇩` es un retículo,
el nivel es una valuación modular estrictamente monótona (Ax4) y la proyección lee `u`, el nivel y
`⇧`. Por lo tanto (`trianguloCerrado_sin_paralelas`) **todo modelo del sistema sin paralelas
tiene la propiedad del triángulo**. Se usan Ax2 y Ax4; el resultado vale en todo nivel.
-/

set_option linter.style.show false
set_option linter.deprecated false
set_option linter.style.longLine false
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false

namespace Dimz

open Conglomerado EstructuraConglomerado

namespace EstructuraConglomerado

namespace SinParalelas

variable {𝒞 : Type*} [EstructuraConglomerado 𝒞]

/-- El cociente por la congruencia. -/
def Q (𝒞 : Type*) [EstructuraConglomerado 𝒞] : Type _ := Quotient (congSetoid (𝒞 := 𝒞))

/-- `u` es compatible con la congruencia. -/
theorem u_cong {A A' B B' : 𝒞} (hA : A ≅ₜ A') (hB : B ≅ₜ B') : A ≤ᵤ B ↔ A' ≤ᵤ B' := by
  constructor
  · intro h; exact prop15c (prop13b hA.symm) (prop14b h hB)
  · intro h; exact prop15c (prop13b hA) (prop14b h hB.symm)

theorem delta_cong {A B : 𝒞} (h : A ≅ₜ B) : δ A = δ B := (prop13c.2 h).1

instance : LE (Q 𝒞) where
  le := Quotient.lift₂ (fun A B : 𝒞 => A ≤ᵤ B) fun _ _ _ _ h1 h2 => propext (u_cong h1 h2)

theorem mk_le {A B : 𝒞} : (Quotient.mk _ A : Q 𝒞) ≤ Quotient.mk _ B ↔ A ≤ᵤ B := Iff.rfl

instance : PartialOrder (Q 𝒞) where
  le_refl := by
    rintro ⟨A⟩
    exact prop15a A
  le_trans := by
    rintro ⟨A⟩ ⟨B⟩ ⟨C⟩ h1 h2
    exact prop15c h1 h2
  le_antisymm := by
    rintro ⟨A⟩ ⟨B⟩ h1 h2
    exact Quotient.sound (cong_de_u_nivel h1 (le_antisymm h1.1 h2.1))

variable [Ax2O 𝒞]

theorem sup_cong {A A' B B' : 𝒞} (hA : A ≅ₜ A') (hB : B ≅ₜ B') : A ⇧ B ≅ₜ A' ⇧ B' :=
  ((prop31bO hA).trans (prop29dO A' B)).trans ((prop31bO hB).trans (prop29dO B' A'))

theorem inf_cong (hm : ∀ A B : 𝒞, mExiste A B) {A A' B B' : 𝒞} (hA : A ≅ₜ A') (hB : B ≅ₜ B') :
    A ⇩ B ≅ₜ A' ⇩ B' :=
  ((prop31aO hA (hm A B)).trans (prop30dO (hm A' B))).trans
    ((prop31aO hB (hm B A')).trans (prop30dO (hm B' A')))

/-- **El retículo cociente** de un modelo sin paralelas. -/
noncomputable def lat (hm : ∀ A B : 𝒞, mExiste A B) : Lattice (Q 𝒞) :=
  { (inferInstance : PartialOrder (Q 𝒞)) with
    sup := Quotient.map₂ (· ⇧ ·) fun _ _ h1 _ _ h2 => sup_cong h1 h2
    inf := Quotient.map₂ (· ⇩ ·) fun _ _ h1 _ _ h2 => inf_cong hm h1 h2
    le_sup_left := by rintro ⟨A⟩ ⟨B⟩; exact (prop29bO A B).1
    le_sup_right := by rintro ⟨A⟩ ⟨B⟩; exact (prop29bO A B).2
    sup_le := by rintro ⟨A⟩ ⟨B⟩ ⟨C⟩ h1 h2; exact prop34aO h1 h2
    inf_le_left := by rintro ⟨A⟩ ⟨B⟩; exact (prop30bO (hm A B)).1
    inf_le_right := by rintro ⟨A⟩ ⟨B⟩; exact (prop30bO (hm A B)).2
    le_inf := by rintro ⟨A⟩ ⟨B⟩ ⟨C⟩ h1 h2; exact prop34bO (hm B C) h1 h2 }

/-- El nivel en el cociente. -/
noncomputable def vQ : Q 𝒞 → ℤ := Quotient.lift (fun A : 𝒞 => δ A) fun _ _ h => delta_cong h

variable [ModularO 𝒞]

/-- **Un modelo sin paralelas es su propia envolvente modular.** -/
noncomputable def envolvente (hm : ∀ A B : 𝒞, mExiste A B) :
    @EnvolventeModular 𝒞 _ _ (Q 𝒞) (lat hm) :=
  letI := lat hm
  { v := vQ
    v_lt := by
      rintro ⟨A⟩ ⟨B⟩ ⟨h1, h2⟩
      show δ A < δ B
      rcases lt_or_eq_of_le (show δ A ≤ δ B from h1.1) with h | h
      · exact h
      · exact absurd (prop13b (cong_de_u_nivel h1 h).symm) h2
    v_mod := by
      rintro ⟨A⟩ ⟨B⟩
      show δ (A ⇧ B) + δ (A ⇩ B) = δ A + δ B
      have h1 := (arriba_specO A B).1
      have h2 := (abajo_specO (hm A B)).1
      have h3 := ModularO.modular A B (hm A B)
      omega
    φ := Quotient.mk _
    u_iff := Iff.rfl
    v_φ := fun _ => rfl
    φ_sup := fun _ _ => rfl }

/-- **Todo modelo sin paralelas tiene la propiedad del triángulo.** -/
theorem trianguloCerrado_sin_paralelas (hm : ∀ A B : 𝒞, mExiste A B) : TrianguloCerrado 𝒞 :=
  letI := lat hm
  (envolvente hm).trianguloCerrado

end SinParalelas

end EstructuraConglomerado

end Dimz
