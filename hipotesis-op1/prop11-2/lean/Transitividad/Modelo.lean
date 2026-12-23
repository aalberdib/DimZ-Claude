import Dimz.ModeloAfin
import Dimz.Lineal

/-!
# Un modelo del sistema mínimo de la opción 1 donde el paralelismo no es transitivo

Pregunta: ¿Ax5 implica la transitividad de `∥`?
Respuesta: **no**.

## El modelo `DosH K`

`V = ℤ →₀ K`, `K` un cuerpo cualquiera. Objetos: los subespacios conmensurables `W`
(encajonados entre dos colas, como en `Lin K` y `Afin K`) **no contenidos en el hiperplano
`H₀ = {f : f 0 = 0}` ni en el hiperplano `H₁ = {f : f 1 = 0}`**. Orden: inclusión. Grado: la
dimensión relativa `dimRel`, que toma **todos** los valores enteros, también los negativos.

Es el modelo afín `Afin K` con un segundo hiperplano quitado. Que `W ⊄ H₀` y `W ⊄ H₁` equivale
a que `W` tenga un vector con las coordenadas `0` y `1` no nulas (`esDosH_iff`).

* `DosH K` es un `RedAfin` (`instRedAfin`), así que cumple el sistema completo de la opción 1
  (`sistema_dosH`): Ax1, Ax2O, Ax3O, el axioma modular y el axioma de dirección.
* En `DosH K`, en **todo** nivel `k ∈ ℤ`, hay tres objetos `ℓ₁ ∥ ℓ₂`, `ℓ₂ ∥ ℓ₃` con
  `ℓ₁ ∦ ℓ₃` (`no_transitivo`). Además `ℓ₁` y `ℓ₃` pasan por un mismo objeto `R` de nivel
  `k − 1` y son distintas: falla la unicidad de Playfair.

Lectura proyectiva (con `k = 1`): en el plano `⟨e₀, e₁, e₂⟩`, la recta `ℓ₂ = ⟨e₀, e₁⟩`
corta a `ℓ₁ = ⟨e₁, e₀ + e₂⟩` solo en `⟨e₁⟩ ⊂ H₀` y a `ℓ₃ = ⟨e₀, e₁ + e₂⟩` solo en
`⟨e₀⟩ ⊂ H₁`: las dos intersecciones quedan fuera del modelo, así que `ℓ₂` es paralela a las dos;
pero `ℓ₁ ∩ ℓ₃ = ⟨e₀ + e₁ + e₂⟩`, que sí es objeto.
-/

set_option linter.style.show false
set_option linter.deprecated false
set_option linter.style.numericProjections false
set_option linter.style.longLine false

namespace Dimz

namespace Sato

open Finsupp Module

variable {K : Type*} [Field K]

theorem e_self (i : ℤ) : (e i : ℤ →₀ K) i = 1 := by simp [e]

theorem e_ne {i j : ℤ} (h : i ≠ j) : (e i : ℤ →₀ K) j = 0 := by
  simp [e, h]

variable {W W' : Submodule K (ℤ →₀ K)}

/-- `W` es conmensurable y tiene un vector con las coordenadas `0` y `1` no nulas. -/
def EsDosH (W : Submodule K (ℤ →₀ K)) : Prop := Conm W ∧ ∃ f ∈ W, f 0 ≠ 0 ∧ f 1 ≠ 0

/-- `EsDosH W` dice exactamente que `W` es conmensurable, `W ⊄ H₀` y `W ⊄ H₁`. -/
theorem esDosH_iff : EsDosH W ↔ Conm W ∧ (∃ f ∈ W, f 0 ≠ 0) ∧ ∃ g ∈ W, g 1 ≠ 0 := by
  constructor
  · rintro ⟨hc, f, hf, h0, h1⟩
    exact ⟨hc, ⟨f, hf, h0⟩, f, hf, h1⟩
  · rintro ⟨hc, ⟨f, hf, h0⟩, g, hg, h1⟩
    refine ⟨hc, ?_⟩
    by_cases hf1 : f 1 = 0
    · by_cases hg0 : g 0 = 0
      · exact ⟨f + g, add_mem hf hg, by simp [hg0, h0], by simp [hf1, h1]⟩
      · exact ⟨g, hg, hg0, h1⟩
    · exact ⟨f, hf, h0, hf1⟩

theorem EsDosH.sup (h : EsDosH W) (h' : EsDosH W') : EsDosH (W ⊔ W') := by
  obtain ⟨a, b, -, hv, hv'⟩ := ventana2 h.1 h'.1
  obtain ⟨f, hf, hf0, hf1⟩ := h.2
  exact ⟨⟨a, b, hv.sup hv'⟩, f, Submodule.mem_sup_left hf, hf0, hf1⟩

/-- En una ventana con `a ≤ 0`, el vector testigo se puede tomar dentro de la ventana. -/
theorem dosH_window {a b : ℤ} (h : Ventana W a b) (ha : a ≤ 0) {f : ℤ →₀ K} (hf : f ∈ W)
    (hf0 : f 0 ≠ 0) (hf1 : f 1 ≠ 0) : ∃ x ∈ W, x ∈ Wd K a b ∧ x 0 ≠ 0 ∧ x 1 ≠ 0 := by
  rw [← decomp h] at hf
  obtain ⟨s, hs, x, hx, rfl⟩ := Submodule.mem_sup.1 hf
  have hs0 : s 0 = 0 := apply_eq_zero_of_mem_S hs ha
  have hs1 : s 1 = 0 := apply_eq_zero_of_mem_S hs (by omega)
  refine ⟨x, hx.1, hx.2, ?_, ?_⟩
  · simpa [hs0] using hf0
  · simpa [hs1] using hf1

variable (K) in
/-- **El modelo `DosH K`**: subespacios conmensurables fuera de `H₀` y de `H₁`. -/
abbrev DosH := {W : Submodule K (ℤ →₀ K) // EsDosH W}

noncomputable instance : SemilatticeSup (DosH K) := Subtype.semilatticeSup fun _ _ h h' => h.sup h'

theorem S2_dosH : EsDosH (S K 2) :=
  ⟨⟨2, 2, le_rfl, le_rfl, le_rfl⟩, e 0 + e 1,
    add_mem (single_mem_supported K _ (show (0 : ℤ) < 2 by norm_num))
      (single_mem_supported K _ (show (1 : ℤ) < 2 by norm_num)),
    by simp, by simp⟩

namespace DosH

theorem le_def {A B : DosH K} : A ≤ B ↔ A.1 ≤ B.1 := Iff.rfl

theorem coe_sup (A B : DosH K) : (A ⊔ B).1 = A.1 ⊔ B.1 := rfl

theorem conm_inf (A B : DosH K) : Conm (A.1 ⊓ B.1) := by
  obtain ⟨a, b, -, hA, hB⟩ := ventana2 A.2.1 B.2.1
  exact ⟨a, b, hA.inf hB⟩

theorem mono' (A B : DosH K) (h : A < B) : dimRel A.1 < dimRel B.1 := by
  obtain ⟨a, b, -, hA, hB⟩ := ventana2 A.2.1 B.2.1
  exact dimRel_lt hA hB (lt_of_le_of_ne h.le fun he => h.ne (Subtype.ext he))

theorem intermedio' (A B : DosH K) (hAB : A ≤ B) (hlt : dimRel A.1 < dimRel B.1) :
    ∃ C : DosH K, A ≤ C ∧ C ≤ B ∧ dimRel C.1 = dimRel A.1 + 1 := by
  obtain ⟨a, b, -, hA, hB⟩ := ventana2 A.2.1 B.2.1
  have hn : ¬ B.1 ≤ A.1 := fun h => by have := dimRel_le hB hA h; omega
  obtain ⟨x, hxB, hx, hxA⟩ := elige hA hB hn
  obtain ⟨hv, hd⟩ := paso hA hx hxA
  obtain ⟨f, hf, hf0, hf1⟩ := A.2.2
  let C : DosH K := ⟨A.1 ⊔ K ∙ x, ⟨a, b, hv⟩, f, Submodule.mem_sup_left hf, hf0, hf1⟩
  refine ⟨C, show A.1 ≤ A.1 ⊔ K ∙ x from le_sup_left, ?_, hd⟩
  exact show A.1 ⊔ K ∙ x ≤ B.1 from
    sup_le (le_def.1 hAB) ((Submodule.span_singleton_le_iff_mem _ _).2 hxB)

theorem abajo' (A : DosH K) : ∃ C : DosH K, C ≤ A ∧ dimRel C.1 = dimRel A.1 - 1 := by
  obtain ⟨a, b, ha, -, hA⟩ := conm_win A.2.1 0 0
  obtain ⟨f, hf, hf0, hf1⟩ := A.2.2
  obtain ⟨x, hxA, hx, hx0, hx1⟩ := dosH_window hA ha hf hf0 hf1
  have hY : A.1 ⊓ Wd K a b ≤ Wd K (a - 1) b := inf_le_right.trans (Wd_mono_left (by omega))
  obtain ⟨hv, he⟩ := obj_window (show a - 1 ≤ b by have := hA.1; omega) hY
  let C : DosH K := ⟨S K (a - 1) ⊔ (A.1 ⊓ Wd K a b), ⟨_, _, hv⟩, x,
    Submodule.mem_sup_right (Submodule.mem_inf.2 ⟨hxA, hx⟩), hx0, hx1⟩
  refine ⟨C, ?_, ?_⟩
  · exact show S K (a - 1) ⊔ (A.1 ⊓ Wd K a b) ≤ A.1 from
      sup_le ((S_mono (by omega)).trans hA.2.1) inf_le_left
  · show dimRel (S K (a - 1) ⊔ (A.1 ⊓ Wd K a b)) = dimRel A.1 - 1
    rw [dimRel_eq hv, he, dimRel_eq hA]; ring

theorem cubre' (B' B C' : DosH K) (hB'B : B' ≤ B) (hδ : dimRel B.1 = dimRel B'.1 + 1)
    (hC'B' : C' ≤ B') :
    ∃ C : DosH K, C' ≤ C ∧ C ≤ B ∧ dimRel C.1 = dimRel C'.1 + 1 ∧ ¬ C ≤ B' := by
  obtain ⟨a, b, -, hB', hB, hC'⟩ := ventana3 B'.2.1 B.2.1 C'.2.1
  have hn : ¬ B.1 ≤ B'.1 := fun h => by have := dimRel_le hB hB' h; omega
  obtain ⟨x, hxB, hx, hxB'⟩ := elige hB' hB hn
  have hxC' : x ∉ C'.1 := fun h => hxB' (le_def.1 hC'B' h)
  obtain ⟨hv, hd⟩ := paso hC' hx hxC'
  obtain ⟨f, hf, hf0, hf1⟩ := C'.2.2
  let C : DosH K := ⟨C'.1 ⊔ K ∙ x, ⟨a, b, hv⟩, f, Submodule.mem_sup_left hf, hf0, hf1⟩
  refine ⟨C, show C'.1 ≤ C'.1 ⊔ K ∙ x from le_sup_left, ?_, hd, fun h => ?_⟩
  · exact show C'.1 ⊔ K ∙ x ≤ B.1 from
      sup_le ((le_def.1 hC'B').trans (le_def.1 hB'B))
        ((Submodule.span_singleton_le_iff_mem _ _).2 hxB)
  · exact hxB' (le_def.1 h (Submodule.mem_sup_right (Submodule.mem_span_singleton_self x)))

theorem fuera' (E D : DosH K) (hDE : D ≤ E) : ∃ D' : DosH K, D ≤ D' ∧
    dimRel D'.1 = dimRel D.1 + 1 ∧ ∀ X : DosH K, X ≤ E → X ≤ D' → X ≤ D := by
  obtain ⟨a, b, -, hD, hE⟩ := ventana2 D.2.1 E.2.1
  have hvE : Finsupp.single b (1 : K) ∉ E.1 := fun h => single_not_mem_S b (hE.2.2 h)
  have hvD : Finsupp.single b (1 : K) ∉ D.1 := fun h => hvE (le_def.1 hDE h)
  have hv : Finsupp.single b (1 : K) ∈ Wd K a (b + 1) :=
    single_mem_supported K _ ⟨hD.1, by omega⟩
  obtain ⟨hv', hd⟩ := paso (hD.ext le_rfl (by omega : b ≤ b + 1)) hv hvD
  obtain ⟨f, hf, hf0, hf1⟩ := D.2.2
  let D' : DosH K := ⟨D.1 ⊔ K ∙ Finsupp.single b (1 : K), ⟨a, b + 1, hv'⟩, f,
    Submodule.mem_sup_left hf, hf0, hf1⟩
  refine ⟨D', show D.1 ≤ D.1 ⊔ K ∙ Finsupp.single b (1 : K) from le_sup_left, hd,
    fun X hXE hXD' => ?_⟩
  have hdisj : K ∙ Finsupp.single b (1 : K) ⊓ E.1 = ⊥ := by
    rw [inf_comm]
    exact disjoint_iff.1 ((Submodule.disjoint_span_singleton' (by simp)).2 hvE)
  have he : (D.1 ⊔ K ∙ Finsupp.single b (1 : K)) ⊓ E.1 = D.1 := by
    rw [sup_inf_assoc_of_le _ (le_def.1 hDE), hdisj, sup_bot_eq]
  show X.1 ≤ D.1
  rw [← he]
  exact le_inf (le_def.1 hXD') (le_def.1 hXE)

/-- `DosH K` es un orden graduado. -/
noncomputable instance : RedGraduada (DosH K) where
  δr A := dimRel A.1
  no_vacio := ⟨⟨S K 2, S2_dosH⟩⟩
  mono := mono'
  intermedio := intermedio'
  abajo := abajo'
  cubre := cubre'
  fuera := fuera'

theorem inf_cond' (A B D : DosH K) (hA : D ≤ A) (hB : D ≤ B) :
    ∃ I : DosH K, I ≤ A ∧ I ≤ B ∧ ∀ X : DosH K, X ≤ A → X ≤ B → X ≤ I := by
  obtain ⟨f, hf, hf0, hf1⟩ := D.2.2
  let I : DosH K := ⟨A.1 ⊓ B.1, conm_inf A B, f,
    Submodule.mem_inf.2 ⟨le_def.1 hA hf, le_def.1 hB hf⟩, hf0, hf1⟩
  exact ⟨I, show A.1 ⊓ B.1 ≤ A.1 from inf_le_left, show A.1 ⊓ B.1 ≤ B.1 from inf_le_right,
    fun X hXA hXB => show X.1 ≤ A.1 ⊓ B.1 from le_inf hXA hXB⟩

/-- **Ínfimo ideal**: la dimensión relativa de la intersección lineal. -/
noncomputable def mu (A B : DosH K) : ℤ := dimRel (A.1 ⊓ B.1)

theorem mu_sup (A B : DosH K) : dimRel (A ⊔ B).1 = dimRel A.1 + dimRel B.1 - mu A B := by
  obtain ⟨a, b, -, hA, hB⟩ := ventana2 A.2.1 B.2.1
  have := dimRel_modular hA hB
  rw [coe_sup, mu]; omega

theorem mu_inf (A B I : DosH K) (hIA : I ≤ A) (hIB : I ≤ B)
    (hI : ∀ X : DosH K, X ≤ A → X ≤ B → X ≤ I) : mu A B = dimRel I.1 := by
  obtain ⟨f, hf, hf0, hf1⟩ := I.2.2
  let J : DosH K := ⟨A.1 ⊓ B.1, conm_inf A B, f,
    Submodule.mem_inf.2 ⟨le_def.1 hIA hf, le_def.1 hIB hf⟩, hf0, hf1⟩
  have h := hI J (show A.1 ⊓ B.1 ≤ A.1 from inf_le_left) (show A.1 ⊓ B.1 ≤ B.1 from inf_le_right)
  have : A.1 ⊓ B.1 = I.1 := le_antisymm h (le_inf hIA hIB)
  rw [mu, this]

theorem mu_mono (A B C D : DosH K) (hC : C ≤ A) (hD : D ≤ B) : mu C D ≤ mu A B := by
  obtain ⟨a, b, -, h1, h2⟩ := ventana2 (conm_inf C D) (conm_inf A B)
  exact dimRel_le h1 h2 (inf_le_inf (le_def.1 hC) (le_def.1 hD))

theorem mu_estricto (A B C D : DosH K) (hC : C ≤ A) (hD : D ≤ B)
    (hE : ∃ E : DosH K, E ≤ A ∧ E ≤ B) (hn : ¬ ∃ E : DosH K, E ≤ C ∧ E ≤ D) :
    mu C D < mu A B := by
  obtain ⟨a, b, -, h1, h2⟩ := ventana2 (conm_inf C D) (conm_inf A B)
  refine dimRel_lt h1 h2 (lt_of_le_of_ne (inf_le_inf (le_def.1 hC) (le_def.1 hD)) fun he => hn ?_)
  obtain ⟨E, hEA, hEB⟩ := hE
  obtain ⟨f, hf, hf0, hf1⟩ := E.2.2
  have hfm : f ∈ C.1 ⊓ D.1 := by
    rw [he]; exact Submodule.mem_inf.2 ⟨le_def.1 hEA hf, le_def.1 hEB hf⟩
  exact ⟨⟨C.1 ⊓ D.1, conm_inf C D, f, hfm, hf0, hf1⟩, show C.1 ⊓ D.1 ≤ C.1 from inf_le_left,
    show C.1 ⊓ D.1 ≤ D.1 from inf_le_right⟩

theorem mu_par (A B : DosH K) (hn : ¬ ∃ E : DosH K, E ≤ A ∧ E ≤ B) :
    ∃ C D : DosH K, C ≤ A ∧ D ≤ B ∧ dimRel C.1 = mu A B + 1 ∧ dimRel D.1 = mu A B + 1 ∧
      ¬ (∃ E : DosH K, E ≤ C ∧ E ≤ D) ∧ dimRel (C ⊔ D).1 = mu A B + 2 := by
  obtain ⟨a, b, ha, hA, hB⟩ := ventana2 A.2.1 B.2.1
  have hM : Ventana (A.1 ⊓ B.1) a b := hA.inf hB
  have hMH : ∀ g ∈ A.1 ⊓ B.1, g 0 = 0 ∨ g 1 = 0 := by
    intro g hg
    by_contra hg0
    obtain ⟨h0, h1⟩ := not_or.1 hg0
    exact hn ⟨⟨A.1 ⊓ B.1, ⟨a, b, hM⟩, g, hg, h0, h1⟩, show A.1 ⊓ B.1 ≤ A.1 from inf_le_left,
      show A.1 ⊓ B.1 ≤ B.1 from inf_le_right⟩
  obtain ⟨fa, hfa, hfa0, hfa1⟩ := A.2.2
  obtain ⟨x, hxA, hx, hx0, hx1⟩ := dosH_window hA ha hfa hfa0 hfa1
  obtain ⟨fb, hfb, hfb0, hfb1⟩ := B.2.2
  obtain ⟨y, hyB, hy, hy0, hy1⟩ := dosH_window hB ha hfb hfb0 hfb1
  obtain ⟨hvC, hdC⟩ := paso hM hx fun h => (hMH x h).elim hx0 hx1
  obtain ⟨hvD, hdD⟩ := paso hM hy fun h => (hMH y h).elim hy0 hy1
  let C : DosH K := ⟨A.1 ⊓ B.1 ⊔ K ∙ x, ⟨a, b, hvC⟩, x,
    Submodule.mem_sup_right (Submodule.mem_span_singleton_self x), hx0, hx1⟩
  let D : DosH K := ⟨A.1 ⊓ B.1 ⊔ K ∙ y, ⟨a, b, hvD⟩, y,
    Submodule.mem_sup_right (Submodule.mem_span_singleton_self y), hy0, hy1⟩
  have hCA : A.1 ⊓ B.1 ⊔ K ∙ x ≤ A.1 :=
    sup_le inf_le_left ((Submodule.span_singleton_le_iff_mem _ _).2 hxA)
  have hDB : A.1 ⊓ B.1 ⊔ K ∙ y ≤ B.1 :=
    sup_le inf_le_right ((Submodule.span_singleton_le_iff_mem _ _).2 hyB)
  have hCD : (A.1 ⊓ B.1 ⊔ K ∙ x) ⊓ (A.1 ⊓ B.1 ⊔ K ∙ y) = A.1 ⊓ B.1 :=
    le_antisymm (inf_le_inf hCA hDB) (le_inf le_sup_left le_sup_left)
  refine ⟨C, D, hCA, hDB, hdC, hdD, ?_, ?_⟩
  · rintro ⟨X, hXC, hXD⟩
    obtain ⟨g, hg, hg0, hg1⟩ := X.2.2
    have : g ∈ A.1 ⊓ B.1 := by
      rw [← hCD]; exact Submodule.mem_inf.2 ⟨le_def.1 hXC hg, le_def.1 hXD hg⟩
    exact (hMH g this).elim hg0 hg1
  · have := dimRel_modular hvC hvD
    rw [hCD, hdC, hdD] at this
    show dimRel ((A.1 ⊓ B.1 ⊔ K ∙ x) ⊔ (A.1 ⊓ B.1 ⊔ K ∙ y)) = dimRel (A.1 ⊓ B.1) + 2
    omega

/-- `DosH K` es un orden graduado afín. -/
noncomputable instance instRedAfin : RedAfin (DosH K) where
  toRedGraduada := inferInstance
  inf_cond := inf_cond'
  μ := mu
  μ_sup := mu_sup
  μ_inf := mu_inf
  μ_mono := mu_mono
  μ_estricto := mu_estricto
  μ_par := mu_par

end DosH

open Conglomerado EstructuraConglomerado

/-- **`DosH K` cumple el sistema completo de la opción 1.** -/
theorem sistema_dosH :
    Ax1 (DosH K) ∧ Ax2O (DosH K) ∧ Ax3O (DosH K) ∧ ModularO (DosH K) ∧ AxDireccion (DosH K) :=
  RedGraduada.sistema_opcion1

end Sato

end Dimz
