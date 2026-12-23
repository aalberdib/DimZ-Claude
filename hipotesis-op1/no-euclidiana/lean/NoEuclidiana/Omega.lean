import Transitividad.Modelo

/-!
# La familia `LinΩ`: el espacio proyectivo con una región elegida

`V = ℤ →₀ K`, `K` un cuerpo cualquiera, y `Ω ⊆ V` un conjunto **no vacío** cualquiera de vectores
(la «región visible»). Objetos de `LinΩ K Ω`: los subespacios conmensurables `W` (encajonados
entre dos colas, como en `Lin K`) que **contienen algún vector de `Ω`**. Orden: inclusión.
Grado: la dimensión relativa `dimRel`, que toma todos los valores de `ℤ`.

Teorema (`sistema_omega`): para todo `Ω` no vacío, `LinΩ K Ω` es un orden graduado afín, así que
cumple el sistema completo de la opción 1 (Ax1, Ax2, Ax3, modular y dirección).

Casos:
* `Ω = V`: `Lin K` (geometría proyectiva; con `K = ℝ`, la elíptica en su forma de incidencia).
* `Ω = {f : f 0 ≠ 0}`: el modelo afín `Afin K` (euclídeo, una paralela).
* `Ω = {f : f 0 ≠ 0 ∧ f 1 ≠ 0}`: `DosH K`.
* `Ω = {f : q f < 0}` con `q f = Σ f i² − 2 (f 0)²` (forma de Lorentz): el **modelo de Klein**
  de la geometría hiperbólica, en `NoEuclidiana/Klein.lean`.
* `K` finito: geometrías finitas.

La prueba copia la de `DosH` (`Transitividad/Modelo.lean`), cambiando el testigo
«coordenadas 0 y 1 no nulas» por «pertenece a `Ω`»; el único paso nuevo es elegir la ventana
de modo que el vector testigo quede dentro de ella (`ventana_vec`).
-/

set_option linter.style.show false
set_option linter.deprecated false
set_option linter.style.numericProjections false
set_option linter.style.longLine false

namespace Dimz

namespace Sato

open Finsupp Module

variable {K : Type*} [Field K]

variable {W W' : Submodule K (ℤ →₀ K)}

/-- `W` es conmensurable y contiene un vector de `Ω`. -/
def EsOmega (Ω : Set (ℤ →₀ K)) (W : Submodule K (ℤ →₀ K)) : Prop := Conm W ∧ ∃ f ∈ W, f ∈ Ω

theorem EsOmega.sup {Ω : Set (ℤ →₀ K)} (h : EsOmega Ω W) (h' : EsOmega Ω W') :
    EsOmega Ω (W ⊔ W') := by
  obtain ⟨a, b, -, hv, hv'⟩ := ventana2 h.1 h'.1
  obtain ⟨f, hf, hfΩ⟩ := h.2
  exact ⟨⟨a, b, hv.sup hv'⟩, f, Submodule.mem_sup_left hf, hfΩ⟩

/-- Se puede bajar el borde inferior de una ventana para que un vector dado de `W` quede dentro
de la ventana. -/
theorem ventana_vec {a b : ℤ} (h : Ventana W a b) {f : ℤ →₀ K} (hf : f ∈ W) :
    ∃ a', a' ≤ a ∧ Ventana W a' b ∧ f ∈ Wd K a' b := by
  obtain ⟨c, hc⟩ := f.support.bddBelow
  refine ⟨min a c, min_le_left _ _, h.ext (min_le_left _ _) le_rfl, ?_⟩
  have hfS : f ∈ S K b := h.2.2 hf
  rw [S, mem_supported] at hfS
  rw [Wd, mem_supported]
  intro i hi
  exact ⟨(min_le_right _ _).trans (hc hi), hfS hi⟩

variable (K) in
/-- **El modelo `LinΩ K Ω`**. -/
abbrev LinOmega (Ω : Set (ℤ →₀ K)) := {W : Submodule K (ℤ →₀ K) // EsOmega Ω W}

variable {Ω : Set (ℤ →₀ K)}

noncomputable instance : SemilatticeSup (LinOmega K Ω) :=
  Subtype.semilatticeSup fun _ _ h h' => h.sup h'

/-- Si `Ω` no es vacío, hay un objeto (una cola que contiene al testigo). -/
theorem existe_objeto (hΩ : Ω.Nonempty) : ∃ W, EsOmega Ω W := by
  obtain ⟨f, hf⟩ := hΩ
  obtain ⟨c, hc⟩ := f.support.bddAbove
  refine ⟨S K (c + 1), ⟨c + 1, c + 1, le_rfl, le_rfl, le_rfl⟩, f, ?_, hf⟩
  rw [S, mem_supported]
  intro i hi
  have := hc hi
  simp only [Set.mem_Iio]
  omega

namespace LinOmega

theorem le_def {A B : LinOmega K Ω} : A ≤ B ↔ A.1 ≤ B.1 := Iff.rfl

theorem coe_sup (A B : LinOmega K Ω) : (A ⊔ B).1 = A.1 ⊔ B.1 := rfl

theorem conm_inf (A B : LinOmega K Ω) : Conm (A.1 ⊓ B.1) := by
  obtain ⟨a, b, -, hA, hB⟩ := ventana2 A.2.1 B.2.1
  exact ⟨a, b, hA.inf hB⟩

theorem mono' (A B : LinOmega K Ω) (h : A < B) : dimRel A.1 < dimRel B.1 := by
  obtain ⟨a, b, -, hA, hB⟩ := ventana2 A.2.1 B.2.1
  exact dimRel_lt hA hB (lt_of_le_of_ne h.le fun he => h.ne (Subtype.ext he))

theorem intermedio' (A B : LinOmega K Ω) (hAB : A ≤ B) (hlt : dimRel A.1 < dimRel B.1) :
    ∃ C : LinOmega K Ω, A ≤ C ∧ C ≤ B ∧ dimRel C.1 = dimRel A.1 + 1 := by
  obtain ⟨a, b, -, hA, hB⟩ := ventana2 A.2.1 B.2.1
  have hn : ¬ B.1 ≤ A.1 := fun h => by have := dimRel_le hB hA h; omega
  obtain ⟨x, hxB, hx, hxA⟩ := elige hA hB hn
  obtain ⟨hv, hd⟩ := paso hA hx hxA
  obtain ⟨f, hf, hfΩ⟩ := A.2.2
  let C : LinOmega K Ω := ⟨A.1 ⊔ K ∙ x, ⟨a, b, hv⟩, f, Submodule.mem_sup_left hf, hfΩ⟩
  refine ⟨C, show A.1 ≤ A.1 ⊔ K ∙ x from le_sup_left, ?_, hd⟩
  exact show A.1 ⊔ K ∙ x ≤ B.1 from
    sup_le (le_def.1 hAB) ((Submodule.span_singleton_le_iff_mem _ _).2 hxB)

theorem abajo' (A : LinOmega K Ω) : ∃ C : LinOmega K Ω, C ≤ A ∧ dimRel C.1 = dimRel A.1 - 1 := by
  obtain ⟨a₀, b, -, -, hA₀⟩ := conm_win A.2.1 0 0
  obtain ⟨f, hf, hfΩ⟩ := A.2.2
  obtain ⟨a, -, hA, hfW⟩ := ventana_vec hA₀ hf
  have hY : A.1 ⊓ Wd K a b ≤ Wd K (a - 1) b := inf_le_right.trans (Wd_mono_left (by omega))
  obtain ⟨hv, he⟩ := obj_window (show a - 1 ≤ b by have := hA.1; omega) hY
  let C : LinOmega K Ω := ⟨S K (a - 1) ⊔ (A.1 ⊓ Wd K a b), ⟨_, _, hv⟩, f,
    Submodule.mem_sup_right (Submodule.mem_inf.2 ⟨hf, hfW⟩), hfΩ⟩
  refine ⟨C, ?_, ?_⟩
  · exact show S K (a - 1) ⊔ (A.1 ⊓ Wd K a b) ≤ A.1 from
      sup_le ((S_mono (by omega)).trans hA.2.1) inf_le_left
  · show dimRel (S K (a - 1) ⊔ (A.1 ⊓ Wd K a b)) = dimRel A.1 - 1
    rw [dimRel_eq hv, he, dimRel_eq hA]; ring

theorem cubre' (B' B C' : LinOmega K Ω) (hB'B : B' ≤ B) (hδ : dimRel B.1 = dimRel B'.1 + 1)
    (hC'B' : C' ≤ B') :
    ∃ C : LinOmega K Ω, C' ≤ C ∧ C ≤ B ∧ dimRel C.1 = dimRel C'.1 + 1 ∧ ¬ C ≤ B' := by
  obtain ⟨a, b, -, hB', hB, hC'⟩ := ventana3 B'.2.1 B.2.1 C'.2.1
  have hn : ¬ B.1 ≤ B'.1 := fun h => by have := dimRel_le hB hB' h; omega
  obtain ⟨x, hxB, hx, hxB'⟩ := elige hB' hB hn
  have hxC' : x ∉ C'.1 := fun h => hxB' (le_def.1 hC'B' h)
  obtain ⟨hv, hd⟩ := paso hC' hx hxC'
  obtain ⟨f, hf, hfΩ⟩ := C'.2.2
  let C : LinOmega K Ω := ⟨C'.1 ⊔ K ∙ x, ⟨a, b, hv⟩, f, Submodule.mem_sup_left hf, hfΩ⟩
  refine ⟨C, show C'.1 ≤ C'.1 ⊔ K ∙ x from le_sup_left, ?_, hd, fun h => ?_⟩
  · exact show C'.1 ⊔ K ∙ x ≤ B.1 from
      sup_le ((le_def.1 hC'B').trans (le_def.1 hB'B))
        ((Submodule.span_singleton_le_iff_mem _ _).2 hxB)
  · exact hxB' (le_def.1 h (Submodule.mem_sup_right (Submodule.mem_span_singleton_self x)))

theorem fuera' (E D : LinOmega K Ω) (hDE : D ≤ E) : ∃ D' : LinOmega K Ω, D ≤ D' ∧
    dimRel D'.1 = dimRel D.1 + 1 ∧ ∀ X : LinOmega K Ω, X ≤ E → X ≤ D' → X ≤ D := by
  obtain ⟨a, b, -, hD, hE⟩ := ventana2 D.2.1 E.2.1
  have hvE : Finsupp.single b (1 : K) ∉ E.1 := fun h => single_not_mem_S b (hE.2.2 h)
  have hvD : Finsupp.single b (1 : K) ∉ D.1 := fun h => hvE (le_def.1 hDE h)
  have hv : Finsupp.single b (1 : K) ∈ Wd K a (b + 1) :=
    single_mem_supported K _ ⟨hD.1, by omega⟩
  obtain ⟨hv', hd⟩ := paso (hD.ext le_rfl (by omega : b ≤ b + 1)) hv hvD
  obtain ⟨f, hf, hfΩ⟩ := D.2.2
  let D' : LinOmega K Ω := ⟨D.1 ⊔ K ∙ Finsupp.single b (1 : K), ⟨a, b + 1, hv'⟩, f,
    Submodule.mem_sup_left hf, hfΩ⟩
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

/-- `LinΩ K Ω` es un orden graduado (si `Ω ≠ ∅`). -/
noncomputable instance instRedGraduada [hΩ : Fact Ω.Nonempty] : RedGraduada (LinOmega K Ω) where
  δr A := dimRel A.1
  no_vacio := let h := existe_objeto hΩ.out; ⟨⟨h.choose, h.choose_spec⟩⟩
  mono := mono'
  intermedio := intermedio'
  abajo := abajo'
  cubre := cubre'
  fuera := fuera'

theorem inf_cond' (A B D : LinOmega K Ω) (hA : D ≤ A) (hB : D ≤ B) :
    ∃ I : LinOmega K Ω, I ≤ A ∧ I ≤ B ∧ ∀ X : LinOmega K Ω, X ≤ A → X ≤ B → X ≤ I := by
  obtain ⟨f, hf, hfΩ⟩ := D.2.2
  let I : LinOmega K Ω := ⟨A.1 ⊓ B.1, conm_inf A B, f,
    Submodule.mem_inf.2 ⟨le_def.1 hA hf, le_def.1 hB hf⟩, hfΩ⟩
  exact ⟨I, show A.1 ⊓ B.1 ≤ A.1 from inf_le_left, show A.1 ⊓ B.1 ≤ B.1 from inf_le_right,
    fun X hXA hXB => show X.1 ≤ A.1 ⊓ B.1 from le_inf hXA hXB⟩

/-- **Ínfimo ideal**: la dimensión relativa de la intersección lineal. -/
noncomputable def mu (A B : LinOmega K Ω) : ℤ := dimRel (A.1 ⊓ B.1)

theorem mu_sup (A B : LinOmega K Ω) :
    dimRel (A ⊔ B).1 = dimRel A.1 + dimRel B.1 - mu A B := by
  obtain ⟨a, b, -, hA, hB⟩ := ventana2 A.2.1 B.2.1
  have := dimRel_modular hA hB
  rw [coe_sup, mu]; omega

theorem mu_inf (A B I : LinOmega K Ω) (hIA : I ≤ A) (hIB : I ≤ B)
    (hI : ∀ X : LinOmega K Ω, X ≤ A → X ≤ B → X ≤ I) : mu A B = dimRel I.1 := by
  obtain ⟨f, hf, hfΩ⟩ := I.2.2
  let J : LinOmega K Ω := ⟨A.1 ⊓ B.1, conm_inf A B, f,
    Submodule.mem_inf.2 ⟨le_def.1 hIA hf, le_def.1 hIB hf⟩, hfΩ⟩
  have h := hI J (show A.1 ⊓ B.1 ≤ A.1 from inf_le_left) (show A.1 ⊓ B.1 ≤ B.1 from inf_le_right)
  have : A.1 ⊓ B.1 = I.1 := le_antisymm h (le_inf hIA hIB)
  rw [mu, this]

theorem mu_mono (A B C D : LinOmega K Ω) (hC : C ≤ A) (hD : D ≤ B) : mu C D ≤ mu A B := by
  obtain ⟨a, b, -, h1, h2⟩ := ventana2 (conm_inf C D) (conm_inf A B)
  exact dimRel_le h1 h2 (inf_le_inf (le_def.1 hC) (le_def.1 hD))

theorem mu_estricto (A B C D : LinOmega K Ω) (hC : C ≤ A) (hD : D ≤ B)
    (hE : ∃ E : LinOmega K Ω, E ≤ A ∧ E ≤ B) (hn : ¬ ∃ E : LinOmega K Ω, E ≤ C ∧ E ≤ D) :
    mu C D < mu A B := by
  obtain ⟨a, b, -, h1, h2⟩ := ventana2 (conm_inf C D) (conm_inf A B)
  refine dimRel_lt h1 h2 (lt_of_le_of_ne (inf_le_inf (le_def.1 hC) (le_def.1 hD)) fun he => hn ?_)
  obtain ⟨E, hEA, hEB⟩ := hE
  obtain ⟨f, hf, hfΩ⟩ := E.2.2
  have hfm : f ∈ C.1 ⊓ D.1 := by
    rw [he]; exact Submodule.mem_inf.2 ⟨le_def.1 hEA hf, le_def.1 hEB hf⟩
  exact ⟨⟨C.1 ⊓ D.1, conm_inf C D, f, hfm, hfΩ⟩, show C.1 ⊓ D.1 ≤ C.1 from inf_le_left,
    show C.1 ⊓ D.1 ≤ D.1 from inf_le_right⟩

theorem mu_par (A B : LinOmega K Ω) (hn : ¬ ∃ E : LinOmega K Ω, E ≤ A ∧ E ≤ B) :
    ∃ C D : LinOmega K Ω, C ≤ A ∧ D ≤ B ∧ dimRel C.1 = mu A B + 1 ∧ dimRel D.1 = mu A B + 1 ∧
      ¬ (∃ E : LinOmega K Ω, E ≤ C ∧ E ≤ D) ∧ dimRel (C ⊔ D).1 = mu A B + 2 := by
  obtain ⟨a₀, b, -, hA₀, hB₀⟩ := ventana2 A.2.1 B.2.1
  obtain ⟨x, hxA, hxΩ⟩ := A.2.2
  obtain ⟨y, hyB, hyΩ⟩ := B.2.2
  obtain ⟨a₁, ha₁, hA₁, hx₁⟩ := ventana_vec hA₀ hxA
  obtain ⟨a, ha, hB, hy⟩ := ventana_vec (hB₀.ext ha₁ le_rfl) hyB
  have hA : Ventana A.1 a b := hA₁.ext ha le_rfl
  have hx : x ∈ Wd K a b := Wd_mono_left ha hx₁
  have hM : Ventana (A.1 ⊓ B.1) a b := hA.inf hB
  have hMH : ∀ g ∈ A.1 ⊓ B.1, g ∉ Ω := by
    intro g hg hgΩ
    exact hn ⟨⟨A.1 ⊓ B.1, ⟨a, b, hM⟩, g, hg, hgΩ⟩, show A.1 ⊓ B.1 ≤ A.1 from inf_le_left,
      show A.1 ⊓ B.1 ≤ B.1 from inf_le_right⟩
  obtain ⟨hvC, hdC⟩ := paso hM hx fun h => hMH x h hxΩ
  obtain ⟨hvD, hdD⟩ := paso hM hy fun h => hMH y h hyΩ
  let C : LinOmega K Ω := ⟨A.1 ⊓ B.1 ⊔ K ∙ x, ⟨a, b, hvC⟩, x,
    Submodule.mem_sup_right (Submodule.mem_span_singleton_self x), hxΩ⟩
  let D : LinOmega K Ω := ⟨A.1 ⊓ B.1 ⊔ K ∙ y, ⟨a, b, hvD⟩, y,
    Submodule.mem_sup_right (Submodule.mem_span_singleton_self y), hyΩ⟩
  have hCA : A.1 ⊓ B.1 ⊔ K ∙ x ≤ A.1 :=
    sup_le inf_le_left ((Submodule.span_singleton_le_iff_mem _ _).2 hxA)
  have hDB : A.1 ⊓ B.1 ⊔ K ∙ y ≤ B.1 :=
    sup_le inf_le_right ((Submodule.span_singleton_le_iff_mem _ _).2 hyB)
  have hCD : (A.1 ⊓ B.1 ⊔ K ∙ x) ⊓ (A.1 ⊓ B.1 ⊔ K ∙ y) = A.1 ⊓ B.1 :=
    le_antisymm (inf_le_inf hCA hDB) (le_inf le_sup_left le_sup_left)
  refine ⟨C, D, hCA, hDB, hdC, hdD, ?_, ?_⟩
  · rintro ⟨X, hXC, hXD⟩
    obtain ⟨g, hg, hgΩ⟩ := X.2.2
    have : g ∈ A.1 ⊓ B.1 := by
      rw [← hCD]; exact Submodule.mem_inf.2 ⟨le_def.1 hXC hg, le_def.1 hXD hg⟩
    exact hMH g this hgΩ
  · have := dimRel_modular hvC hvD
    rw [hCD, hdC, hdD] at this
    show dimRel ((A.1 ⊓ B.1 ⊔ K ∙ x) ⊔ (A.1 ⊓ B.1 ⊔ K ∙ y)) = dimRel (A.1 ⊓ B.1) + 2
    omega

/-- `LinΩ K Ω` es un orden graduado afín. -/
noncomputable instance instRedAfin [Fact Ω.Nonempty] : RedAfin (LinOmega K Ω) where
  toRedGraduada := inferInstance
  inf_cond := inf_cond'
  μ := mu
  μ_sup := mu_sup
  μ_inf := mu_inf
  μ_mono := mu_mono
  μ_estricto := mu_estricto
  μ_par := mu_par

end LinOmega

open Conglomerado EstructuraConglomerado

/-- **Para todo cuerpo `K` y todo `Ω` no vacío, `LinΩ K Ω` cumple el sistema completo de la
opción 1.** -/
theorem sistema_omega [Fact Ω.Nonempty] :
    Ax1 (LinOmega K Ω) ∧ Ax2O (LinOmega K Ω) ∧ Ax3O (LinOmega K Ω) ∧
      ModularO (LinOmega K Ω) ∧ AxDireccion (LinOmega K Ω) :=
  RedGraduada.sistema_opcion1

/-- Todo nivel entero tiene objetos (vale en cualquier Estructura de Conglomerado). -/
theorem omega_todo_nivel [Fact Ω.Nonempty] (k : ℤ) : ∃ W : LinOmega K Ω, δ W = k := by
  obtain ⟨W⟩ := (RedGraduada.no_vacio : Nonempty (LinOmega K Ω))
  rcases le_or_gt k (δ W) with h | h
  · obtain ⟨C, -, hC⟩ := RedGraduada.abajo_todo W h
    exact ⟨C, hC⟩
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 h.le)
    have key : ∀ m : ℕ, ∃ X : LinOmega K Ω, δ X = δ W + m := by
      intro m
      induction m with
      | zero => exact ⟨W, by simp⟩
      | succ m ih =>
        obtain ⟨X, hX⟩ := ih
        obtain ⟨Y, -, hY, -⟩ := RedGraduada.fuera X X le_rfl
        exact ⟨Y, by rw [RedGraduada.delta_eq, hY, ← RedGraduada.delta_eq, hX]; push_cast; ring⟩
    obtain ⟨X, hX⟩ := key n
    exact ⟨X, by rw [hX, ← hn]; ring⟩

end Sato

end Dimz
