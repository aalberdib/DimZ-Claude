import Transitividad.Niveles

/-!
# Paralelas por dirección

Definición (19 dic 2026): `C` y `D` son **paralelas por dirección**,
`C ∥d D`, si tienen el mismo nivel y la misma dirección común con todo objeto:
`d(C,X) = d(D,X)` para todo `X`. La noción anterior (`ParaleloO`: no tienen nada debajo en
común y juntas suben un nivel) pasa a llamarse **no secantes**.

Entre niveles distintos: `A ≤∥ B` («la dirección de `A` está contenida en la de `B`») si
`δA ≤ δB` y `d(A,X) ≤ d(B,X)` para todo `X`.

Resultados generales (con Ax5):
* `∥d` es de equivalencia (`paraleloDir_refl/symm/trans`) y `≤∥` es un preorden.
* `∥d ⟹` no secantes o congruentes (`paraleloO_de_dir`); `≤∥ ⟹ ∥*`
  (`paraleloD_de_dirLe`); en el mismo nivel, `≤∥` en los dos sentidos es `∥d`.
* **Unicidad de Playfair es un teorema** (`playfair_unicidad`).
* Si todo par tiene `m` (ℚ₊, Canedo, `Lin K`), `∥d` es `≅` (`paraleloDir_iff_cong`).

En los modelos:
* `DosH K`: `∥d` es estrictamente más fina que «no secantes»: `ℓ₁, ℓ₂` del contraejemplo son no
  secantes pero no paralelas por dirección, en todo nivel (`dosH_separa`).
* `LibreP`: `∥d` coincide con «no secantes» (`libreP_dir_iff`).
* `Afin K`: `∥d` coincide con «no secantes», el paralelismo afín usual (`afin_dir_iff`).
-/

set_option linter.style.show false
set_option linter.deprecated false
set_option linter.style.numericProjections false
set_option linter.style.longLine false

namespace Dimz

open Conglomerado EstructuraConglomerado

namespace EstructuraConglomerado

variable {𝒞 : Type*} [EstructuraConglomerado 𝒞]

/-- **Paralelas por dirección**: mismo nivel y la misma dirección común con todo objeto. -/
def ParaleloDir (C D : 𝒞) : Prop := δ C = δ D ∧ ∀ X : 𝒞, dComun C X = dComun D X

/-- **Dirección contenida** (niveles distintos): `δA ≤ δB` y `d(A,X) ≤ d(B,X)` para todo `X`. -/
def DirLe (A B : 𝒞) : Prop := δ A ≤ δ B ∧ ∀ X : 𝒞, dComun A X ≤ dComun B X

theorem paraleloDir_refl (C : 𝒞) : ParaleloDir C C := ⟨rfl, fun _ => rfl⟩

theorem paraleloDir_symm {C D : 𝒞} (h : ParaleloDir C D) : ParaleloDir D C :=
  ⟨h.1.symm, fun X => (h.2 X).symm⟩

theorem paraleloDir_trans {C D E : 𝒞} (h1 : ParaleloDir C D) (h2 : ParaleloDir D E) :
    ParaleloDir C E :=
  ⟨h1.1.trans h2.1, fun X => (h1.2 X).trans (h2.2 X)⟩

/-- `∥d` es una relación de equivalencia. -/
theorem paraleloDir_equiv : Equivalence (ParaleloDir (𝒞 := 𝒞)) :=
  ⟨paraleloDir_refl, paraleloDir_symm, paraleloDir_trans⟩

theorem dirLe_refl (A : 𝒞) : DirLe A A := ⟨le_rfl, fun _ => le_rfl⟩

theorem dirLe_trans {A B C : 𝒞} (h1 : DirLe A B) (h2 : DirLe B C) : DirLe A C :=
  ⟨h1.1.trans h2.1, fun X => (h1.2 X).trans (h2.2 X)⟩

/-- En el mismo nivel, la dirección contenida en los dos sentidos es `∥d`. -/
theorem paraleloDir_iff_dirLe {C D : 𝒞} : ParaleloDir C D ↔ DirLe C D ∧ DirLe D C :=
  ⟨fun h => ⟨⟨h.1.le, fun X => (h.2 X).le⟩, ⟨h.1.ge, fun X => (h.2 X).ge⟩⟩,
    fun ⟨h1, h2⟩ => ⟨le_antisymm h1.1 h2.1, fun X => le_antisymm (h1.2 X) (h2.2 X)⟩⟩

/-- Con Ax5, la dirección común de un objeto consigo mismo es su nivel. -/
theorem dComun_self [AxDireccion 𝒞] (C : 𝒞) : dComun C C = δ C := by
  have hmem : δ C ∈ dirSet C C := ⟨C, C, prop15a C, prop15a C, paraleloO_refl C, rfl⟩
  refine le_antisymm ?_ (le_csSup (bddAbove_dirSet C C) hmem)
  have := dComun_le (A := C) (B := C) ⟨_, hmem⟩
  rw [min_self] at this
  exact this

/-- **`∥d` implica «no secantes o congruentes»** (la noción `ParaleloO`). -/
theorem paraleloO_de_dir [AxDireccion 𝒞] {C D : 𝒞} (h : ParaleloDir C D) : ParaleloO C D := by
  refine paraleloO_iff_ax5.2 ⟨h.1, ?_⟩
  rw [dComun_comm, ← h.2 C, dComun_self]

/-- **`≤∥` implica el paralelismo amplio** `d(A,B) = mín(δA, δB)`. -/
theorem paraleloD_de_dirLe [AxDireccion 𝒞] {A B : 𝒞} (h : DirLe A B) : ParaleloD A B := by
  unfold ParaleloD
  rw [min_eq_left h.1]
  refine le_antisymm ?_ ?_
  · exact (dComun_le (AxDireccion.existe A B)).trans (min_le_left _ _)
  · have := h.2 A
    rw [dComun_self, dComun_comm] at this
    exact this

/-- **La transitividad en cadena vale para `≤∥`** (es un preorden). -/
theorem cadena_dir {A B C : 𝒞} (h1 : DirLe A B) (h2 : DirLe B C) : DirLe A C :=
  dirLe_trans h1 h2

/-- **Unicidad de Playfair** (teorema): si `P` está debajo de `C` y de `C'`, y las dos son
paralelas por dirección a `D`, entonces `C ≅ C'`. Vale en todo nivel. -/
theorem playfair_unicidad [AxDireccion 𝒞] {P C C' D : 𝒞} (hC : P ≤ᵤ C) (hC' : P ≤ᵤ C')
    (h1 : ParaleloDir C D) (h2 : ParaleloDir C' D) : C ≅ₜ C' :=
  paraleloO_con_m (paraleloO_de_dir (paraleloDir_trans h1 (paraleloDir_symm h2)))
    (prop22cO hC hC')

/-- Si todo par tiene `m`, `∥d` es la congruencia (no hay paralelas distintas). -/
theorem paraleloDir_iff_cong [AxDireccion 𝒞] (hm : ∀ A B : 𝒞, mExiste A B) {C D : 𝒞} :
    ParaleloDir C D ↔ C ≅ₜ D :=
  ⟨fun h => paraleloO_con_m (paraleloO_de_dir h) (hm C D),
    fun h => ⟨h.1, fun X => dComun_cong X h⟩⟩

end EstructuraConglomerado

/-! ## `Lin K`: paralelas por dirección = igualdad -/

namespace Sato

variable {K : Type*} [Field K]

theorem lin_dir_iff {C D : Lin K} : ParaleloDir C D ↔ C = D := by
  rw [paraleloDir_iff_cong RedModular.mExiste_siempre, RedModular.cong_iff]

/-! ## `DosH K`: «no secantes» no implica «paralelas por dirección» -/

/-- En todo nivel `k`, las rectas `ℓ₁, ℓ₂` del contraejemplo son no secantes pero no son
paralelas por dirección: con `ℓ₃` tienen direcciones comunes distintas. -/
theorem dosH_separa (k : ℤ) : ∃ ℓ₁ ℓ₂ : DosH K, δ ℓ₁ = k ∧ δ ℓ₂ = k ∧ ℓ₁ ≠ ℓ₂ ∧
    ParaleloO ℓ₁ ℓ₂ ∧ ¬ ParaleloDir ℓ₁ ℓ₂ := by
  obtain ⟨ℓ₁, ℓ₂, ℓ₃, R, -, -, h1, h2, h3, -, -, -, -, R1, R3, -, -, -, p12, p23, n13, ne13⟩ :=
    no_transitivo (K := K) k
  refine ⟨ℓ₁, ℓ₂, h1, h2, fun e => ?_, p12, fun hd => n13 ?_⟩
  · subst e; exact n13 p23
  · -- ℓ₂ ∥d ℓ₁ da d(ℓ₁,ℓ₃) = d(ℓ₂,ℓ₃) = δ; con ℓ₂ ∥ ℓ₃ eso fuerza ℓ₁ ∥ ℓ₃
    refine paraleloO_iff_ax5.2 ⟨h1.trans h3.symm, ?_⟩
    rw [hd.2 ℓ₃, (paraleloO_iff_ax5.1 p23).2, ← hd.1]

end Sato

/-! ## `LibreP`: paralelas por dirección = no secantes -/

namespace LibreP

theorem libreP_dir_iff {C D : LibreP} : ParaleloDir C D ↔ ParaleloO C D := by
  classical
  refine ⟨paraleloO_de_dir, fun h => ?_⟩
  by_cases e : C = D
  · subst e; exact paraleloDir_refl C
  obtain ⟨s0, s1, hj⟩ := paralelo_distinto h e
  refine ⟨h.1, fun X => ?_⟩
  have hC := C.ok
  have hD := D.ok
  have hX := X.ok
  rw [dComun_formula, dComun_formula]
  set a := C.v ⊓ X.v with ha
  set b := D.v ⊓ X.v with hb
  have key : a = b + Finsupp.single 0 (a 0 - b 0) + Finsupp.single 1 (a 1 - b 1) := by
    ext j
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]
    by_cases j0 : j = 0
    · subst j0; simp
    by_cases j1 : j = 1
    · subst j1; simp
    rw [if_neg j0, if_neg j1, add_zero, add_zero, ha, hb, infAp, infAp,
      hj j (by omega)]
  have hdeg : degP a = degP b + (a 0 - b 0) + (a 1 - b 1) := by
    conv_lhs => rw [key]
    simp only [map_add, degP_single]
  unfold okP at hC hD hX
  have a0 : a 0 = min (C.v 0) (X.v 0) := infAp _ _ _
  have a1 : a 1 = min (C.v 1) (X.v 1) := infAp _ _ _
  have b0 : b 0 = min (D.v 0) (X.v 0) := infAp _ _ _
  have b1 : b 1 = min (D.v 1) (X.v 1) := infAp _ _ _
  by_cases pa : okP a <;> by_cases pb : okP b <;> simp only [pa, pb, if_true, if_false] <;>
    unfold okP at pa pb <;> omega

end LibreP

/-! ## Fórmula de la dirección común en un orden graduado afín -/

namespace RedGraduada

variable {P : Type*} [SemilatticeSup P] [RedAfin P]

open scoped Classical in
/-- `d(A,B) = μ(A,B) + ε`, con `ε = 0` si hay cota inferior común y `ε = 1` si no. -/
theorem dComun_eq_mu (A B : P) :
    dComun A B = RedAfin.μ A B + if (∃ E, E ≤ A ∧ E ≤ B) then 0 else 1 := by
  by_cases h : ∃ E, E ≤ A ∧ E ≤ B
  · rw [if_pos h, add_zero]
    obtain ⟨E, hEA, hEB⟩ := h
    obtain ⟨I, hIA, hIB, hI⟩ := RedAfin.inf_cond A B E hEA hEB
    rw [AxDireccion.con_m A B (mExiste_iff.2 ⟨E, hEA, hEB⟩), mVal_eq hIA hIB hI,
      RedAfin.μ_inf A B I hIA hIB hI]
  · rw [if_neg h]
    have h1 := AxDireccion.sin_m A B (fun hm => h (mExiste_iff.1 hm))
    rw [MValO_eq, RedAfin.μ_sup, delta_eq, delta_eq] at h1
    omega

end RedGraduada

/-! ## `Afin K`: paralelas por dirección = paralelismo afín usual -/

namespace Sato

open Finsupp Module

variable {K : Type*} [Field K]

/-- El hiperplano `H = {f : f 0 = 0}`. -/
noncomputable def H0 : Submodule K (ℤ →₀ K) := LinearMap.ker (Finsupp.lapply 0)

theorem mem_H0 {f : ℤ →₀ K} : f ∈ (H0 : Submodule K (ℤ →₀ K)) ↔ f 0 = 0 := by
  simp [H0, Finsupp.lapply_apply]

theorem ventana_H0 {W : Submodule K (ℤ →₀ K)} {a b : ℤ} (h : Ventana W a b) (ha : a ≤ 0) :
    Ventana (W ⊓ H0) a b :=
  ⟨h.1, le_inf h.2.1 fun _ hf => mem_H0.2 (apply_eq_zero_of_mem_S hf ha), inf_le_left.trans h.2.2⟩

/-- Si `W ⊄ H`, `W ⊓ H` está un nivel abajo de `W`. -/
theorem dimRel_H0 {W : Submodule K (ℤ →₀ K)} {a b : ℤ} (h : Ventana W a b) (ha : a ≤ 0)
    {f : ℤ →₀ K} (hf : f ∈ W) (hf0 : f 0 ≠ 0) : dimRel W = dimRel (W ⊓ H0) + 1 := by
  obtain ⟨x, hxW, hx, hx0⟩ := afin_window h ha hf hf0
  have hv := ventana_H0 h ha
  obtain ⟨hv', hd⟩ := paso hv hx fun hm => hx0 (mem_H0.1 (Submodule.mem_inf.1 hm).2)
  have e : W ⊓ H0 ⊔ K ∙ x = W := by
    refine le_antisymm (sup_le inf_le_left ((Submodule.span_singleton_le_iff_mem _ _).2 hxW))
      fun w hw => ?_
    have hsplit : w = (w - (w 0 / x 0) • x) + (w 0 / x 0) • x := by abel
    rw [hsplit]
    refine Submodule.add_mem_sup (Submodule.mem_inf.2 ⟨sub_mem hw (Submodule.smul_mem _ _ hxW),
      mem_H0.2 ?_⟩) (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self x))
    simp [div_mul_cancel₀ _ hx0]
  rw [show dimRel W = dimRel (W ⊓ H0 ⊔ K ∙ x) by rw [e], hd]

theorem eq_of_le_dimRel {W W' : Submodule K (ℤ →₀ K)} {a b : ℤ} (h : Ventana W a b)
    (h' : Ventana W' a b) (hle : W ≤ W') (hd : dimRel W = dimRel W') : W = W' := by
  by_contra hne
  have := dimRel_lt h h' (lt_of_le_of_ne hle hne)
  omega

namespace Afin

/-- En el modelo afín, `d(C,X) = dimRel (C ∩ X ∩ H) + 1` para todo par: la dirección común es
la dimensión de la intersección de las «direcciones» (las trazas en `H`), más uno. -/
theorem dComun_afin (C X : Afin K) : dComun C X = dimRel (C.1 ⊓ X.1 ⊓ H0) + 1 := by
  classical
  rw [RedGraduada.dComun_eq_mu]
  obtain ⟨a, b, ha, hC, hX⟩ := ventana2 C.2.1 X.2.1
  have hv : Ventana (C.1 ⊓ X.1) a b := hC.inf hX
  show dimRel (C.1 ⊓ X.1) + _ = _
  by_cases h : ∃ E : Afin K, E ≤ C ∧ E ≤ X
  · rw [if_pos h, add_zero]
    obtain ⟨E, hEC, hEX⟩ := h
    obtain ⟨f, hf, hf0⟩ := E.2.2
    exact dimRel_H0 hv ha (Submodule.mem_inf.2 ⟨le_def.1 hEC hf, le_def.1 hEX hf⟩) hf0
  · rw [if_neg h]
    have hsub : C.1 ⊓ X.1 ≤ H0 := fun g hg => mem_H0.2 (by
      by_contra hg0
      exact h ⟨⟨C.1 ⊓ X.1, conm_inf C X, g, hg, hg0⟩, show C.1 ⊓ X.1 ≤ C.1 from inf_le_left,
        show C.1 ⊓ X.1 ≤ X.1 from inf_le_right⟩)
    rw [inf_eq_left.2 hsub]

/-- Dos paralelas afines distintas tienen la misma traza en `H` (la misma dirección). -/
theorem traza {C D : Afin K} (h : ParaleloO C D) (hne : C ≠ D) : C.1 ⊓ H0 = D.1 ⊓ H0 := by
  obtain ⟨hδ, hc | ⟨hm, hM⟩⟩ := h
  · exact absurd (RedGraduada.cong_iff.1 hc) hne
  obtain ⟨a, b, ha, hC, hD⟩ := ventana2 C.2.1 D.2.1
  have hsub : C.1 ⊓ D.1 ≤ H0 := fun g hg => mem_H0.2 (by
    by_contra hg0
    exact hm (RedGraduada.mExiste_iff.2 ⟨⟨C.1 ⊓ D.1, conm_inf C D, g, hg, hg0⟩,
      show C.1 ⊓ D.1 ≤ C.1 from inf_le_left, show C.1 ⊓ D.1 ≤ D.1 from inf_le_right⟩))
  have hmod := dimRel_modular hC hD
  rw [RedGraduada.MValO_eq] at hM
  have hδ' : dimRel C.1 = dimRel D.1 := hδ
  have hM' : dimRel (C.1 ⊔ D.1) = dimRel C.1 + 1 := hM
  obtain ⟨f, hf, hf0⟩ := C.2.2
  obtain ⟨g, hg, hg0⟩ := D.2.2
  have dC := dimRel_H0 hC ha hf hf0
  have dD := dimRel_H0 hD ha hg hg0
  have hI : Ventana (C.1 ⊓ D.1) a b := hC.inf hD
  have e1 := eq_of_le_dimRel hI (ventana_H0 hC ha) (le_inf inf_le_left hsub) (by omega)
  have e2 := eq_of_le_dimRel hI (ventana_H0 hD ha) (le_inf inf_le_right hsub) (by omega)
  rw [← e1, ← e2]

/-- **En el modelo afín, paralelas por dirección = paralelismo afín usual.** -/
theorem afin_dir_iff {C D : Afin K} : ParaleloDir C D ↔ ParaleloO C D := by
  refine ⟨paraleloO_de_dir, fun h => ?_⟩
  by_cases e : C = D
  · subst e; exact paraleloDir_refl C
  refine ⟨h.1, fun X => ?_⟩
  rw [dComun_afin, dComun_afin, inf_right_comm C.1 X.1 H0, traza h e, inf_right_comm]

/-- Corolario: el paralelismo afín es transitivo. -/
theorem afin_transitivo : TransMismoNivel (Afin K) := fun _ _ _ h1 h2 =>
  afin_dir_iff.1 (paraleloDir_trans (afin_dir_iff.2 h1) (afin_dir_iff.2 h2))

end Afin

end Sato

/-- **LibreP**: no secantes = paralelas por dirección, así que es transitiva (otra prueba). -/
theorem libreP_transitivo_dir : TransMismoNivel LibreP := fun _ _ _ h1 h2 =>
  LibreP.libreP_dir_iff.1 (paraleloDir_trans (LibreP.libreP_dir_iff.2 h1)
    (LibreP.libreP_dir_iff.2 h2))

end Dimz
