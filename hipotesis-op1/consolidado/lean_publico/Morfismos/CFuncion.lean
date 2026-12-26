import Morfismos.Limites
import Dimz.Exponentes

/-!
# c-funciones: alcance

* `CFun f`: c-función dada como relación.
* `cfun_saturada`: toda función que respeta `≅` da una c-función relacional, y al revés.
* `invertible_iff`: c-función biyectiva (con sobreyectividad literal) ⟺ la inversa es c-función.
* `sobre_literal_falla`: con la sobreyectividad literal, la función `q ↦ q` de `ℚ₊` en `ℚ^×`, que es
  biyectiva módulo `≅`, no es invertible; saturada sí.
* `pdim_biyectiva`: entre conglomerados numerables con todos los niveles infinitos hay siempre una
  biyección que conserva el nivel. Con eso, `ningun_axioma`: las c-funciones biyectivas que son
  p-dim no conservan ninguno de los axiomas Ax1–Ax5, ni la existencia de `m`.
-/

set_option linter.style.show false
set_option linter.style.numericProjections false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedVariables false

namespace Dimz.Morfismos

open Conglomerado EstructuraConglomerado OrdenGrad Producto

section Relacional

variable {𝒞 𝒜 : Type*} [EstructuraConglomerado 𝒞] [EstructuraConglomerado 𝒜]

/-- c-función, como relación. -/
structure CFun (f : 𝒞 → 𝒜 → Prop) : Prop where
  total : ∀ A, ∃ X, f A X
  cong : ∀ A B X Y, f A X → f B Y → A ≅ₜ B → X ≅ₜ Y

/-- Inyectiva y sobreyectiva, en el sentido literal. -/
def CFun.Iny (f : 𝒞 → 𝒜 → Prop) : Prop := ∀ A B X Y, f A X → f B Y → X ≅ₜ Y → A ≅ₜ B
def CFun.SobreLit (f : 𝒞 → 𝒜 → Prop) : Prop := ∀ X, ∃ A, f A X

/-- Toda c-función relacional contiene una función que respeta `≅`. -/
theorem cfun_seleccion {f : 𝒞 → 𝒜 → Prop} (h : CFun f) :
    ∃ φ : 𝒞 → 𝒜, (∀ A, f A (φ A)) ∧ EsC φ := by
  choose φ hφ using h.total
  exact ⟨φ, hφ, fun A B e => h.cong _ _ _ _ (hφ A) (hφ B) e⟩

/-- La saturación `{(A,X) : X ≅ φA}` de una función que respeta `≅` es c-función. -/
theorem cfun_saturada {φ : 𝒞 → 𝒜} (h : EsC φ) : CFun (fun A X => X ≅ₜ φ A) :=
  ⟨fun A => ⟨φ A, cong_refl _⟩, fun A B _ _ h1 h2 e => h1.trans ((h A B e).trans h2.symm)⟩

/-- Para la saturada, la sobreyectividad literal es la sobreyectividad módulo `≅`. -/
theorem saturada_sobre {φ : 𝒞 → 𝒜} :
    CFun.SobreLit (fun A X => X ≅ₜ φ A) ↔ CSobre φ :=
  ⟨fun h X => (h X).imp fun _ e => e.symm, fun h X => (h X).imp fun _ e => e.symm⟩

/-- **Biyectiva ⟺ invertible** con la sobreyectividad literal. -/
theorem invertible_iff {f : 𝒞 → 𝒜 → Prop} :
    CFun (fun X A => f A X) ↔ CFun.Iny f ∧ CFun.SobreLit f :=
  ⟨fun h => ⟨fun A B X Y h1 h2 e => h.cong X Y A B h1 h2 e, h.total⟩,
    fun h => ⟨h.2, fun X Y A B h1 h2 e => h.1 A B X Y h1 h2 e⟩⟩

end Relacional

/-! ## La sobreyectividad debe pedirse módulo `≅` -/

/-- `q ↦ q`, de `ℚ₊` en `ℚ^×` (`Libre ℕ Bool`: exponentes y signo). -/
def incSigno (A : Qpos) : Libre ℕ Bool := ⟨A.v, true⟩

/-- `q ↦ q` conserva todo y es biyectiva módulo `≅`; su grafo no es sobreyectivo en el sentido
literal (no toca los negativos), así que su inversa relacional no es c-función. La saturada sí. -/
theorem sobre_literal_falla :
    EsT incSigno ∧ EsC incSigno ∧ CIny incSigno ∧ CSobre incSigno ∧
      ¬ CFun.SobreLit (fun A X => X = incSigno A) ∧
      CFun (fun (X : Libre ℕ Bool) (A : Qpos) => X ≅ₜ incSigno A) := by
  have hc : EsC incSigno := fun A B e => Libre.cong_iff.2 (show A.v = B.v from Libre.cong_iff.1 e)
  have hi : CIny incSigno := fun A B e =>
    Libre.cong_iff.2 (show (incSigno A).v = (incSigno B).v from Libre.cong_iff.1 e)
  have hs : CSobre incSigno := fun X => ⟨⟨X.v, ()⟩, Libre.cong_iff.2 rfl⟩
  refine ⟨fun A B e => e, hc, hi, hs, fun h => ?_, ?_⟩
  · obtain ⟨A, hA⟩ := h ⟨0, false⟩
    have := congrArg Libre.w hA
    simp [incSigno] at this
  · refine (invertible_iff (f := fun (A : Qpos) X => X ≅ₜ incSigno A)).2
      ⟨fun A B X Y h1 h2 e => hi _ _ (h1.symm.trans (e.trans h2)), saturada_sobre.2 hs⟩

/-! ## p-dim y biyectiva: no conserva ningún axioma -/

section Pdim

variable {𝒞 𝒜 : Type*} [EstructuraConglomerado 𝒞] [EstructuraConglomerado 𝒜]

/-- Todos los niveles infinitos. -/
def NivelesInf (𝒞 : Type*) [EstructuraConglomerado 𝒞] : Prop :=
  ∀ z : ℤ, Infinite {A : 𝒞 // δ A = z}

/-- **Biyección que conserva el nivel** entre conglomerados numerables con niveles infinitos. -/
theorem pdim_biyectiva [Countable 𝒞] [Countable 𝒜] (h1 : NivelesInf 𝒞) (h2 : NivelesInf 𝒜) :
    ∃ e : 𝒞 ≃ 𝒜, ∀ A, δ (e A) = δ A := by
  have key : ∀ z : ℤ, Nonempty ({A : 𝒞 // δ A = z} ≃ {X : 𝒜 // δ X = z}) := fun z => by
    have := h1 z
    have := h2 z
    have := Classical.choice (nonempty_denumerable {A : 𝒞 // δ A = z})
    have := Classical.choice (nonempty_denumerable {X : 𝒜 // δ X = z})
    exact ⟨Denumerable.equiv₂ _ _⟩
  let k := fun z => Classical.choice (key z)
  refine ⟨(Equiv.sigmaFiberEquiv (δ : 𝒞 → ℤ)).symm.trans
    ((Equiv.sigmaCongrRight k).trans (Equiv.sigmaFiberEquiv (δ : 𝒜 → ℤ))), fun A => ?_⟩
  exact (k (δ A) ⟨A, rfl⟩).2

end Pdim

theorem inf_de_iny {𝒞 : Type*} [EstructuraConglomerado 𝒞]
    (g : ℤ → ℤ → 𝒞) (h : ∀ z n, δ (g z n) = z) (hi : ∀ z, Function.Injective (g z)) :
    NivelesInf 𝒞 := fun z =>
  Infinite.of_injective (fun n : ℤ => (⟨g z n, h z n⟩ : {A : 𝒞 // δ A = z}))
    fun _ _ e => hi z (congrArg Subtype.val e)

/-- Vector con `n` y `z − n` en las coordenadas `0` y `1`. -/
noncomputable def par (z n : ℤ) : ℕ →₀ ℤ := Finsupp.single 0 n + Finsupp.single 1 (z - n)

theorem deg_par (z n : ℤ) : LibreN.deg (par z n) = z := by
  rw [par, map_add, LibreN.deg_single, LibreN.deg_single]; ring

theorem par_iny (z : ℤ) : Function.Injective (par z) := fun a b e => by
  have := congrArg (· 0) e
  simpa [par] using this

theorem inf_Q {Q : Type*} [PartialOrder Q] [QGrad Q] : NivelesInf (Q × (ℕ →₀ ℤ)) := by
  obtain ⟨q⟩ := QGrad.ne (Q := Q)
  refine inf_de_iny (fun z n => (q, par (z - QGrad.rq q) n)) (fun z n => ?_) fun z a b e => ?_
  · rw [delta_eqP, deg_par]; ring
  · exact par_iny _ (congrArg Prod.snd e)

theorem inf_Qpos : NivelesInf Qpos :=
  inf_de_iny (fun z n => ⟨par z n, ()⟩) (fun z n => deg_par z n)
    fun z _ _ e => par_iny z (congrArg Libre.v e)

theorem inf_caja {G : ℤ → Prop} [CondCaja G] : NivelesInf (Caja G) := by
  have x0 := Classical.choice (no_vacio : Nonempty (Caja G))
  refine inf_de_iny (fun z n => Caja.mv x0 n (z - LibreN.deg x0.1 - n)) (fun z n => ?_)
    fun z a b e => ?_
  · show LibreN.deg _ = z
    rw [Caja.deg_mv]; ring
  · have := congrArg (fun x : Caja G => x.1 0) e
    simp only [Caja.mv_ap0] at this
    omega

instance : Countable Qpos := by
  have : Function.Injective (fun A : Qpos => A.v) := fun A B e => Libre.ext e rfl
  exact this.countable

instance {G : ℤ → Prop} [CondCaja G] : Countable (Caja G) :=
  inferInstanceAs (Countable {x : ℕ →₀ ℤ // _})

/-- De una biyección de tipos a c-función c-biyectiva, si `≅` es la igualdad en los dos lados. -/
theorem c_biyectiva {𝒞 𝒜 : Type*} [EstructuraConglomerado 𝒞] [EstructuraConglomerado 𝒜]
    (h1 : ∀ A B : 𝒞, A ≅ₜ B ↔ A = B) (h2 : ∀ A B : 𝒜, A ≅ₜ B ↔ A = B) (e : 𝒞 ≃ 𝒜) :
    EsC e ∧ CIny e ∧ CSobre e :=
  ⟨fun A B h => (h2 _ _).2 (congrArg e ((h1 _ _).1 h)),
    fun A B h => (h1 _ _).2 (e.injective ((h2 _ _).1 h)),
    fun X => ⟨e.symm X, (h2 _ _).2 (e.apply_symm_apply X)⟩⟩

/-- `φ` es p-dim y c-función c-biyectiva. -/
def PdimBiy {𝒞 𝒜 : Type*} [EstructuraConglomerado 𝒞] [EstructuraConglomerado 𝒜] (φ : 𝒞 → 𝒜) :
    Prop := EsPdim φ ∧ EsC φ ∧ CIny φ ∧ CSobre φ

theorem cong_Qpos (A B : Qpos) : A ≅ₜ B ↔ A = B :=
  ⟨fun h => Libre.ext (Libre.cong_iff.1 h) rfl, fun h => h ▸ cong_refl A⟩

theorem biy_de {𝒜 : Type*} [EstructuraConglomerado 𝒜] [Countable 𝒜] (h : NivelesInf 𝒜)
    (hc : ∀ A B : 𝒜, A ≅ₜ B ↔ A = B) : ∃ φ : Qpos → 𝒜, PdimBiy φ := by
  obtain ⟨e, he⟩ := pdim_biyectiva inf_Qpos h
  exact ⟨e, he, c_biyectiva cong_Qpos hc e⟩

open Separador1 in
/-- **Una c-función c-biyectiva que conserva el nivel no conserva ningún axioma.** Desde `ℚ₊`, que
cumple todo, hay una hacia un conglomerado que falla Ax1, otra hacia uno que falla Ax2, y lo mismo
con Ax3.a, Ax3.b, Ax4 y Ax5; y otra hacia uno con pares sin `m`. -/
theorem ningun_axioma :
    (∃ φ : MDup → MPunto, PdimBiy φ ∧ Ax1 MPunto ∧ ¬ Ax1 MDup) ∧
    (∃ φ : Qpos → MCorbata, PdimBiy φ ∧ ¬ Ax2O MCorbata) ∧
    (∃ φ : Qpos → SMas, PdimBiy φ ∧ ¬ Ax3a SMas) ∧
    (∃ φ : Qpos → SMenos, PdimBiy φ ∧ ¬ Ax3b SMenos) ∧
    (∃ φ : Qpos → MHex, PdimBiy φ ∧ ¬ ModularO MHex) ∧
    (∃ φ : Qpos → MGancho, PdimBiy φ ∧ ¬ Ax5i MGancho) ∧
    (∃ φ : Qpos → MUve, PdimBiy φ ∧ (∀ A B : Qpos, mExiste A B) ∧ ∃ A B : MUve, ¬ mExiste A B) := by
  have : Countable Corbata := Finite.to_countable
  have : Countable Hexagono := Finite.to_countable
  have : Countable Gancho := Finite.to_countable
  have : Countable Uve := Finite.to_countable
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨-, h2, h3, h4, h5⟩ := duplicado_ax1
    exact ⟨Dup.π, ⟨fun x => Dup.hδ x, (fun A B => (h2.cong_iff A B).1),
      (fun A B => (h2.cong_iff A B).2), fun X => (h3 X).imp fun _ e => by rw [e]; exact cong_refl _⟩, h4, h5⟩
  · exact (biy_de inf_Q OrdenGrad.cong_iff).imp fun _ h => ⟨h, corbata_no_ax2O⟩
  · exact (biy_de inf_caja OrdenGrad.cong_iff).imp fun _ h => ⟨h, sMas_falla_ax3a⟩
  · exact (biy_de inf_caja OrdenGrad.cong_iff).imp fun _ h => ⟨h, sMenos_falla_ax3b⟩
  · exact (biy_de inf_Q OrdenGrad.cong_iff).imp fun _ h => ⟨h, hex_falla_ax4⟩
  · exact (biy_de inf_Q OrdenGrad.cong_iff).imp fun _ h => ⟨h, gancho_falla_ax5i⟩
  · exact (biy_de inf_Q OrdenGrad.cong_iff).imp fun _ h =>
      ⟨h, fun A B => (Libre.mExiste_mVal A B).1, _, _, uve_encaja.2.1⟩

/-! ## Una relación-T que no es c-función -/

/-- De `ℚ^×` en `ℚ₊`: `q ↦ 2^(δq)` si `δq < 0`, o si `δq = 0` y `q > 0`; `q ↦ 3·2^(δq−1)` en los demás
casos. -/
noncomputable def noC (A : Libre ℕ Bool) : Qpos :=
  if δ A < 0 ∨ (δ A = 0 ∧ A.w = true) then ⟨Finsupp.single 0 (δ A), ()⟩
  else ⟨Finsupp.single 0 (δ A - 1) + Finsupp.single 1 1, ()⟩

/-- **Una relación-T no tiene por qué ser c-función**, aunque los dos sean modelos del sistema: en
`ℚ^×`, `1 ≅ −1`, y van a `1` y a `3/2`. -/
theorem T_no_c : EsT noC ∧ ¬ EsC noC := by
  constructor
  · intro A B e
    have h := D0 _ _ e
    rw [Libre.t_iff]
    unfold noC
    by_cases hA : δ A < 0 ∨ (δ A = 0 ∧ A.w = true)
    · by_cases hB : δ B < 0 ∨ (δ B = 0 ∧ B.w = true)
      · rw [if_pos hA, if_pos hB]
        exact ⟨0, by rw [h, ← Finsupp.single_add]⟩
      · rw [if_pos hA, if_neg hB]
        exact ⟨1, by rw [h]; simp⟩
    · have hB : ¬ (δ B < 0 ∨ (δ B = 0 ∧ B.w = true)) := by
        push Not at hA ⊢
        exact ⟨by omega, fun h0 => by omega⟩
      rw [if_neg hA, if_neg hB]
      refine ⟨0, ?_⟩
      show Finsupp.single 0 (δ B - 1) + Finsupp.single 1 1 =
        Finsupp.single 0 (δ A - 1) + Finsupp.single 1 1 + Finsupp.single 0 1
      rw [h, add_right_comm, ← Finsupp.single_add]
      congr 2; ring
  · intro h
    have h1 : δ (⟨0, true⟩ : Libre ℕ Bool) = 0 := map_zero Libre.deg
    have h2 : δ (⟨0, false⟩ : Libre ℕ Bool) = 0 := map_zero Libre.deg
    have e := Libre.cong_iff.1 (h ⟨0, true⟩ ⟨0, false⟩ (Libre.cong_iff.2 rfl))
    unfold noC at e
    rw [if_pos (Or.inr ⟨h1, rfl⟩), if_neg (by rw [h2]; simp)] at e
    have := congrArg (· 1) e
    simp at this

end Dimz.Morfismos
