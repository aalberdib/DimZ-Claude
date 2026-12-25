import AnillosFondos.PegaTecho
import AnillosFondos.Techo

/-!
# Dos anillos bajo un mismo techo

* `modelo_de_pega`: un orden graduado `G` con supremos, ínfimos y fórmula modular para las parejas con cota
  inferior, y con la condición finita del Ax5, da el modelo `G × ℤ^(ℕ)` del sistema mínimo.
* `techo_modelo`: si `D₁` y `D₂` tienen el mismo cardinal, hay un modelo del sistema mínimo con dos planos
  `[o₁, Ω]` y `[o₂, Ω]` de anillos `D₁` y `D₂`, con el mismo techo y un hiperplano común; `o₁` y `o₂` no tienen
  cota inferior común y `o₁ ⊔ o₂` es sucesor de los dos. El fondo está en cualquier nivel `m ∈ ℤ`.
* `mismo_techo_minimo`: en todo modelo del sistema mínimo esa es la única excepción.
* `ejemplo_techo`: `ℝ` y `ℂ`, con los fondos en el nivel `-5` y el techo en el nivel `-2`.
-/

set_option linter.unusedSectionVars false

namespace AnillosFondos

open Module Resto Resto.Valuado Dimz Dimz.Producto Dimz.LibreN

universe u

theorem modelo_de_pega {G : Type*} [PartialOrder G] [QGrad G]
    (hs : ∀ p q : G, ∃ e, p ≤ e ∧ q ≤ e ∧ ∀ z, p ≤ z → q ≤ z → e ≤ z)
    (h : ∀ p q : G, (∃ c, c ≤ p ∧ c ≤ q) → ∃ e i, p ≤ e ∧ q ≤ e ∧ (∀ z, p ≤ z → q ≤ z → e ≤ z) ∧
      i ≤ p ∧ i ≤ q ∧ (∀ z, z ≤ p → z ≤ q → z ≤ i) ∧
      QGrad.rq e + QGrad.rq i = QGrad.rq p + QGrad.rq q)
    (hp : ParQ G) : EstructuraConglomerado.SistemaMinimo (G × (ℕ →₀ ℤ)) := by
  have hi : InfQ G := fun p q hc => by
    obtain ⟨e, i, -, -, -, h4, h5, h6, -⟩ := h p q hc; exact ⟨i, h4, h5, h6⟩
  have hm : ModQ G := fun p q hc => by
    obtain ⟨e, i, h1, h2, h3, h4, h5, h6, h7⟩ := h p q hc
    exact ⟨e, i, h1, h2, fun z a b => rq_le (h3 z a b), h4, h5, fun z a b => rq_le (h6 z a b), h7⟩
  have i2 := ax2O hs hi
  have i4 := modularO hm
  exact EstructuraConglomerado.completo_iff_minimo.1
    ⟨inferInstance, i2, EstructuraConglomerado.ax3O_iff_orden.2 inferInstance, i4,
      EstructuraConglomerado.axDireccion_iff_ax5i.2 (ax5i hp)⟩

/-- **Dos planos con el mismo techo.** Para todo par `D₁`, `D₂` con el mismo cardinal y todo nivel `m` hay un
modelo del sistema mínimo con ventanas `[o₁, Ω]` y `[o₂, Ω]` de altura 3 y anillos `D₁` y `D₂`, con un
hiperplano común `H`, sin cota inferior común de los fondos y con `j = o₁ ⊔ o₂` sucesor de los dos. -/
theorem techo_modelo {D₁ D₂ : Type u} [DivisionRing D₁] [DivisionRing D₂] (f : D₁ ≃ D₂) (m : ℤ) :
    ∃ (P : Type u) (_ : PartialOrder P) (_ : EstructuraConglomerado P),
      EstructuraConglomerado.SistemaMinimo P ∧
      (∀ A B : P, EstructuraConglomerado.U A B ↔ A ≤ B) ∧
      ∃ o₁ o₂ j H Ω : P, o₁ ≤ j ∧ o₂ ≤ j ∧ (∀ z, o₁ ≤ z → o₂ ≤ z → j ≤ z) ∧ j ≤ H ∧ H ≤ Ω ∧
        (¬ ∃ z, z ≤ o₁ ∧ z ≤ o₂) ∧
        Conglomerado.δ o₁ = m ∧ Conglomerado.δ o₂ = m ∧ Conglomerado.δ j = m + 1 ∧
        Conglomerado.δ H = m + 2 ∧ Conglomerado.δ Ω = m + 3 ∧
        Coord D₁ 3 o₁ Ω ∧ Coord D₂ 3 o₂ Ω := by
  obtain ⟨g₁⟩ := medio_dos D₁
  obtain ⟨g₂⟩ := medio_dos D₂
  obtain ⟨e⟩ := iso_de_medio two_pos le_rfl ((g₁.symm.trans f.optionCongr).trans g₂)
  obtain ⟨X, -, hX, -, ⟨eX⟩, -⟩ := hay_codim D₁ (N := 3) (h := 2) (by norm_num)
  obtain ⟨Y, -, hY, -, ⟨eY⟩, -⟩ := hay_codim D₂ (N := 3) (h := 2) (by norm_num)
  let φ : Set.Ici X ≃o Set.Ici Y := (eX.trans e).trans eY.symm
  have pA := subPasos (D := D₁) (V := Fin 3 → D₁)
  have pB := subPasos (D := D₂) (V := Fin 3 → D₂)
  have vX : v X = v (⊥ : Submodule D₁ (Fin 3 → D₁)) + 1 := by
    rw [v_sub, v_sub, finrank_bot]; push_cast; omega
  have vY : v Y = v (⊥ : Submodule D₂ (Fin 3 → D₂)) + 1 := by
    rw [v_sub, v_sub, finrank_bot]; push_cast; omega
  let _ : QGrad (PegaT φ) := PegaT.grad pA pB vY
  have vT : v (⊤ : Submodule D₁ (Fin 3 → D₁)) = 3 := by
    rw [v_sub, finrank_top, finrank_fin_fun]; rfl
  have v0 : v (⊥ : Submodule D₁ (Fin 3 → D₁)) = 0 := by rw [v_sub, finrank_bot]; rfl
  obtain ⟨W, w1, w2, w3⟩ := pA X ⊤ (lt_of_le_of_ne le_top fun E => by rw [E, vT, v0] at vX; omega)
  obtain ⟨z, hz⟩ := hay_deg m
  let o₂ : PegaT φ := .inr ⊥ (PegaT.not_y_bot vY)
  have hr (a : Submodule D₁ (Fin 3 → D₁)) : QGrad.rq (PegaT.inl a : PegaT φ) = v a := rfl
  have hr2 : QGrad.rq o₂ = 0 := by
    show v (⊥ : Submodule D₂ (Fin 3 → D₂)) - (v Y - v X) = 0
    omega
  have hψ : PegaT.ψ φ ⊤ = ⊤ := by
    have h1 : φ.symm ⟨⊤, Set.mem_Ici.2 le_top⟩ ≤ ⟨⊤ ⊔ X, Set.mem_Ici.2 le_sup_right⟩ :=
      (le_top.trans le_sup_left : (φ.symm _).1 ≤ ⊤ ⊔ X)
    rw [φ.symm_apply_le] at h1
    exact top_le_iff.1 h1
  refine ⟨PegaT φ × (ℕ →₀ ℤ), inferInstance, inferInstance,
    modelo_de_pega PegaT.sup_ex (PegaT.inf_ex pA pB) (PegaT.par_ex vX vY),
    fun _ _ => OrdenGrad.u_iff _ _, (.inl ⊥, z), (o₂, z), (.inl X, z), (.inl W, z), (.inl ⊤, z),
    ⟨(bot_le : ⊥ ≤ X), le_rfl⟩, ⟨(PegaT.χ_bot (φ := φ)).le, le_rfl⟩, ?_, ⟨w1, le_rfl⟩,
    ⟨(le_top : W ≤ ⊤), le_rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨a | ⟨b, hb⟩, w⟩ h1 h2
    · exact ⟨(PegaT.χ_bot (φ := φ)).ge.trans h2.1, h1.2⟩
    · exact absurd h1.1 id
  · rintro ⟨c, h1, h2⟩
    exact PegaT.sin_cota (φ := φ) vX vY ⟨c.1, h1.1, h2.1⟩
  · rw [delta_eqP, hz]; dsimp only; rw [hr, v0]; ring
  · rw [delta_eqP, hz]; dsimp only; rw [hr2]; ring
  · rw [delta_eqP, hz]; dsimp only; rw [hr]; omega
  · rw [delta_eqP, hz]; dsimp only; rw [hr]; omega
  · rw [delta_eqP, hz]; dsimp only; rw [hr]; omega
  · exact ⟨((isoIzq _ _ z).trans (PegaT.isoA φ)).trans
      ((Set.orderIsoOfEq _ _ Set.Icc_bot_top).trans OrderIso.Set.univ)⟩
  · refine ⟨((isoIzq _ _ z).trans (PegaT.isoB φ vY (Ω := ⊤) le_top)).trans ?_⟩
    exact (Set.orderIsoOfEq _ _ (by rw [hψ, Set.Icc_bot_top])).trans OrderIso.Set.univ

/-- Ejemplo: `ℝ` y `ℂ`, dos planos con los fondos en el nivel `-5` y el mismo techo en el nivel `-2`. -/
theorem ejemplo_techo : ∃ (P : Type) (_ : PartialOrder P) (_ : EstructuraConglomerado P),
    EstructuraConglomerado.SistemaMinimo P ∧ (∀ A B : P, EstructuraConglomerado.U A B ↔ A ≤ B) ∧
      ∃ o₁ o₂ H Ω : P, o₁ ≤ H ∧ o₂ ≤ H ∧ H ≤ Ω ∧ (¬ ∃ z, z ≤ o₁ ∧ z ≤ o₂) ∧
        Conglomerado.δ o₁ = -5 ∧ Conglomerado.δ o₂ = -5 ∧ Conglomerado.δ H = -3 ∧
        Conglomerado.δ Ω = -2 ∧ Coord ℝ 3 o₁ Ω ∧ Coord ℂ 3 o₂ Ω ∧ ¬ Nonempty (ℝ ≃+* ℂ) := by
  have f : Nonempty (ℝ ≃ ℂ) := Cardinal.eq.1 (by rw [Cardinal.mk_real, Cardinal.mk_complex])
  obtain ⟨f⟩ := f
  obtain ⟨P, i, j, h0, hu, o₁, o₂, J, H, Ω, h1, h2, -, h3, h4, h5, d1, d2, -, d4, d5, c₁, c₂⟩ :=
    techo_modelo f (-5)
  exact ⟨P, i, j, h0, hu, o₁, o₂, H, Ω, h1.trans h3, h2.trans h3, h4, h5, d1, d2, by omega, by omega,
    c₁, c₂, no_iso_real_complex⟩

/-! ## En todo modelo del sistema mínimo -/

section Modelo

open Dimz.Conglomerado Dimz.EstructuraConglomerado Hilbert Hilbert.Puente

set_option warn.classDefReducibility false in
attribute [local instance] EstructuraConglomerado.congSetoid

variable {𝒞 : Type u} [EstructuraConglomerado 𝒞]

/-- El Ax5 del modelo da el Ax5 en el cociente. -/
theorem direccion_clase [Ax2O 𝒞] [Ax3O 𝒞] (h : Ax5i 𝒞) : Direccion (ClaseO 𝒞) := by
  intro a b hab
  induction a using Quotient.inductionOn with
  | h A =>
  induction b using Quotient.inductionOn with
  | h B =>
    have key {A B : 𝒞} : Baja (⟦A⟧ : ClaseO 𝒞) ⟦B⟧ ↔ mExiste A B := by
      constructor
      · rintro ⟨c, h1, h2⟩
        induction c using Quotient.inductionOn with
        | h C => exact prop22c h1 h2
      · rintro ⟨C, hC⟩
        exact ⟨⟦C⟧, (mem_orbInf2.1 hC).1, (mem_orbInf2.1 hC).2⟩
    obtain ⟨-, C, D, hC, hD, ⟨e, hP⟩, -⟩ := h A B fun hm => hab (key.2 hm)
    by_cases hm : mExiste C D
    · obtain ⟨E, hE⟩ := hm
      have hE := mem_orbInf2.1 hE
      exact absurd (key.2 (prop22c (prop15c hE.1 hC) (prop15c hE.2 hD))) hab
    rcases hP with hP | ⟨-, hP⟩
    · exact absurd (prop22c (prop15a C) (prop13b hP)) hm
    · refine ⟨⟦C⟧, ⟦D⟧, hC, hD, e, fun k => hm (key.1 k), ?_⟩
      show δ (C ⇧ D) = δ C + 1
      rw [(arriba_specO C D).1, hP]

/-- **Mismo techo, en todo modelo del sistema mínimo** (fondos de cualquier nivel, con o sin cota inferior
común): dos ventanas de altura ≥ 3 con el mismo techo y un hiperplano común tienen el mismo anillo, salvo que
las dos sean planos y `o₁ ⊔ o₂` sea sucesor de los dos fondos, sin `m`; ahí tienen el mismo cardinal. -/
theorem mismo_techo_minimo (h : SistemaMinimo 𝒞) : ∃ (_ : Ax2O 𝒞) (_ : Ax3O 𝒞),
    ∀ (D₁ D₂ : Type u) [DivisionRing D₁] [DivisionRing D₂] (o₁ o₂ Ω H : ClaseO 𝒞) (N₁ N₂ : ℕ),
      Coord D₁ N₁ o₁ Ω → Coord D₂ N₂ o₂ Ω → 3 ≤ N₁ → 3 ≤ N₂ →
      EstructuraO.δ Ω = EstructuraO.δ o₁ + N₁ → EstructuraO.δ Ω = EstructuraO.δ o₂ + N₂ →
      o₁ ≤ H → o₂ ≤ H → H ≤ Ω → EstructuraO.δ H + 1 = EstructuraO.δ Ω →
      Nonempty (D₁ ≃+* D₂) ∨ (N₁ = 3 ∧ N₂ = 3 ∧ ¬ Baja o₁ o₂ ∧ EstructuraO.δ o₁ = EstructuraO.δ o₂ ∧
        EstructuraO.δ (o₁ ⊔ o₂) = EstructuraO.δ o₁ + 1 ∧ Nonempty (D₁ ≃ D₂)) := by
  obtain ⟨-, i2, i3, i4, i5⟩ := completo_iff_minimo.2 h
  exact ⟨i2, i3, fun D₁ D₂ _ _ o₁ o₂ Ω H N₁ N₂ c₁ c₂ k₁ k₂ a₁ a₂ h₁ h₂ hH vH =>
    mismo_techo_total (direccion_clase (axDireccion_iff_ax5i.1 i5)) c₁ c₂ k₁ k₂ a₁ a₂ h₁ h₂ hH vH⟩

end Modelo

end AnillosFondos
