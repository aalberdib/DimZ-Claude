import AnillosFondos.Pega
import AnillosFondos.ProductoLin
import Dimz.Indep.Producto

/-!
# Dos anillos distintos en ventanas que se solapan

* `modelo_de_orden`: si `G` es un orden graduado, sin huecos, con supremo, ínfimo y fórmula modular para
  toda pareja, `G × ℤ^(ℕ)` cumple el sistema mínimo. No hace falta que las ventanas de `G` sean
  generadas.
* `ventana_arbitraria`: por eso, todo retículo modular de altura finita es una ventana de un modelo del
  sistema mínimo, sobre un fondo de cualquier nivel.
* `solape_modelo`: dados `D₁`, `D₂` y un isomorfismo de orden entre los subespacios de `D₁^h` y los de
  `D₂^h`, hay un modelo con una ventana de anillo `D₁` y otra de anillo `D₂` que comparten una ventana
  de altura `h`.
* `solape_uno`: `h = 1`, para todo par `D₁`, `D₂`.
* `solape_dos`: `h = 2`, para todo par `D₁`, `D₂` con el mismo cardinal; y `solape_dos_cardinal`: con un
  solape de altura 2 los cardinales tienen que coincidir. Con `h ≥ 3` los anillos son isomorfos
  (`solape`, en `Ventana.lean`), así que 3 es la altura exacta.
-/

set_option linter.unusedSectionVars false

namespace AnillosFondos

open Module Resto Resto.Valuado Dimz Dimz.Producto Dimz.LibreN

universe u

/-! ## Modelos a partir de un orden graduado modular -/

section DeOrden

variable {G : Type*} [PartialOrder G] [QGrad G]

theorem modelo_de_orden (h : ∀ p q : G, ∃ e i, p ≤ e ∧ q ≤ e ∧ (∀ z, p ≤ z → q ≤ z → e ≤ z) ∧
      i ≤ p ∧ i ≤ q ∧ (∀ z, z ≤ p → z ≤ q → z ≤ i) ∧
      QGrad.rq e + QGrad.rq i = QGrad.rq p + QGrad.rq q) :
    EstructuraConglomerado.SistemaMinimo (G × (ℕ →₀ ℤ)) := by
  have hs : SupQ G := fun p q => by
    obtain ⟨e, i, h1, h2, h3, -⟩ := h p q; exact ⟨e, h1, h2, h3⟩
  have hi : InfQ G := fun p q _ => by
    obtain ⟨e, i, -, -, -, h4, h5, h6, -⟩ := h p q; exact ⟨i, h4, h5, h6⟩
  have hm : ModQ G := fun p q _ => by
    obtain ⟨e, i, h1, h2, h3, h4, h5, h6, h7⟩ := h p q
    exact ⟨e, i, h1, h2, fun z a b => rq_le (h3 z a b), h4, h5, fun z a b => rq_le (h6 z a b), h7⟩
  have hp : ParQ G := parQ_of_fondo fun p q => by
    obtain ⟨e, i, -, -, -, h4, h5, -, -⟩ := h p q; exact ⟨i, h4, h5⟩
  have i2 := ax2O hs hi
  have i4 := modularO hm
  exact EstructuraConglomerado.completo_iff_minimo.1
    ⟨inferInstance, i2, EstructuraConglomerado.ax3O_iff_orden.2 inferInstance, i4,
      EstructuraConglomerado.axDireccion_iff_ax5i.2 (ax5i hp)⟩

/-- Hay objetos de `ℤ^(ℕ)` de cualquier nivel. -/
theorem hay_deg (m : ℤ) : ∃ z : ℕ →₀ ℤ, deg z = m := ⟨Finsupp.single 0 m, deg_single _ _⟩

end DeOrden

/-- **Las ventanas del sistema mínimo no cumplen ninguna ley de orden aparte de la modular.** Todo
retículo acotado `G` con niveles que suben de a uno y fórmula modular es la ventana `[o, Ω]` de un modelo
del sistema mínimo, con el fondo en cualquier nivel `m`. -/
theorem ventana_arbitraria (G : Type u) [Lattice G] [BoundedOrder G] [Valuado G] (hG : Pasos G)
    (m : ℤ) : ∃ (P : Type u) (_ : PartialOrder P) (_ : EstructuraConglomerado P),
      EstructuraConglomerado.SistemaMinimo P ∧
      (∀ A B : P, EstructuraConglomerado.U A B ↔ A ≤ B) ∧
      ∃ o Ω : P, Conglomerado.δ o = m ∧ Conglomerado.δ Ω = m + (v (⊤ : G) - v (⊥ : G)) ∧
        Nonempty (Set.Icc o Ω ≃o G) := by
  let _ : QGrad G := ⟨v, ⟨⊥⟩, fun _ _ h => v_lt h, hG⟩
  obtain ⟨z, hz⟩ := hay_deg (m - v (⊥ : G))
  refine ⟨G × (ℕ →₀ ℤ), inferInstance, inferInstance, modelo_de_orden fun p q =>
    ⟨p ⊔ q, p ⊓ q, le_sup_left, le_sup_right, fun _ => sup_le, inf_le_left, inf_le_right,
      fun _ => le_inf, Valuado.v_mod p q⟩, fun _ _ => OrdenGrad.u_iff _ _,
    (⊥, z), (⊤, z), ?_, ?_, ⟨(isoIzq ⊥ ⊤ z).trans ?_⟩⟩
  · rw [delta_eqP, hz]; show v (⊥ : G) + _ = _; ring
  · rw [delta_eqP, hz]; show v (⊤ : G) + _ = _; ring
  · exact (Set.orderIsoOfEq _ _ Set.Icc_bot_top).trans OrderIso.Set.univ

/-! ## El retículo de subespacios, como retículo valuado -/

section Sub

variable {D V : Type*} [DivisionRing D] [AddCommGroup V] [Module D V] [FiniteDimensional D V]

noncomputable instance subValuado : Valuado (Submodule D V) where
  v U := finrank D U
  v_lt h := by exact_mod_cast Submodule.finrank_lt_finrank_of_lt h
  v_mod U W := by exact_mod_cast Submodule.finrank_sup_add_finrank_inf_eq U W

theorem v_sub (U : Submodule D V) : v U = finrank D U := rfl

theorem subPasos : Pasos (Submodule D V) := by
  intro U W h
  obtain ⟨x, hxW, hxU⟩ := Set.exists_of_ssubset (show (U : Set V) ⊂ W from h)
  have hx0 : x ≠ 0 := by rintro rfl; exact hxU U.zero_mem
  refine ⟨U ⊔ D ∙ x, le_sup_left, ?_, sup_le h.le ((Submodule.span_singleton_le_iff_mem _ _).2 hxW)⟩
  rw [v_sub, v_sub]
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq U (D ∙ x)
  have h2 : U ⊓ (D ∙ x) = ⊥ := by
    rw [← disjoint_iff]
    exact (Submodule.disjoint_span_singleton' hx0).2 hxU
  rw [h2, finrank_bot, finrank_span_singleton hx0] at h1
  omega

/-- Un subespacio de codimensión `h` y otro de dimensión `h`. -/
theorem hay_codim (D : Type*) [DivisionRing D] {N h : ℕ} (hN : h ≤ N) :
    ∃ X L : Submodule D (Fin N → D), finrank D X + h = N ∧ finrank D L = h ∧
      Nonempty (Set.Ici X ≃o Submodule D (Fin h → D)) ∧
      Nonempty (Set.Iic L ≃o Submodule D (Fin h → D)) := by
  let f : (Fin N → D) →ₗ[D] (Fin h → D) := LinearMap.funLeft D D (Fin.castLE hN)
  have hf : Function.Surjective f :=
    LinearMap.funLeft_surjective_of_injective _ _ _ (Fin.castLE_injective hN)
  have h1 := LinearMap.finrank_range_add_finrank_ker f
  rw [LinearMap.range_eq_top.2 hf, finrank_top, finrank_fin_fun, finrank_fin_fun] at h1
  obtain ⟨L, hL⟩ := Submodule.exists_isCompl (LinearMap.ker f)
  have h2 := Submodule.finrank_add_eq_of_isCompl hL
  rw [finrank_fin_fun] at h2
  refine ⟨LinearMap.ker f, L, by omega, by omega, ⟨?_⟩, ⟨?_⟩⟩
  · exact (Submodule.comapMkQRelIso _).symm.trans
      (Submodule.orderIsoMapComap (f.quotKerEquivOfSurjective hf))
  · exact (Submodule.mapIic L).symm.trans
      (Submodule.orderIsoMapComap (LinearEquiv.ofFinrankEq _ _ (by rw [finrank_fin_fun]; omega)))

end Sub

/-! ## El modelo con solape de altura `h` -/

/-- **Dos anillos en ventanas con un solape de altura `h`.** Si los subespacios de `D₁^h` y los de
`D₂^h` forman el mismo orden, hay un modelo del sistema mínimo con ventanas `[o₁, Ω₁]` y `[o₂, Ω₂]`,
`o₁ ≤ o₂ ≤ Ω₁ ≤ Ω₂`, de anillos `D₁` y `D₂` y alturas `N₁`, `N₂`, cuya parte común `[o₂, Ω₁]` tiene
altura `h`. El fondo `o₁` puede estar en cualquier nivel `m`, también negativo. -/
theorem solape_modelo {D₁ D₂ : Type u} [DivisionRing D₁] [DivisionRing D₂] {h N₁ N₂ : ℕ}
    (e : Submodule D₁ (Fin h → D₁) ≃o Submodule D₂ (Fin h → D₂)) (h₁ : h ≤ N₁) (h₂ : h < N₂)
    (m : ℤ) : ∃ (P : Type u) (_ : PartialOrder P) (_ : EstructuraConglomerado P),
      EstructuraConglomerado.SistemaMinimo P ∧
      (∀ A B : P, EstructuraConglomerado.U A B ↔ A ≤ B) ∧
      ∃ o₁ o₂ Ω₁ Ω₂ : P, o₁ ≤ o₂ ∧ o₂ ≤ Ω₁ ∧ Ω₁ ≤ Ω₂ ∧
        Conglomerado.δ o₁ = m ∧ Conglomerado.δ Ω₁ = m + N₁ ∧
        Conglomerado.δ o₂ + h = Conglomerado.δ Ω₁ ∧
        Conglomerado.δ Ω₂ = Conglomerado.δ o₂ + N₂ ∧
        Coord D₁ N₁ o₁ Ω₁ ∧ Coord D₂ N₂ o₂ Ω₂ := by
  obtain ⟨X, -, hX, -, ⟨eX⟩, -⟩ := hay_codim D₁ h₁
  obtain ⟨-, L, -, hL, -, ⟨eL⟩⟩ := hay_codim D₂ h₂.le
  let φ : Set.Ici X ≃o Set.Iic L := (eX.trans e).trans eL.symm
  have pA := subPasos (D := D₁) (V := Fin N₁ → D₁)
  have pB := subPasos (D := D₂) (V := Fin N₂ → D₂)
  let _ : QGrad (Pega φ) := ⟨Pega.r, ⟨.inl ⊥⟩, Pega.r_mono pA pB, Pega.r_pasos pA pB⟩
  have hT : ¬ (⊤ : Submodule D₂ (Fin N₂ → D₂)) ≤ L := fun h => by
    have := Submodule.finrank_mono h
    rw [finrank_top, finrank_fin_fun] at this
    omega
  -- el fondo de `B`
  have hψ : Pega.ψ φ X = ⊥ := by
    have h1 : φ ⟨X, Set.mem_Ici.2 le_rfl⟩ ≤ ⟨⊥, Set.mem_Iic.2 bot_le⟩ := by
      rw [← φ.le_symm_apply]; exact (φ.symm _).2
    have h2 : Pega.ψ φ X = (φ ⟨X, Set.mem_Ici.2 le_rfl⟩).1 := by
      unfold Pega.ψ; congr 2; exact Subtype.ext (sup_idem X)
    rw [h2]; exact le_bot_iff.1 h1
  have vψ := Pega.nivel_ψ φ pA pB X
  rw [hψ, sup_idem, v_sub, v_sub, finrank_bot] at vψ
  obtain ⟨z, hz⟩ := hay_deg m
  have hr1 : QGrad.rq (Pega.inl ⊥ : Pega φ) = 0 := by
    show v (⊥ : Submodule D₁ (Fin N₁ → D₁)) = 0
    rw [v_sub, finrank_bot]; rfl
  have hr2 : QGrad.rq (Pega.inl ⊤ : Pega φ) = N₁ := by
    show v (⊤ : Submodule D₁ (Fin N₁ → D₁)) = N₁
    rw [v_sub, finrank_top, finrank_fin_fun]
  have hr3 : QGrad.rq (Pega.inl X : Pega φ) = finrank D₁ X := rfl
  have hr4 : QGrad.rq (Pega.inr ⊤ hT : Pega φ) = N₂ - Pega.k φ := by
    show v (⊤ : Submodule D₂ (Fin N₂ → D₂)) - _ = _
    rw [v_sub, finrank_top, finrank_fin_fun]
  refine ⟨Pega φ × (ℕ →₀ ℤ), inferInstance, inferInstance, modelo_de_orden (Pega.pareja pA pB),
    fun _ _ => OrdenGrad.u_iff _ _, (.inl ⊥, z), (.inl X, z), (.inl ⊤, z), (.inr ⊤ hT, z),
    ⟨(bot_le : ⊥ ≤ X), le_rfl⟩, ⟨(le_top : X ≤ ⊤), le_rfl⟩, ⟨(le_top : Pega.ψ φ ⊤ ≤ ⊤), le_rfl⟩,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [delta_eqP, hz, hr1]; ring
  · rw [delta_eqP, hz, hr2]; ring
  · rw [delta_eqP, delta_eqP, hr2, hr3]; dsimp only; omega
  · rw [delta_eqP, delta_eqP, hr3, hr4]; dsimp only; push_cast at vψ; omega
  · exact ⟨((isoIzq _ _ z).trans (Pega.isoA φ)).trans
      ((Set.orderIsoOfEq _ _ Set.Icc_bot_top).trans OrderIso.Set.univ)⟩
  · refine ⟨((isoIzq _ _ z).trans (Pega.isoB φ hT)).trans ?_⟩
    exact (Set.orderIsoOfEq _ _ (by rw [hψ, Set.Icc_bot_top])).trans OrderIso.Set.univ

/-! ## Alturas 1 y 2 -/

/-- Los subespacios propios no nulos. -/
abbrev Medio (D : Type*) [DivisionRing D] (h : ℕ) : Type _ :=
  {U : Submodule D (Fin h → D) // U ≠ ⊥ ∧ U ≠ ⊤}

theorem Medio.dim {D : Type*} [DivisionRing D] {h : ℕ} (h2 : h ≤ 2) (U : Medio D h) :
    finrank D U.1 = 1 := by
  have h1 := Submodule.finrank_lt_finrank_of_lt (bot_lt_iff_ne_bot.2 U.2.1)
  have h2 := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.2 U.2.2)
  rw [finrank_bot] at h1
  rw [finrank_top, finrank_fin_fun] at h2
  omega

theorem Medio.eq {D : Type*} [DivisionRing D] {h : ℕ} (h2 : h ≤ 2) {U W : Medio D h}
    (l : U.1 ≤ W.1) : U = W :=
  Subtype.ext (Submodule.eq_of_le_of_finrank_eq l (by rw [U.dim h2, W.dim h2]))

/-- En dimensión ≤ 2 el orden de los subespacios solo depende de cuántas rectas hay. -/
theorem iso_de_medio {D₁ D₂ : Type*} [DivisionRing D₁] [DivisionRing D₂] {h : ℕ} (h0 : 0 < h)
    (h2 : h ≤ 2) (f : Medio D₁ h ≃ Medio D₂ h) :
    Nonempty (Submodule D₁ (Fin h → D₁) ≃o Submodule D₂ (Fin h → D₂)) := by
  classical
  have : NeZero h := ⟨h0.ne'⟩
  have nt₁ : (⊥ : Submodule D₁ (Fin h → D₁)) ≠ ⊤ := bot_ne_top
  have nt₂ : (⊥ : Submodule D₂ (Fin h → D₂)) ≠ ⊤ := bot_ne_top
  let F : Submodule D₁ (Fin h → D₁) → Submodule D₂ (Fin h → D₂) := fun U =>
    if a : U = ⊥ then ⊥ else if b : U = ⊤ then ⊤ else (f ⟨U, a, b⟩).1
  have F0 : F ⊥ = ⊥ := dite_eq_left rfl
  have F1 : F ⊤ = ⊤ := by
    show (if a : _ then _ else _) = _
    rw [dite_eq_right nt₁.symm, dite_eq_left rfl]
  have Fm (U : Medio D₁ h) : F U.1 = (f U).1 := by
    show (if a : _ then _ else _) = _
    rw [dite_eq_right U.2.1, dite_eq_right U.2.2]
  have cas (U : Submodule D₁ (Fin h → D₁)) : U = ⊥ ∨ U = ⊤ ∨ ∃ U' : Medio D₁ h, U = U'.1 := by
    by_cases a : U = ⊥
    · exact .inl a
    by_cases b : U = ⊤
    · exact .inr (.inl b)
    exact .inr (.inr ⟨⟨U, a, b⟩, rfl⟩)
  refine ⟨RelIso.ofSurjective (RelEmbedding.ofMapRelIff F fun U W => ?_) fun W => ?_⟩
  · rcases cas U with rfl | rfl | ⟨U, rfl⟩
    · rw [F0]; exact iff_of_true bot_le bot_le
    · rcases cas W with rfl | rfl | ⟨W, rfl⟩
      · rw [F0, F1]
        exact iff_of_false (fun e => nt₂ (top_le_iff.1 e)) (fun e => nt₁ (top_le_iff.1 e))
      · exact iff_of_true le_rfl le_rfl
      · rw [F1, Fm]
        exact iff_of_false (fun e => (f W).2.2 (top_le_iff.1 e)) (fun e => W.2.2 (top_le_iff.1 e))
    · rcases cas W with rfl | rfl | ⟨W, rfl⟩
      · rw [F0, Fm]
        exact iff_of_false (fun e => (f U).2.1 (le_bot_iff.1 e)) (fun e => U.2.1 (le_bot_iff.1 e))
      · rw [F1]; exact iff_of_true le_top le_top
      · rw [Fm, Fm]
        exact ⟨fun l => (f.injective (Medio.eq h2 l)) ▸ le_rfl, fun l => (Medio.eq h2 l) ▸ le_rfl⟩
  · by_cases a : W = ⊥
    · exact ⟨⊥, by rw [a]; exact F0⟩
    by_cases b : W = ⊤
    · exact ⟨⊤, by rw [b]; exact F1⟩
    exact ⟨(f.symm ⟨W, a, b⟩).1, by
      show F _ = W
      rw [Fm, f.apply_symm_apply]⟩

theorem medio_uno (D : Type*) [DivisionRing D] : IsEmpty (Medio D 1) := by
  refine ⟨fun U => ?_⟩
  have h1 := Submodule.finrank_lt_finrank_of_lt (bot_lt_iff_ne_bot.2 U.2.1)
  have h2 := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.2 U.2.2)
  rw [finrank_bot] at h1
  rw [finrank_top, finrank_fin_fun] at h2
  omega

/-- Las rectas de `D²` son tantas como `D` más una: `⟨(1, a)⟩` y `⟨(0, 1)⟩`. -/
theorem medio_dos (D : Type*) [DivisionRing D] : Nonempty (Option D ≃ Medio D 2) := by
  have hne {w : Fin 2 → D} (hw : w ≠ 0) : (D ∙ w) ≠ ⊥ ∧ (D ∙ w) ≠ ⊤ := by
    have h1 := finrank_span_singleton (K := D) hw
    constructor <;> intro e <;> rw [e] at h1
    · rw [finrank_bot] at h1; omega
    · rw [finrank_top, finrank_fin_fun] at h1; omega
  let w : Option D → (Fin 2 → D) := fun a => a.elim ![0, 1] fun a => ![1, a]
  have w0 (a : Option D) : w a ≠ 0 := by
    cases a with
    | none => intro e; exact one_ne_zero (congrFun e 1)
    | some a => intro e; exact one_ne_zero (congrFun e 0)
  let g : Option D → Medio D 2 := fun a => ⟨D ∙ w a, hne (w0 a)⟩
  refine ⟨Equiv.ofBijective g ⟨fun a b e => ?_, fun U => ?_⟩⟩
  · have e' : (D ∙ w a) = D ∙ w b := congrArg Subtype.val e
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (e' ▸ Submodule.mem_span_singleton_self (w a) :
      w a ∈ D ∙ w b)
    have c0 := congrFun hc 0
    have c1 := congrFun hc 1
    cases a with
    | none =>
      cases b with
      | none => rfl
      | some b =>
        have : c * 1 = 0 := c0
        have h' : c * b = 1 := c1
        rw [mul_one] at this
        rw [this, zero_mul] at h'
        exact absurd h' zero_ne_one
    | some a =>
      cases b with
      | none =>
        have : c * 0 = 1 := c0
        rw [mul_zero] at this
        exact absurd this zero_ne_one
      | some b =>
        have h' : c * 1 = 1 := c0
        have h'' : c * b = a := c1
        rw [mul_one] at h'
        rw [h', one_mul] at h''
        rw [h'']
  · obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1 U.2.1
    have d1 := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.2 U.2.2)
    rw [finrank_top, finrank_fin_fun] at d1
    have key {a : Option D} (ha : w a ∈ U.1) : ∃ a, g a = U := by
      refine ⟨a, Subtype.ext (Submodule.eq_of_le_of_finrank_le
        ((Submodule.span_singleton_le_iff_mem _ _).2 ha) ?_)⟩
      rw [finrank_span_singleton (w0 a)]; omega
    by_cases h0 : x 0 = 0
    · have h1 : x 1 ≠ 0 := fun h1 => hx0 (by ext i; fin_cases i <;> [exact h0; exact h1])
      refine key (a := none) ?_
      have : w none = (x 1)⁻¹ • x := by
        ext i; fin_cases i
        · show (0 : D) = (x 1)⁻¹ * x 0; rw [h0, mul_zero]
        · show (1 : D) = (x 1)⁻¹ * x 1; rw [inv_mul_cancel₀ h1]
      rw [this]; exact Submodule.smul_mem _ _ hx
    · refine key (a := some ((x 0)⁻¹ * x 1)) ?_
      have : w (some ((x 0)⁻¹ * x 1)) = (x 0)⁻¹ • x := by
        ext i; fin_cases i
        · show (1 : D) = (x 0)⁻¹ * x 0; rw [inv_mul_cancel₀ h0]
        · rfl
      rw [this]; exact Submodule.smul_mem _ _ hx

/-- **Solape de altura 1 (un solo paso): ningún anillo queda determinado.** Para todo par `D₁`, `D₂`
hay un modelo del sistema mínimo con ventanas de esos anillos que comparten un paso. -/
theorem solape_uno (D₁ D₂ : Type u) [DivisionRing D₁] [DivisionRing D₂] {N₁ N₂ : ℕ} (h₁ : 1 ≤ N₁)
    (h₂ : 1 < N₂) (m : ℤ) : ∃ (P : Type u) (_ : PartialOrder P) (_ : EstructuraConglomerado P),
      EstructuraConglomerado.SistemaMinimo P ∧
      (∀ A B : P, EstructuraConglomerado.U A B ↔ A ≤ B) ∧
      ∃ o₁ o₂ Ω₁ Ω₂ : P, o₁ ≤ o₂ ∧ o₂ ≤ Ω₁ ∧ Ω₁ ≤ Ω₂ ∧
        Conglomerado.δ o₁ = m ∧ Conglomerado.δ Ω₁ = m + N₁ ∧
        Conglomerado.δ o₂ + (1 : ℕ) = Conglomerado.δ Ω₁ ∧
        Conglomerado.δ Ω₂ = Conglomerado.δ o₂ + N₂ ∧
        Coord D₁ N₁ o₁ Ω₁ ∧ Coord D₂ N₂ o₂ Ω₂ := by
  have := medio_uno D₁
  have := medio_uno D₂
  obtain ⟨e⟩ := iso_de_medio (D₁ := D₁) (D₂ := D₂) one_pos one_le_two (Equiv.equivOfIsEmpty _ _)
  exact solape_modelo e h₁ h₂ m

/-- **Solape de altura 2: solo queda determinado el cardinal.** Si `D₁` y `D₂` tienen el mismo cardinal,
hay un modelo del sistema mínimo con ventanas de esos anillos que comparten una ventana de altura 2. -/
theorem solape_dos {D₁ D₂ : Type u} [DivisionRing D₁] [DivisionRing D₂] (f : D₁ ≃ D₂) {N₁ N₂ : ℕ}
    (h₁ : 2 ≤ N₁) (h₂ : 2 < N₂) (m : ℤ) :
    ∃ (P : Type u) (_ : PartialOrder P) (_ : EstructuraConglomerado P),
      EstructuraConglomerado.SistemaMinimo P ∧
      (∀ A B : P, EstructuraConglomerado.U A B ↔ A ≤ B) ∧
      ∃ o₁ o₂ Ω₁ Ω₂ : P, o₁ ≤ o₂ ∧ o₂ ≤ Ω₁ ∧ Ω₁ ≤ Ω₂ ∧
        Conglomerado.δ o₁ = m ∧ Conglomerado.δ Ω₁ = m + N₁ ∧
        Conglomerado.δ o₂ + (2 : ℕ) = Conglomerado.δ Ω₁ ∧
        Conglomerado.δ Ω₂ = Conglomerado.δ o₂ + N₂ ∧
        Coord D₁ N₁ o₁ Ω₁ ∧ Coord D₂ N₂ o₂ Ω₂ := by
  obtain ⟨g₁⟩ := medio_dos D₁
  obtain ⟨g₂⟩ := medio_dos D₂
  obtain ⟨e⟩ := iso_de_medio two_pos le_rfl ((g₁.symm.trans f.optionCongr).trans g₂)
  exact solape_modelo e h₁ h₂ m

/-- Recíproco: si dos ventanas tienen en común una ventana de altura 2, sus anillos tienen el mismo
cardinal (`Coord D₁ 2 a b` y `Coord D₂ 2 a b` son las coordenadas de la parte común). -/
theorem solape_dos_cardinal {P : Type*} [PartialOrder P] {D₁ D₂ : Type*} [DivisionRing D₁]
    [DivisionRing D₂] {a b : P} (c₁ : Coord D₁ 2 a b) (c₂ : Coord D₂ 2 a b) :
    Nonempty (D₁ ≃ D₂) := by
  obtain ⟨e₁⟩ := c₁
  obtain ⟨e₂⟩ := c₂
  let e := e₁.symm.trans e₂
  have hb : e ⊥ = ⊥ := e.map_bot
  have ht : e ⊤ = ⊤ := e.map_top
  let g : Medio D₁ 2 ≃ Medio D₂ 2 := e.toEquiv.subtypeEquiv fun U => by
    show _ ↔ e U ≠ ⊥ ∧ e U ≠ ⊤
    rw [← hb, ← ht, e.injective.ne_iff, e.injective.ne_iff]
  obtain ⟨g₁⟩ := medio_dos D₁
  obtain ⟨g₂⟩ := medio_dos D₂
  exact ⟨((g₁.trans g).trans g₂.symm).removeNone⟩

/-- Con anillos finitos, el solape de altura 2 sí determina el anillo (Wedderburn y la unicidad del cuerpo
finito de un cardinal dado). -/
theorem solape_dos_finito {P : Type*} [PartialOrder P] {D₁ D₂ : Type*} [DivisionRing D₁]
    [DivisionRing D₂] [Finite D₁] {a b : P} (c₁ : Coord D₁ 2 a b) (c₂ : Coord D₂ 2 a b) :
    Nonempty (D₁ ≃+* D₂) := by
  obtain ⟨f⟩ := solape_dos_cardinal c₁ c₂
  have : Finite D₂ := Finite.of_equiv _ f
  let _ := Fintype.ofFinite D₁
  let _ := Fintype.ofFinite D₂
  let _ : Field D₁ := littleWedderburn D₁
  let _ : Field D₂ := littleWedderburn D₂
  exact ⟨FiniteField.ringEquivOfCardEq (Fintype.card_congr f)⟩

/-- Ejemplo: `ℝ` y `ℂ`, en espacios de altura 4 con un solape de altura 2, sobre un fondo de nivel
`-7`. -/
theorem ejemplo_solape_dos : ∃ (P : Type) (_ : PartialOrder P) (_ : EstructuraConglomerado P),
    EstructuraConglomerado.SistemaMinimo P ∧ (∀ A B : P, EstructuraConglomerado.U A B ↔ A ≤ B) ∧
      ∃ o₁ o₂ Ω₁ Ω₂ : P, o₁ ≤ o₂ ∧ o₂ ≤ Ω₁ ∧ Ω₁ ≤ Ω₂ ∧ Conglomerado.δ o₁ = -7 ∧
        Conglomerado.δ Ω₁ = -3 ∧ Conglomerado.δ o₂ = -5 ∧ Conglomerado.δ Ω₂ = -1 ∧
        Coord ℝ 4 o₁ Ω₁ ∧ Coord ℂ 4 o₂ Ω₂ ∧ ¬ Nonempty (ℝ ≃+* ℂ) := by
  have f : Nonempty (ℝ ≃ ℂ) := Cardinal.eq.1 (by rw [Cardinal.mk_real, Cardinal.mk_complex])
  obtain ⟨f⟩ := f
  obtain ⟨P, i, j, h0, hu, o₁, o₂, Ω₁, Ω₂, h1, h2, h3, h4, h5, h6, h7, c₁, c₂⟩ :=
    solape_dos f (N₁ := 4) (N₂ := 4) (by norm_num) (by norm_num) (-7)
  push_cast at h5 h6 h7
  exact ⟨P, i, j, h0, hu, o₁, o₂, Ω₁, Ω₂, h1, h2, h3, h4, by omega, by omega, by omega, c₁, c₂,
    no_iso_real_complex⟩

end AnillosFondos
