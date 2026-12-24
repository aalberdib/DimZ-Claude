import OrdenCongruenciaKn.Orden
import OrdenCongruenciaKn.Orto

/-!
# El grupo III en el espacio de una ventana, en cualquier nivel

`S : EspAf o Ω I`, `R` una separación con AxO1 y AxO2. Puntos: `Pts o Ω I`, los puntos de la ventana que
no están en el hiperplano `I`. «Entre»: `EntreP R o Ω I` (grupo II). Plano de tres puntos: `PlP`.

* `espacio_III`: hay congruencia en el espacio si y solo si `K` es conmutativo y pitagórico.
* `espacio_III_plano`: si y solo si la hay en un plano cualquiera (y entonces en todos).
* `congruencia_en_coordenadas`: en coordenadas adecuadas de `Kⁿ`, los segmentos se comparan con la suma de
  cuadrados y los ángulos con el producto escalar.
* `III4_en_espacio`: con `n ≥ 3`, el transporte de ángulos ya pide que `K` sea pitagórico.
* `restringe_plano`: la congruencia del espacio, restringida a cada plano, cumple el grupo III del plano.
* `espacio_III_arq`, `espacio_III_completa`: con Arquímedes y con Dedekind.
-/

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false

namespace HilbertIIIV

open Resto Resto.Valuado Orden Congruencia Module

variable {α : Type*} [Lattice α] [Valuado α]
variable {R : α → α → α → α → Prop} {o Ω I O E : α}

/-- `X` está en el plano de `A, B, D` (puntos afines de la ventana). -/
def PlP (o Ω I : α) (A B D X : Carta.Pts o Ω I) : Prop := X.1 ≤ A.1 ⊔ B.1 ⊔ D.1

namespace EspAf

variable (S : EspAf o Ω I) (C : Carta.Coord o Ω I O E)

/-- Estar en el plano de tres puntos, en coordenadas. -/
theorem plP_iff (A B D X : Vc S C) : PlP o Ω I A B D X ↔ PlK (Kc S C) A B D X := by
  constructor
  · intro h
    let W : AffineSubspace (Kc S C) (Vc S C) :=
      AffineSubspace.mk' A (Submodule.span (Kc S C) {B - A, D - A})
    have hW : ∀ Q, Q ∈ W ↔ ∃ x y : Kc S C, x • (B - A) + y • (D - A) = Q - A := fun Q => by
      rw [AffineSubspace.mem_mk', Submodule.mem_span_pair]; rfl
    have a : A ∈ W := (hW A).2 ⟨0, 0, by simp⟩
    have b : B ∈ W := (hW B).2 ⟨1, 0, by simp⟩
    have d : D ∈ W := (hW D).2 ⟨0, 1, by simp⟩
    have paso : ∀ {y : α} {Q : Vc S C}, o ≤ y → y ≤ Ω → ¬ y ≤ I → S.subesp C y ≤ W → Q ∈ W →
        S.subesp C (y ⊔ Q.1) ≤ W := by
      intro y Q h1 h2 h3 h4 h5 Z hZ
      by_cases hQ : Q.1 ≤ y
      · exact h4 (show Z.1 ≤ y from (sup_eq_left.2 hQ) ▸ hZ)
      · exact une h1 h2 h3 hQ hZ h4 h5
    have h0 : S.subesp C A.1 ≤ W := fun Z hZ => by
      have : Z = A := Subtype.ext (pto_eq Z.2.1 A.2.1 hZ)
      rw [this]; exact a
    have h1 := paso A.2.1.1 A.2.2.1 A.2.2.2 h0 b
    have h2 := paso (A.2.1.1.trans le_sup_left) (sup_le A.2.2.1 B.2.2.1)
      (fun h => A.2.2.2 (le_sup_left.trans h)) h1 d
    obtain ⟨x, y, e⟩ := (hW X).1 (h2 h)
    exact ⟨x, y, by rw [add_assoc, e]; abel⟩
  · rintro ⟨x, y, rfl⟩
    have a : A.1 ≤ A.1 ⊔ B.1 ⊔ D.1 := le_sup_left.trans le_sup_left
    have b : B.1 ≤ A.1 ⊔ B.1 ⊔ D.1 := le_sup_right.trans le_sup_left
    have d : D.1 ≤ A.1 ⊔ B.1 ⊔ D.1 := le_sup_right
    have s := (S.subesp C (A.1 ⊔ B.1 ⊔ D.1))
    have h1 : A + x • (B - A) ∈ S.subesp C (A.1 ⊔ B.1 ⊔ D.1) := by
      have := (S.subesp C (A.1 ⊔ B.1 ⊔ D.1)).smul_vsub_vadd_mem x b a a
      rw [vsub_eq_sub, vadd_eq_add, add_comm] at this; exact this
    have := (S.subesp C (A.1 ⊔ B.1 ⊔ D.1)).smul_vsub_vadd_mem y d a h1
    rw [vsub_eq_sub, vadd_eq_add, add_comm] at this; exact this

theorem plP_eq : (PlP o Ω I : Vc S C → Vc S C → Vc S C → Vc S C → Prop) =
    PlK (V := Vc S C) (Kc S C) := by
  funext A B D X; exact propext (plP_iff S C A B D X)

/-- Los puntos afines tienen dimensión `n = v Ω − v o − 1 ≥ 2`, y hay base. -/
theorem hay_base : ∃ n : ℕ, 2 ≤ n ∧ v Ω = v o + 1 + n ∧ FiniteDimensional (Kc S C) (Vc S C) ∧
    Nonempty (Basis (Fin n) (Kc S C) (Vc S C)) := by
  have hv := S.alt
  have hn : v Ω = v o + 1 + ((v Ω - v o - 1).toNat : ℕ) := by omega
  obtain ⟨h1, h2⟩ := dim_total (S := S) (C := C) hn
  exact ⟨_, by omega, hn, h1, ⟨finBasisOfFinrankEq _ _ h2⟩⟩

/-- **El grupo III en el espacio `Kⁿ`, en cualquier nivel.** Una ventana de altura `n + 1 ≥ 3` con
separación (AxO1, AxO2) admite una igualdad métrica del espacio con III.1–III.5 si y solo si su anillo de
coordenadas es conmutativo y pitagórico. -/
theorem espacio_III (h1 : AxO1 R) (h2 : AxO2 R) :
    TieneIIIE (EntreP R o Ω I) (PlP o Ω I) ↔
      (∀ s t : Kc S C, s * t = t * s) ∧ Pitagorico (Kc S C) := by
  obtain ⟨lo, hs, -, he⟩ := orden_espacio S C h1 h2
  obtain ⟨n, hn, -, -, ⟨b⟩⟩ := S.hay_base C
  have e : (EntreP R o Ω I : Vc S C → Vc S C → Vc S C → Prop) = Ent (V := Vc S C) (Kc S C) := by
    funext A B D; exact propext (he A B D)
  have := tieneIIIE_iff hn b
  rw [← plP_eq S C, ← e] at this
  exact this

include S in
theorem hay_coord : ∃ O E, Carta.Coord o Ω I O E := by
  have hΩI : ¬ Ω ≤ I := fun h => by have := v_mono h; have := S.vI; omega
  obtain ⟨O, hO, -⟩ := S.hay_afin (S.oI.trans S.hI) le_rfl hΩI
  by_contra hno
  push Not at hno
  have := v_mono (S.genera (S.oI.trans S.hI) le_rfl hΩI fun P hP _ => by
    by_contra h
    exact hno O P ⟨hO, hP, fun e => h e.ge⟩)
  have h1 := hO.1.2
  have h2 := S.alt
  omega

include S in
/-- Un plano que no está en `I` tiene coordenadas. -/
theorem coord_plano {π : α} (hπ : Pla o π) (hπΩ : π ≤ Ω) (hπI : ¬ π ≤ I) :
    ∃ O E, Carta.Coord o Ω I O E ∧ O ≤ π ∧ E ≤ π := by
  obtain ⟨O, hO, c⟩ := S.hay_afin hπ.1 hπΩ hπI
  by_contra hno
  push Not at hno
  have := v_mono (S.genera hπ.1 hπΩ hπI fun P hP hPπ => by
    by_contra h
    exact hno O P ⟨hO, hP, fun e => h e.ge⟩ c hPπ)
  have h1 := hO.1.2
  have h2 := hπ.2
  omega

/-- `Pitagorico` y la conmutatividad pasan por un isomorfismo de anillos. -/
theorem _root_.Congruencia.pitagorico_iso {K F : Type*} [DivisionRing K] [DivisionRing F]
    (f : K ≃+* F) : ((∀ s t : K, s * t = t * s) ↔ ∀ s t : F, s * t = t * s) ∧
      (Pitagorico K ↔ Pitagorico F) := by
  refine ⟨⟨fun h s t => ?_, fun h s t => ?_⟩, ⟨fun h x y => ?_, fun h x y => ?_⟩⟩
  · have := congrArg f (h (f.symm s) (f.symm t)); simpa using this
  · have := congrArg f.symm (h (f s) (f t)); simpa using this
  · obtain ⟨z, hz⟩ := h (f.symm x) (f.symm y)
    refine ⟨f z, ?_⟩
    have := congrArg f hz
    rwa [map_add, map_mul, map_mul, map_mul, f.apply_symm_apply, f.apply_symm_apply] at this
  · obtain ⟨z, hz⟩ := h (f x) (f y)
    refine ⟨f.symm z, ?_⟩
    have := congrArg f.symm hz
    rwa [map_add, map_mul, map_mul, map_mul, f.symm_apply_apply, f.symm_apply_apply] at this

include S in
/-- **El espacio admite congruencia si y solo si la admite uno cualquiera de sus planos** (y entonces la
admiten todos). -/
theorem espacio_III_plano (h1 : AxO1 R) (h2 : AxO2 R) {π : α} (hπ : Pla o π) (hπΩ : π ≤ Ω)
    (hπI : ¬ π ≤ I) :
    TieneIIIE (EntreP R o Ω I) (PlP o Ω I) ↔ TieneIII (EntreP R o π (π ⊓ I)) := by
  obtain ⟨O, E, C, c, e⟩ := S.coord_plano hπ hπΩ hπI
  have H := S.carta hπ hπΩ C.hO c
  letI := H.anillo (bajaC C c e)
  rw [espacio_III S C h1 h2, congruencia_iff H (bajaC C c e) h1 h2]
  have := pitagorico_iso (S.eqAnillo C hπ hπΩ c e)
  exact and_congr this.1 this.2

/-- **Con Arquímedes** en la recta de coordenadas de un plano, hay congruencia en el espacio si y solo si
ese anillo (un subcuerpo de `ℝ`) es pitagórico. -/
theorem espacio_III_arq (h1 : AxO1 R) (h2 : AxO2 R) {π : α} (hπ : Pla o π) (hπΩ : π ≤ Ω)
    (c : O ≤ π) (e : E ≤ π) (hA : Carta.Arq R (S.carta hπ hπΩ C.hO c) (bajaC C c e)) :
    TieneIIIE (EntreP R o Ω I) (PlP o Ω I) ↔ Pitagorico (Kc S C) := by
  rw [S.espacio_III_plano h1 h2 hπ hπΩ (fun h => C.hO.2.2 (c.trans h)),
    congruencia_arq _ _ h1 h2 hA]
  letI := (S.carta hπ hπΩ C.hO c).anillo (bajaC C c e)
  exact (pitagorico_iso (S.eqAnillo C hπ hπΩ c e)).2.symm

/-- **Con Dedekind siempre hay congruencia en el espacio** (`K ≅ ℝ`, los puntos son `ℝⁿ`). -/
theorem espacio_III_completa (h1 : AxO1 R) (h2 : AxO2 R) {π : α} (hπ : Pla o π) (hπΩ : π ≤ Ω)
    (c : O ≤ π) (e : E ≤ π) (hD : Carta.Completa R (S.carta hπ hπΩ C.hO c) (bajaC C c e)) :
    TieneIIIE (EntreP R o Ω I) (PlP o Ω I) :=
  (S.espacio_III_plano h1 h2 hπ hπΩ (fun h => C.hO.2.2 (c.trans h))).2
    (congruencia_completa _ _ h1 h2 hD)

/-- **Toda congruencia del espacio, en coordenadas.** Hay coordenadas lineales `V ≅ Kⁿ` en las que dos
segmentos son iguales si y solo si lo son sus sumas de cuadrados, y dos ángulos si y solo si coincide
`p |p| / (N(u) N(w))`, con `p` el producto escalar usual (`segBase`, `angBase`). -/
theorem congruencia_en_coordenadas (h1 : AxO1 R) (h2 : AxO2 R)
    {seg : Vc S C → Vc S C → Vc S C → Vc S C → Prop}
    {ang : Vc S C → Vc S C → Vc S C → Vc S C → Vc S C → Vc S C → Prop}
    (M : HilbertIIIE (EntreP R o Ω I) (PlP o Ω I) seg ang) {n : ℕ} (hn : v Ω = v o + 1 + n) :
    ∃ (_ : LinearOrder (Kc S C)) (b : Basis (Fin n) (Kc S C) (Vc S C)),
      (∀ r : Kc S C, 0 < r ↔ PosV R S C r) ∧
      (∀ {A B D F : Vc S C}, A ≠ B → D ≠ F → (seg A B D F ↔ segBase b A B D F)) ∧
      ∀ {A P D A' P' D' : Vc S C}, P ≠ A → ¬ D.1 ≤ P.1 ⊔ A.1 → P' ≠ A' → ¬ D'.1 ≤ P'.1 ⊔ A'.1 →
        (ang A P D A' P' D' ↔ angBase b A P D A' P' D') := by
  obtain ⟨lo, hs, hp, he⟩ := orden_espacio S C h1 h2
  obtain ⟨m, hm, hv, -, ⟨b₀⟩⟩ := S.hay_base C
  obtain rfl : m = n := by omega
  have e : (EntreP R o Ω I : Vc S C → Vc S C → Vc S C → Prop) = Ent (V := Vc S C) (Kc S C) := by
    funext A B D; exact propext (he A B D)
  have M' : HilbertIIIE (Ent (Kc S C)) (PlK (Kc S C)) seg ang := by
    rw [← plP_eq S C, ← e]; exact M
  obtain ⟨b, a1, a2⟩ := congruencia_de_base hm b₀ M'
  have nc : ∀ {A P D : Vc S C}, P ≠ A → ¬ D.1 ≤ P.1 ⊔ A.1 → ¬ Col (Ent (Kc S C)) P A D :=
    fun h h' hc => h' ((rectasE h).2 ((col_iff h).1 hc))
  exact ⟨lo, b, hp, a1, fun h h' h3 h4 => a2 h (nc h h') h3 (nc h3 h4)⟩

/-- **En el espacio, III.4 ya pide la raíz cuadrada.** Si `K` es conmutativo y la ventana tiene altura al
menos 4 (`n ≥ 3`), la congruencia de una base cumple III.2–III.5 si y solo si `K` es pitagórico. -/
theorem III4_en_espacio (h1 : AxO1 R) (h2 : AxO2 R) (hc : ∀ s t : Kc S C, s * t = t * s) {n : ℕ}
    (hn3 : 3 ≤ n) (b : Basis (Fin n) (Kc S C) (Vc S C)) :
    ∃ _ : LinearOrder (Kc S C), (∀ r : Kc S C, 0 < r ↔ PosV R S C r) ∧
      (SinTransporteE (P := Vc S C) (EntreP R o Ω I) (PlP o Ω I) (segBase b) (angBase b) ↔
        Pitagorico (Kc S C)) := by
  obtain ⟨lo, hs, hp, he⟩ := orden_espacio S C h1 h2
  have e : (EntreP R o Ω I : Vc S C → Vc S C → Vc S C → Prop) = Ent (V := Vc S C) (Kc S C) := by
    funext A B D; exact propext (he A B D)
  refine ⟨lo, hp, ?_⟩
  have := III4_base_iff hc hn3 b
  rw [← plP_eq S C, ← e] at this
  exact this

/-- La congruencia no queda fijada por el anillo: si hay una, hay otra distinta. -/
theorem espacio_no_unica (h1 : AxO1 R) (h2 : AxO2 R)
    {seg : Vc S C → Vc S C → Vc S C → Vc S C → Prop}
    {ang : Vc S C → Vc S C → Vc S C → Vc S C → Vc S C → Vc S C → Prop}
    (M : HilbertIIIE (EntreP R o Ω I) (PlP o Ω I) seg ang) :
    ∃ (seg' : Vc S C → Vc S C → Vc S C → Vc S C → Prop)
      (ang' : Vc S C → Vc S C → Vc S C → Vc S C → Vc S C → Vc S C → Prop),
      HilbertIIIE (EntreP R o Ω I) (PlP o Ω I) seg' ang' ∧
      ∃ A B D F : Vc S C, A ≠ B ∧ D ≠ F ∧ seg A B D F ∧ ¬ seg' A B D F := by
  obtain ⟨lo, hs, hp, he⟩ := orden_espacio S C h1 h2
  obtain ⟨m, hm, hv, -, ⟨b₀⟩⟩ := S.hay_base C
  have e : (EntreP R o Ω I : Vc S C → Vc S C → Vc S C → Prop) = Ent (V := Vc S C) (Kc S C) := by
    funext A B D; exact propext (he A B D)
  have M' : HilbertIIIE (Ent (Kc S C)) (PlK (Kc S C)) seg ang := by
    rw [← plP_eq S C, ← e]; exact M
  have := no_unicaE hm b₀ M'
  rw [← plP_eq S C, ← e] at this
  exact this

end EspAf

end HilbertIIIV
