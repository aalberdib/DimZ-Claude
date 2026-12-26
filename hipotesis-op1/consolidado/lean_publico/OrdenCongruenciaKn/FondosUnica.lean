import OrdenCongruenciaKn.Fondos

/-!
# Unicidad de la congruencia sobre los fondos de `[o, I]`

`congruencia_fondo` construye, desde la congruencia sobre `o`, una congruencia del espacio sobre cada
fondo `o'` con `o ≤ o' ≤ I`, con ortocomplementación `d ↦ τ d ⊔ o'`. Aquí se prueba que esa congruencia
es **única**: dos igualdades métricas del espacio sobre `o'` con la misma perpendicularidad coinciden en
todos los segmentos y ángulos no degenerados.

* `transversal`: un objeto `T` con `T ⊓ o' = o`, `T ⊔ o' = Ω` y `T` fuera de `I`.
* `espAf_transversal`: `T`, con hiperplano impropio `T ⊓ I`, es un espacio afín de la ventana sobre `o`
  (altura `v o' + 3 ≤ v Ω`).
* `equiv_fondo`: `X ↦ X ⊔ o'` es una biyección de los puntos afines de `T` sobre `o` a los de `Ω` sobre
  `o'`, que conserva «entre», los planos y las rectas.
* `determina_fondo`: dos congruencias sobre `o'` con las mismas perpendiculares coinciden.
* `congruencia_fondo_unica`: la congruencia de `congruencia_fondo` es la única con perpendicularidad
  `d ↦ τ d ⊔ o'`.

En cualquier nivel, también negativo. No se agrega ningún axioma.
-/

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false

namespace HilbertIIIV

open Resto Resto.Valuado Orden Congruencia Module OrdenFondos

variable {α : Type*} [Lattice α] [Valuado α]
variable {R : α → α → α → α → Prop} {o Ω I O E : α}

namespace EspAf

variable (S : EspAf o Ω I)

section Fondos
variable {o' T : α}

/-- `(a ⊔ c) ⊔ (b ⊔ c) = (a ⊔ b) ⊔ c`. -/
theorem sup_sup_der (a b c : α) : a ⊔ c ⊔ (b ⊔ c) = a ⊔ b ⊔ c := by
  rw [sup_sup_sup_comm, sup_idem]

/-- Para objetos de `T` sobre `o`, `X ⊔ o' ≤ y ⊔ o'` si y solo si `X ≤ y`. -/
theorem le_sube (hoo' : o ≤ o') (hT : T ⊓ o' = o) {X y : α} (hoX : o ≤ X) (hX : X ≤ T)
    (hoy : o ≤ y) (hy : y ≤ T) : X ⊔ o' ≤ y ⊔ o' ↔ X ≤ y := by
  constructor
  · intro h
    have := inf_le_inf h (le_refl T)
    rwa [vuelve hoo' hT hoX hX, vuelve hoo' hT hoy hy] at this
  · intro h; exact sup_le_sup_right h _

include S in
/-- **Un objeto transversal a `o'`**: `T = O ⊔ s`, con `O` un punto afín y `s` un complemento de `o'` en
`[o, I]`. -/
theorem transversal (hoo' : o ≤ o') (ho'I : o' ≤ I) :
    ∃ T, o ≤ T ∧ T ≤ Ω ∧ T ⊓ o' = o ∧ T ⊔ o' = Ω ∧ ¬ T ≤ I := by
  obtain ⟨O, E, C⟩ := S.hay_coord
  have hO := C.hO
  obtain ⟨s, hos, hsI, hsup, hv⟩ := existe_complemento (generada_sub S.gen S.oI S.hI) hoo' ho'I
  have hinf : o' ⊓ s = o := (eq_of_le_v (le_inf hoo' hos) hv.symm).symm
  have hTI : (O ⊔ s) ⊓ I = s := S.inf_I hO hos hsI
  refine ⟨O ⊔ s, hos.trans le_sup_right, sup_le hO.2.1 (hsI.trans S.hI), ?_, ?_,
    fun h => hO.2.2 (le_sup_left.trans h)⟩
  · rw [← inf_eq_right.2 ho'I, ← inf_assoc, hTI, inf_comm, hinf]
  · rw [sup_assoc, sup_comm s, hsup]
    refine eq_of_le_v (sup_le hO.2.1 S.hI) ?_
    have k1 : v I < v (O ⊔ I) := v_lt_of_lt_of_le le_sup_right fun e => hO.2.2 (e ▸ le_sup_left)
    have k2 := v_mono (sup_le hO.2.1 S.hI)
    have := S.vI
    omega

include S in
/-- **El transversal es un espacio afín** sobre `o`, con hiperplano impropio `T ⊓ I`, si
`v o' + 3 ≤ v Ω`. -/
theorem espAf_transversal {o' T : α} (hoT : o ≤ T) (hTΩ : T ≤ Ω) (hT : T ⊓ o' = o) (hT' : T ⊔ o' = Ω)
    (hTI : ¬ T ≤ I) (halt : v o' + 3 ≤ v Ω) : EspAf o T (T ⊓ I) := by
  have hm := Valuado.v_mod T o'
  rw [hT, hT'] at hm
  exact ⟨generada_sub S.gen hoT hTΩ,
    fun a b ha hb haT hbT hab => S.tres a b ha hb (haT.trans hTΩ) (hbT.trans hTΩ) hab,
    fun π hπ hπT => S.des π hπ (hπT.trans hTΩ), by omega, le_inf hoT S.oI, inf_le_left,
    S.v_inf hTΩ hTI⟩

/-- **`X ↦ X ⊔ o'` es una biyección** de los puntos afines de `T` sobre `o` a los de la ventana sobre
`o'` que conserva «entre», los planos y las rectas. -/
theorem equiv_fondo (hα : Escalonado α) (h1 : AxO1 R) (hc : Coherente R) (hoT : o ≤ T)
    (hoo' : o ≤ o') (ho'I : o' ≤ I) (hT : T ⊓ o' = o) (hT' : T ⊔ o' = Ω) (hTΩ : T ≤ Ω)
    (hI : I ≤ Ω) (hvI : v I + 1 = v Ω) :
    ∃ e : Carta.Pts o T (T ⊓ I) ≃ Carta.Pts o' Ω I,
      (∀ A B D, EntreP R o T (T ⊓ I) A B D ↔ EntreP R o' Ω I (e A) (e B) (e D)) ∧
      (∀ A B D X, PlP o T (T ⊓ I) A B D X ↔ PlP o' Ω I (e A) (e B) (e D) (e X)) ∧
      (∀ A B D : Carta.Pts o T (T ⊓ I), D.1 ≤ A.1 ⊔ B.1 ↔ (e D).1 ≤ (e A).1 ⊔ (e B).1) := by
  let e : Carta.Pts o T (T ⊓ I) ≃ Carta.Pts o' Ω I :=
    { toFun := fun X => ⟨_, sube_afin hoo' ho'I hT hTΩ hI X.2⟩
      invFun := fun Y => ⟨Y.1 ⊓ T, (baja_afin hoT hoo' ho'I hT hT' Y.2).1⟩
      left_inv := fun X => Subtype.ext (vuelve hoo' hT X.2.1.1 X.2.2.1)
      right_inv := fun Y => Subtype.ext (baja_afin hoT hoo' ho'I hT hT' Y.2).2 }
  refine ⟨e, fun A B D => entre_fondo hα h1 hc hoo' ho'I hT hTΩ hI hvI A B D, ?_, ?_⟩
  · intro A B D X
    unfold PlP
    show X.1 ≤ A.1 ⊔ B.1 ⊔ D.1 ↔ X.1 ⊔ o' ≤ A.1 ⊔ o' ⊔ (B.1 ⊔ o') ⊔ (D.1 ⊔ o')
    rw [sup_sup_der, sup_sup_der]
    exact (le_sube hoo' hT X.2.1.1 X.2.2.1 (A.2.1.1.trans (le_sup_left.trans le_sup_left))
      (sup_le (sup_le A.2.2.1 B.2.2.1) D.2.2.1)).symm
  · intro A B D
    show D.1 ≤ A.1 ⊔ B.1 ↔ D.1 ⊔ o' ≤ A.1 ⊔ o' ⊔ (B.1 ⊔ o')
    rw [sup_sup_der]
    exact (le_sube hoo' hT D.2.1.1 D.2.2.1 (A.2.1.1.trans le_sup_left)
      (sup_le A.2.2.1 B.2.2.1)).symm

end Fondos

/-- La perpendicularidad pasa por una biyección que conserva «entre» y las rectas. -/
theorem perpP_equiv {o₁ Ω₁ I₁ o₂ Ω₂ I₂ : α} (e : Carta.Pts o₁ Ω₁ I₁ ≃ Carta.Pts o₂ Ω₂ I₂)
    (hE : ∀ A B D, EntreP R o₁ Ω₁ I₁ A B D ↔ EntreP R o₂ Ω₂ I₂ (e A) (e B) (e D))
    (hL : ∀ A B D : Carta.Pts o₁ Ω₁ I₁, D.1 ≤ A.1 ⊔ B.1 ↔ (e D).1 ≤ (e A).1 ⊔ (e B).1)
    (ang : Carta.Pts o₂ Ω₂ I₂ → Carta.Pts o₂ Ω₂ I₂ → Carta.Pts o₂ Ω₂ I₂ → Carta.Pts o₂ Ω₂ I₂ →
      Carta.Pts o₂ Ω₂ I₂ → Carta.Pts o₂ Ω₂ I₂ → Prop) (A P D : Carta.Pts o₁ Ω₁ I₁) :
    PerpP R o₁ Ω₁ I₁ (fun A P D A' P' D' => ang (e A) (e P) (e D) (e A') (e P') (e D')) A P D ↔
      PerpP R o₂ Ω₂ I₂ ang (e A) (e P) (e D) := by
  unfold PerpP
  refine and_congr e.injective.ne_iff.symm (and_congr (not_congr (hL P A D)) ?_)
  constructor
  · rintro ⟨A', a, b⟩; exact ⟨e A', (hE _ _ _).1 a, b⟩
  · rintro ⟨A', a, b⟩
    refine ⟨e.symm A', ?_, ?_⟩
    · rw [hE, e.apply_symm_apply]; exact a
    · simpa only [e.apply_symm_apply] using b

/-- El grupo III del espacio pasa por una biyección que conserva «entre» y los planos. -/
theorem IIIE_equiv {o₁ Ω₁ I₁ o₂ Ω₂ I₂ : α} (e : Carta.Pts o₁ Ω₁ I₁ ≃ Carta.Pts o₂ Ω₂ I₂)
    (hE : ∀ A B D, EntreP R o₁ Ω₁ I₁ A B D ↔ EntreP R o₂ Ω₂ I₂ (e A) (e B) (e D))
    (hPl : ∀ A B D X, PlP o₁ Ω₁ I₁ A B D X ↔ PlP o₂ Ω₂ I₂ (e A) (e B) (e D) (e X))
    {seg : Carta.Pts o₂ Ω₂ I₂ → Carta.Pts o₂ Ω₂ I₂ → Carta.Pts o₂ Ω₂ I₂ → Carta.Pts o₂ Ω₂ I₂ → Prop}
    {ang : Carta.Pts o₂ Ω₂ I₂ → Carta.Pts o₂ Ω₂ I₂ → Carta.Pts o₂ Ω₂ I₂ → Carta.Pts o₂ Ω₂ I₂ →
      Carta.Pts o₂ Ω₂ I₂ → Carta.Pts o₂ Ω₂ I₂ → Prop}
    (M : HilbertIIIE (EntreP R o₂ Ω₂ I₂) (PlP o₂ Ω₂ I₂) seg ang) :
    HilbertIIIE (EntreP R o₁ Ω₁ I₁) (PlP o₁ Ω₁ I₁) (fun A B C D => seg (e A) (e B) (e C) (e D))
      (fun A O B A' O' B' => ang (e A) (e O) (e B) (e A') (e O') (e B')) :=
  transporta e e.injective hE hPl (fun _ _ Z _ _ => ⟨e.symm Z, e.apply_symm_apply Z⟩)
    (fun _ _ _ Z _ => ⟨e.symm Z, e.apply_symm_apply Z⟩) M

include S in
/-- **Las perpendiculares determinan la congruencia del espacio sobre todo fondo `o'` de `[o, I]`.** Si
la separación es coherente entre niveles y `v o' + 3 ≤ v Ω`, dos igualdades métricas del espacio sobre
`o'` tales que toda perpendicular de la primera lo es de la segunda coinciden en todos los segmentos no
degenerados y en todos los ángulos no degenerados. -/
theorem determina_fondo (hα : Escalonado α) (h1 : AxO1 R) (hc : Coherente R) {o' : α}
    (hoo' : o ≤ o') (ho'I : o' ≤ I) (halt : v o' + 3 ≤ v Ω)
    {seg seg' : Carta.Pts o' Ω I → Carta.Pts o' Ω I → Carta.Pts o' Ω I → Carta.Pts o' Ω I → Prop}
    {ang ang' : Carta.Pts o' Ω I → Carta.Pts o' Ω I → Carta.Pts o' Ω I → Carta.Pts o' Ω I →
      Carta.Pts o' Ω I → Carta.Pts o' Ω I → Prop}
    (M : HilbertIIIE (EntreP R o' Ω I) (PlP o' Ω I) seg ang)
    (M' : HilbertIIIE (EntreP R o' Ω I) (PlP o' Ω I) seg' ang')
    (h : ∀ A P D, PerpP R o' Ω I ang A P D → PerpP R o' Ω I ang' A P D) :
    (∀ {A B D F : Carta.Pts o' Ω I}, A ≠ B → D ≠ F → (seg A B D F ↔ seg' A B D F)) ∧
    ∀ {A P D A' P' D' : Carta.Pts o' Ω I}, P ≠ A → ¬ D.1 ≤ P.1 ⊔ A.1 → P' ≠ A' →
      ¬ D'.1 ≤ P'.1 ⊔ A'.1 → (ang A P D A' P' D' ↔ ang' A P D A' P' D') := by
  have h2 := AxO2_de_coherente h1 hc
  obtain ⟨T, hoT, hTΩ, hT, hT', hTI⟩ := S.transversal hoo' ho'I
  have ST := S.espAf_transversal hoT hTΩ hT hT' hTI halt
  obtain ⟨O', E', C'⟩ := ST.hay_coord
  obtain ⟨e, hE, hPl, hL⟩ := equiv_fondo hα h1 hc hoT hoo' ho'I hT hT' hTΩ S.hI S.vI
  have MT := IIIE_equiv e hE hPl M
  have MT' := IIIE_equiv e hE hPl M'
  obtain ⟨a1, a2⟩ := ST.ortocomplemento_determina C' h1 h2 MT MT' (fun A P D k =>
    (perpP_equiv e hE hL ang' A P D).2 (h _ _ _ ((perpP_equiv e hE hL ang A P D).1 k)))
  have ne : ∀ {A B : Carta.Pts o' Ω I}, A ≠ B → e.symm A ≠ e.symm B := fun h k =>
    h (e.symm.injective k)
  have nl : ∀ {A P D : Carta.Pts o' Ω I}, ¬ D.1 ≤ P.1 ⊔ A.1 →
      ¬ (e.symm D).1 ≤ (e.symm P).1 ⊔ (e.symm A).1 := fun k k' => by
    rw [hL, e.apply_symm_apply, e.apply_symm_apply, e.apply_symm_apply] at k'
    exact k k'
  refine ⟨fun {A B D F} hAB hDF => ?_, fun {A P D A' P' D'} k1 k2 k3 k4 => ?_⟩
  · have := a1 (A := e.symm A) (B := e.symm B) (D := e.symm D) (F := e.symm F) (ne hAB) (ne hDF)
    simpa only [e.apply_symm_apply] using this
  · have := a2 (A := e.symm A) (P := e.symm P) (D := e.symm D) (A' := e.symm A') (P' := e.symm P')
      (D' := e.symm D') (ne k1) (nl k2) (ne k3) (nl k4)
    simpa only [e.apply_symm_apply] using this

include S in
/-- **La congruencia sobre un fondo más alto es única.** Si la separación es coherente entre niveles, `τ`
es una ortocomplementación de `[o, I]`, `o ≤ o' ≤ I` y `v o' + 3 ≤ v Ω`, dos igualdades métricas del
espacio sobre `o'` cuya perpendicularidad es la de `d ↦ τ d ⊔ o'` (la de `congruencia_fondo`) coinciden
en todos los segmentos no degenerados y en todos los ángulos no degenerados. -/
theorem congruencia_fondo_unica (hα : Escalonado α) (h1 : AxO1 R) (hc : Coherente R) {τ : α → α}
    {o' : α} (hoo' : o ≤ o') (ho'I : o' ≤ I) (halt : v o' + 3 ≤ v Ω)
    {seg₁ seg₂ : Carta.Pts o' Ω I → Carta.Pts o' Ω I → Carta.Pts o' Ω I → Carta.Pts o' Ω I → Prop}
    {ang₁ ang₂ : Carta.Pts o' Ω I → Carta.Pts o' Ω I → Carta.Pts o' Ω I → Carta.Pts o' Ω I →
      Carta.Pts o' Ω I → Carta.Pts o' Ω I → Prop}
    (M₁ : HilbertIIIE (EntreP R o' Ω I) (PlP o' Ω I) seg₁ ang₁)
    (M₂ : HilbertIIIE (EntreP R o' Ω I) (PlP o' Ω I) seg₂ ang₂)
    (hp₁ : ∀ A P D : Carta.Pts o' Ω I, P ≠ A → P ≠ D →
      (PerpP R o' Ω I ang₁ A P D ↔ (P.1 ⊔ D.1) ⊓ I ≤ τ ((P.1 ⊔ A.1) ⊓ I) ⊔ o'))
    (hp₂ : ∀ A P D : Carta.Pts o' Ω I, P ≠ A → P ≠ D →
      (PerpP R o' Ω I ang₂ A P D ↔ (P.1 ⊔ D.1) ⊓ I ≤ τ ((P.1 ⊔ A.1) ⊓ I) ⊔ o')) :
    (∀ {A B D F : Carta.Pts o' Ω I}, A ≠ B → D ≠ F → (seg₁ A B D F ↔ seg₂ A B D F)) ∧
    ∀ {A P D A' P' D' : Carta.Pts o' Ω I}, P ≠ A → ¬ D.1 ≤ P.1 ⊔ A.1 → P' ≠ A' →
      ¬ D'.1 ≤ P'.1 ⊔ A'.1 → (ang₁ A P D A' P' D' ↔ ang₂ A P D A' P' D') := by
  refine S.determina_fondo hα h1 hc hoo' ho'I halt M₁ M₂ fun A P D k => ?_
  have hPA : P ≠ A := k.1
  have hPD : P ≠ D := fun e => k.2.1 (e ▸ le_sup_left)
  exact (hp₂ A P D hPA hPD).2 ((hp₁ A P D hPA hPD).1 k)

end EspAf

end HilbertIIIV
