import OrdenCongruenciaKn.Dato
import OrdenFondos.Coherencia

/-!
# Una sola congruencia para todos los planos y para los fondos de `[o, I]`

* `restringe_objeto`, `restringe_plano`: la congruencia del espacio, restringida a los puntos de un objeto
  `y` (en particular, de un plano) cumple el grupo III en `y`. Las de todos los planos son, pues,
  compatibles: salen de una misma relación.
* `congruencia_fondo`: si la separación es coherente entre niveles, la congruencia sobre el fondo `o` da
  una congruencia sobre todo fondo `o'` con `o ≤ o' ≤ I`, y su ortocomplementación es `d ↦ τ d ⊔ o'`.
-/

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false

namespace Congruencia

/-- El grupo III pasa por una inyección `j` que conserva «entre» y cuya imagen es cerrada por rectas y por
planos (`Pl`). -/
theorem transporta {P Q : Type*} {E : P → P → P → Prop} {Pl : P → P → P → P → Prop}
    {seg : P → P → P → P → Prop} {ang : P → P → P → P → P → P → Prop}
    {E' : Q → Q → Q → Prop} {Pl' : Q → Q → Q → Q → Prop} (j : Q → P) (hj : Function.Injective j)
    (hE : ∀ A B D, E' A B D ↔ E (j A) (j B) (j D))
    (hPl : ∀ A B D X, Pl' A B D X ↔ Pl (j A) (j B) (j D) (j X))
    (rec : ∀ A B Z, A ≠ B → Col E (j A) (j B) Z → ∃ z, j z = Z)
    (plan : ∀ A B D Z, Pl (j A) (j B) (j D) Z → ∃ z, j z = Z)
    (M : HilbertIIIE E Pl seg ang) :
    HilbertIIIE E' Pl' (fun A B C D => seg (j A) (j B) (j C) (j D))
      (fun A O B A' O' B' => ang (j A) (j O) (j B) (j A') (j O') (j B')) := by
  have ne := fun {A B : Q} (h : A ≠ B) => hj.ne h
  have col : ∀ {A B D : Q}, Col E' A B D ↔ Col E (j A) (j B) (j D) := by
    intro A B D; unfold Col; simp only [hE, hj.eq_iff]
  have nc : ∀ {A B D : Q}, ¬ Col E' A B D → ¬ Col E (j A) (j B) (j D) := fun h h' => h (col.2 h')
  have ray : ∀ {A B D : Q}, Rayo E' A B D ↔ Rayo E (j A) (j B) (j D) := by
    intro A B D; unfold Rayo; simp only [hE, hj.eq_iff]
  have lad : ∀ {A B X Y : Q}, A ≠ B → (Lado E' A B X Y ↔ Lado E (j A) (j B) (j X) (j Y)) := by
    intro A B X Y hAB
    unfold Lado
    refine not_congr ⟨fun ⟨Z, h1, h2⟩ => ⟨j Z, col.1 h1, (hE _ _ _).1 h2⟩, ?_⟩
    rintro ⟨Z, h1, h2⟩
    obtain ⟨z, rfl⟩ := rec A B Z hAB h1
    exact ⟨z, col.2 h1, (hE _ _ _).2 h2⟩
  refine ⟨⟨M.seg_sim, M.ang_sim, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro A O B A' O' B' X h1 h2 h3; exact M.ang_rayo (ne h1) (ray.1 h2) h3
  · intro A B C D X Y h1 h2 h3 h4 h5; exact M.III2 (ne h1) (ne h2) (ne h3) h4 h5
  · intro A B C A' B' C' h1 h2 h3 h4; exact M.III3 ((hE _ _ _).1 h1) ((hE _ _ _).1 h2) h3 h4
  · intro A O B h1 h2; exact M.III4r (ne h1) (nc h2)
  · intro A O B A' O' B' X Q' Y h1 h2 h3 h4 h5 h6 h7 h8
    exact M.III4t (ne h1) (nc h2) (ne h3) (nc h4) (ne h5) (nc h6) h7 h8
  · intro A O B A' O' C' h1 h2 h3 h4
    obtain ⟨B', b0, b1, b2, b3, b4⟩ := M.III4 (ne h1) (nc h2) (ne h3) (nc h4)
    obtain ⟨z, rfl⟩ := plan _ _ _ _ b0
    exact ⟨z, (hPl _ _ _ _).2 b0, fun h => b1 (col.1 h), (lad h3).2 b2, b3, fun q q0 q1 q2 q3 =>
      ray.2 (b4 _ ((hPl _ _ _ _).1 q0) (nc q1) ((lad h3).1 q2) q3)⟩
  · intro A B C A' B' C' h1 h2 h3 h4 h5 h6 h7
    exact M.III5 (ne h1) (nc h2) (ne h3) (nc h4) h5 h6 h7
  · intro A B A' C' h1 h2
    obtain ⟨B', b1, b2⟩ := M.III1 (ne h1) (ne h2)
    have hc : Col E (j A') (j C') B' := by
      rcases b1 with h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
    obtain ⟨z, rfl⟩ := rec _ _ _ h2 hc
    exact ⟨z, ray.2 b1, b2⟩

/-- Cuando todos los puntos están en un plano, el grupo III del espacio es el del plano. -/
theorem HilbertIIIE.plano {P : Type*} {E : P → P → P → Prop} {Pl : P → P → P → P → Prop}
    {seg : P → P → P → P → Prop} {ang : P → P → P → P → P → P → Prop} (M : HilbertIIIE E Pl seg ang)
    (h : ∀ {O A C} X, O ≠ A → ¬ Col E O A C → Pl O A C X) : HilbertIII E seg ang := by
  refine ⟨⟨M.seg_sim, M.ang_sim, M.ang_rayo, M.III2, M.III3, M.III4r, M.III4t, ?_, M.III5⟩, M.III1⟩
  intro A O B A' O' C' h1 h2 h3 h4
  obtain ⟨B', -, b1, b2, b3, b4⟩ := M.III4 h1 h2 h3 h4
  exact ⟨B', b1, b2, b3, fun q q1 q2 q3 => b4 q (h q h3 h4) q1 q2 q3⟩

end Congruencia

namespace HilbertIIIV

open Resto Resto.Valuado Orden Congruencia Module OrdenFondos

variable {α : Type*} [Lattice α] [Valuado α]
variable {R : α → α → α → α → Prop} {o Ω I O E : α}

namespace EspAf

variable (S : EspAf o Ω I)

/-- Los puntos afines de `y`, como puntos afines de la ventana. -/
def enΩ {y : α} (hy : y ≤ Ω) (X : Carta.Pts o y (y ⊓ I)) : Carta.Pts o Ω I := ⟨X.1, subeA hy X.2⟩

include S in
theorem col_le (h1 : AxO1 R) (h2 : AxO2 R) {A B Z : Carta.Pts o Ω I} (hAB : A ≠ B) :
    Col (EntreP R o Ω I) A B Z ↔ Z.1 ≤ A.1 ⊔ B.1 := by
  obtain ⟨O, E, C⟩ := S.hay_coord
  obtain ⟨lo, hs, -, he⟩ := orden_espacio S C h1 h2
  have e : (EntreP R o Ω I : Vc S C → Vc S C → Vc S C → Prop) = Ent (V := Vc S C) (Kc S C) := by
    funext A B D; exact propext (he A B D)
  have : ∀ A B Z : Vc S C, A ≠ B → (Col (Ent (Kc S C)) A B Z ↔ Z.1 ≤ A.1 ⊔ B.1) :=
    fun A B Z h => (col_iff h).trans (rectasE h).symm
  rw [← e] at this
  exact this A B Z hAB

include S in
/-- Si `P` está entre `A` y `A'`, `A'` está en la recta `P ⊔ A`. -/
theorem alineado (h1 : AxO1 R) (h2 : AxO2 R) {A P A' : Carta.Pts o Ω I}
    (h : EntreP R o Ω I A P A') : A'.1 ≤ P.1 ⊔ A.1 := by
  have h3 : P.1 ≤ A.1 ⊔ A'.1 := h.2.2.2.1.2
  have hne : A.1 ≠ A'.1 := fun e => by
    have hx := h.2.2.2.2
    rw [e, sup_idem] at hx
    exact A'.2.2.2 (inf_eq_left.1 (pto_eq hx.1 A'.2.1 hx.2))
  have hr := (pto_inf A.2.1 A'.2.1 hne).2
  have hPA : P.1 ≠ A.1 := fun e => ((h1 o _ hr).dist h).2.1 e.symm
  rw [sup_eq_rec hr P.2.1 A.2.1 h3 le_sup_left hPA]
  exact le_sup_right

include S in
/-- **La congruencia del espacio, restringida a los puntos de un objeto `y`**, cumple el grupo III en
`y` (con hiperplano impropio `y ⊓ I`). -/
theorem restringe_objeto (h1 : AxO1 R) (h2 : AxO2 R)
    {seg : Carta.Pts o Ω I → Carta.Pts o Ω I → Carta.Pts o Ω I → Carta.Pts o Ω I → Prop}
    {ang : Carta.Pts o Ω I → Carta.Pts o Ω I → Carta.Pts o Ω I → Carta.Pts o Ω I → Carta.Pts o Ω I →
      Carta.Pts o Ω I → Prop}
    (M : HilbertIIIE (EntreP R o Ω I) (PlP o Ω I) seg ang) {y : α} (hy : y ≤ Ω) :
    HilbertIIIE (EntreP R o y (y ⊓ I)) (PlP o y (y ⊓ I))
      (fun A B D F => seg (enΩ hy A) (enΩ hy B) (enΩ hy D) (enΩ hy F))
      (fun A P D A' P' D' => ang (enΩ hy A) (enΩ hy P) (enΩ hy D) (enΩ hy A') (enΩ hy P')
        (enΩ hy D')) := by
  have im : ∀ Z : Carta.Pts o Ω I, Z.1 ≤ y → ∃ z, enΩ hy z = Z := fun Z hZ =>
    ⟨⟨Z.1, baja Z.2 hZ⟩, rfl⟩
  have hj : Function.Injective (enΩ (o := o) (I := I) hy) := fun A B h =>
    Subtype.ext (congrArg (fun X : Carta.Pts o Ω I => X.1) h)
  refine transporta (enΩ hy) hj ?_ (fun _ _ _ _ => Iff.rfl) ?_ ?_ M
  · intro A B D
    unfold EntreP EntreAf
    rw [inf_pl (sup_le A.2.2.1 D.2.2.1)]; rfl
  · intro A B Z hAB h
    exact im Z (((S.col_le h1 h2 (hj.ne hAB)).1 h).trans (sup_le A.2.2.1 B.2.2.1))
  · intro A B D Z h
    exact im Z (h.trans (sup_le (sup_le A.2.2.1 B.2.2.1) D.2.2.1))

include S in
/-- **En cada plano, la congruencia del espacio es una congruencia del plano** (la de
`CongruenciaIII/Definicion.lean`). -/
theorem restringe_plano (h1 : AxO1 R) (h2 : AxO2 R)
    {seg : Carta.Pts o Ω I → Carta.Pts o Ω I → Carta.Pts o Ω I → Carta.Pts o Ω I → Prop}
    {ang : Carta.Pts o Ω I → Carta.Pts o Ω I → Carta.Pts o Ω I → Carta.Pts o Ω I → Carta.Pts o Ω I →
      Carta.Pts o Ω I → Prop}
    (M : HilbertIIIE (EntreP R o Ω I) (PlP o Ω I) seg ang) {π : α} (hπ : Pla o π) (hπΩ : π ≤ Ω) :
    HilbertIII (EntreP R o π (π ⊓ I))
      (fun A B D F => seg (enΩ hπΩ A) (enΩ hπΩ B) (enΩ hπΩ D) (enΩ hπΩ F))
      (fun A P D A' P' D' => ang (enΩ hπΩ A) (enΩ hπΩ P) (enΩ hπΩ D) (enΩ hπΩ A') (enΩ hπΩ P')
        (enΩ hπΩ D')) := by
  refine (S.restringe_objeto h1 h2 M hπΩ).plano ?_
  intro P A D X hPA hn
  have hne : P.1 ≠ A.1 := fun e => hPA (Subtype.ext e)
  have hD : ¬ D.1 ≤ P.1 ⊔ A.1 := by
    intro h
    apply hn
    have hj : enΩ (I := I) hπΩ P ≠ enΩ hπΩ A := fun e =>
      hne (congrArg (fun X : Carta.Pts o Ω I => X.1) e)
    have := (S.col_le h1 h2 (Z := enΩ hπΩ D) hj).2 h
    have he : ∀ A B D : Carta.Pts o π (π ⊓ I), EntreP R o π (π ⊓ I) A B D ↔
        EntreP R o Ω I (enΩ hπΩ A) (enΩ hπΩ B) (enΩ hπΩ D) := by
      intro A B D
      unfold EntreP EntreAf
      rw [inf_pl (sup_le A.2.2.1 D.2.2.1)]; rfl
    have hi : ∀ {A B : Carta.Pts o π (π ⊓ I)}, enΩ (I := I) hπΩ A = enΩ hπΩ B ↔ A = B := fun {A B} =>
      ⟨fun h => Subtype.ext (congrArg (fun X : Carta.Pts o Ω I => X.1) h), fun h => h ▸ rfl⟩
    unfold Col at this ⊢
    simpa only [he, hi] using this
  have hp := plano_nc P.2.1 A.2.1 D.2.1 hne hD
  have := pla_eq hp hπ (sup_le (sup_le P.2.2.1 A.2.2.1) D.2.2.1)
  show X.1 ≤ P.1 ⊔ A.1 ⊔ D.1
  rw [this]; exact X.2.2.1

/-! ## Fondos más altos -/

section Fondos
variable {o' T : α}

/-- `X ↦ X ⊔ o'`, de los puntos afines de `T` sobre `o` a los de la ventana sobre `o'`. -/
theorem sube_afin (hoo' : o ≤ o') (ho'I : o' ≤ I) (hT : T ⊓ o' = o) (hTΩ : T ≤ Ω) (hI : I ≤ Ω) {X : α}
    (hX : Afin o T (T ⊓ I) X) : Afin o' Ω I (X ⊔ o') := by
  have hXI : ¬ X ≤ I := fun h => hX.2.2 (le_inf hX.2.1 h)
  have e : X ⊓ o' = o := le_antisymm ((inf_le_inf hX.2.1 le_rfl).trans hT.le) (le_inf hX.1.1 hoo')
  have h1 := Valuado.v_mod X o'
  have h2 := hX.1.2
  rw [e] at h1
  exact ⟨⟨le_sup_right, by omega⟩, sup_le (hX.2.1.trans hTΩ) (ho'I.trans hI),
    fun h => hXI (le_sup_left.trans h)⟩

/-- `Y ↦ Y ⊓ T`, la aplicación inversa. -/
theorem baja_afin (hoT : o ≤ T) (hoo' : o ≤ o') (ho'I : o' ≤ I) (hT : T ⊓ o' = o) (hT' : T ⊔ o' = Ω)
    {Y : α} (hY : Afin o' Ω I Y) : Afin o T (T ⊓ I) (Y ⊓ T) ∧ (Y ⊓ T) ⊔ o' = Y := by
  have e2 : (Y ⊓ T) ⊔ o' = Y := by
    have := modular T hY.1.1
    rw [sup_comm o' T, hT', inf_eq_right.2 hY.2.1] at this
    rw [sup_comm, inf_comm Y, ← this]
  have e1 : (Y ⊓ T) ⊓ o' = o := by rw [inf_assoc, hT, inf_eq_right.2 (hoo'.trans hY.1.1)]
  have h1 := Valuado.v_mod (Y ⊓ T) o'
  have h2 := hY.1.2
  rw [e1, e2] at h1
  refine ⟨⟨⟨le_inf (hoo'.trans hY.1.1) hoT, by omega⟩, inf_le_right, fun h => hY.2.2 ?_⟩, e2⟩
  rw [← e2]; exact sup_le (h.trans inf_le_right) ho'I

/-- `(X ⊔ o') ⊓ T = X` si `X ≤ T`. -/
theorem vuelve (hoo' : o ≤ o') (hT : T ⊓ o' = o) {X : α} (hoX : o ≤ X) (hX : X ≤ T) :
    (X ⊔ o') ⊓ T = X := by
  rw [modular o' hX, inf_comm o', hT, sup_eq_left.2 hoX]

/-- «Entre» sobre `o` en `T` es «entre» sobre `o'`, si la separación es coherente entre niveles. -/
theorem entre_fondo (hα : Escalonado α) (h1 : AxO1 R) (hc : Coherente R) (hoo' : o ≤ o') (ho'I : o' ≤ I)
    (hT : T ⊓ o' = o) (hTΩ : T ≤ Ω) (hI : I ≤ Ω) (hvI : v I + 1 = v Ω)
    (A B D : Carta.Pts o T (T ⊓ I)) :
    EntreP R o T (T ⊓ I) A B D ↔
      EntreP R o' Ω I ⟨_, sube_afin hoo' ho'I hT hTΩ hI A.2⟩ ⟨_, sube_afin hoo' ho'I hT hTΩ hI B.2⟩
        ⟨_, sube_afin hoo' ho'I hT hTΩ hI D.2⟩ := by
  unfold EntreP EntreAf
  have hAD : A.1 ⊔ D.1 ≤ T := sup_le A.2.2.1 D.2.2.1
  have dI : (A.1 ⊔ D.1) ⊓ (T ⊓ I) = (A.1 ⊔ D.1) ⊓ I := inf_pl hAD
  have e1 : A.1 ⊔ o' ⊔ (D.1 ⊔ o') = o' ⊔ (A.1 ⊔ D.1) := by
    rw [sup_sup_sup_comm, sup_idem, sup_comm]
  have e2 : (o' ⊔ (A.1 ⊔ D.1)) ⊓ I = o' ⊔ (A.1 ⊔ D.1) ⊓ I := modular _ ho'I
  have hA : ∀ X : Carta.Pts o T (T ⊓ I), ¬ X.1 ≤ I := fun X h => X.2.2.2 (le_inf X.2.2.1 h)
  show SepEn R o (A.1 ⊔ D.1) A.1 D.1 B.1 _ ↔
    SepEn R o' (A.1 ⊔ o' ⊔ (D.1 ⊔ o')) (A.1 ⊔ o') (D.1 ⊔ o') (B.1 ⊔ o') _
  rw [dI, e1, e2]
  by_cases hne : A.1 = D.1
  · constructor
    · intro h
      exfalso
      have hx := h.2.2.2.2
      rw [hne, sup_idem] at hx
      exact hA D (inf_eq_left.1 (pto_eq hx.1 D.2.1 hx.2))
    · intro h
      exfalso
      have hx := h.2.2.2.2
      have hD := sube_afin hoo' ho'I hT hTΩ hI D.2
      rw [hne, sup_idem] at hx
      have := pto_eq hx.1 hD.1 (hx.2.trans (sup_comm _ _).le)
      exact hD.2.2 (this ▸ sup_le ho'I inf_le_right)
  have hr := (pto_inf A.2.1 D.2.1 hne).2
  have hℓ : (A.1 ⊔ D.1) ⊓ o' = o :=
    le_antisymm ((inf_le_inf hAD le_rfl).trans hT.le) (le_inf hr.1 hoo')
  have hv := v_mono hoo'
  obtain ⟨hr', hco⟩ := coherente_niveles hα h1 hc (v o' - v o).toNat o o' (A.1 ⊔ D.1) hoo'
    (by omega) hr hℓ
  have pX : (A.1 ⊔ D.1) ⊓ I ∈ Ptos o (A.1 ⊔ D.1) := by
    refine ⟨⟨le_inf hr.1 (hoo'.trans ho'I), ?_⟩, inf_le_left⟩
    have k1 := Valuado.v_mod (A.1 ⊔ D.1) I
    have k2 : v I < v (A.1 ⊔ D.1 ⊔ I) := v_lt_of_lt_of_le le_sup_right
      (fun e => hA A (le_sup_left.trans (e ▸ le_sup_left)))
    have k3 := v_mono (sup_le (hAD.trans hTΩ) hI)
    have k4 := hr.2
    omega
  rw [sup_comm A.1 o', sup_comm D.1 o', sup_comm B.1 o']
  constructor
  · intro h
    exact (hco _ h.2.1 _ h.2.2.1 _ h.2.2.2.1 _ h.2.2.2.2).1 h
  · intro h
    have hB : B.1 ∈ Ptos o (A.1 ⊔ D.1) := by
      refine ⟨B.2.1, ?_⟩
      have h5 := inf_le_inf h.2.2.2.1.2 (le_refl T)
      rwa [sup_comm o' B.1, sup_comm o', vuelve hoo' hT B.2.1.1 B.2.2.1, vuelve hoo' hT hr.1 hAD]
        at h5
    exact (hco _ ⟨A.2.1, le_sup_left⟩ _ ⟨D.2.1, le_sup_right⟩ _ hB _ pX).2 h

include S in
/-- **Una sola congruencia sirve para todos los fondos de `[o, I]`.** Si la separación es coherente entre
niveles, la congruencia sobre `o`, con ortocomplementación `τ`, induce una congruencia del espacio sobre
todo fondo `o'` con `o ≤ o' ≤ I`: se comparan los puntos en el objeto `T = P₀ ⊔ τ o'`, perpendicular a
`o'`. Su ortocomplementación es `d ↦ τ d ⊔ o'`. -/
theorem congruencia_fondo (hα : Escalonado α) (h1 : AxO1 R) (hc : Coherente R)
    {seg : Carta.Pts o Ω I → Carta.Pts o Ω I → Carta.Pts o Ω I → Carta.Pts o Ω I → Prop}
    {ang : Carta.Pts o Ω I → Carta.Pts o Ω I → Carta.Pts o Ω I → Carta.Pts o Ω I → Carta.Pts o Ω I →
      Carta.Pts o Ω I → Prop}
    (M : HilbertIIIE (EntreP R o Ω I) (PlP o Ω I) seg ang) {τ : α → α} (hτ : Ortocompl o I τ)
    (hp : ∀ A P D : Carta.Pts o Ω I, P ≠ A → P ≠ D →
      (PerpP R o Ω I ang A P D ↔ (P.1 ⊔ D.1) ⊓ I ≤ τ ((P.1 ⊔ A.1) ⊓ I)))
    (hoo' : o ≤ o') (ho'I : o' ≤ I) :
    ∃ (seg' : Carta.Pts o' Ω I → Carta.Pts o' Ω I → Carta.Pts o' Ω I → Carta.Pts o' Ω I → Prop)
      (ang' : Carta.Pts o' Ω I → Carta.Pts o' Ω I → Carta.Pts o' Ω I → Carta.Pts o' Ω I →
        Carta.Pts o' Ω I → Carta.Pts o' Ω I → Prop),
      HilbertIIIE (EntreP R o' Ω I) (PlP o' Ω I) seg' ang' ∧
      Ortocompl o' I (fun d => τ d ⊔ o') ∧
      ∀ A P D : Carta.Pts o' Ω I, P ≠ A → P ≠ D →
        (PerpP R o' Ω I ang' A P D ↔ (P.1 ⊔ D.1) ⊓ I ≤ τ ((P.1 ⊔ A.1) ⊓ I) ⊔ o') := by
  have h2 := AxO2_de_coherente h1 hc
  obtain ⟨O, E, C⟩ := S.hay_coord
  have hO := C.hO
  set s := τ o' with hs
  have hos : o ≤ s := hτ.lo o' hoo' ho'I
  have hsI : s ≤ I := hτ.hi o' hoo' ho'I
  set T := O ⊔ s with hTd
  have hTI : T ⊓ I = s := S.inf_I hO hos hsI
  have hT : T ⊓ o' = o := by
    rw [← inf_eq_right.2 ho'I, ← inf_assoc, hTI, inf_comm]; exact hτ.inf o' hoo' ho'I
  have hTΩ : T ≤ Ω := sup_le hO.2.1 (hsI.trans S.hI)
  have hT' : T ⊔ o' = Ω := by
    rw [hTd, sup_assoc, sup_comm s, hτ.sup o' hoo' ho'I]
    refine eq_of_le_v (sup_le hO.2.1 S.hI) ?_
    have k1 : v I < v (O ⊔ I) := v_lt_of_lt_of_le le_sup_right fun e => hO.2.2 (e ▸ le_sup_left)
    have k2 := v_mono (sup_le hO.2.1 S.hI)
    have := S.vI
    omega
  have hoT : o ≤ T := hos.trans le_sup_right
  let j : Carta.Pts o' Ω I → Carta.Pts o T (T ⊓ I) := fun Y =>
    ⟨Y.1 ⊓ T, (baja_afin hoT hoo' ho'I hT hT' Y.2).1⟩
  have jup : ∀ Y, (j Y).1 ⊔ o' = Y.1 := fun Y => (baja_afin hoT hoo' ho'I hT hT' Y.2).2
  have hj : Function.Injective j := fun A B h => Subtype.ext (by rw [← jup A, ← jup B, h])
  have hsur : ∀ X, ∃ Y, j Y = X := fun X =>
    ⟨⟨_, sube_afin hoo' ho'I hT hTΩ S.hI X.2⟩, Subtype.ext (vuelve hoo' hT X.2.1.1 X.2.2.1)⟩
  have hE : ∀ A B D, EntreP R o' Ω I A B D ↔ EntreP R o T (T ⊓ I) (j A) (j B) (j D) := by
    intro A B D
    rw [entre_fondo hα h1 hc hoo' ho'I hT hTΩ S.hI S.vI]
    have : ∀ Y : Carta.Pts o' Ω I, (⟨_, sube_afin hoo' ho'I hT hTΩ S.hI (j Y).2⟩ :
      Carta.Pts o' Ω I) = Y := fun Y => Subtype.ext (jup Y)
    rw [this, this, this]
  -- `X ≤ y` se lee igual en los dos fondos
  have hle : ∀ (X : Carta.Pts o' Ω I) (y : α), o ≤ y → y ≤ T → (X.1 ≤ y ⊔ o' ↔ (j X).1 ≤ y) := by
    intro X y hy hyT
    constructor
    · intro h
      have := inf_le_inf h (le_refl T)
      rwa [vuelve hoo' hT hy hyT] at this
    · intro h; rw [← jup X]; exact sup_le_sup h le_rfl
  have hsup : ∀ A B : Carta.Pts o' Ω I, A.1 ⊔ B.1 = ((j A).1 ⊔ (j B).1) ⊔ o' := by
    intro A B
    have h : ∀ a b c : α, a ⊔ b ⊔ c = a ⊔ c ⊔ (b ⊔ c) := fun a b c => by
      rw [sup_sup_sup_comm, sup_idem]
    rw [h, jup, jup]
  have hPl : ∀ A B D X, PlP o' Ω I A B D X ↔ PlP o T (T ⊓ I) (j A) (j B) (j D) (j X) := by
    intro A B D X
    have e : A.1 ⊔ B.1 ⊔ D.1 = ((j A).1 ⊔ (j B).1 ⊔ (j D).1) ⊔ o' := by
      have h : ∀ a b c : α, a ⊔ c ⊔ (b ⊔ c) = a ⊔ b ⊔ c := fun a b c => by
        rw [sup_sup_sup_comm, sup_idem]
      have h' := h ((j A).1 ⊔ (j B).1) (j D).1 o'
      rw [← hsup, jup] at h'
      exact h'
    unfold PlP
    rw [e]
    exact hle X _ ((j A).2.1.1.trans (le_sup_left.trans le_sup_left))
      (sup_le (sup_le (j A).2.2.1 (j B).2.2.1) (j D).2.2.1)
  have MT := S.restringe_objeto h1 h2 M hTΩ
  refine ⟨_, _, transporta j hj hE hPl (fun _ _ Z _ _ => hsur Z) (fun _ _ _ Z _ => hsur Z) MT,
    hτ.sube hoo' ho'I, ?_⟩
  intro A P D hPA hPD
  -- la perpendicularidad sobre `o'` es la de los puntos de `T`
  let k : Carta.Pts o' Ω I → Carta.Pts o Ω I := fun Y => enΩ hTΩ (j Y)
  have hk : Function.Injective k := fun A B h =>
    hj (Subtype.ext (congrArg (fun X : Carta.Pts o Ω I => X.1) h))
  have hEk : ∀ A B D, EntreP R o' Ω I A B D ↔ EntreP R o Ω I (k A) (k B) (k D) := by
    intro A B D
    rw [hE]
    unfold EntreP EntreAf
    rw [inf_pl (sup_le (j A).2.2.1 (j D).2.2.1)]; rfl
  have step : PerpP R o' Ω I (fun A P D A' P' D' => ang (k A) (k P) (k D) (k A') (k P') (k D')) A P D ↔
      PerpP R o Ω I ang (k A) (k P) (k D) := by
    unfold PerpP
    refine and_congr (hk.ne_iff).symm (and_congr (not_congr ?_) ?_)
    · rw [hsup]
      exact hle D _ ((j P).2.1.1.trans le_sup_left) (sup_le (j P).2.2.1 (j A).2.2.1)
    · constructor
      · rintro ⟨A', a, b⟩; exact ⟨k A', (hEk _ _ _).1 a, b⟩
      · rintro ⟨A', a, b⟩
        have hcol : A'.1 ≤ (k P).1 ⊔ (k A).1 :=
          S.alineado h1 h2 a
        obtain ⟨Y, hY⟩ := hsur ⟨A'.1, baja A'.2 (hcol.trans (sup_le (j P).2.2.1 (j A).2.2.1))⟩
        have : k Y = A' := Subtype.ext (by
          show (j Y).1 = A'.1
          rw [hY])
        rw [← this] at a b
        exact ⟨Y, (hEk _ _ _).2 a, b⟩
  refine step.trans ((hp _ _ _ (hk.ne hPA) (hk.ne hPD)).trans ?_)
  -- cálculo con `τ`
  have dir : ∀ B : Carta.Pts o' Ω I, (P.1 ⊔ B.1) ⊓ I = ((k P).1 ⊔ (k B).1) ⊓ I ⊔ o' := by
    intro B
    rw [hsup, sup_comm _ o', modular _ ho'I, sup_comm]; rfl
  have cot : ∀ B : Carta.Pts o' Ω I, o ≤ ((k P).1 ⊔ (k B).1) ⊓ I ∧ ((k P).1 ⊔ (k B).1) ⊓ I ≤ s := by
    intro B
    refine ⟨le_inf ((k P).2.1.1.trans le_sup_left) S.oI, ?_⟩
    rw [← hTI]; exact inf_le_inf (sup_le (j P).2.2.1 (j B).2.2.1) le_rfl
  rw [dir A, dir D]
  obtain ⟨d1, d2⟩ := cot A
  obtain ⟨e1, e2⟩ := cot D
  set d := ((k P).1 ⊔ (k A).1) ⊓ I
  set e := ((k P).1 ⊔ (k D).1) ⊓ I
  have hdI := d2.trans hsI
  rw [hτ.de_sup d1 hdI hoo' ho'I]
  constructor
  · intro h; exact sup_le_sup (le_inf h e2) le_rfl
  · intro h
    have h3 := inf_le_inf (le_sup_left.trans h) (le_refl s)
    rw [inf_eq_left.2 e2, modular o' inf_le_right, hτ.inf o' hoo' ho'I,
      sup_eq_left.2 (le_inf (hτ.lo d d1 hdI) hos)] at h3
    exact h3.trans inf_le_left

end Fondos

end EspAf

end HilbertIIIV
