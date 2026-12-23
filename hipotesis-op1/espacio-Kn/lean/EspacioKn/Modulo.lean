import EspacioKn.Espacio

/-!
# El espacio vectorial de los puntos afines de una ventana

Sobre un espacio afín `EspAf o Ω I` (fondo de **cualquier nivel**) y dos puntos afines `O ≠ E`:

* `sumaE`, `negE`: suma por traslaciones con origen `O`, calculada en cualquier plano que contenga
  los puntos. `sumaE_asoc`: asociatividad, también para cuatro puntos que no están en un plano.
* `Kc S C`: los puntos afines de la recta `O ⊔ E`, con su estructura de **anillo de división**. Es
  el anillo de la carta de *cualquier* plano que contenga la recta (`Kc_mul`, `Kc_add`).
* `Vc S C`: los puntos afines de la ventana, **espacio vectorial a izquierda sobre `Kc`**.
* `rectasE`: las rectas de la ventana son las rectas afines `X + K·(P − X)`.

No se agrega ningún axioma.
-/

set_option linter.unusedSectionVars false

namespace HilbertIIIV

open Resto Resto.Valuado Orden

variable {α : Type*} [Lattice α] [Valuado α]

namespace Carta

variable {o π h O A B : α}

/-- `Hm` fuera de la recta `OA`, también si `A = B`. -/
theorem Hm_hm (H : Carta o π h) (K : Hom o π h O A B) {Y : α} (hY : Afin o π h Y)
    (hYl : ¬ Y ≤ O ⊔ A) : Hm o π h O A B Y = hm h O A B Y := by
  by_cases hAB : A = B
  · subst hAB
    rw [Hm_igual]
    have hAY : A ≠ Y := fun e => hYl (e ▸ le_sup_right)
    refine H.hm_unico K.hO K.hA K.hA hY K.hOA K.hOA le_sup_right hYl hY.1 le_sup_right ?_
    rw [H.linea_dir K.hA hY hAY]; exact le_sup_right
  · exact Hm_fuera hAB hYl

end Carta

/-! ## Las operaciones -/

open Classical in
/-- `X + Y` con origen `O`, calculada en un plano que contiene los tres puntos. -/
noncomputable def sumaE (o Ω I O X Y : α) : α :=
  if hh : ∃ π, Pla o π ∧ π ≤ Ω ∧ O ≤ π ∧ X ≤ π ∧ Y ≤ π then
    suma o (Classical.choose hh) (Classical.choose hh ⊓ I) O X Y else O

open Classical in
/-- `−X` con origen `O`. -/
noncomputable def negE (o Ω I O X : α) : α :=
  if hh : ∃ π, Pla o π ∧ π ≤ Ω ∧ O ≤ π ∧ X ≤ π then
    neg o (Classical.choose hh) (Classical.choose hh ⊓ I) O X else O

open Classical in
/-- `a • X`: la homotecia de centro `O` que lleva `E` a `a`, aplicada a `X`. -/
noncomputable def mulE (o Ω I O E a X : α) : α :=
  if hh : ∃ π, Pla o π ∧ π ≤ Ω ∧ O ≤ π ∧ E ≤ π ∧ X ≤ π then
    mul o (Classical.choose hh) (Classical.choose hh ⊓ I) O E a X else O

namespace EspAf

variable {o Ω I O E : α}

theorem sumaE_eq (S : EspAf o Ω I) (hO : Afin o Ω I O) {X Y π : α} (hX : Afin o Ω I X)
    (hY : Afin o Ω I Y) (hπ : Pla o π) (hπΩ : π ≤ Ω) (c : O ≤ π) (x : X ≤ π) (y : Y ≤ π) :
    sumaE o Ω I O X Y = suma o π (π ⊓ I) O X Y := by
  have hh : ∃ π, Pla o π ∧ π ≤ Ω ∧ O ≤ π ∧ X ≤ π ∧ Y ≤ π := ⟨π, hπ, hπΩ, c, x, y⟩
  unfold sumaE
  rw [dite_eq_left hh]
  obtain ⟨h1, h2, h3, h4, h5⟩ := Classical.choose_spec hh
  exact S.T_indep hO hX hY h1 h2 hπ hπΩ h3 h4 h5 c x y

theorem negE_eq (S : EspAf o Ω I) (hO : Afin o Ω I O) {X π : α} (hX : Afin o Ω I X)
    (hπ : Pla o π) (hπΩ : π ≤ Ω) (c : O ≤ π) (x : X ≤ π) :
    negE o Ω I O X = neg o π (π ⊓ I) O X := by
  have hh : ∃ π, Pla o π ∧ π ≤ Ω ∧ O ≤ π ∧ X ≤ π := ⟨π, hπ, hπΩ, c, x⟩
  unfold negE
  rw [dite_eq_left hh]
  obtain ⟨h1, h2, h3, h4⟩ := Classical.choose_spec hh
  exact S.T_indep hX hO hO h1 h2 hπ hπΩ h4 h3 h3 x c c

theorem mulE_eq (S : EspAf o Ω I) (C : Carta.Coord o Ω I O E) {a X π : α}
    (ha : Carta.EnL o Ω I O E a) (hX : Afin o Ω I X) (hπ : Pla o π) (hπΩ : π ≤ Ω) (c : O ≤ π)
    (e : E ≤ π) (x : X ≤ π) : mulE o Ω I O E a X = mul o π (π ⊓ I) O E a X := by
  have hh : ∃ π, Pla o π ∧ π ≤ Ω ∧ O ≤ π ∧ E ≤ π ∧ X ≤ π := ⟨π, hπ, hπΩ, c, e, x⟩
  unfold mulE
  rw [dite_eq_left hh]
  obtain ⟨h1, h2, h3, h4, h5⟩ := Classical.choose_spec hh
  exact S.mul_indep C.hO C.hE ha.1 hX C.hOE ha.2 h1 h2 hπ hπΩ h3 h4 h5 c e x

theorem bajaC {π : α} (C : Carta.Coord o Ω I O E) (c : O ≤ π) (e : E ≤ π) :
    Carta.Coord o π (π ⊓ I) O E := ⟨baja C.hO c, baja C.hE e, C.hOE⟩

theorem bajaL {π a : α} (ha : Carta.EnL o Ω I O E a) (c : O ≤ π) (e : E ≤ π) :
    Carta.EnL o π (π ⊓ I) O E a := ⟨baja ha.1 (ha.2.trans (sup_le c e)), ha.2⟩

/-! ## El grupo -/

theorem sumaE_afin (S : EspAf o Ω I) (hO : Afin o Ω I O) {X Y : α} (hX : Afin o Ω I X)
    (hY : Afin o Ω I Y) : Afin o Ω I (sumaE o Ω I O X Y) := by
  obtain ⟨π, hπ, hπΩ, c, x, y⟩ := S.plano3 hO hX hY
  rw [S.sumaE_eq hO hX hY hπ hπΩ c x y]
  exact subeA hπΩ ((S.carta hπ hπΩ hO c).suma_afin (baja hO c) (baja hX x) (baja hY y))

theorem negE_afin (S : EspAf o Ω I) (hO : Afin o Ω I O) {X : α} (hX : Afin o Ω I X) :
    Afin o Ω I (negE o Ω I O X) := by
  obtain ⟨π, hπ, hπΩ, c, x, -⟩ := S.plano3 hO hX hX
  rw [S.negE_eq hO hX hπ hπΩ c x]
  exact subeA hπΩ ((S.carta hπ hπΩ hO c).neg_afin (baja hO c) (baja hX x))

theorem cero_sumaE (S : EspAf o Ω I) (hO : Afin o Ω I O) {X : α} (hX : Afin o Ω I X) :
    sumaE o Ω I O O X = X := by
  obtain ⟨π, hπ, hπΩ, c, x, -⟩ := S.plano3 hO hX hX
  rw [S.sumaE_eq hO hO hX hπ hπΩ c c x]; exact Carta.cero_suma X

theorem negE_sumaE (S : EspAf o Ω I) (hO : Afin o Ω I O) {X : α} (hX : Afin o Ω I X) :
    sumaE o Ω I O (negE o Ω I O X) X = O := by
  obtain ⟨π, hπ, hπΩ, c, x, -⟩ := S.plano3 hO hX hX
  have H := S.carta hπ hπΩ hO c
  have hn := S.negE_afin hO hX
  rw [S.negE_eq hO hX hπ hπΩ c x] at *
  have hn' := H.neg_afin (baja hO c) (baja hX x)
  rw [S.sumaE_eq hO hn hX hπ hπΩ c hn'.2.1 x]
  exact H.neg_suma (baja hO c) (baja hX x)

theorem sumaE_conm (S : EspAf o Ω I) (hO : Afin o Ω I O) {X Y : α} (hX : Afin o Ω I X)
    (hY : Afin o Ω I Y) : sumaE o Ω I O X Y = sumaE o Ω I O Y X := by
  obtain ⟨π, hπ, hπΩ, c, x, y⟩ := S.plano3 hO hX hY
  rw [S.sumaE_eq hO hX hY hπ hπΩ c x y, S.sumaE_eq hO hY hX hπ hπΩ c y x]
  exact (S.carta hπ hπΩ hO c).suma_conm (baja hO c) (baja hX x) (baja hY y)

/-- Fuera de la recta, la suma es el paralelogramo. -/
theorem sumaE_tr (S : EspAf o Ω I) (hO : Afin o Ω I O) {X Y : α} (hX : Afin o Ω I X)
    (hY : Afin o Ω I Y) (hOX : O ≠ X) (hYl : ¬ Y ≤ O ⊔ X) :
    sumaE o Ω I O X Y = Carta.tr I O X Y := by
  obtain ⟨π, hπ, hπΩ, c, x, y⟩ := S.plano3 hO hX hY
  rw [S.sumaE_eq hO hX hY hπ hπΩ c x y, suma, Carta.T_fuera hOX hYl, tr_pl c x y]

theorem en_dir' (S : EspAf o Ω I) {A B d : α} (hA : Afin o Ω I A) (hB : Afin o Ω I B)
    (hAB : A ≠ B) (hd : (A ⊔ B) ⊓ I = d) : A ≤ B ⊔ d := by
  rw [← hd, S.linea_dir' hA hB hAB]; exact le_sup_left

/-- **Asociatividad de la suma en el espacio.** -/
theorem sumaE_asoc (S : EspAf o Ω I) (hO : Afin o Ω I O) {X Y Z : α} (hX : Afin o Ω I X)
    (hY : Afin o Ω I Y) (hZ : Afin o Ω I Z) :
    sumaE o Ω I O (sumaE o Ω I O X Y) Z = sumaE o Ω I O X (sumaE o Ω I O Y Z) := by
  by_cases hcop : ∃ π, Pla o π ∧ π ≤ Ω ∧ O ≤ π ∧ X ≤ π ∧ Y ≤ π ∧ Z ≤ π
  · obtain ⟨π, hπ, hπΩ, c, x, y, z⟩ := hcop
    have H := S.carta hπ hπΩ hO c
    have hs := S.sumaE_afin hO hX hY
    have hq := S.sumaE_afin hO hY hZ
    rw [S.sumaE_eq hO hX hY hπ hπΩ c x y] at *
    rw [S.sumaE_eq hO hY hZ hπ hπΩ c y z] at *
    have hs' := H.suma_afin (baja hO c) (baja hX x) (baja hY y)
    have hq' := H.suma_afin (baja hO c) (baja hY y) (baja hZ z)
    rw [S.sumaE_eq hO hs hZ hπ hπΩ c hs'.2.1 z, S.sumaE_eq hO hX hq hπ hπΩ c x hq'.2.1]
    exact H.suma_asoc (baja hO c) (baja hX x) (baja hY y) (baja hZ z)
  -- cuatro puntos independientes: un paralelepípedo
  have nc : ∀ π, Pla o π → π ≤ Ω → O ≤ π → X ≤ π → Y ≤ π → Z ≤ π → False :=
    fun π h1 h2 h3 h4 h5 h6 => hcop ⟨π, h1, h2, h3, h4, h5, h6⟩
  have nOX : O ≠ X := by
    intro e
    obtain ⟨π, h1, h2, h3, h4, h5⟩ := S.plano3 hO hY hZ
    exact nc π h1 h2 h3 (e ▸ h3) h4 h5
  have nOY : O ≠ Y := by
    intro e
    obtain ⟨π, h1, h2, h3, h4, h5⟩ := S.plano3 hO hX hZ
    exact nc π h1 h2 h3 h4 (e ▸ h3) h5
  have nYX : ¬ Y ≤ O ⊔ X := by
    intro e
    obtain ⟨π, h1, h2, h3, h4, h5⟩ := S.plano3 hO hX hZ
    exact nc π h1 h2 h3 h4 (e.trans (sup_le h3 h4)) h5
  have nZY : ¬ Z ≤ O ⊔ Y := by
    intro e
    obtain ⟨π, h1, h2, h3, h4, h5⟩ := S.plano3 hO hX hY
    exact nc π h1 h2 h3 h4 h5 (e.trans (sup_le h3 h5))
  have nZX : ¬ Z ≤ O ⊔ X := by
    intro e
    obtain ⟨π, h1, h2, h3, h4, h5⟩ := S.plano3 hO hX hY
    exact nc π h1 h2 h3 h4 h5 (e.trans (sup_le h3 h4))
  have nOZ : O ≠ Z := fun e => nZX (e ▸ le_sup_left)
  obtain ⟨π, hπ, hπΩ, c, x, y⟩ := S.plano3 hO hX hY
  have nZπ : ¬ Z ≤ π := nc π hπ hπΩ c x y
  rw [S.sumaE_tr hO hX hY nOX nYX, S.sumaE_tr hO hY hZ nOY nZY]
  obtain ⟨s, s1, s2, s3, s4, s5, s6, s7⟩ := S.tr_spec hO hX hY nOX nYX
  obtain ⟨q, q1, q2, q3, q4, q5, q6, q7⟩ := S.tr_spec hO hY hZ nOY nZY
  set M := Carta.tr I O X Y
  set Q := Carta.tr I O Y Z
  have hdX := S.dir hO hX nOX
  have eX := S.linea_dir hO hX nOX
  have dXπ : (O ⊔ X) ⊓ I ≤ π := inf_le_left.trans (sup_le c x)
  have dYπ : (O ⊔ Y) ⊓ I ≤ π := inf_le_left.trans (sup_le c y)
  have Mπ : M ≤ π := s1.trans (sup_le y dXπ)
  have zQ : Z ≤ Q ⊔ (O ⊔ Y) ⊓ I := S.en_dir' hZ q (Ne.symm q3) q6
  have nQπ : ¬ Q ≤ π := fun h => nZπ (zQ.trans (sup_le h dYπ))
  have nQX : ¬ Q ≤ O ⊔ X := fun h => nQπ (h.trans (sup_le c x))
  have nOM : O ≠ M := fun e => s5 (e ▸ le_sup_left)
  have nZM : ¬ Z ≤ O ⊔ M := fun h => nZπ (h.trans (sup_le c Mπ))
  rw [S.sumaE_tr hO hX q nOX nQX, S.sumaE_tr hO s hZ nOM nZM]
  obtain ⟨r, r1, r2, r3, r4, r5, r6, r7⟩ := S.tr_spec hO hX q nOX nQX
  set R := Carta.tr I O X Q
  -- (i) `MR ∥ OZ`
  have qR : Q ≤ R ⊔ (O ⊔ X) ⊓ I := S.en_dir' q r (Ne.symm r3) r6
  have nMR : M ≠ R := fun e => nQπ (qR.trans (sup_le (e ▸ Mπ) dXπ))
  have nd : ¬ (O ⊔ X) ⊓ I ≤ Y ⊔ Q := by
    intro h
    have e1 : (O ⊔ X) ⊓ I = (Y ⊔ Q) ⊓ I :=
      pto_eq hdX (S.dir hY q (Ne.symm q4)) (le_inf h inf_le_right)
    apply nZX
    rw [← eX, e1, q7, S.linea_dir hO hZ nOZ]; exact le_sup_right
  have hρ := plano_nc hY.1 q.1 hdX (Ne.symm q4) nd
  have hρΩ : Y ⊔ Q ⊔ (O ⊔ X) ⊓ I ≤ Ω :=
    sup_le (sup_le hY.2.1 q.2.1) (inf_le_right.trans S.hI)
  have nOρ : ¬ O ≤ Y ⊔ Q ⊔ (O ⊔ X) ⊓ I := by
    intro h
    have hYρ : Y ≤ Y ⊔ Q ⊔ (O ⊔ X) ⊓ I := le_sup_left.trans le_sup_left
    refine nc _ hρ hρΩ h ?_ hYρ ?_
    · exact (le_sup_right.trans eX.ge).trans (sup_le h le_sup_right)
    · exact zQ.trans (sup_le (le_sup_right.trans le_sup_left)
        (inf_le_left.trans (sup_le h hYρ)))
  have p1 := S.prisma hO hY q hX s r nOY q5 (ρ := Y ⊔ Q ⊔ (O ⊔ X) ⊓ I)
    (le_sup_left.trans le_sup_left) (le_sup_right.trans le_sup_left)
    (s1.trans (sup_le (le_sup_left.trans le_sup_left) le_sup_right))
    (r1.trans (sup_le (le_sup_right.trans le_sup_left) le_sup_right)) nOρ nMR s2 r2
  rw [q7] at p1
  have R1 : R ≤ M ⊔ (O ⊔ Z) ⊓ I := S.en_dir s r nMR p1
  -- (ii) `ZR ∥ OM`
  have nMY : ¬ M ≤ Y ⊔ O := by
    intro h
    have e1 : Y ⊔ M = Y ⊔ O :=
      sup_eq_rec (pto_inf hY.1 hO.1 (Ne.symm nOY)).2 hY.1 s.1 le_sup_left h (Ne.symm s3)
    rw [e1, sup_comm] at s6
    apply nYX
    rw [← eX, ← s6, S.linea_dir hO hY nOY]; exact le_sup_right
  have hτ := plano_nc hO.1 s.1 hZ.1 nOM nZM
  have hτΩ : O ⊔ M ⊔ Z ≤ Ω := sup_le (sup_le hO.2.1 s.2.1) hZ.2.1
  have Oτ : O ≤ O ⊔ M ⊔ Z := le_sup_left.trans le_sup_left
  have Mτ : M ≤ O ⊔ M ⊔ Z := le_sup_right.trans le_sup_left
  have nYτ : ¬ Y ≤ O ⊔ M ⊔ Z := by
    intro h
    refine nc _ hτ hτΩ Oτ ?_ h le_sup_right
    have h2 : (O ⊔ X) ⊓ I ≤ O ⊔ M ⊔ Z := s6 ▸ inf_le_left.trans (sup_le h Mτ)
    exact (le_sup_right.trans eX.ge).trans (sup_le Oτ h2)
  have nZR : Z ≠ R := by
    intro e
    have h1 : M ≤ Z ⊔ (O ⊔ Z) ⊓ I := by
      have := S.en_dir' s r nMR p1
      rwa [← e] at this
    rw [S.linea_dir' hO hZ nOZ] at h1
    have e2 : O ⊔ M = O ⊔ Z := sup_eq_rec (pto_inf hO.1 hZ.1 nOZ).2 hO.1 s.1 le_sup_left h1 nOM
    exact nZM (e2 ▸ le_sup_right)
  have p2 := S.prisma hY hO s q hZ r (Ne.symm nOY) nMY (ρ := O ⊔ M ⊔ Z) Oτ Mτ le_sup_right
    (R1.trans (sup_le Mτ (inf_le_left.trans (sup_le Oτ le_sup_right)))) nYτ nZR
    (by rw [sup_comm Y O]; exact zQ) (by rw [s6]; exact r1)
  exact (S.tr_unico hO s hZ nOM nZM r.1 (S.en_dir hZ r nZR p2) R1).symm

/-! ## El producto -/

theorem mulE_afin (S : EspAf o Ω I) (C : Carta.Coord o Ω I O E) {a X : α}
    (ha : Carta.EnL o Ω I O E a) (hX : Afin o Ω I X) : Afin o Ω I (mulE o Ω I O E a X) := by
  obtain ⟨π, hπ, hπΩ, c, e, x⟩ := S.plano3 C.hO C.hE hX
  rw [S.mulE_eq C ha hX hπ hπΩ c e x]
  exact subeA hπΩ (((S.carta hπ hπΩ C.hO c).mul_endo (bajaC C c e) (bajaL ha c e)).afin X
    (baja hX x))

theorem mulE_hm (S : EspAf o Ω I) (C : Carta.Coord o Ω I O E) {a X : α}
    (ha : Carta.EnL o Ω I O E a) (haO : a ≠ O) (hX : Afin o Ω I X) (hXl : ¬ X ≤ O ⊔ E) :
    mulE o Ω I O E a X = Carta.hm I O E a X := by
  obtain ⟨π, hπ, hπΩ, c, e, x⟩ := S.plano3 C.hO C.hE hX
  rw [S.mulE_eq C ha hX hπ hπΩ c e x, Carta.mul_de haO,
    (S.carta hπ hπΩ C.hO c).Hm_hm ((bajaC C c e).hom (bajaL ha c e) haO) (baja hX x) hXl,
    hm_pl e x]

/-- **`a • (X + Y) = a • X + a • Y` en el espacio.** -/
theorem mulE_sumaE (S : EspAf o Ω I) (C : Carta.Coord o Ω I O E) {a P Q : α}
    (ha : Carta.EnL o Ω I O E a) (hP : Afin o Ω I P) (hQ : Afin o Ω I Q) :
    mulE o Ω I O E a (sumaE o Ω I O P Q) =
      sumaE o Ω I O (mulE o Ω I O E a P) (mulE o Ω I O E a Q) := by
  have hO := C.hO
  have hE := C.hE
  by_cases hcop : ∃ π, Pla o π ∧ π ≤ Ω ∧ O ≤ π ∧ E ≤ π ∧ P ≤ π ∧ Q ≤ π
  · obtain ⟨π, hπ, hπΩ, c, e, p, q⟩ := hcop
    have H := S.carta hπ hπΩ hO c
    have C' := bajaC C c e
    have ha' := bajaL (π := π) ha c e
    have h1 := H.suma_afin C'.hO (baja hP p) (baja hQ q)
    have h2 := (H.mul_endo C' ha').afin P (baja hP p)
    have h3 := (H.mul_endo C' ha').afin Q (baja hQ q)
    rw [S.sumaE_eq hO hP hQ hπ hπΩ c p q, S.mulE_eq C ha (subeA hπΩ h1) hπ hπΩ c e h1.2.1,
      S.mulE_eq C ha hP hπ hπΩ c e p, S.mulE_eq C ha hQ hπ hπΩ c e q,
      S.sumaE_eq hO (subeA hπΩ h2) (subeA hπΩ h3) hπ hπΩ c h2.2.1 h3.2.1]
    exact H.mul_suma C' ha' (baja hP p) (baja hQ q)
  have nc : ∀ π, Pla o π → π ≤ Ω → O ≤ π → E ≤ π → P ≤ π → Q ≤ π → False :=
    fun π h1 h2 h3 h4 h5 h6 => hcop ⟨π, h1, h2, h3, h4, h5, h6⟩
  by_cases haO : a = O
  · subst haO
    have hc {X : α} (hX : Afin o Ω I X) : mulE o Ω I a E a X = a := by
      obtain ⟨π, hπ, hπΩ, c, e, x⟩ := S.plano3 hO hE hX
      rw [S.mulE_eq C ha hX hπ hπΩ c e x]; exact Carta.mul_cero_izq X
    rw [hc (S.sumaE_afin hO hP hQ), hc hP, hc hQ, S.cero_sumaE hO hO]
  have nOP : O ≠ P := by
    intro e
    obtain ⟨π, h1, h2, h3, h4, h5⟩ := S.plano3 hO hE hQ
    exact nc π h1 h2 h3 h4 (e ▸ h3) h5
  have nQP : ¬ Q ≤ O ⊔ P := by
    intro e
    obtain ⟨π, h1, h2, h3, h4, h5⟩ := S.plano3 hO hE hP
    exact nc π h1 h2 h3 h4 h5 (e.trans (sup_le h3 h5))
  obtain ⟨ρ, hρ, hρΩ, c, p, q⟩ := S.plano3 hO hP hQ
  have nE : ¬ E ≤ ρ := fun h => nc ρ hρ hρΩ c h p q
  have H := S.carta hρ hρΩ hO c
  have fuera {Y : α} (hY : Afin o Ω I Y) (hYρ : Y ≤ ρ) (hOY : O ≠ Y) : ¬ Y ≤ O ⊔ E :=
    no_alineado hO.1 c hE.1 nE hY.1 hYρ (Ne.symm hOY)
  have nOQ : O ≠ Q := fun e => nQP (e ▸ le_sup_left)
  have hOa : O ≠ a := Ne.symm haO
  have hM := H.suma_afin (baja hO c) (baja hP p) (baja hQ q)
  have nMP : ¬ suma o ρ (ρ ⊓ I) O P Q ≤ O ⊔ P := by
    rw [suma, Carta.T_fuera nOP nQP]
    exact (H.tr_spec (baja hO c) (baja hP p) (baja hQ q) nOP nQP).2.2.2.2.2.1
  rw [S.sumaE_eq hO hP hQ hρ hρΩ c p q]
  set M := suma o ρ (ρ ⊓ I) O P Q
  have nOM : O ≠ M := fun e => nMP (e ▸ le_sup_left)
  have hM' := subeA hρΩ hM
  obtain ⟨p', p1, p2, p3, -⟩ := S.hm_spec hO hE ha.1 hP C.hOE hOa ha.2 (fuera hP p nOP)
  rw [S.mulE_hm C ha haO hM' (fuera hM' hM.2.1 nOM), S.mulE_hm C ha haO hP (fuera hP p nOP),
    S.mulE_hm C ha haO hQ (fuera hQ q nOQ),
    S.hm_transporte hO hE ha.1 hP hM' C.hOE hOa ha.2 c p hM.2.1 nE nOP nMP,
    S.hm_transporte hO hE ha.1 hP hQ C.hOE hOa ha.2 c p q nE nOP nQP]
  set P' := Carta.hm I O E a P
  have P'ρ : P' ≤ ρ := p1.trans (sup_le c p)
  have K : Carta.Hom o ρ (ρ ⊓ I) O P P' :=
    ⟨baja hO c, baja hP p, baja p' P'ρ, nOP, Ne.symm p3, p1⟩
  have e1 := H.Hm_suma K (baja hP p) (baja hQ q)
  have hQ' := H.Hm_afin K (baja hQ q)
  rw [H.Hm_A K] at e1
  rw [H.Hm_hm K (baja hQ q) nQP] at e1 hQ'
  rw [H.Hm_hm K hM nMP, hm_pl p hM.2.1, hm_pl p q] at e1
  rw [hm_pl p q] at hQ'
  rw [e1, S.sumaE_eq hO p' (subeA hρΩ hQ') hρ hρΩ c P'ρ hQ'.2.1]

end EspAf

/-! ## El anillo de coordenadas y el espacio vectorial -/

/-- **El anillo de coordenadas** `K`: los puntos afines de la recta `O ⊔ E` de la ventana. -/
def Kc {o Ω I O E : α} (_S : EspAf o Ω I) (_C : Carta.Coord o Ω I O E) : Type _ :=
  Carta.Lin o Ω I O E

/-- **El espacio de puntos** `V`: los puntos afines de la ventana, con origen `O`. -/
def Vc {o Ω I O E : α} (_S : EspAf o Ω I) (_C : Carta.Coord o Ω I O E) : Type _ :=
  Carta.Pts o Ω I

namespace EspAf

variable {o Ω I O E : α} (S : EspAf o Ω I) (C : Carta.Coord o Ω I O E)

/-- Un plano por la recta `O ⊔ E`. -/
noncomputable def plL : α := Classical.choose (S.plano3 C.hO C.hE C.hE)

theorem plL_spec : Pla o (S.plL C) ∧ S.plL C ≤ Ω ∧ O ≤ S.plL C ∧ E ≤ S.plL C :=
  let h := Classical.choose_spec (S.plano3 C.hO C.hE C.hE)
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

/-- Los puntos afines de la recta, vistos en la carta de un plano que la contiene. -/
def eqL {π : α} (hπΩ : π ≤ Ω) (c : O ≤ π) (e : E ≤ π) :
    Kc S C ≃ Carta.Lin o π (π ⊓ I) O E where
  toFun a := ⟨a.1, bajaL a.2 c e⟩
  invFun a := ⟨a.1, subeA hπΩ a.2.1, a.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- **`K` es un anillo de división**: el de la carta de un plano por `O ⊔ E` (cualquiera: ver
`Kc_add` y `Kc_mul`). -/
noncomputable instance : DivisionRing (Kc S C) :=
  letI := (S.carta (S.plL_spec C).1 (S.plL_spec C).2.1 C.hO (S.plL_spec C).2.2.1).anillo
    (bajaC C (S.plL_spec C).2.2.1 (S.plL_spec C).2.2.2)
  (eqL S C (S.plL_spec C).2.1 (S.plL_spec C).2.2.1 (S.plL_spec C).2.2.2).divisionRing

theorem Kc_cero : (0 : Kc S C).1 = O := rfl
theorem Kc_uno : (1 : Kc S C).1 = E := rfl

theorem Kc_addE (a b : Kc S C) : (a + b).1 = sumaE o Ω I O a.1 b.1 := by
  obtain ⟨h1, h2, h3, h4⟩ := S.plL_spec C
  rw [S.sumaE_eq C.hO a.2.1 b.2.1 h1 h2 h3 (a.2.2.trans (sup_le h3 h4))
    (b.2.2.trans (sup_le h3 h4))]
  rfl

theorem Kc_mulE (a b : Kc S C) : (a * b).1 = mulE o Ω I O E a.1 b.1 := by
  obtain ⟨h1, h2, h3, h4⟩ := S.plL_spec C
  rw [S.mulE_eq C a.2 b.2.1 h1 h2 h3 h4 (b.2.2.trans (sup_le h3 h4))]
  rfl

/-- La suma de `K` es la de la carta de **cualquier** plano por `O ⊔ E`. -/
theorem Kc_add {π : α} (hπ : Pla o π) (hπΩ : π ≤ Ω) (c : O ≤ π) (e : E ≤ π) (a b : Kc S C) :
    (a + b).1 = suma o π (π ⊓ I) O a.1 b.1 := by
  rw [S.Kc_addE C, S.sumaE_eq C.hO a.2.1 b.2.1 hπ hπΩ c (a.2.2.trans (sup_le c e))
    (b.2.2.trans (sup_le c e))]

/-- El producto de `K` es el de la carta de **cualquier** plano por `O ⊔ E`. -/
theorem Kc_mul {π : α} (hπ : Pla o π) (hπΩ : π ≤ Ω) (c : O ≤ π) (e : E ≤ π) (a b : Kc S C) :
    (a * b).1 = mul o π (π ⊓ I) O E a.1 b.1 := by
  rw [S.Kc_mulE C, S.mulE_eq C a.2 b.2.1 hπ hπΩ c e (b.2.2.trans (sup_le c e))]

/-- **Los puntos afines forman un grupo abeliano.** -/
noncomputable instance : AddCommGroup (Vc S C) :=
  letI : Zero (Vc S C) := ⟨⟨O, C.hO⟩⟩
  letI : Add (Vc S C) := ⟨fun X Y => ⟨sumaE o Ω I O X.1 Y.1, S.sumaE_afin C.hO X.2 Y.2⟩⟩
  letI : Neg (Vc S C) := ⟨fun X => ⟨negE o Ω I O X.1, S.negE_afin C.hO X.2⟩⟩
  { add := (· + ·)
    zero := 0
    neg := Neg.neg
    add_assoc := fun X Y Z => Subtype.ext (S.sumaE_asoc C.hO X.2 Y.2 Z.2)
    zero_add := fun X => Subtype.ext (S.cero_sumaE C.hO X.2)
    add_zero := fun X => Subtype.ext
      ((S.sumaE_conm C.hO X.2 C.hO).trans (S.cero_sumaE C.hO X.2))
    neg_add_cancel := fun X => Subtype.ext (S.negE_sumaE C.hO X.2)
    add_comm := fun X Y => Subtype.ext (S.sumaE_conm C.hO X.2 Y.2)
    nsmul := nsmulRec
    zsmul := zsmulRec }

theorem Vc_cero : (0 : Vc S C).1 = O := rfl
theorem Vc_add (X Y : Vc S C) : (X + Y).1 = sumaE o Ω I O X.1 Y.1 := rfl

noncomputable instance : SMul (Kc S C) (Vc S C) :=
  ⟨fun a P => ⟨mulE o Ω I O E a.1 P.1, S.mulE_afin C a.2 P.2⟩⟩

theorem Vc_smul (a : Kc S C) (P : Vc S C) : (a • P).1 = mulE o Ω I O E a.1 P.1 := rfl

/-- **Los puntos afines forman un espacio vectorial a izquierda sobre `K`.** -/
noncomputable instance : Module (Kc S C) (Vc S C) where
  one_smul P := by
    obtain ⟨π, hπ, hπΩ, c, e, x⟩ := S.plano3 C.hO C.hE P.2
    apply Subtype.ext
    rw [Vc_smul, S.mulE_eq C (1 : Kc S C).2 P.2 hπ hπΩ c e x]
    exact Carta.uno_mul (bajaC C c e) P.1
  mul_smul a b P := by
    obtain ⟨π, hπ, hπΩ, c, e, x⟩ := S.plano3 C.hO C.hE P.2
    have H := S.carta hπ hπΩ C.hO c
    have hb := (H.mul_endo (bajaC C c e) (bajaL b.2 c e)).afin P.1 (baja P.2 x)
    apply Subtype.ext
    rw [Vc_smul, Vc_smul, Vc_smul, S.mulE_eq C (a * b).2 P.2 hπ hπΩ c e x,
      S.mulE_eq C b.2 P.2 hπ hπΩ c e x, S.mulE_eq C a.2 (subeA hπΩ hb) hπ hπΩ c e hb.2.1,
      S.Kc_mul C hπ hπΩ c e]
    exact H.mul_asoc (bajaC C c e) (bajaL a.2 c e) (bajaL b.2 c e) (baja P.2 x)
  smul_zero a := by
    obtain ⟨π, hπ, hπΩ, c, e, -⟩ := S.plano3 C.hO C.hE C.hE
    apply Subtype.ext
    rw [Vc_smul, S.mulE_eq C a.2 (0 : Vc S C).2 hπ hπΩ c e c]
    exact (S.carta hπ hπΩ C.hO c).mul_cero (bajaC C c e) (bajaL a.2 c e)
  smul_add a P Q := Subtype.ext (S.mulE_sumaE C a.2 P.2 Q.2)
  add_smul a b P := by
    obtain ⟨π, hπ, hπΩ, c, e, x⟩ := S.plano3 C.hO C.hE P.2
    have H := S.carta hπ hπΩ C.hO c
    have ha := (H.mul_endo (bajaC C c e) (bajaL a.2 c e)).afin P.1 (baja P.2 x)
    have hb := (H.mul_endo (bajaC C c e) (bajaL b.2 c e)).afin P.1 (baja P.2 x)
    apply Subtype.ext
    rw [Vc_add, Vc_smul, Vc_smul, Vc_smul, S.mulE_eq C (a + b).2 P.2 hπ hπΩ c e x,
      S.mulE_eq C b.2 P.2 hπ hπΩ c e x, S.mulE_eq C a.2 P.2 hπ hπΩ c e x,
      S.sumaE_eq C.hO (subeA hπΩ ha) (subeA hπΩ hb) hπ hπΩ c ha.2.1 hb.2.1,
      S.Kc_add C hπ hπΩ c e]
    exact H.suma_mul (bajaC C c e) (bajaL a.2 c e) (bajaL b.2 c e) (baja P.2 x)
  zero_smul P := by
    obtain ⟨π, hπ, hπΩ, c, e, x⟩ := S.plano3 C.hO C.hE P.2
    apply Subtype.ext
    rw [Vc_smul, S.mulE_eq C (0 : Kc S C).2 P.2 hπ hπΩ c e x]
    exact Carta.mul_cero_izq P.1

/-! ## Rectas -/

variable {S C}

/-- **Dirección de una diferencia**: `P − X` está en la recta por `O` paralela a `X ⊔ P`. -/
theorem dir_resta {X P : Vc S C} (hXP : X ≠ P) :
    O ≠ (P - X).1 ∧ (O ⊔ (P - X).1) ⊓ I = (X.1 ⊔ P.1) ⊓ I := by
  have hne : O ≠ (P - X).1 := by
    intro e
    exact hXP (sub_eq_zero.1 (show P - X = 0 from Subtype.ext e.symm)).symm
  refine ⟨hne, ?_⟩
  obtain ⟨π, hπ, hπΩ, c, x, p⟩ := S.plano3 C.hO X.2 P.2
  have H := S.carta hπ hπΩ C.hO c
  have hO' := baja (π := π) C.hO c
  have hX' := baja (π := π) X.2 x
  have hP' := baja (π := π) P.2 p
  have hXP' : X.1 ≠ P.1 := fun e => hXP (Subtype.ext e)
  -- valor de `P − X` en la carta del plano
  have hD : (P - X).1 = T o π (π ⊓ I) X.1 O P.1 := by
    let _ := H.grupo hO'
    let Xp : Carta.Pts o π (π ⊓ I) := ⟨X.1, hX'⟩
    let Pp : Carta.Pts o π (π ⊓ I) := ⟨P.1, hP'⟩
    have h1 := H.resta_val hO' Xp Pp
    have h2 : Pp - Xp + Xp = Pp := sub_add_cancel Pp Xp
    have h3 : suma o π (π ⊓ I) O (Pp - Xp).1 X.1 = P.1 := congrArg Subtype.val h2
    have hd := (Pp - Xp).2
    let D : Vc S C := ⟨(Pp - Xp).1, subeA hπΩ hd⟩
    have h4 : D + X = P := by
      apply Subtype.ext
      rw [Vc_add, S.sumaE_eq C.hO D.2 X.2 hπ hπΩ c hd.2.1 x]
      exact h3
    rw [← h1, ← h4, add_sub_cancel_right]
  have hDa : Afin o π (π ⊓ I) (P - X).1 := by
    rw [hD]
    by_cases hXO : X.1 = O
    · rw [hXO, Carta.T_igual]; exact hP'
    · exact (H.T_spec hX' hO' hP' hXO).1
  by_cases hXO : X.1 = O
  · rw [hD, hXO, Carta.T_igual]
  have h := H.T_dir hX' hO' hX' hP' hXO hXP'
  rw [H.T_A hX' hO', ← hD, inf_pl (sup_le c hDa.2.1), inf_pl (sup_le x p)] at h
  exact h

/-- Los puntos de la recta `O ⊔ R` son los múltiplos de `R`. -/
theorem linea_OE {R Y : Vc S C} (hR : R ≠ 0) :
    Y.1 ≤ O ⊔ R.1 ↔ ∃ a : Kc S C, a • R = Y := by
  have hRO : R.1 ≠ O := fun e => hR (Subtype.ext e)
  obtain ⟨π, hπ, hπΩ, c, e, r⟩ := S.plano3 C.hO C.hE R.2
  have H := S.carta hπ hπΩ C.hO c
  have C' := bajaC (π := π) C c e
  constructor
  · intro hY
    have y := hY.trans (sup_le c r)
    obtain ⟨a, ha⟩ := (H.linea_O C' (R := ⟨R.1, baja R.2 r⟩) (Y := ⟨Y.1, baja Y.2 y⟩) hRO).1 hY
    refine ⟨⟨a.1, subeA hπΩ a.2.1, a.2.2⟩, Subtype.ext ?_⟩
    show mulE o Ω I O E a.1 R.1 = Y.1
    rw [S.mulE_eq C ⟨subeA hπΩ a.2.1, a.2.2⟩ R.2 hπ hπΩ c e r]
    exact congrArg Subtype.val ha
  · rintro ⟨a, rfl⟩
    rw [Vc_smul, S.mulE_eq C a.2 R.2 hπ hπΩ c e r]
    exact (H.mul_endo C' (bajaL a.2 c e)).traza R.1 (baja R.2 r)

/-- **Las rectas de la ventana son las rectas afines**: para `X ≠ P`, `Z ∈ X ⊔ P` si y solo si
`Z = X + a • (P − X)` para algún `a ∈ K`. -/
theorem rectasE {X P Z : Vc S C} (hXP : X ≠ P) :
    Z.1 ≤ X.1 ⊔ P.1 ↔ ∃ a : Kc S C, Z = X + a • (P - X) := by
  have hPX : P - X ≠ 0 := fun e => hXP (sub_eq_zero.1 e).symm
  have key : Z.1 ≤ X.1 ⊔ P.1 ↔ (Z - X).1 ≤ O ⊔ (P - X).1 := by
    by_cases hZX : Z = X
    · subst hZX
      rw [sub_self]
      exact ⟨fun _ => le_sup_left, fun _ => le_sup_left⟩
    obtain ⟨n1, d1⟩ := dir_resta hXP
    obtain ⟨n2, d2⟩ := dir_resta (Ne.symm hZX : X ≠ Z)
    have hXP' : X.1 ≠ P.1 := fun e => hXP (Subtype.ext e)
    have hXZ' : X.1 ≠ Z.1 := fun e => hZX (Subtype.ext e.symm)
    constructor
    · intro h
      have e1 : X.1 ⊔ Z.1 = X.1 ⊔ P.1 :=
        sup_eq_rec (pto_inf X.2.1 P.2.1 hXP').2 X.2.1 Z.2.1 le_sup_left h hXZ'
      rw [e1, ← d1] at d2
      exact (S.en_dir C.hO (Z - X).2 n2 d2).trans (S.linea_dir C.hO (P - X).2 n1).le
    · intro h
      have e1 : O ⊔ (Z - X).1 = O ⊔ (P - X).1 :=
        sup_eq_rec (pto_inf C.hO.1 (P - X).2.1 n1).2 C.hO.1 (Z - X).2.1 le_sup_left h n2
      rw [e1, d1] at d2
      exact (S.en_dir X.2 Z.2 hXZ' d2.symm).trans (S.linea_dir X.2 P.2 hXP').le
  rw [key, linea_OE hPX]
  constructor
  · rintro ⟨a, ha⟩; exact ⟨a, by rw [ha]; abel⟩
  · rintro ⟨a, ha⟩; exact ⟨a, by rw [ha]; abel⟩

/-- Un objeto que contiene `A`, `B` y `Q` contiene el cuarto vértice `(B − A) + Q`. -/
theorem traslado {A B Q : Vc S C} {y : α} (hA : A.1 ≤ y) (hB : B.1 ≤ y) (hQ : Q.1 ≤ y) :
    ((B - A) + Q).1 ≤ y := by
  by_cases hAB : A = B
  · subst hAB; rw [sub_self, zero_add]; exact hQ
  have hne : Q ≠ (B - A) + Q := by
    intro e
    have : B - A = 0 := by simpa using e.symm
    exact hAB (sub_eq_zero.1 this).symm
  have d1 := (dir_resta hAB).2
  have d2 := (dir_resta hne).2
  rw [add_sub_cancel_right, d1] at d2
  exact (S.en_dir Q.2 ((B - A) + Q).2 (fun e => hne (Subtype.ext e)) d2.symm).trans
    (sup_le hQ (inf_le_left.trans (sup_le hA hB)))

end EspAf

end HilbertIIIV
