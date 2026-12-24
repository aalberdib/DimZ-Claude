import EspacioKn.Unico
import EspacioKn.Real
import CongruenciaIII.Carta

/-!
# El orden en el espacio `Kⁿ`

`S : EspAf o Ω I`, `C : Coord o Ω I O E`, `K = Kc S C`, `V = Vc S C`; `R` es una separación con AxO1 y
AxO2. Todo sobre un fondo `o` de **cualquier nivel**.

* `EntreV`: «entre» para los puntos afines de la ventana (el del grupo II, `EntreAf`).
* `orden_espacio`: `K` es un anillo de división ordenado, con los positivos del lado de `E`, y para
  todos los puntos `A, B, D` de la ventana, `B` está entre `A` y `D` si y solo si
  `B = A + t (D − A)` con `0 < t < 1`. Un mismo orden de `K` sirve para todas las rectas y planos.

No se agrega ningún axioma.
-/

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace HilbertIIIV

open Resto Resto.Valuado Orden Congruencia

variable {α : Type*} [Lattice α] [Valuado α]
variable {R : α → α → α → α → Prop} {o Ω I O E : α}

namespace EspAf

variable {S : EspAf o Ω I} {C : Carta.Coord o Ω I O E}

/-- «`B` está entre `A` y `D`», para puntos afines de la ventana. -/
def EntreV (R : α → α → α → α → Prop) (S : EspAf o Ω I) (C : Carta.Coord o Ω I O E)
    (A B D : Vc S C) : Prop := EntreAf R o I A.1 B.1 D.1

/-- `r` es positivo: está en la recta `O ⊔ E` del lado de `O` donde está `E`. -/
def PosV (R : α → α → α → α → Prop) (S : EspAf o Ω I) (C : Carta.Coord o Ω I O E)
    (r : Kc S C) : Prop :=
  r.1 ≠ O ∧ ¬ SepEn R o (O ⊔ E) O ((O ⊔ E) ⊓ I) E r.1

theorem entreV_ne {A B D : Vc S C} (h : EntreV R S C A B D) : A ≠ D := by
  intro hAD
  have hx := h.2.2.2.2
  rw [hAD, sup_idem] at hx
  exact D.2.2.2 (inf_eq_left.1 (pto_eq hx.1 D.2.1 hx.2))

/-- `A` y `A + z` son distintos y su recta tiene la dirección de `O ⊔ z`. -/
theorem dir_sumaV (A z : Vc S C) (hz : z ≠ 0) :
    A ≠ A + z ∧ (A.1 ⊔ (A + z).1) ⊓ I = (O ⊔ z.1) ⊓ I := by
  have hne : A ≠ A + z := fun e => hz (by simpa using e)
  have := (dir_resta hne).2
  rw [add_sub_cancel_left] at this
  exact ⟨hne, this.symm⟩

/-- `B` está en la recta por `A` de dirección `z` si y solo si `B − A` es múltiplo de `z`. -/
theorem en_dirV (A B z : Vc S C) (hz : z ≠ 0) :
    B.1 ≤ A.1 ⊔ (O ⊔ z.1) ⊓ I ↔ ∃ k : Kc S C, B = A + k • z := by
  obtain ⟨hne, e⟩ := dir_sumaV A z hz
  rw [← e, S.linea_dir A.2 (A + z).2 (fun e => hne (Subtype.ext e)), rectasE hne,
    add_sub_cancel_left]

/-- **Una perspectividad de centro impropio conserva «entre»**, en el espacio. -/
theorem sep_perspE (h2 : AxO2 R) {A D B A' D' B' z : Vc S C} (hz : z ≠ 0) (hAD : A ≠ D)
    (hAD' : A' ≠ D') (e1 : ∃ k : Kc S C, A' = A + k • z) (e2 : ∃ k : Kc S C, D' = D + k • z)
    (e3 : ∃ k : Kc S C, B' = B + k • z) (n1 : ¬ ∃ k : Kc S C, D = A + k • z)
    (n2 : ¬ ∃ k : Kc S C, D' = A' + k • z) (hB' : B'.1 ≤ A'.1 ⊔ D'.1)
    (hs : EntreV R S C A B D) : EntreV R S C A' B' D' := by
  set Z := (O ⊔ z.1) ⊓ I with hZ
  have pZ : Pto o Z := S.dir C.hO z.2 (fun e => hz (Subtype.ext e.symm))
  have hZI : Z ≤ I := inf_le_right
  have hv := fun {X Y : Vc S C} (h : X ≠ Y) (e : X.1 = Y.1) => h (Subtype.ext e)
  have rl := (pto_inf A.2.1 D.2.1 (hv hAD)).2
  have rm := (pto_inf A'.2.1 D'.2.1 (hv hAD')).2
  have nXZ : ∀ X : Vc S C, X.1 ≠ Z := fun X e => X.2.2.2 (e ▸ hZI)
  have noZ : ∀ {X Y : Vc S C}, X ≠ Y → (¬ ∃ k : Kc S C, Y = X + k • z) → ¬ Z ≤ X.1 ⊔ Y.1 := by
    intro X Y hne hn hle
    apply hn
    rw [← en_dirV X Y z hz,
      sup_eq_rec (pto_inf X.2.1 Y.2.1 (hv hne)).2 X.2.1 pZ le_sup_left hle (nXZ X)]
    exact le_sup_right
  have hZl := noZ hAD n1
  have hZm := noZ hAD' n2
  -- el plano de las dos rectas
  set π := A.1 ⊔ D.1 ⊔ Z with hπd
  have hπ : Pla o π := plano_recta_punto rl pZ hZl
  have hZπ : Z ≤ π := le_sup_right
  have hlπ : A.1 ⊔ D.1 ≤ π := le_sup_left
  have hπΩ : π ≤ Ω := sup_le (sup_le A.2.2.1 D.2.2.1) (hZI.trans S.hI)
  have sube : ∀ {X X' : Vc S C}, (∃ k : Kc S C, X' = X + k • z) → X.1 ≤ π → X'.1 ≤ π :=
    fun hk hX => ((en_dirV _ _ z hz).2 hk).trans (sup_le hX hZπ)
  have a' := sube e1 (le_sup_left.trans hlπ)
  have d' := sube e2 (le_sup_right.trans hlπ)
  have hmπ : A'.1 ⊔ D'.1 ≤ π := sup_le a' d'
  have pr : ∀ {X X' : Vc S C}, (∃ k : Kc S C, X' = X + k • z) → X.1 ≤ π → X'.1 ≤ A'.1 ⊔ D'.1 →
      (Z ⊔ X.1) ⊓ (A'.1 ⊔ D'.1) = X'.1 := by
    intro X X' hk hX hX'
    have p := (pto_inf X.2.1 pZ (nXZ X)).2
    rw [sup_comm Z]
    exact corte_eq hπ p rm (sup_le hX hZπ) hmπ (fun e => hZm (e ▸ le_sup_right)) X'.2.1
      ((en_dirV _ _ z hz).2 hk) hX'
  have hBl : B.1 ≤ A.1 ⊔ D.1 := hs.2.2.2.1.2
  have hs' := h2 o π _ _ Z hπ rl rm hlπ hmπ pZ hZπ hZl hZm _ _ _ _ hs
  have hI' : Rec o (π ⊓ I) := S.rec_inf hπ hπΩ fun h => A.2.2.2 ((le_sup_left.trans hlπ).trans h)
  have eX : (Z ⊔ (A.1 ⊔ D.1) ⊓ I) ⊓ (A'.1 ⊔ D'.1) = (A'.1 ⊔ D'.1) ⊓ I := by
    rw [← inf_pl hlπ, ← inf_pl hmπ, inf_comm (A'.1 ⊔ D'.1)]
    refine proy_recta hI' pZ ?_ (le_inf hZπ hZI) inf_le_right (fun e => hZl (e ▸ inf_le_left))
    rw [inf_pl hlπ]; exact S.dir A.2 D.2 (hv hAD)
  rw [pr e1 (le_sup_left.trans hlπ) le_sup_left, pr e2 (le_sup_right.trans hlπ) le_sup_right,
    pr e3 (hBl.trans hlπ) hB', eX] at hs'
  exact hs'

section
variable [LinearOrder (Kc S C)] [IsStrictOrderedRing (Kc S C)]

/-- Cambio de vector: si `a, b` son independientes, «`P + x a` está entre `P` y `P + a`» y
«`P + x b` está entre `P` y `P + b`» son lo mismo. -/
theorem giroE (h2 : AxO2 R) {a b : Vc S C} (hi : Ind (Kc S C) a b) (P : Vc S C) (x : Kc S C)
    (hs : EntreV R S C P (P + x • a) (P + a)) : EntreV R S C P (P + x • b) (P + b) := by
  have ha := hi.ne_left
  have hb := hi.ne_right
  have hz : b - a ≠ 0 := sub_ne_zero.2 hi.ne.symm
  refine sep_perspE h2 (z := b - a) hz ?_ ?_ ⟨0, by simp⟩ ⟨1, by rw [one_smul]; abel⟩
    ⟨x, by rw [smul_sub]; abel⟩ ?_ ?_ ?_ hs
  · intro e; exact ha (by simpa using e)
  · intro e; exact hb (by simpa using e)
  · rintro ⟨k, e⟩
    exact hi.sub_right.symm.no_mult k (add_left_cancel e)
  · rintro ⟨k, e⟩
    have e' : b = k • (b - a) := add_left_cancel e
    have := hi (-k) (k - 1) (by
      rw [sub_smul, one_smul, neg_smul]; nth_rw 2 [e']; rw [smul_sub]; abel)
    have h3 := this.2
    rw [neg_eq_zero.1 this.1, zero_sub, neg_eq_zero] at h3
    exact one_ne_zero h3
  · have hne : P ≠ P + b := fun e => hb (by simpa using e)
    rw [rectasE hne]; exact ⟨x, by simp⟩

/-- Traslación en una dirección independiente. -/
theorem trasE (h2 : AxO2 R) {a c : Vc S C} (hi : Ind (Kc S C) a c) (P : Vc S C) (x : Kc S C)
    (hs : EntreV R S C P (P + x • a) (P + a)) :
    EntreV R S C (P + c) (P + c + x • a) (P + c + a) := by
  have ha := hi.ne_left
  have no : ¬ ∃ k : Kc S C, a = k • c := fun ⟨k, e⟩ => hi.symm.no_mult k e
  refine sep_perspE h2 (z := c) hi.ne_right ?_ ?_ ⟨1, by rw [one_smul]⟩ ⟨1, by rw [one_smul]; abel⟩
    ⟨1, by rw [one_smul]; abel⟩ ?_ ?_ ?_ hs
  · intro e; exact ha (by simpa using e)
  · intro e; exact ha (by simpa using e)
  · rintro ⟨k, e⟩; exact no ⟨k, add_left_cancel e⟩
  · rintro ⟨k, e⟩; exact no ⟨k, add_left_cancel e⟩
  · have hne : P + c ≠ P + c + a := fun e => ha (by simpa using e)
    rw [rectasE hne]; exact ⟨x, by simp⟩

variable (S C) in
/-- Fuera de la recta de un vector hay otro: `V` tiene dimensión al menos 2. -/
theorem otroV (a : Vc S C) (ha : a ≠ 0) : ∃ b, Ind (Kc S C) a b := by
  by_contra hno
  push Not at hno
  have hΩI : ¬ Ω ≤ I := fun h => by have := v_mono h; have := S.vI; omega
  have r := (pto_inf C.hO.1 a.2.1 (fun e => ha (Subtype.ext e.symm))).2
  have : Ω ≤ O ⊔ a.1 := by
    refine S.genera (S.oI.trans S.hI) le_rfl hΩI fun P hP _ => ?_
    have h := hno (S.pt C hP)
    rw [ind_iff ha] at h
    push Not at h
    obtain ⟨k, hk⟩ := h
    exact (linea_OE (Y := S.pt C hP) ha).2 ⟨k, hk.symm⟩
  have h1 := v_mono this
  have h3 := r.2
  have h4 := S.alt
  omega

/-- «Entre» no depende del punto de partida ni del vector: solo de la razón `x`. -/
theorem razonE (h2 : AxO2 R) {a b : Vc S C} (ha : a ≠ 0) (hb : b ≠ 0) (P Q : Vc S C) (x : Kc S C)
    (hs : EntreV R S C P (P + x • a) (P + a)) : EntreV R S C Q (Q + x • b) (Q + b) := by
  -- cambio de vector en un mismo punto
  have g : ∀ (P : Vc S C) {a b : Vc S C}, a ≠ 0 → b ≠ 0 → EntreV R S C P (P + x • a) (P + a) →
      EntreV R S C P (P + x • b) (P + b) := by
    intro P a b ha hb hs
    by_cases hi : Ind (Kc S C) a b
    · exact giroE h2 hi P x hs
    obtain ⟨c, hc⟩ := otroV S C a ha
    have hbc : Ind (Kc S C) c b := by
      rw [ind_iff ha] at hi
      push Not at hi
      obtain ⟨k, rfl⟩ := hi
      exact hc.symm.smul_right fun e => hb (by rw [e, zero_smul])
    exact giroE h2 hbc P x (giroE h2 hc P x hs)
  by_cases hPQ : Q = P
  · subst hPQ; exact g Q ha hb hs
  obtain ⟨c, hc⟩ := otroV S C (Q - P) (sub_ne_zero.2 hPQ)
  have h3 := trasE h2 hc.symm P x (g P ha hc.ne_right hs)
  rw [add_sub_cancel] at h3
  exact g Q hc.ne_right hb h3

end

theorem posV_iff {π : α} (hπΩ : π ≤ Ω) (c : O ≤ π) (e : E ≤ π) (r : Kc S C) :
    PosV R S C r ↔ Carta.Pos R o π (π ⊓ I) O E (EspAf.eqL S C hπΩ c e r) := by
  unfold PosV Carta.Pos
  rw [inf_pl (sup_le c e)]; rfl

variable (S C) in
/-- **El orden del espacio.** Con AxO1 y AxO2, el anillo `K` de la ventana es un anillo de división
ordenado, con los positivos del lado de `E`, y **«entre» en toda la ventana** se lee con ese único
orden: `B` está entre `A` y `D` si y solo si `B = A + t (D − A)` con `0 < t < 1`. En cualquier nivel. -/
theorem orden_espacio (h1 : AxO1 R) (h2 : AxO2 R) :
    ∃ _ : LinearOrder (Kc S C), IsStrictOrderedRing (Kc S C) ∧
      (∀ r : Kc S C, 0 < r ↔ PosV R S C r) ∧
      ∀ A B D : Vc S C, EntreV R S C A B D ↔ Ent (Kc S C) A B D := by
  obtain ⟨π, hπ, hπΩ, c, e, -⟩ := S.plano3 C.hO C.hE C.hE
  have H := S.carta hπ hπΩ C.hO c
  have C' := bajaC C c e
  letI := H.anillo C'
  obtain ⟨lo, hs, hp⟩ := Carta.anillo_ordenado h1 h2 H C'
  let f : Kc S C ≃+* Carta.Lin o π (π ⊓ I) O E := S.eqAnillo C hπ hπΩ c e
  letI lo' : LinearOrder (Kc S C) := LinearOrder.lift' f f.injective
  have hlt : ∀ a b : Kc S C, a < b ↔ f a < f b := fun _ _ => Iff.rfl
  have hs' : IsStrictOrderedRing (Kc S C) :=
    Function.Injective.isStrictOrderedRing f (map_zero f) (map_one f) (map_add f) (map_mul f)
      (Iff.rfl) (Iff.rfl)
  have base : ∀ x : Kc S C, EntreV R S C 0 (0 + x • S.pt C C.hE) (0 + S.pt C C.hE) ↔
      0 < x ∧ x < 1 := by
    intro x
    have h := entre_L H C' h1 h2 hp (f x)
    rw [hlt, hlt, map_zero, map_one, ← h, inf_pl (sup_le c e), zero_add, zero_add]
    have : (x • S.pt C C.hE).1 = x.1 := by
      exact (S.mulE_eq C x.2 C.hE hπ hπΩ c e e).trans (H.mul_uno C' (bajaL x.2 c e))
    unfold EntreV EntreAf
    rw [this]; rfl
  have hE0 : S.pt C C.hE ≠ 0 := fun h => C.hOE (congrArg Subtype.val h).symm
  have T : ∀ (A v : Vc S C) (x : Kc S C), v ≠ 0 →
      (EntreV R S C A (A + x • v) (A + v) ↔ 0 < x ∧ x < 1) := fun A v x hv => by
    rw [← base x]
    exact ⟨razonE h2 hv hE0 A 0 x, razonE h2 hE0 hv 0 A x⟩
  refine ⟨lo', hs', fun r => ?_, fun A B D => ?_⟩
  · rw [hlt, map_zero, hp, posV_iff hπΩ c e]; rfl
  constructor
  · intro h
    have hAD := entreV_ne h
    obtain ⟨t, rfl⟩ := (rectasE hAD).1 h.2.2.2.1.2
    have := (T A (D - A) t (sub_ne_zero.2 hAD.symm)).1 (by rwa [add_sub_cancel])
    exact ⟨hAD, t, this.1, this.2, rfl⟩
  · rintro ⟨hne, t, t0, t1, rfl⟩
    have := (T A (D - A) t (sub_ne_zero.2 hne.symm)).2 ⟨t0, t1⟩
    rwa [add_sub_cancel] at this

end EspAf

end HilbertIIIV
