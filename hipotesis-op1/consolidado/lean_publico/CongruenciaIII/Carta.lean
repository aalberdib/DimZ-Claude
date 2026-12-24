import CongruenciaIII.Dato
import HilbertIIIV.Plano
import HilbertIIIV.ContinuidadAnillo

/-!
# El grupo III en los planos de la teoría, en cualquier nivel

`π` es un plano desarguesiano sobre un fondo `o` de **cualquier nivel**, con recta impropia `h` y
separación (AxO1, AxO2). La relación «entre» es la del grupo II (`EntreAf`).

* `entre_iff`: en las coordenadas del anillo `K` de `L = O ⊔ E`, `B` está entre `A` y `D` si y solo
  si `B = A + t (D − A)` con `0 < t < 1`.
* `congruencia_iff`: el plano admite una congruencia con III.1–III.5 si y solo si `K` es
  conmutativo y pitagórico.
* `congruencia_arq`, `congruencia_completa`: con Arquímedes basta «pitagórico»; con Dedekind
  siempre hay congruencia.
* `congruencia_en_ventana`: lo mismo en ventanas generadas de altura ≥ 4.
-/

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace Congruencia

open HilbertIIIV Resto Resto.Valuado Orden HilbertIIIV.Carta

variable {α : Type*} [Lattice α] [Valuado α]
variable {S : α → α → α → α → Prop} {o π h O E : α}

/-- «Entre» en los puntos afines del plano. -/
def EntreP (S : α → α → α → α → Prop) (o π h : α) (A B D : Pts o π h) : Prop :=
  EntreAf S o h A.1 B.1 D.1

section
variable (H : Carta o π h) (C : Coord o π h O E)

/-- La dirección de la recta por `P` y `P + z` es la de `O ⊔ z`. -/
theorem dir_suma (P z : Pts o π h) (hz : z.1 ≠ O) :
    letI := H.grupo C.hO;
    P.1 ⊔ (P + z).1 = P.1 ⊔ (O ⊔ z.1) ⊓ h ∧ P ≠ P + z := by
  letI := H.grupo C.hO
  have e : (P + z).1 = T o π h O z.1 P.1 := by rw [add_comm]; rfl
  have := H.linea_T C.hO z.2 P.2 (Ne.symm hz)
  rw [e]
  refine ⟨this.1, fun e' => ?_⟩
  have h0 : z = 0 := by
    have : P + 0 = P + z := by rw [add_zero]; exact e'
    exact (add_left_cancel this).symm
  exact hz (congrArg Subtype.val h0)

/-- `Q` está en la recta por `P` de dirección `z` si y solo si `Q − P` es múltiplo de `z`. -/
theorem en_dir (P Q z : Pts o π h) (hz : z.1 ≠ O) :
    letI := H.anillo C; letI := H.grupo C.hO; letI := H.modulo C;
    Q.1 ≤ P.1 ⊔ (O ⊔ z.1) ⊓ h ↔ ∃ k : Lin o π h O E, Q = P + k • z := by
  letI := H.anillo C; letI := H.grupo C.hO; letI := H.modulo C
  obtain ⟨e, hne⟩ := dir_suma H C P z hz
  rw [← e, H.rectas C hne]
  simp

/-- **Una perspectividad de centro impropio conserva la separación** de `A, D, B` y el punto
impropio, si las diferencias `A' − A`, `D' − D`, `B' − B` son múltiplos de `z`. -/
theorem sep_persp (h2 : AxO2 S) {A D B A' D' B' z : Pts o π h} (hz : z.1 ≠ O) (hAD : A ≠ D)
    (hAD' : A' ≠ D')
    (e1 : letI := H.anillo C; letI := H.grupo C.hO; letI := H.modulo C;
      ∃ k : Lin o π h O E, A' = A + k • z)
    (e2 : letI := H.anillo C; letI := H.grupo C.hO; letI := H.modulo C;
      ∃ k : Lin o π h O E, D' = D + k • z)
    (e3 : letI := H.anillo C; letI := H.grupo C.hO; letI := H.modulo C;
      ∃ k : Lin o π h O E, B' = B + k • z)
    (n1 : letI := H.anillo C; letI := H.grupo C.hO; letI := H.modulo C;
      ¬ ∃ k : Lin o π h O E, D = A + k • z)
    (n2 : letI := H.anillo C; letI := H.grupo C.hO; letI := H.modulo C;
      ¬ ∃ k : Lin o π h O E, D' = A' + k • z)
    (hB' : B'.1 ≤ A'.1 ⊔ D'.1) (hs : EntreP S o π h A B D) : EntreP S o π h A' B' D' := by
  letI := H.anillo C; letI := H.grupo C.hO; letI := H.modulo C
  set Z := (O ⊔ z.1) ⊓ h with hZ
  have pZ : Pto o Z := H.dir C.hO z.2 (Ne.symm hz)
  have hZh : Z ≤ h := inf_le_right
  have hA := fun {X Y : Pts o π h} (hne : X ≠ Y) =>
    recta_afin H.pla H.rh H.hle X.2 Y.2 (fun e => hne (Subtype.ext e))
  have rl := hA hAD
  have rm := hA hAD'
  have noZ : ∀ {X Y : Pts o π h}, X ≠ Y → (¬ ∃ k : Lin o π h O E, Y = X + k • z) →
      ¬ Z ≤ X.1 ⊔ Y.1 := by
    intro X Y hne hn hle
    apply hn
    rw [← en_dir H C X Y z hz]
    have p := H.por_dir X.2 pZ hZh
    have := rec_eq p.2.1 (hA hne).1 (sup_le le_sup_left hle)
    rw [this]; exact le_sup_right
  have hZl := noZ hAD n1
  have hZm := noZ hAD' n2
  have pr : ∀ {X X' : Pts o π h}, (∃ k : Lin o π h O E, X' = X + k • z) → X'.1 ≤ A'.1 ⊔ D'.1 →
      (Z ⊔ X.1) ⊓ (A'.1 ⊔ D'.1) = X'.1 := by
    intro X X' hk hX'
    have p := H.por_dir X.2 pZ hZh
    have hl := (en_dir H C X X' z hz).2 hk
    rw [sup_comm Z]
    exact corte_eq H.pla p.2.1 rm.1 p.2.2.1 rm.2.1 (fun e => hZm (e ▸ le_sup_right)) X'.2.1 hl hX'
  have hs' := h2 o π _ _ Z H.pla rl.1 rm.1 rl.2.1 rm.2.1 pZ (hZh.trans H.hle) hZl hZm _ _ _ _ hs
  have eX : (Z ⊔ (A.1 ⊔ D.1) ⊓ h) ⊓ (A'.1 ⊔ D'.1) = (A'.1 ⊔ D'.1) ⊓ h := by
    rw [inf_comm (A'.1 ⊔ D'.1)]
    exact proy_recta H.rh pZ rl.2.2.2.1 hZh inf_le_right (fun e => hZl (e ▸ inf_le_left))
  rw [pr e1 le_sup_left, pr e2 le_sup_right, pr e3 hB', eX] at hs'
  exact hs'

/-- En la recta de coordenadas, «entre `O` y `E`» es `0 < x < 1`. -/
theorem entre_L (h1 : AxO1 S) (h2 : AxO2 S) : letI := H.anillo C;
    ∀ [LinearOrder (Lin o π h O E)] [IsStrictOrderedRing (Lin o π h O E)]
      (_ : ∀ r : Lin o π h O E, 0 < r ↔ Pos S o π h O E r) (x : Lin o π h O E),
      SepEn S o (O ⊔ E) O E x.1 ((O ⊔ E) ⊓ h) ↔ 0 < x ∧ x < 1 := by
  letI := H.anillo C
  intro _ _ hp x
  have rL := C.recta H
  have hs := h1 o _ rL
  set X := (O ⊔ E) ⊓ h with hX
  have pX : Pto o X := H.dir C.hO C.hE C.hOE
  have mX : X ∈ Ptos o (O ⊔ E) := ⟨pX, inf_le_left⟩
  have nX : ∀ y : Lin o π h O E, y.1 ≠ X := fun y e => y.2.1.2.2 (e ▸ inf_le_right)
  have mem : ∀ y : Lin o π h O E, y.1 ∈ Ptos o (O ⊔ E) := fun y => ⟨y.2.1.1, y.2.2⟩
  have pos : ∀ y : Lin o π h O E, SepEn S o (O ⊔ E) O E y.1 X → 0 < y := by
    intro y hy
    exact (hp y).2 ⟨(hs.dist hy).2.1.symm, hs.excl' hy⟩
  have fwd : ∀ x : Lin o π h O E, SepEn S o (O ⊔ E) O E x.1 X → 0 < x ∧ x < 1 := by
    intro x hx
    refine ⟨pos x hx, ?_⟩
    have hne : (-1 : Lin o π h O E).1 ≠ O := fun e => by
      have : (-1 : Lin o π h O E) = 0 := Subtype.ext e
      simp at this
    have s1 := sep_mul h2 H C (-1 : Lin o π h O E).2 hne hx
    have s2 := sep_suma h2 H C (1 : Lin o π h O E).2 s1
    rw [mul_X H C (-1 : Lin o π h O E).2 hne, suma_X H C (1 : Lin o π h O E).2] at s2
    have a1 : suma o π h O (1 : Lin o π h O E).1 (mul o π h O E (-1 : Lin o π h O E).1 O) = E :=
      congrArg Subtype.val (show (1 : Lin o π h O E) + -1 * 0 = 1 by simp)
    have a2 : suma o π h O (1 : Lin o π h O E).1 (mul o π h O E (-1 : Lin o π h O E).1 E) = O :=
      congrArg Subtype.val (show (1 : Lin o π h O E) + -1 * 1 = 0 by simp)
    have a3 : suma o π h O (1 : Lin o π h O E).1 (mul o π h O E (-1 : Lin o π h O E).1 x.1) =
        (1 - x : Lin o π h O E).1 :=
      congrArg Subtype.val (show (1 : Lin o π h O E) + -1 * x = 1 - x by
        rw [neg_one_mul, sub_eq_add_neg])
    rw [a1, a2, a3] at s2
    exact sub_pos.1 (pos _ (hs.simA s2))
  refine ⟨fwd x, ?_⟩
  · rintro ⟨h0, h01⟩
    have hxO : x.1 ≠ O := fun e => h0.ne' (Subtype.ext e)
    have hxE : x.1 ≠ E := fun e => h01.ne (Subtype.ext e)
    rcases hs.tot (mem 0) (mem 1) (mem x) mX C.hOE hxO.symm (nX 0).symm.symm hxE.symm (nX 1) (nX x)
      with c | c | c
    · exact c
    · exfalso
      have hi : (x⁻¹ : Lin o π h O E).1 ≠ O := fun e =>
        (inv_pos.2 h0).ne' (Subtype.ext e : x⁻¹ = 0)
      have s1 := sep_mul h2 H C (x⁻¹ : Lin o π h O E).2 hi c
      rw [mul_X H C (x⁻¹ : Lin o π h O E).2 hi] at s1
      have a1 : mul o π h O E (x⁻¹ : Lin o π h O E).1 (0 : Lin o π h O E).1 = O :=
        congrArg Subtype.val (show x⁻¹ * 0 = 0 from mul_zero _)
      have a2 : mul o π h O E (x⁻¹ : Lin o π h O E).1 x.1 = E :=
        congrArg Subtype.val (show x⁻¹ * x = 1 from inv_mul_cancel₀ h0.ne')
      have a3 : mul o π h O E (x⁻¹ : Lin o π h O E).1 (1 : Lin o π h O E).1 = (x⁻¹).1 :=
        congrArg Subtype.val (show x⁻¹ * 1 = x⁻¹ from mul_one _)
      rw [a1, a2, a3] at s1
      exact absurd (fwd _ s1).2 (not_lt.2 ((one_lt_inv₀ h0).2 h01).le)
    · exact (((hp x).1 h0).2 c).elim

/-- Un vector fuera de la recta `O ⊔ u` es independiente de `u`. -/
theorem ind_fuera {u w : Pts o π h} (hu : u.1 ≠ O) (hw : ¬ w.1 ≤ O ⊔ u.1) :
    letI := H.anillo C; letI := H.grupo C.hO; letI := H.modulo C;
    Ind (Lin o π h O E) u w := by
  letI := H.anillo C; letI := H.grupo C.hO; letI := H.modulo C
  have hu0 : u ≠ 0 := fun e => hu (congrArg Subtype.val e)
  intro x y e
  by_cases hy : y = 0
  · subst hy
    simp only [zero_smul, add_zero] at e
    exact ⟨(smul_eq_zero.1 e).resolve_right hu0, rfl⟩
  · exfalso
    apply hw
    rw [H.linea_O C hu]
    refine ⟨-(y⁻¹ * x), ?_⟩
    have : y • w = -(x • u) := by rw [eq_neg_iff_add_eq_zero, add_comm]; exact e
    rw [neg_smul, mul_smul, ← smul_neg, ← this, smul_smul, inv_mul_cancel₀ hy, one_smul]

theorem paso_giro (h2 : AxO2 S) : letI := H.anillo C; letI := H.grupo C.hO; letI := H.modulo C;
    ∀ {a b : Pts o π h} (_ : Ind (Lin o π h O E) a b) (P : Pts o π h) (x : Lin o π h O E),
      EntreP S o π h P (P + x • a) (P + a) → EntreP S o π h P (P + x • b) (P + b) := by
  letI := H.anillo C; letI := H.grupo C.hO; letI := H.modulo C
  intro a b hi P x hs
  have ha : a ≠ 0 := by
    rintro rfl; have := hi 1 0 (by simp); exact one_ne_zero this.1
  have hb : b ≠ 0 := by
    rintro rfl; have := hi 0 1 (by simp); exact one_ne_zero this.2
  have hz : (b - a).1 ≠ O := fun e => by
    have h0 : b - a = 0 := Subtype.ext e
    have := hi (-1) 1 (by rw [neg_smul, one_smul, one_smul, ← h0]; abel)
    exact one_ne_zero this.2
  refine sep_persp H C h2 (z := b - a) hz ?_ ?_ ⟨0, by simp⟩ ⟨1, by rw [one_smul]; abel⟩
    ⟨x, by rw [smul_sub]; abel⟩ ?_ ?_ ?_ hs
  · intro e; exact ha (by simpa using e)
  · intro e; exact hb (by simpa using e)
  · rintro ⟨k, e⟩
    have e' : a = k • (b - a) := add_left_cancel e
    have := hi (1 + k) (-k) (by
      rw [add_smul, one_smul, neg_smul]; nth_rw 1 [e']; rw [smul_sub]; abel)
    rw [neg_eq_zero.1 this.2, add_zero] at this
    exact one_ne_zero this.1
  · rintro ⟨k, e⟩
    have e' : b = k • (b - a) := add_left_cancel e
    have := hi (-k) (k - 1) (by
      rw [sub_smul, one_smul, neg_smul]; nth_rw 2 [e']; rw [smul_sub]; abel)
    have h3 := this.2
    rw [neg_eq_zero.1 this.1, zero_sub, neg_eq_zero] at h3
    exact one_ne_zero h3
  · have hne : P ≠ P + b := fun e => hb (by simpa using e)
    rw [H.rectas C hne]; exact ⟨x, by simp⟩

theorem paso_tras (h2 : AxO2 S) : letI := H.anillo C; letI := H.grupo C.hO; letI := H.modulo C;
    ∀ {a c : Pts o π h} (_ : Ind (Lin o π h O E) a c) (P : Pts o π h) (x : Lin o π h O E),
      EntreP S o π h P (P + x • a) (P + a) →
        EntreP S o π h (P + c) (P + c + x • a) (P + c + a) := by
  letI := H.anillo C; letI := H.grupo C.hO; letI := H.modulo C
  intro a c hi P x hs
  have ha : a ≠ 0 := by
    rintro rfl; have := hi 1 0 (by simp); exact one_ne_zero this.1
  have hz : c.1 ≠ O := fun e => by
    have h0 : c = 0 := Subtype.ext e
    subst h0; have := hi 0 1 (by simp); exact one_ne_zero this.2
  have no : ¬ ∃ k : Lin o π h O E, a = k • c := by
    rintro ⟨k, e⟩
    have := hi 1 (-k) (by rw [one_smul, neg_smul]; nth_rw 1 [e]; abel)
    exact one_ne_zero this.1
  refine sep_persp H C h2 (z := c) hz ?_ ?_ ⟨1, by rw [one_smul]⟩ ⟨1, by rw [one_smul]; abel⟩
    ⟨1, by rw [one_smul]; abel⟩ ?_ ?_ ?_ hs
  · intro e; exact ha (by simpa using e)
  · intro e; exact ha (by simpa using e)
  · rintro ⟨k, e⟩; exact no ⟨k, add_left_cancel e⟩
  · rintro ⟨k, e⟩; exact no ⟨k, add_left_cancel e⟩
  · have hne : P + c ≠ P + c + a := fun e => ha (by simpa using e)
    rw [H.rectas C hne]; exact ⟨x, by simp⟩

include H in
/-- Con AxO1, las rectas de un plano con carta son infinitas (cada una tiene tres puntos). -/
theorem infinitas_orden (h1 : AxO1 S) : Infinitas o π := by
  classical
  intro n ℓ hℓ hℓπ
  obtain ⟨T, hT, hT'⟩ := H.tres ℓ hℓ hℓπ
  obtain ⟨a, ha, c, hc, x, hx, hac, hax, hcx⟩ := Finset.two_lt_card.1 (show 2 < T.card by omega)
  exact Lados.infinitos (h1 o ℓ hℓ) (hT' a ha) (hT' c hc) (hT' x hx) hac hax hcx n

/-- **El «entre» del grupo II en coordenadas**: `B` está entre `A` y `D` si y solo si
`B = A + t (D − A)` con `0 < t < 1` en el anillo ordenado de la recta de coordenadas. -/
theorem entre_iff (h1 : AxO1 S) (h2 : AxO2 S) :
    letI := H.anillo C; letI := H.grupo C.hO; letI := H.modulo C;
    ∀ [LinearOrder (Lin o π h O E)] [IsStrictOrderedRing (Lin o π h O E)]
      (_ : ∀ r : Lin o π h O E, 0 < r ↔ Pos S o π h O E r) (A B D : Pts o π h),
      EntreP S o π h A B D ↔ Ent (Lin o π h O E) A B D := by
  letI := H.anillo C; letI := H.grupo C.hO; letI := H.modulo C
  intro _ _ hp A B D
  have T : ∀ (A v : Pts o π h) (x : Lin o π h O E), v ≠ 0 →
      (EntreP S o π h A (A + x • v) (A + v) ↔ 0 < x ∧ x < 1) := by
    intro A v x hv
    let e : Pts o π h := ⟨E, C.hE⟩
    have base : EntreP S o π h 0 (0 + x • e) (0 + e) ↔ 0 < x ∧ x < 1 := by
      rw [zero_add, zero_add, ← entre_L H C h1 h2 hp x]
      have : (x • e).1 = x.1 := H.mul_uno C x.2
      unfold EntreP EntreAf
      rw [this]; rfl
    have hvO : v.1 ≠ O := fun e' => hv (Subtype.ext e')
    have rec' : ∀ u : Pts o π h, u.1 ≠ O → ¬ π ≤ O ⊔ u.1 := fun u hu =>
      H.no_plano (recta_afin H.pla H.rh H.hle C.hO u.2 (Ne.symm hu)).1
    obtain ⟨W, hW, hL⟩ := libre_de_infinitas H.pla H.rh H.hle H.punto (infinitas_orden H h1)
      [O ⊔ E, O ⊔ v.1, O ⊔ A.1] (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      refine ⟨rec' e C.hOE.symm, rec' v hvO, ?_⟩
      by_cases hA : A.1 = O
      · rw [hA, sup_idem]
        exact fun hh => rec' e C.hOE.symm (hh.trans le_sup_left)
      · exact rec' A hA)
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hL
    obtain ⟨L1, L2, L3⟩ := hL
    let w : Pts o π h := ⟨W, hW⟩
    have i1 : Ind (Lin o π h O E) e w := ind_fuera H C C.hOE.symm L1
    have i2 : Ind (Lin o π h O E) v w := ind_fuera H C hvO L2
    rw [← base]
    have st2 : EntreP S o π h 0 (0 + x • w) (0 + w) ↔ EntreP S o π h A (A + x • w) (A + w) := by
      by_cases hA : A.1 = O
      · have : A = 0 := Subtype.ext hA
        rw [this]
      · have i3 : Ind (Lin o π h O E) A w := ind_fuera H C hA L3
        constructor
        · intro h; simpa using paso_tras H C h2 i3.symm 0 x h
        · intro h; simpa using paso_tras H C h2 i3.symm.neg_right A x h
    exact ⟨fun h => paso_giro H C h2 i1.symm 0 x (st2.2 (paso_giro H C h2 i2 A x h)),
      fun h => paso_giro H C h2 i2.symm A x (st2.1 (paso_giro H C h2 i1 0 x h))⟩
  constructor
  · intro hs
    obtain ⟨-, hAD, -, -, hB, -⟩ := hilbert_II1 h1 H.pla H.rh H.hle A.2 D.2 hs
    have hne : A ≠ D := fun e => hAD (congrArg Subtype.val e)
    obtain ⟨t, rfl⟩ := (H.rectas C hne).1 hB
    have := (T A (D - A) t (sub_ne_zero.2 hne.symm)).1 (by
      rwa [add_sub_cancel])
    exact ⟨hne, t, this.1, this.2, rfl⟩
  · rintro ⟨hne, t, t0, t1, rfl⟩
    have := (T A (D - A) t (sub_ne_zero.2 hne.symm)).2 ⟨t0, t1⟩
    rwa [add_sub_cancel] at this

theorem plano2_carta (h1 : AxO1 S) (h2 : AxO2 S) :
    letI := H.anillo C; letI := H.grupo C.hO; letI := H.modulo C;
    Plano2 (Lin o π h O E) (Pts o π h) := by
  letI := H.anillo C; letI := H.grupo C.hO; letI := H.modulo C
  obtain ⟨lo, hs, -⟩ := anillo_ordenado h1 h2 H C
  obtain ⟨hE', hl⟩ := H.aux_spec C.hO C.hE C.hOE
  obtain ⟨b, -⟩ := H.base C hE' hl
  exact plano2_de_base b

/-- **El grupo III de Hilbert en coordenadas, en cualquier nivel.** Un plano desarguesiano con
separación admite una igualdad de segmentos y ángulos con III.1–III.5 si y solo si su anillo de
coordenadas es **conmutativo y pitagórico**. -/
theorem congruencia_iff (h1 : AxO1 S) (h2 : AxO2 S) :
    TieneIII (EntreP S o π h) ↔ (letI := H.anillo C;
      (∀ s t : Lin o π h O E, s * t = t * s) ∧ Pitagorico (Lin o π h O E)) := by
  letI := H.anillo C; letI := H.grupo C.hO; letI := H.modulo C
  obtain ⟨lo, hs, hp⟩ := anillo_ordenado h1 h2 H C
  have e : EntreP S o π h = Ent (Lin o π h O E) := by
    funext A B D; exact propext (entre_iff H C h1 h2 hp A B D)
  rw [e]
  exact tieneIII_iff (plano2_carta H C h1 h2)

/-- Si el anillo es conmutativo (por ejemplo, con Arquímedes), el plano tiene una congruencia con
**III.2–III.5**, sin pedir que sea pitagórico: solo falta el transporte de segmentos III.1. -/
theorem sin_transporte_carta (h1 : AxO1 S) (h2 : AxO2 S)
    (hc : letI := H.anillo C; ∀ s t : Lin o π h O E, s * t = t * s) :
    ∃ seg ang, SinTransporte (EntreP S o π h) seg ang := by
  letI := H.anillo C; letI := H.grupo C.hO; letI := H.modulo C
  obtain ⟨lo, hs, hp⟩ := anillo_ordenado h1 h2 H C
  have e : EntreP S o π h = Ent (Lin o π h O E) := by
    funext A B D; exact propext (entre_iff H C h1 h2 hp A B D)
  rw [e]
  exact existe_sin_transporte (plano2_carta H C h1 h2) hc

include H C in
/-- **El anillo no determina la congruencia** (en el plano): si hay una, hay otra que compara
distinto dos segmentos. -/
theorem congruencia_no_unica (h1 : AxO1 S) (h2 : AxO2 S)
    {seg : Pts o π h → Pts o π h → Pts o π h → Pts o π h → Prop}
    {ang : Pts o π h → Pts o π h → Pts o π h → Pts o π h → Pts o π h → Pts o π h → Prop}
    (M : HilbertIII (EntreP S o π h) seg ang) :
    ∃ seg' ang', HilbertIII (EntreP S o π h) seg' ang' ∧
      ∃ A B D F : Pts o π h, A ≠ B ∧ D ≠ F ∧ seg A B D F ∧ ¬ seg' A B D F := by
  letI := H.anillo C; letI := H.grupo C.hO; letI := H.modulo C
  obtain ⟨lo, hs, hp⟩ := anillo_ordenado h1 h2 H C
  have e : EntreP S o π h = Ent (Lin o π h O E) := by
    funext A B D; exact propext (entre_iff H C h1 h2 hp A B D)
  rw [e] at M ⊢
  exact no_unica M (plano2_carta H C h1 h2)

/-- Con Arquímedes, la conmutatividad sale sola y **III equivale a que el cuerpo sea
pitagórico**. -/
theorem congruencia_arq (h1 : AxO1 S) (h2 : AxO2 S) (hA : Arq S H C) :
    TieneIII (EntreP S o π h) ↔ (letI := H.anillo C; Pitagorico (Lin o π h O E)) := by
  rw [congruencia_iff H C h1 h2]
  exact and_iff_right (campo_de_arq h1 h2 H C hA).1

/-- Con Dedekind (`K ≅ ℝ`) **siempre hay congruencia**. -/
theorem congruencia_completa (h1 : AxO1 S) (h2 : AxO2 S) (hD : Completa S H C) :
    TieneIII (EntreP S o π h) := by
  letI := H.anillo C
  obtain ⟨-, hc, f, hf, -⟩ := real_de_completa h1 h2 H C hD
  refine (congruencia_iff H C h1 h2).2 ⟨hc, fun x y => ?_⟩
  obtain ⟨r, hr⟩ := pitagorico_real (f x) (f y)
  obtain ⟨z, rfl⟩ := hf.2 r
  exact ⟨z, hf.1 (by rw [map_add, map_mul, map_mul, map_mul]; exact hr)⟩

end

/-- **En ventanas, en todo nivel** (`v o` es cualquier entero): en una ventana generada de altura
≥ 4 con tres puntos por recta, AxO1 y AxO2, todo plano con una recta impropia admite el grupo III
si y solo si su anillo de coordenadas es conmutativo y pitagórico. -/
theorem congruencia_en_ventana {Ω : α} (hg : Generada o Ω) (h3 : TresPuntos o Ω)
    (h4 : v o + 4 ≤ v Ω) (hπ : Pla o π) (hπΩ : π ≤ Ω) (hh : Rec o h) (hhπ : h ≤ π)
    (h1 : AxO1 S) (h2 : AxO2 S) (C : Coord o π h O E) :
    ∃ H : Carta o π h, TieneIII (EntreP S o π h) ↔ (letI := H.anillo C;
      (∀ s t : Lin o π h O E, s * t = t * s) ∧ Pitagorico (Lin o π h O E)) := by
  have H := Carta.de_puntos hπ hh hhπ (desPl_de_ventana hg h3 h4 hπ hπΩ) ⟨O, C.hO⟩
    (infinitas_de_orden hg h3 hπΩ h1 8)
  exact ⟨H, congruencia_iff H C h1 h2⟩

end Congruencia
