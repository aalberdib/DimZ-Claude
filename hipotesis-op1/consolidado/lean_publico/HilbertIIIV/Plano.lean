import HilbertIIIV.Anillo

/-!
# El plano es `K²` (Veblen–Young, parte final)

Con el anillo de división `K` de la recta `L = O ⊔ E` (`Anillo.lean`), los puntos afines del plano
forman un **espacio vectorial a izquierda sobre `K`** (la suma es la de las traslaciones y el
producto por escalares es la homotecia de centro `O`), de dimensión 2, con base `E, E'` para
cualquier `E'` fuera de `L`. Las rectas del plano son exactamente las rectas afines `X + K·v`.
Así el plano afín es `K²` con sus rectas, en cualquier nivel.
-/

namespace HilbertIIIV

open Resto Resto.Valuado Orden

variable {α : Type*} [Lattice α] [Valuado α]
variable {o π h : α}

namespace Carta

/-- **Las traslaciones son dilataciones**: llevan cada recta a una paralela. -/
theorem T_dir (H : Carta o π h) {A B X Y : α} (hA : Afin o π h A) (hB : Afin o π h B)
    (hX : Afin o π h X) (hY : Afin o π h Y) (hAB : A ≠ B) (hXY : X ≠ Y) :
    (T o π h A B X ⊔ T o π h A B Y) ⊓ h = (X ⊔ Y) ⊓ h := by
  obtain ⟨hX', hX'X, -⟩ := H.T_spec hA hB hX hAB
  rw [← H.T_cambio hA hB hX hY]
  set X' := T o π h A B X with hX'd
  have hXX' : X ≠ X' := Ne.symm hX'X
  by_cases hYl : Y ≤ X ⊔ X'
  · obtain ⟨hY', -, hY'l⟩ := H.T_spec hX hX' hY hXX'
    have rXX' := recta_afin H.pla H.rh H.hle hX hX' hXX'
    have hd := H.dir hX hX' hXX'
    have e1 : Y ⊔ (X ⊔ X') ⊓ h = X ⊔ X' :=
      rec_eq (H.por_dir hY hd inf_le_right).2.1 rXX'.1 (sup_le hYl inf_le_left)
    have hY'L : T o π h X X' Y ≤ X ⊔ X' := e1 ▸ hY'l
    have hne : X' ≠ T o π h X X' Y := by
      intro e
      apply hXY
      have h1 := H.T_inv hX hX' hX
      have h2 := H.T_inv hX hX' hY
      rw [H.T_A hX hX'] at h1
      rw [← e] at h2
      exact h1.symm.trans h2
    have e2 : X' ⊔ T o π h X X' Y = X ⊔ X' :=
      rec_eq (pto_inf hX'.1 hY'.1 hne).2 rXX'.1 (sup_le le_sup_right hY'L)
    have e3 : X ⊔ Y = X ⊔ X' := sup_eq_rec rXX'.1 hX.1 hY.1 le_sup_left hYl hXY
    rw [e2, e3]
  · rw [T_fuera hXX' hYl]
    exact (H.tr_spec hX hX' hY hXX' hYl).2.2.2.2.2.2.2

variable {O E : α}

/-- `P − X` (en el grupo con origen `O`) es la traslación `X ↦ O` aplicada a `P`. -/
theorem resta_val (H : Carta o π h) (hO : Afin o π h O) (X P : Pts o π h) :
    letI := H.grupo hO; (P - X).1 = T o π h X.1 O P.1 := by
  letI := H.grupo hO
  rw [sub_eq_add_neg, add_comm]
  show suma o π h O (neg o π h O X.1) P.1 = _
  have hn := H.neg_afin hO X.2
  have e : T o π h O (neg o π h O X.1) X.1 = O := H.neg_suma hO X.2
  rw [suma, ← H.T_cambio hO hn X.2 P.2, e]

/-- **Recta por dos puntos en términos de la diferencia**: `Z ∈ X ⊔ P` si y solo si `Z − X` está
en la recta por `O` y `P − X`. -/
theorem dif_O (H : Carta o π h) (hO : Afin o π h O) {X P Z : Pts o π h} (hXP : X ≠ P) :
    letI := H.grupo hO; Z.1 ≤ X.1 ⊔ P.1 ↔ (Z - X).1 ≤ O ⊔ (P - X).1 := by
  letI := H.grupo hO
  rw [H.resta_val hO X Z, H.resta_val hO X P]
  by_cases hXO : X.1 = O
  · rw [hXO, T_igual, T_igual]
  have hXP' : X.1 ≠ P.1 := fun e => hXP (Subtype.ext e)
  have hτX : T o π h X.1 O X.1 = O := H.T_A X.2 hO
  have hτ := fun {Y : α} (hY : Afin o π h Y) => (H.T_spec X.2 hO hY hXO).1
  have inj : ∀ {Y W : α}, Afin o π h Y → Afin o π h W →
      T o π h X.1 O Y = T o π h X.1 O W → Y = W := by
    intro Y W hY hW e
    rw [← H.T_inv X.2 hO hY, e, H.T_inv X.2 hO hW]
  have hτP : O ≠ T o π h X.1 O P.1 := by
    intro e; exact hXP' (inj X.2 P.2 (hτX.trans e))
  constructor
  · intro hZ
    by_cases hZX : Z.1 = X.1
    · rw [hZX, hτX]; exact le_sup_left
    have hτZ : O ≠ T o π h X.1 O Z.1 := by
      intro e; exact hZX (inj X.2 Z.2 (hτX.trans e)).symm
    have rXP := recta_afin H.pla H.rh H.hle X.2 P.2 hXP'
    have eXZ : X.1 ⊔ Z.1 = X.1 ⊔ P.1 :=
      sup_eq_rec rXP.1 X.2.1 Z.2.1 le_sup_left hZ (Ne.symm hZX)
    have d1 := H.T_dir X.2 hO X.2 Z.2 hXO (Ne.symm hZX)
    have d2 := H.T_dir X.2 hO X.2 P.2 hXO hXP'
    rw [hτX] at d1 d2
    exact H.misma_dir hO (hτ P.2) (hτ Z.2) hτP hτZ (by rw [d1, d2, eXZ])
  · intro hZ
    by_cases hZO : T o π h X.1 O Z.1 = O
    · rw [inj Z.2 X.2 (hZO.trans hτX.symm)]; exact le_sup_left
    have hZX : X.1 ≠ Z.1 := fun e => hZO (by rw [← e, hτX])
    have rOP := recta_afin H.pla H.rh H.hle hO (hτ P.2) hτP
    have eOZ : O ⊔ T o π h X.1 O Z.1 = O ⊔ T o π h X.1 O P.1 :=
      sup_eq_rec rOP.1 hO.1 (hτ Z.2).1 le_sup_left hZ (Ne.symm hZO)
    have d1 := H.T_dir X.2 hO X.2 Z.2 hXO hZX
    have d2 := H.T_dir X.2 hO X.2 P.2 hXO hXP'
    rw [hτX] at d1 d2
    exact H.misma_dir X.2 P.2 Z.2 hXP' hZX (by rw [← d1, ← d2, eOZ])

/-! ## El espacio vectorial de los puntos -/

/-- **Los puntos afines forman un espacio vectorial a izquierda sobre el anillo `K` de `L`**:
`a • P` es la imagen de `P` por la homotecia de centro `O` que lleva `E` a `a`. -/
noncomputable def modulo (H : Carta o π h) (C : Coord o π h O E) :
    letI := H.anillo C; letI := H.grupo C.hO; Module (Lin o π h O E) (Pts o π h) :=
  letI := H.anillo C
  letI := H.grupo C.hO
  { smul := fun a P => ⟨mul o π h O E a.1 P.1, (H.mul_endo C a.2).afin _ P.2⟩
    one_smul := fun P => Subtype.ext (uno_mul C P.1)
    mul_smul := fun a b P => Subtype.ext (H.mul_asoc C a.2 b.2 P.2)
    smul_zero := fun a => Subtype.ext (H.mul_cero C a.2)
    smul_add := fun a P Q => Subtype.ext (H.mul_suma C a.2 P.2 Q.2)
    add_smul := fun a b P => Subtype.ext (H.suma_mul C a.2 b.2 P.2)
    zero_smul := fun P => Subtype.ext (mul_cero_izq P.1) }

/-- **Recta por `O`**: los puntos de `O ⊔ R` (con `R ≠ O`) son los múltiplos `a • R`. -/
theorem linea_O (H : Carta o π h) (C : Coord o π h O E) {R Y : Pts o π h} (hRO : R.1 ≠ O) :
    letI := H.anillo C; letI := H.grupo C.hO; letI := H.modulo C;
    Y.1 ≤ O ⊔ R.1 ↔ ∃ a : Lin o π h O E, a • R = Y := by
  letI := H.anillo C; letI := H.grupo C.hO; letI := H.modulo C
  constructor
  · intro hY
    by_cases hYO : Y.1 = O
    · exact ⟨0, Subtype.ext (by rw [hYO]; exact mul_cero_izq R.1)⟩
    have K : Hom o π h O R.1 Y.1 := ⟨C.hO, R.2, Y.2, Ne.symm hRO, Ne.symm hYO, hY⟩
    obtain ⟨hb, hbO, hbl⟩ := H.Hm_spec K C.hE C.hOE
    refine ⟨⟨Hm o π h O R.1 Y.1 E, hb, hbl⟩, Subtype.ext ?_⟩
    show mul o π h O E (Hm o π h O R.1 Y.1 E) R.1 = Y.1
    rw [mul_de hbO, H.Hm_cambio K C.hE R.2 C.hOE, H.Hm_A K]
  · rintro ⟨a, rfl⟩
    exact (H.mul_endo C a.2).traza R.1 R.2

/-- **Las rectas del plano son las rectas afines de `K²`**: para `X ≠ P`, un punto `Z` está en
`X ⊔ P` si y solo si `Z = X + a • (P − X)` para algún `a ∈ K`. -/
theorem rectas (H : Carta o π h) (C : Coord o π h O E) {X P Z : Pts o π h} (hXP : X ≠ P) :
    letI := H.anillo C; letI := H.grupo C.hO; letI := H.modulo C;
    Z.1 ≤ X.1 ⊔ P.1 ↔ ∃ a : Lin o π h O E, Z = X + a • (P - X) := by
  letI := H.anillo C; letI := H.grupo C.hO; letI := H.modulo C
  have hPX : (P - X).1 ≠ O := by
    intro e
    apply hXP
    have : P - X = 0 := Subtype.ext e
    exact (sub_eq_zero.1 this).symm
  rw [H.dif_O C.hO hXP, H.linea_O C hPX]
  constructor
  · rintro ⟨a, ha⟩; exact ⟨a, by rw [ha]; abel⟩
  · rintro ⟨a, ha⟩; exact ⟨a, by rw [ha]; abel⟩

/-! ## Base de dos puntos y coordenadas -/

theorem recta_le' (C : Coord o π h O E) : O ⊔ E ≤ π := sup_le C.hO.2.1 C.hE.2.1

/-- **Base**: `E` y cualquier `E'` fuera de `L` forman una base del espacio de puntos. -/
theorem base (H : Carta o π h) (C : Coord o π h O E) {E' : α} (hE' : Afin o π h E')
    (hl : ¬ E' ≤ O ⊔ E) :
    letI := H.anillo C; letI := H.grupo C.hO; letI := H.modulo C;
    ∃ b : Module.Basis (Fin 2) (Lin o π h O E) (Pts o π h),
      b 0 = ⟨E, C.hE⟩ ∧ b 1 = ⟨E', hE'⟩ := by
  letI := H.anillo C; letI := H.grupo C.hO; letI := H.modulo C
  set e : Pts o π h := ⟨E, C.hE⟩ with hed
  set e' : Pts o π h := ⟨E', hE'⟩ with he'd
  have smul_val : ∀ (a : Lin o π h O E) (P : Pts o π h), (a • P).1 = mul o π h O E a.1 P.1 :=
    fun _ _ => rfl
  have hOE' : O ≠ E' := fun e => hl (e ▸ le_sup_left)
  have hli : LinearIndependent (Lin o π h O E) ![e, e'] := by
    refine (LinearIndependent.pair_iff' ?_).2 ?_
    · intro h0; exact C.hOE (congrArg Subtype.val h0).symm
    · intro a ha
      apply hl
      have := congrArg Subtype.val ha
      rw [smul_val, H.mul_uno C a.2] at this
      rw [← show a.1 = E' from this]; exact a.2.2
  have hsp : ∀ P : Pts o π h, ∃ s t : Lin o π h O E, s • e + t • e' = P := by
    intro P
    by_cases hPL : P.1 ≤ O ⊔ E
    · refine ⟨⟨P.1, P.2, hPL⟩, 0, ?_⟩
      rw [zero_smul, add_zero]
      exact Subtype.ext (H.mul_uno C ⟨P.2, hPL⟩)
    have rL := C.recta H
    have hd2 := H.dir C.hO hE' hOE'
    set d2 := (O ⊔ E') ⊓ h with hd2d
    have pd := H.por_dir P.2 hd2 inf_le_right
    have hne : P.1 ⊔ d2 ≠ O ⊔ E := fun e => hPL (e ▸ le_sup_left)
    have hx := corte H.pla pd.2.1 rL pd.2.2.1 (recta_le' C) hne
    set x := (P.1 ⊔ d2) ⊓ (O ⊔ E) with hxd
    have hxh : ¬ x ≤ h := by
      intro hxh
      have e1 : x = d2 := H.unico pd.2.1 H.rh pd.2.2.1 H.hle pd.2.2.2.1 hd2 le_sup_right
        inf_le_right hx inf_le_left hxh
      have hdL : Pto o ((O ⊔ E) ⊓ h) := H.dir C.hO C.hE C.hOE
      have e2 : d2 = (O ⊔ E) ⊓ h :=
        pto_eq hd2 hdL (le_inf (e1 ▸ inf_le_right) inf_le_right)
      exact hl (H.misma_dir C.hO C.hE hE' C.hOE hOE' e2.symm)
    have hxA : Afin o π h x := ⟨hx, inf_le_right.trans (recta_le' C), hxh⟩
    let xs : Lin o π h O E := ⟨x, hxA, inf_le_right⟩
    let xP : Pts o π h := ⟨x, hxA⟩
    have hxP : x ≠ P.1 := fun e => hPL (e ▸ inf_le_right)
    have hxe : xs • e = xP := Subtype.ext (H.mul_uno C xs.2)
    have hy : (P - xP).1 ≤ O ⊔ E' := by
      rw [H.resta_val C.hO xP P]
      by_cases hxO : x = O
      · show T o π h x O P.1 ≤ _
        rw [hxO, T_igual]
        have e1 : O ⊔ d2 = O ⊔ E' := H.linea_dir C.hO hE' hOE'
        have hOl : O ≤ P.1 ⊔ d2 := hxO ▸ inf_le_left
        have e2 : O ⊔ d2 = P.1 ⊔ d2 :=
          rec_eq (H.por_dir C.hO hd2 inf_le_right).2.1 pd.2.1 (sup_le hOl le_sup_right)
        rw [← e1, e2]; exact le_sup_left
      have hdir := H.T_dir hxA C.hO hxA P.2 hxO hxP
      rw [H.T_A hxA C.hO] at hdir
      have exP : x ⊔ P.1 = P.1 ⊔ d2 := sup_eq_rec pd.2.1 hx P.2.1 inf_le_left le_sup_left hxP
      rw [exP, pd.2.2.2.2] at hdir
      have hyA := (H.T_spec hxA C.hO P.2 hxO).1
      have hyO : O ≠ T o π h x O P.1 := by
        intro e
        apply hxP
        have h1 := H.T_inv hxA C.hO hxA
        have h2 := H.T_inv hxA C.hO P.2
        rw [H.T_A hxA C.hO] at h1
        rw [← e] at h2
        exact h1.symm.trans h2
      exact H.misma_dir C.hO hE' hyA hOE' hyO hdir.symm
    obtain ⟨t, ht⟩ := (H.linea_O C (R := e') (Y := P - xP) (Ne.symm hOE')).1 hy
    exact ⟨xs, t, by rw [hxe, ht]; abel⟩
  refine ⟨Module.Basis.mk hli ?_, ?_, ?_⟩
  · intro P _
    rw [Matrix.range_cons_cons_empty]
    exact Submodule.mem_span_pair.2 (hsp P)
  · rw [Module.Basis.mk_apply]; rfl
  · rw [Module.Basis.mk_apply]; rfl

/-- **Veblen–Young, el plano es `K²`.** Para un plano desarguesiano (con la elección genérica de
`Carta`), en cualquier nivel: hay una biyección lineal `Φ` de los puntos afines en `K²` (`K` el
anillo de `L = O ⊔ E`, actuando por la izquierda) con `Φ O = 0`, `Φ E = (1, 0)`, `Φ E' = (0, 1)`
para un `E'` fuera de `L`, que lleva las rectas del plano exactamente a las rectas afines
`{u + a·(w − u) : a ∈ K}` de `K²`. -/
theorem plano_K2 (H : Carta o π h) (C : Coord o π h O E) :
    letI := H.anillo C; letI := H.grupo C.hO; letI := H.modulo C;
    ∃ E' : Pts o π h, ¬ E'.1 ≤ O ⊔ E ∧
      ∃ Φ : Pts o π h ≃ₗ[Lin o π h O E] (Fin 2 → Lin o π h O E),
        Φ ⟨E, C.hE⟩ = Pi.single 0 1 ∧ Φ E' = Pi.single 1 1 ∧
        ∀ X P Z : Pts o π h, X ≠ P →
          (Z.1 ≤ X.1 ⊔ P.1 ↔ ∃ a : Lin o π h O E, Φ Z = Φ X + a • (Φ P - Φ X)) := by
  letI := H.anillo C; letI := H.grupo C.hO; letI := H.modulo C
  obtain ⟨hE', hl⟩ := H.aux_spec C.hO C.hE C.hOE
  obtain ⟨b, hb0, hb1⟩ := H.base C hE' hl
  refine ⟨⟨_, hE'⟩, hl, b.equivFun, ?_, ?_, fun X P Z hXP => ?_⟩
  · rw [← hb0]; ext j; rw [Module.Basis.equivFun_self]; simp [Pi.single_apply, eq_comm]
  · rw [← hb1]; ext j; rw [Module.Basis.equivFun_self]; simp [Pi.single_apply, eq_comm]
  rw [H.rectas C hXP]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, by rw [map_add, map_smul, map_sub]⟩
  · rintro ⟨a, ha⟩
    refine ⟨a, b.equivFun.injective ?_⟩
    rw [ha, map_add, map_smul, map_sub]

end Carta

/-- **En ventanas, en todo nivel**: en una ventana generada de altura ≥ 4 con tres puntos por
recta, todo plano cuyas rectas tengan al menos 8 puntos es `K²` con sus rectas afines. -/
theorem plano_K2_en_ventana {Ω : α} (hg : Generada o Ω) (h3 : TresPuntos o Ω)
    (h4 : v o + 4 ≤ v Ω) (hπ : Pla o π) (hπΩ : π ≤ Ω) (hh : Rec o h) (hhπ : h ≤ π)
    (h8 : Puntos o π 8) {O E : α} (C : Carta.Coord o π h O E) :
    ∃ H : Carta o π h,
      letI := H.anillo C; letI := H.grupo C.hO; letI := H.modulo C;
      ∃ E' : Carta.Pts o π h, ¬ E'.1 ≤ O ⊔ E ∧
        ∃ Φ : Carta.Pts o π h ≃ₗ[Carta.Lin o π h O E] (Fin 2 → Carta.Lin o π h O E),
          Φ ⟨E, C.hE⟩ = Pi.single 0 1 ∧ Φ E' = Pi.single 1 1 ∧
          ∀ X P Z : Carta.Pts o π h, X ≠ P →
            (Z.1 ≤ X.1 ⊔ P.1 ↔ ∃ a : Carta.Lin o π h O E, Φ Z = Φ X + a • (Φ P - Φ X)) := by
  have H := Carta.de_puntos hπ hh hhπ (desPl_de_ventana hg h3 h4 hπ hπΩ) ⟨O, C.hO⟩ h8
  exact ⟨H, H.plano_K2 C⟩

end HilbertIIIV
