import HilbertIIIV.Homotecias

/-!
# Veblen–Young, mitad algebraica (etapa 2b): el anillo de división de una recta

Plano desarguesiano `π` con recta impropia `h` (`Carta`), sobre un fondo `o` de **cualquier
nivel**. Se fijan dos puntos afines `O ≠ E`; la recta `L = O ⊔ E` es la recta de coordenadas.

* `uniq`: un endomorfismo aditivo de los puntos que conserva las rectas por `O` queda
  determinado por la imagen de `E` (argumento de Artin).
* `mul`: `a · b` = imagen de `b` por la homotecia de centro `O` que lleva `E` a `a`.
* `anillo`: **los puntos afines de `L` forman un anillo de división** (`DivisionRing`), con la
  suma por traslaciones y el producto por homotecias.

No se agrega ningún axioma.
-/

set_option linter.unusedSectionVars false

namespace HilbertIIIV

open Resto Resto.Valuado Orden

variable {α : Type*} [Lattice α] [Valuado α]

variable {o π h : α}

namespace Carta

variable {O : α}

/-! ## Unicidad de los endomorfismos que conservan las rectas por `O` -/

/-- Endomorfismo de los puntos que conserva las rectas por `O`. -/
structure Endo (o π h O : α) (f : α → α) : Prop where
  afin : ∀ X, Afin o π h X → Afin o π h (f X)
  aditiva : ∀ X Y, Afin o π h X → Afin o π h Y → f (suma o π h O X Y) = suma o π h O (f X) (f Y)
  traza : ∀ X, Afin o π h X → f X ≤ O ⊔ X

/-- **Un endomorfismo que conserva las rectas por `O` queda determinado por la imagen de un
punto `E ≠ O`.** -/
theorem uniq (H : Carta o π h) (hO : Afin o π h O) {E : α} (hE : Afin o π h E) (hOE : O ≠ E)
    {f g : α → α} (hf : Endo o π h O f) (hg : Endo o π h O g) (hfg : f E = g E) {X : α}
    (hX : Afin o π h X) : f X = g X := by
  letI := H.grupo hO
  let F : Pts o π h →+ Pts o π h :=
    AddMonoidHom.mk' (fun X => ⟨f X.1, hf.afin _ X.2⟩) (fun X Y => Subtype.ext (hf.aditiva _ _ X.2 Y.2))
  let G : Pts o π h →+ Pts o π h :=
    AddMonoidHom.mk' (fun X => ⟨g X.1, hg.afin _ X.2⟩) (fun X Y => Subtype.ext (hg.aditiva _ _ X.2 Y.2))
  have Fv : ∀ Y : Pts o π h, (F Y).1 = f Y.1 := fun _ => rfl
  have Gv : ∀ Y : Pts o π h, (G Y).1 = g Y.1 := fun _ => rfl
  have add_v : ∀ Y Z : Pts o π h, (Y + Z).1 = suma o π h O Y.1 Z.1 := fun _ _ => rfl
  have zero_v : (0 : Pts o π h).1 = O := rfl
  have rOE := recta_afin H.pla H.rh H.hle hO hE hOE
  let e : Pts o π h := ⟨E, hE⟩
  have hFG : F e = G e := Subtype.ext hfg
  -- caso `X` fuera de `L = OE`
  have key : ∀ x : Pts o π h, ¬ x.1 ≤ O ⊔ E → F x = G x := by
    intro x hxl
    have hOx : O ≠ x.1 := fun e' => hxl (e' ▸ le_sup_left)
    have rOx := recta_afin H.pla H.rh H.hle hO x.2 hOx
    set v := x - e with hv
    have hxv : x = e + v := by rw [hv]; abel
    have hvL : ¬ v.1 ≤ O ⊔ E := by
      intro hh
      apply hxl
      have : (e + v).1 ≤ O ⊔ E :=
        H.suma_linea hO rOE.1 le_sup_left hE v.2 le_sup_right hh
      rwa [← hxv] at this
    have hOv : O ≠ v.1 := fun e' => hvL (e' ▸ le_sup_left)
    have hvx : ¬ v.1 ≤ O ⊔ x.1 := by
      intro hh
      apply hxl
      have hEl : e.1 ≤ O ⊔ x.1 := by
        have he' : e = x + -v := by rw [hxv]; abel
        rw [he']
        exact H.suma_linea hO rOx.1 le_sup_left x.2 (H.neg_afin hO v.2) le_sup_right
          (H.neg_linea hO rOx.1 le_sup_left v.2 hh)
      exact recta_simetrica hO.1 hE.1 x.2.1 hOE hOx hEl
    have hdv := H.dir hO v.2 hOv
    -- cotas para la imagen por un endomorfismo
    have cota : ∀ (P : Pts o π h →+ Pts o π h), (∀ Y : Pts o π h, (P Y).1 ≤ O ⊔ Y.1) →
        P e = F e → (F e).1 ≠ O →
        (P x).1 ≤ O ⊔ x.1 ∧ (P x).1 ≤ (F e).1 ⊔ (O ⊔ v.1) ⊓ h := by
      intro P hP hPe ha
      refine ⟨hP x, ?_⟩
      have hPx : P x = F e + P v := by rw [hxv, map_add, hPe]
      have hPvO : (P v).1 ≠ O := by
        intro h0
        have : P x = F e := by
          rw [hPx]; have : P v = 0 := Subtype.ext h0
          rw [this, add_zero]
        have h1 : (F e).1 ≤ O ⊔ x.1 := this ▸ hP x
        have h2 : (F e).1 ≤ O ⊔ E := hf.traza E hE
        exact ha (H.por_O hO hE x.2 hOE hOx hxl (F e).2.1 h2 h1)
      rw [hPx, add_v, H.suma_conm hO (F e).2 (P v).2]
      have hT := (H.T_spec hO (P v).2 (F e).2 (Ne.symm hPvO)).2.2
      have e1 : (O ⊔ (P v).1) ⊓ h = (O ⊔ v.1) ⊓ h :=
        H.dir_eq hO (P v).2 (Ne.symm hPvO) hdv inf_le_right
          (by rw [H.linea_dir hO v.2 hOv]; exact hP v)
      rw [e1] at hT
      exact hT
    by_cases ha : (F e).1 = O
    · -- `F e = 0`: las dos imágenes son `O`
      have nul : ∀ (P : Pts o π h →+ Pts o π h), (∀ Y : Pts o π h, (P Y).1 ≤ O ⊔ Y.1) →
          P e = F e → (P x).1 = O := by
        intro P hP hPe
        have hPx : P x = P v := by
          rw [hxv, map_add, hPe]; have : F e = 0 := Subtype.ext ha
          rw [this, zero_add]
        have h1 := hP x
        have h2 : (P x).1 ≤ O ⊔ v.1 := hPx ▸ hP v
        exact H.por_O hO x.2 v.2 hOx hOv hvx (P x).2.1 h1 h2
      exact Subtype.ext ((nul F (fun Y => hf.traza _ Y.2) rfl).trans
        (nul G (fun Y => hg.traza _ Y.2) hFG.symm).symm)
    · obtain ⟨f1, f2⟩ := cota F (fun Y => hf.traza _ Y.2) rfl ha
      obtain ⟨g1, g2⟩ := cota G (fun Y => hg.traza _ Y.2) hFG.symm ha
      have pa := H.por_dir (F e).2 hdv inf_le_right
      have hne : O ⊔ x.1 ≠ (F e).1 ⊔ (O ⊔ v.1) ⊓ h := by
        intro e'
        have h1 : (F e).1 ≤ O ⊔ x.1 := e' ▸ le_sup_left
        exact ha (H.por_O hO hE x.2 hOE hOx hxl (F e).2.1 (hf.traza E hE) h1)
      exact Subtype.ext (H.unico rOx.1 pa.2.1 rOx.2.1 pa.2.2.1 hne (G x).2.1 g1 g2 (F x).2.1
        f1 f2)
  -- caso general
  let x : Pts o π h := ⟨X, hX⟩
  show (F x).1 = (G x).1
  by_cases hxl : X ≤ O ⊔ E
  swap
  · rw [key x hxl]
  obtain ⟨P, hP, hL⟩ := H.libre [O ⊔ E] (by simp) (by simpa using H.no_plano rOE.1)
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hL
  let p : Pts o π h := ⟨P, hP⟩
  have hq : ¬ (x - p).1 ≤ O ⊔ E := by
    intro hh
    apply hL
    have : p = x + -(x - p) := by abel
    show p.1 ≤ O ⊔ E
    rw [this]
    exact H.suma_linea hO rOE.1 le_sup_left hX (H.neg_afin hO (x - p).2) hxl
      (H.neg_linea hO rOE.1 le_sup_left (x - p).2 hh)
  have hx : x = p + (x - p) := by abel
  rw [hx, map_add, map_add, key p hL, key (x - p) hq]

end Carta

open Classical in
/-- `a · b`: la imagen de `b` por la homotecia de centro `O` que lleva `E` a `a`. -/
noncomputable def mul (o π h O E a b : α) : α := if a = O then O else Hm o π h O E a b

open Classical in
/-- `a⁻¹`: la imagen de `E` por la homotecia de centro `O` que lleva `a` a `E`. -/
noncomputable def inv (o π h O E a : α) : α := if a = O then O else Hm o π h O a E E

namespace Carta

variable {O E : α}

/-- Datos de la recta de coordenadas `L = O ⊔ E`. -/
structure Coord (o π h O E : α) : Prop where
  hO : Afin o π h O
  hE : Afin o π h E
  hOE : O ≠ E

/-- Un punto afín de la recta `L = O ⊔ E`. -/
def EnL (o π h O E a : α) : Prop := Afin o π h a ∧ a ≤ O ⊔ E

theorem Coord.recta (H : Carta o π h) (C : Coord o π h O E) : Rec o (O ⊔ E) :=
  (recta_afin H.pla H.rh H.hle C.hO C.hE C.hOE).1

theorem Coord.hom (C : Coord o π h O E) {a : α} (ha : EnL o π h O E a) (haO : a ≠ O) :
    Hom o π h O E a := ⟨C.hO, C.hE, ha.1, C.hOE, Ne.symm haO, ha.2⟩

theorem mul_cero_izq (b : α) : mul o π h O E O b = O := by simp [mul]

theorem mul_de {a b : α} (haO : a ≠ O) : mul o π h O E a b = Hm o π h O E a b := by
  simp [mul, haO]

/-- Multiplicar por `a` es un endomorfismo que conserva las rectas por `O`. -/
theorem mul_endo (H : Carta o π h) (C : Coord o π h O E) {a : α} (ha : EnL o π h O E a) :
    Endo o π h O (mul o π h O E a) := by
  by_cases haO : a = O
  · subst haO
    refine ⟨fun X _ => by rw [mul_cero_izq]; exact C.hO, fun X Y _ _ => ?_, fun X _ => ?_⟩
    · rw [mul_cero_izq, mul_cero_izq, mul_cero_izq, cero_suma]
    · rw [mul_cero_izq]; exact le_sup_left
  have K := C.hom ha haO
  refine ⟨fun X hX => by rw [mul_de haO]; exact H.Hm_afin K hX, fun X Y hX hY => ?_, fun X hX => ?_⟩
  · rw [mul_de haO, mul_de haO, mul_de haO]; exact H.Hm_suma K hX hY
  · rw [mul_de haO]
    by_cases hOX : O = X
    · subst hOX; rw [H.Hm_O K]; exact le_sup_left
    exact (H.Hm_spec K hX hOX).2.2

theorem mul_linea (H : Carta o π h) (C : Coord o π h O E) {a b : α} (ha : EnL o π h O E a)
    (hb : EnL o π h O E b) : EnL o π h O E (mul o π h O E a b) :=
  ⟨(H.mul_endo C ha).afin b hb.1, ((H.mul_endo C ha).traza b hb.1).trans (sup_le le_sup_left hb.2)⟩

theorem mul_uno (H : Carta o π h) (C : Coord o π h O E) {a : α} (ha : EnL o π h O E a) :
    mul o π h O E a E = a := by
  by_cases haO : a = O
  · subst haO; exact mul_cero_izq E
  rw [mul_de haO]; exact H.Hm_A (C.hom ha haO)

theorem uno_mul (C : Coord o π h O E) (b : α) : mul o π h O E E b = b := by
  rw [mul_de (O := O) (E := E) (a := E) (b := b) (Ne.symm C.hOE)]; exact Hm_igual E b

theorem mul_cero (H : Carta o π h) (C : Coord o π h O E) {a : α} (ha : EnL o π h O E a) :
    mul o π h O E a O = O := by
  by_cases haO : a = O
  · rw [haO]; exact mul_cero_izq O
  rw [mul_de haO]; exact H.Hm_O (C.hom ha haO)

/-- **Asociatividad del producto.** -/
theorem mul_asoc (H : Carta o π h) (C : Coord o π h O E) {a b c : α} (ha : EnL o π h O E a)
    (hb : EnL o π h O E b) (hc : Afin o π h c) :
    mul o π h O E (mul o π h O E a b) c = mul o π h O E a (mul o π h O E b c) := by
  by_cases haO : a = O
  · rw [haO, mul_cero_izq, mul_cero_izq, mul_cero_izq]
  by_cases hbO : b = O
  · rw [hbO, H.mul_cero C ha, mul_cero_izq, H.mul_cero C ha]
  have Ka := C.hom ha haO
  have Kb := C.hom hb hbO
  obtain ⟨hab, habO, habl⟩ := H.Hm_spec Ka hb.1 (Ne.symm hbO)
  have rOb := recta_afin H.pla H.rh H.hle C.hO hb.1 (Ne.symm hbO)
  have eOb : O ⊔ b = O ⊔ E := rec_eq rOb.1 (C.recta H) (sup_le le_sup_left hb.2)
  have Kab : Hom o π h O E (Hm o π h O E a b) :=
    ⟨C.hO, C.hE, hab, C.hOE, Ne.symm habO, eOb ▸ habl⟩
  have Kb' : Hom o π h O b (Hm o π h O E a b) :=
    ⟨C.hO, hb.1, hab, Ne.symm hbO, Ne.symm habO, habl⟩
  rw [mul_de haO, mul_de habO, mul_de hbO, mul_de haO, ← H.Hm_cambio Ka hb.1
    (H.Hm_afin Kb hc) (Ne.symm hbO), H.Hm_comp Kb Kb' hc]

/-- **Distributividad a izquierda.** -/
theorem mul_suma (H : Carta o π h) (C : Coord o π h O E) {a b c : α} (ha : EnL o π h O E a)
    (hb : Afin o π h b) (hc : Afin o π h c) :
    mul o π h O E a (suma o π h O b c) = suma o π h O (mul o π h O E a b) (mul o π h O E a c) :=
  (H.mul_endo C ha).aditiva b c hb hc

/-- **Distributividad a derecha** (usa la unicidad de los endomorfismos). -/
theorem suma_mul (H : Carta o π h) (C : Coord o π h O E) {a b c : α} (ha : EnL o π h O E a)
    (hb : EnL o π h O E b) (hc : Afin o π h c) :
    mul o π h O E (suma o π h O a b) c =
      suma o π h O (mul o π h O E a c) (mul o π h O E b c) := by
  have hO := C.hO
  have hab : EnL o π h O E (suma o π h O a b) :=
    ⟨H.suma_afin hO ha.1 hb.1, H.suma_linea hO (C.recta H) le_sup_left ha.1 hb.1 ha.2 hb.2⟩
  have Fa := H.mul_endo C ha
  have Fb := H.mul_endo C hb
  have Fab := H.mul_endo C hab
  have Fg : Endo o π h O (fun X => suma o π h O (mul o π h O E a X) (mul o π h O E b X)) := by
    refine ⟨fun X hX => H.suma_afin hO (Fa.afin X hX) (Fb.afin X hX), fun X Y hX hY => ?_,
      fun X hX => ?_⟩
    · letI := H.grupo hO
      have key : ∀ p q r s : Pts o π h, p + q + (r + s) = p + r + (q + s) := by
        intro p q r s; abel
      have := congrArg Subtype.val (key ⟨_, Fa.afin X hX⟩ ⟨_, Fa.afin Y hY⟩ ⟨_, Fb.afin X hX⟩
        ⟨_, Fb.afin Y hY⟩)
      rw [Fa.aditiva X Y hX hY, Fb.aditiva X Y hX hY]
      exact this
    · by_cases hOX : O = X
      · subst hOX
        show suma o π h O (mul o π h O E a O) (mul o π h O E b O) ≤ O ⊔ O
        rw [H.mul_cero C ha, H.mul_cero C hb, cero_suma]; exact le_sup_left
      have rOX := recta_afin H.pla H.rh H.hle hO hX hOX
      exact H.suma_linea hO rOX.1 le_sup_left (Fa.afin X hX) (Fb.afin X hX) (Fa.traza X hX)
        (Fb.traza X hX)
  refine H.uniq hO C.hE C.hOE Fab Fg ?_ hc
  show mul o π h O E (suma o π h O a b) E = suma o π h O (mul o π h O E a E) (mul o π h O E b E)
  rw [H.mul_uno C hab, H.mul_uno C ha, H.mul_uno C hb]

theorem inv_de {a : α} (haO : a ≠ O) : inv o π h O E a = Hm o π h O a E E := by simp [inv, haO]

theorem inv_cero : inv o π h O E O = O := by simp [inv]

theorem inv_linea (H : Carta o π h) (C : Coord o π h O E) {a : α} (ha : EnL o π h O E a) :
    EnL o π h O E (inv o π h O E a) := by
  by_cases haO : a = O
  · subst haO; rw [inv_cero]; exact ⟨C.hO, le_sup_left⟩
  have K := (C.hom ha haO).inv H
  rw [inv_de haO]
  exact ⟨H.Hm_afin K C.hE, (H.Hm_spec K C.hE C.hOE).2.2⟩

/-- **Inverso multiplicativo.** -/
theorem mul_inv (H : Carta o π h) (C : Coord o π h O E) {a : α} (ha : EnL o π h O E a)
    (haO : a ≠ O) : mul o π h O E a (inv o π h O E a) = E := by
  have K := C.hom ha haO
  rw [mul_de haO, inv_de haO, H.Hm_comp (K.inv H) K C.hE, Hm_igual]

/-! ## El anillo de división -/

/-- Los puntos afines de la recta de coordenadas `L = O ⊔ E`. -/
def Lin (o π h O E : α) : Type _ := {a : α // EnL o π h O E a}

/-- **Veblen–Young, mitad algebraica (plano).** Los puntos afines de la recta `L = O ⊔ E` de un
plano desarguesiano forman un **anillo de división**: suma por traslaciones, producto por
homotecias de centro `O`, cero `O` y uno `E`. -/
noncomputable def anillo (H : Carta o π h) (C : Coord o π h O E) : DivisionRing (Lin o π h O E) :=
  letI : Zero (Lin o π h O E) := ⟨⟨O, C.hO, le_sup_left⟩⟩
  letI : One (Lin o π h O E) := ⟨⟨E, C.hE, le_sup_right⟩⟩
  letI : Add (Lin o π h O E) := ⟨fun a b => ⟨suma o π h O a.1 b.1, H.suma_afin C.hO a.2.1 b.2.1,
    H.suma_linea C.hO (C.recta H) le_sup_left a.2.1 b.2.1 a.2.2 b.2.2⟩⟩
  letI : Neg (Lin o π h O E) := ⟨fun a => ⟨neg o π h O a.1, H.neg_afin C.hO a.2.1,
    H.neg_linea C.hO (C.recta H) le_sup_left a.2.1 a.2.2⟩⟩
  letI : Mul (Lin o π h O E) := ⟨fun a b => ⟨mul o π h O E a.1 b.1, H.mul_linea C a.2 b.2⟩⟩
  letI : Inv (Lin o π h O E) := ⟨fun a => ⟨inv o π h O E a.1, H.inv_linea C a.2⟩⟩
  { add := (· + ·)
    zero := 0
    neg := Neg.neg
    mul := (· * ·)
    one := 1
    inv := Inv.inv
    add_assoc := fun a b c => Subtype.ext (H.suma_asoc C.hO a.2.1 b.2.1 c.2.1)
    zero_add := fun a => Subtype.ext (cero_suma a.1)
    add_zero := fun a => Subtype.ext (H.suma_cero C.hO a.2.1)
    neg_add_cancel := fun a => Subtype.ext (H.neg_suma C.hO a.2.1)
    add_comm := fun a b => Subtype.ext (H.suma_conm C.hO a.2.1 b.2.1)
    nsmul := nsmulRec
    zsmul := zsmulRec
    mul_assoc := fun a b c => Subtype.ext (H.mul_asoc C a.2 b.2 c.2.1)
    one_mul := fun a => Subtype.ext (uno_mul C a.1)
    mul_one := fun a => Subtype.ext (H.mul_uno C a.2)
    zero_mul := fun a => Subtype.ext (mul_cero_izq a.1)
    mul_zero := fun a => Subtype.ext (H.mul_cero C a.2)
    left_distrib := fun a b c => Subtype.ext (H.mul_suma C a.2 b.2.1 c.2.1)
    right_distrib := fun a b c => Subtype.ext (H.suma_mul C a.2 b.2 c.2.1)
    npow := npowRec
    exists_pair_ne := ⟨0, 1, fun e => C.hOE (congrArg Subtype.val e)⟩
    mul_inv_cancel := fun a ha => Subtype.ext (H.mul_inv C a.2 (fun e => ha (Subtype.ext e)))
    inv_zero := Subtype.ext inv_cero
    nnqsmul := _
    nnqsmul_def := fun _ _ => rfl
    qsmul := _
    qsmul_def := fun _ _ => rfl }

/-- **En todo nivel**: si el plano está en una ventana generada de altura ≥ 4 con tres puntos
por recta (donde Desargues es teorema) y cada recta del plano tiene al menos 8 puntos, cada
recta afín por dos puntos `O ≠ E` es un anillo de división. Se excluyen solo los planos finitos
de orden 2, 3, 4 y 5. -/
theorem anillo_en_ventana {Ω : α} (hg : Generada o Ω) (h3 : TresPuntos o Ω)
    (h4 : v o + 4 ≤ v Ω) (hπ : Pla o π) (hπΩ : π ≤ Ω) (hh : Rec o h) (hhπ : h ≤ π)
    (h8 : Puntos o π 8) (C : Coord o π h O E) : Nonempty (DivisionRing (Lin o π h O E)) :=
  ⟨anillo (Carta.de_puntos hπ hh hhπ (desPl_de_ventana hg h3 h4 hπ hπΩ) ⟨O, C.hO⟩ h8) C⟩

/-- Caso de rectas infinitas (por ejemplo `ℝⁿ` o `ℚⁿ`, en cualquier nivel). -/
theorem anillo_en_ventana_inf {Ω : α} (hg : Generada o Ω) (h3 : TresPuntos o Ω)
    (h4 : v o + 4 ≤ v Ω) (hπ : Pla o π) (hπΩ : π ≤ Ω) (hh : Rec o h) (hhπ : h ≤ π)
    (hI : Infinitas o π) (C : Coord o π h O E) : Nonempty (DivisionRing (Lin o π h O E)) :=
  anillo_en_ventana hg h3 h4 hπ hπΩ hh hhπ (hI 8) C

end Carta

end HilbertIIIV
