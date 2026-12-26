import CongruenciaGlobal.Igualdad
import AnillosFondos.ProductoLin
import AnillosFondos.Modelos
import OrdenCongruenciaKn.Modelos

/-!
# El modelo completo

* `cierre`: en un modelo sin paralelas, con toda ventana generada y tres puntos por recta, si **una**
  ventana admite una igualdad métrica con III.1–III.5, la admiten todas, en todo nivel, y se pueden elegir
  compatibles.
* `lin_cierre`: `Lin K` con `K` pitagórico. `lin_real_cierre`: `Lin ℝ`, sin hipótesis.
* `dos_anillos_cierre`: `Lin K₁ × Lin K₂`, con dos anillos distintos, también las tiene, aunque no hay tres
  puntos por recta.
-/

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace CongruenciaGlobal

open Module Congruencia Resto Resto.Valuado HilbertIIIV Orden AnillosFondos Dimz

universe u

/-- **Lo que se pide**: una familia `T` de perpendicularidades, una para cada par `o ≤ I`, que se inducen
unas a otras, y en cada ventana `[o, Ω]` con hiperplano impropio `I`, sobre un fondo de cualquier nivel, una
igualdad métrica con III.1–III.5 cuyo ángulo recto es el de `T o I`. -/
def CongruenciasCompatibles {α : Type*} [Lattice α] [Valuado α] (R : α → α → α → α → Prop) : Prop :=
  ∃ T : α → α → α → α, Compatible T ∧ ∀ o Ω I, EspAf o Ω I →
    ∃ (seg : Carta.Pts o Ω I → Carta.Pts o Ω I → Carta.Pts o Ω I → Carta.Pts o Ω I → Prop)
      (ang : Carta.Pts o Ω I → Carta.Pts o Ω I → Carta.Pts o Ω I → Carta.Pts o Ω I → Carta.Pts o Ω I →
        Carta.Pts o Ω I → Prop),
      HilbertIIIE (EntreP R o Ω I) (PlP o Ω I) seg ang ∧
      ∀ A P D : Carta.Pts o Ω I, P ≠ A → P ≠ D →
        (PerpP R o Ω I ang A P D ↔ (P.1 ⊔ D.1) ⊓ I ≤ T o I ((P.1 ⊔ A.1) ⊓ I))

theorem Loc.de_coord {α : Type*} [Lattice α] {K : Type*} [Field K]
    (h : ∀ o Ω : α, o ≤ Ω → ∃ N, Coord K N o Ω) : Loc K α := fun o I hoI => by
  obtain ⟨N, ⟨e⟩⟩ := h o I hoI
  exact ⟨N, ⟨.ofIso e hoI⟩⟩

section Red

variable {P : Type u} [Lattice P] [RedModular P]

/-- Un modelo graduado modular, visto como estructura de orden del sistema. -/
@[instance_reducible] noncomputable def estr : Hilbert.EstructuraO P where
  toSemilatticeSup := inferInstance
  δ := RedModular.δr
  δ_lt h := RedModular.mono _ _ h
  arriba a k hk := by
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hk)
    induction n generalizing k with
    | zero => exact ⟨a, le_rfl, by simp at hn; omega⟩
    | succ n ih =>
      obtain ⟨b, h1, h2⟩ := ih (k - 1) (by omega) (by push_cast at hn; omega)
      obtain ⟨d, h3, h4, -⟩ := RedModular.fuera b b le_rfl
      exact ⟨d, h1.trans h3, by omega⟩
  abajo a k hk := RedModular.abajo_todo a hk
  inf_ex a b _ _ _ := ⟨a ⊓ b, isGLB_pair⟩
  ax3a a b h z hz := by
    have := RedModular.mono _ _ h
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 this.le)
    obtain ⟨c, h1, -, h2⟩ := RedModular.ax3a_lema n a b h.le hn z hz
    exact ⟨c, h1, h2⟩
  ax3b a b h w hw := by
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hw.le)
    obtain ⟨d, h1, h2, h3⟩ := RedModular.ax3b_lema a b n
    exact ⟨d, by omega, by
      constructor
      · rintro x (rfl | rfl)
        exacts [h.le, h2]
      · exact fun x hx => h3 x (hx (Or.inl rfl)) (hx (Or.inr rfl))⟩

/-- En un modelo sin paralelas, con toda ventana generada y tres puntos por recta, hay un anillo de división
`D` tal que toda ventana es el retículo de subespacios de un `Dⁿ`. -/
theorem ventanas_red (hG : Grueso (P := P) RedModular.δr) :
    ∃ (D : Type u) (_ : DivisionRing D), ∀ o Ω : P, o ≤ Ω → ∃ N, Coord D N o Ω := by
  letI := estr (P := P)
  haveI : Hilbert.ModularO P := ⟨fun a b d h => by
    rw [h.unique isGLB_pair]; exact RedModular.modular a b⟩
  haveI := RedModular.no_vacio (P := P)
  obtain ⟨D, i, h, -⟩ := anillo_del_modelo (P := P) hG fun a b h =>
    RedModular.intermedio a b h.le (RedModular.mono _ _ h)
  refine ⟨D, i, fun o Ω hoΩ => ?_⟩
  obtain ⟨N, hN⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 (RedModular.delta_le hoΩ))
  exact ⟨N, h o Ω N hoΩ (by show RedModular.δr Ω = RedModular.δr o + N; omega)
    fun y a b c => generada_red o Ω y a b c⟩

/-- **El cierre, sin paralelas.** En un modelo sin paralelas, con toda ventana generada y tres puntos por
recta, y con separación (AxO1 y AxO2 sobre cada fondo), si **una** ventana, en cualquier nivel, admite una
igualdad métrica con III.1–III.5, entonces hay congruencias compatibles en todas, en todo nivel. -/
theorem cierre {R : P → P → P → P → Prop} (hG : Grueso (P := P) RedModular.δr) (h1 : AxO1 R)
    (h2 : AxO2 R) {o Ω I : P} (S : EspAf o Ω I) (h : TieneIIIE (EntreP R o Ω I) (PlP o Ω I)) :
    CongruenciasCompatibles R := by
  classical
  obtain ⟨D, i, hD⟩ := ventanas_red hG
  obtain ⟨O, E, C⟩ := S.hay_coord
  obtain ⟨hc, hp⟩ := (S.espacio_III C h1 h2).1 h
  obtain ⟨lo, hs, -, -⟩ := S.orden_espacio C h1 h2
  have oΩ : o ≤ Ω := S.oI.trans S.hI
  obtain ⟨x, y, a1, a2, a3⟩ := cadena S
  obtain ⟨N, c⟩ := hD o Ω oΩ
  have hN : 3 ≤ N := c.alto a1 a2 a3
  have ⟨e⟩ := c
  obtain ⟨F, -⟩ := semilineal hN (Pi.basisFun D (Fin N)) (e.symm.trans (S.isoTotal C))
  letI : Field (Kc S C) := { (inferInstance : DivisionRing (Kc S C)) with mul_comm := hc }
  have L : Loc (Kc S C) P := .de_coord fun a b hab => by
    obtain ⟨M, m⟩ := hD a b hab
    exact ⟨M, m.congr F⟩
  obtain ⟨T, hT, -, hR⟩ := congruencias_compatibles hp L ⟨o, x, y, Ω, a1, a2, a3⟩
  exact ⟨T, hT, hR R h1 h2⟩

end Red

section LinK

variable {K : Type u} [Field K]

theorem lin_loc : Loc K (Sato.Lin K) := .de_coord fun o Ω h => by
  obtain ⟨N, hN⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 (RedModular.delta_le h))
  exact ⟨N, lin_coord h (by omega)⟩

/-- **`Lin K`**: con cualquier separación que cumpla AxO1 y AxO2 hay congruencias compatibles en todas las
ventanas, en todo nivel, si y solo si `K` es pitagórico. -/
theorem lin_cierre {R : Sato.Lin K → Sato.Lin K → Sato.Lin K → Sato.Lin K → Prop} (h1 : AxO1 R)
    (h2 : AxO2 R) : CongruenciasCompatibles R ↔ Pitagorico K := by
  obtain ⟨o, Ω, hoΩ, ho, hΩ⟩ := lin_ventanas_en_todo_nivel K 0 4
  obtain ⟨I, hoI, hI, hvI⟩ := EspAf.crece_gen (lin_generada o Ω) (z := Valuado.v Ω - 1) (by omega)
    (Valuado.v Ω - 1 - Valuado.v o).toNat o le_rfl hoΩ (by omega)
  have S := lin_espAf hoI hI (by omega) (by omega)
  constructor
  · rintro ⟨T, -, h⟩
    obtain ⟨seg, ang, M, -⟩ := h o Ω I S
    exact (lin_congruencia h1 h2 hoI hI (by omega) (by omega)).1 ⟨seg, ang, M⟩
  · intro hp
    exact cierre grueso_lin h1 h2 S ((lin_congruencia h1 h2 hoI hI (by omega) (by omega)).2 hp)

/-- **`Lin ℝ`**, sin ninguna hipótesis. -/
theorem lin_real_cierre : CongruenciasCompatibles (OrdenFinal.OK.linSep (K := ℝ)) := by
  exact (lin_cierre OrdenFinal.OK.lin_AxO1 OrdenFinal.OK.lin_AxO2).2 pitagorico_real

end LinK

section Producto

variable {P Q : Type u} [Lattice P] [RedModular P] [Lattice Q] [RedModular Q]

/-- La familia producto. -/
def prodT (T₁ : P → P → P → P) (T₂ : Q → Q → Q → Q) (o I d : P × Q) : P × Q :=
  (T₁ o.1 I.1 d.1, T₂ o.2 I.2 d.2)

theorem Compatible.prod {T₁ : P → P → P → P} {T₂ : Q → Q → Q → Q} (h₁ : Compatible T₁)
    (h₂ : Compatible T₂) : Compatible (prodT T₁ T₂) :=
  ⟨fun {_ _ _ _} a b c {_} e f =>
    Prod.ext (h₁.induce a.1 b.1 c.1 e.1 f.1) (h₂.induce a.2 b.2 c.2 e.2 f.2)⟩

/-- Una ventana de un producto con tres puntos por recta está dentro de un factor. -/
theorem ventana_en_factor {o Ω : P × Q} (h : o ≤ Ω) (t : TresPuntos o Ω) : o.1 = Ω.1 ∨ o.2 = Ω.2 := by
  by_contra hne
  push Not at hne
  obtain ⟨p, p1, p2, p3⟩ := RedModular.intermedio o.1 Ω.1 h.1 (RedModular.mono _ _ (lt_of_le_of_ne h.1 hne.1))
  obtain ⟨q, q1, q2, q3⟩ := RedModular.intermedio o.2 Ω.2 h.2 (RedModular.mono _ _ (lt_of_le_of_ne h.2 hne.2))
  have vp : ∀ x : P × Q, v x = RedModular.δr x.1 + RedModular.δr x.2 := fun _ => rfl
  obtain ⟨c, hc, hle, n1, n2⟩ := t (p, o.2) (o.1, q) ⟨⟨p1, le_rfl⟩, by rw [vp, vp, p3]; ring⟩
    ⟨⟨le_rfl, q1⟩, by rw [vp, vp, q3]; ring⟩ ⟨p2, h.2⟩ ⟨h.1, q2⟩
    (fun e => by have := congrArg (fun x => RedModular.δr x.1) e; simp only at this; omega)
  have l1 : c.1 ≤ p := hle.1.trans (sup_le le_rfl p1)
  have l2 : c.2 ≤ q := hle.2.trans (sup_le q1 le_rfl)
  have hv := hc.2
  rw [vp, vp] at hv
  have a1 := RedModular.delta_le hc.1.1
  have a2 := RedModular.delta_le hc.1.2
  rcases (show RedModular.δr c.1 = RedModular.δr o.1 ∨ RedModular.δr c.2 = RedModular.δr o.2 by omega)
    with e | e
  · have e1 : c.1 = o.1 := (RedModular.eq_of_le_delta hc.1.1 e.symm).symm
    exact n2 (Prod.ext e1 (RedModular.eq_of_le_delta l2 (by
      show RedModular.δr c.2 = RedModular.δr q; omega)))
  · have e1 : c.2 = o.2 := (RedModular.eq_of_le_delta hc.1.2 e.symm).symm
    exact n1 (Prod.ext (RedModular.eq_of_le_delta l1 (by
      show RedModular.δr c.1 = RedModular.δr p; omega)) e1)

variable {K₁ K₂ : Type u} [Field K₁] [LinearOrder K₁] [IsStrictOrderedRing K₁] [Field K₂] [LinearOrder K₂]
  [IsStrictOrderedRing K₂]

/-- Las coordenadas de `[(a, c), (b, c)]`. -/
def Marco.izq {a b : P} (c : Q) {E : Type*} [AddCommGroup E] [Module K₁ E] (C : Marco K₁ a b E) :
    Marco K₁ (a, c) (b, c) E where
  f d := C.f d.1
  g S := (C.g S, c)
  lo S := ⟨C.lo S, le_rfl⟩
  hi S := ⟨C.hi S, le_rfl⟩
  gf h h' := Prod.ext (C.gf h.1 h'.1) (le_antisymm h.2 h'.2)
  fg S := C.fg S
  le h h' k k' := (C.le h.1 h'.1 k.1 k'.1).trans ⟨fun l => ⟨l, h'.2.trans k.2⟩, fun l => l.1⟩

/-- Las coordenadas de `[(c, a), (c, b)]`. -/
def Marco.der {a b : Q} (c : P) {E : Type*} [AddCommGroup E] [Module K₂ E] (C : Marco K₂ a b E) :
    Marco K₂ (c, a) (c, b) E where
  f d := C.f d.2
  g S := (c, C.g S)
  lo S := ⟨le_rfl, C.lo S⟩
  hi S := ⟨le_rfl, C.hi S⟩
  gf h h' := Prod.ext (le_antisymm h.1 h'.1) (C.gf h.2 h'.2)
  fg S := C.fg S
  le h h' k k' := (C.le h.2 h'.2 k.2 k'.2).trans ⟨fun l => ⟨h'.1.trans k.1, l⟩, fun l => l.2⟩

/-- **Dos anillos.** Si toda ventana de `P` es un `K₁ⁿ` y toda ventana de `Q` un `K₂ⁿ`, con `K₁` y `K₂`
pitagóricos (no hace falta que sean isomorfos), en `P × Q` hay congruencias compatibles en todas las
ventanas de Hilbert, en todo nivel. -/
theorem prod_cierre (p₁ : Pitagorico K₁) (p₂ : Pitagorico K₂) (L₁ : Loc K₁ P) (L₂ : Loc K₂ Q)
    (a₁ : ∃ a x y b : P, a < x ∧ x < y ∧ y < b) (a₂ : ∃ a x y b : Q, a < x ∧ x < y ∧ y < b)
    {R : P × Q → P × Q → P × Q → P × Q → Prop} (h1 : AxO1 R) (h2 : AxO2 R) : CongruenciasCompatibles R := by
  obtain ⟨T₁, c₁, e₁⟩ := compatibles p₁ L₁ a₁
  obtain ⟨T₂, c₂, e₂⟩ := compatibles p₂ L₂ a₂
  refine ⟨prodT T₁ T₂, c₁.prod c₂, fun o Ω I S => ?_⟩
  have oΩ : o ≤ Ω := S.oI.trans S.hI
  rcases ventana_en_factor oΩ S.tres with e | e
  · obtain ⟨E, i1, i2, i3, C, B, hB, hD⟩ := e₂ o.2 Ω.2 oΩ.2
    have hΩ : Ω = (o.1, Ω.2) := Prod.ext e.symm rfl
    have t1 : T₁ o.1 Ω.1 o.1 = o.1 := by
      obtain ⟨_, _, _, _, C', B', _, hD'⟩ := e₁ o.1 Ω.1 oΩ.1
      exact le_antisymm ((hD'.hi le_rfl oΩ.1).trans e.ge) (hD'.lo le_rfl oΩ.1)
    have eu : Euclid K₂ o Ω (prodT T₁ T₂ o Ω) := by
      rw [show o = (o.1, o.2) from rfl, hΩ]
      refine ⟨E, i1, i2, i3, C.der o.1, B, hB, fun d a b => Prod.ext ?_ (hD d.2 a.2 b.2)⟩
      show T₁ o.1 o.1 d.1 = o.1
      rw [show d.1 = o.1 from le_antisymm b.1 a.1]
      rwa [← e] at t1
    exact igualdad_en_ventana S h1 h2 (c₁.prod c₂) eu (cadena S)
  · obtain ⟨E, i1, i2, i3, C, B, hB, hD⟩ := e₁ o.1 Ω.1 oΩ.1
    have hΩ : Ω = (Ω.1, o.2) := Prod.ext rfl e.symm
    have t1 : T₂ o.2 Ω.2 o.2 = o.2 := by
      obtain ⟨_, _, _, _, C', B', _, hD'⟩ := e₂ o.2 Ω.2 oΩ.2
      exact le_antisymm ((hD'.hi le_rfl oΩ.2).trans e.ge) (hD'.lo le_rfl oΩ.2)
    have eu : Euclid K₁ o Ω (prodT T₁ T₂ o Ω) := by
      rw [show o = (o.1, o.2) from rfl, hΩ]
      refine ⟨E, i1, i2, i3, C.izq o.2, B, hB, fun d a b => Prod.ext (hD d.1 a.1 b.1) ?_⟩
      show T₂ o.2 o.2 d.2 = o.2
      rw [show d.2 = o.2 from le_antisymm b.2 a.2]
      rwa [← e] at t1
    exact igualdad_en_ventana S h1 h2 (c₁.prod c₂) eu (cadena S)

theorem lin_cadena (K : Type u) [Field K] : ∃ a x y b : Sato.Lin K, a < x ∧ x < y ∧ y < b := by
  obtain ⟨o, Ω, hoΩ, ho, hΩ⟩ := lin_ventanas_en_todo_nivel K 0 3
  obtain ⟨x, x1, x2, x3⟩ := RedModular.existe_entre hoΩ (k := 1) (by show v o ≤ 1; omega)
    (by show 1 ≤ v Ω; omega)
  obtain ⟨y, y1, y2, y3⟩ := RedModular.existe_entre x2 (k := 2) (by omega) (by show 2 ≤ v Ω; omega)
  have x4 : v x = 1 := x3
  have y4 : v y = 2 := y3
  refine ⟨o, x, y, Ω, lt_of_le_of_ne x1 ?_, lt_of_le_of_ne y1 ?_, lt_of_le_of_ne y2 ?_⟩ <;>
    · intro e; have := congrArg v e; omega

/-- **`Lin K₁ × Lin K₂`**, con dos anillos de coordenadas distintos: también hay congruencias compatibles. -/
theorem dos_anillos_cierre (p₁ : Pitagorico K₁) (p₂ : Pitagorico K₂)
    {R : DosAnillos K₁ K₂ → DosAnillos K₁ K₂ → DosAnillos K₁ K₂ → DosAnillos K₁ K₂ → Prop} (h1 : AxO1 R)
    (h2 : AxO2 R) : CongruenciasCompatibles R :=
  prod_cierre p₁ p₂ lin_loc lin_loc (lin_cadena K₁) (lin_cadena K₂) h1 h2

end Producto

end CongruenciaGlobal
