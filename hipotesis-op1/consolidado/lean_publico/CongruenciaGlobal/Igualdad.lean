import CongruenciaGlobal.Dual
import OrdenCongruenciaKn.Fondos

/-!
# De la familia compatible a las igualdades métricas

`igualdad_en_ventana`: dada una familia compatible `T`, en cada ventana `[o, Ω]` con hiperplano impropio `I`
hay una igualdad métrica con III.1–III.5 cuyo dato es `T o I`. No se pide que la separación sea coherente
entre niveles. `congruencias_compatibles`: el enunciado completo.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false

namespace CongruenciaGlobal

open Module Congruencia Resto Resto.Valuado HilbertIIIV Orden

universe u

/-- En la igualdad métrica de una forma, el ángulo recto es `B n m = 0`. -/
theorem perpE_forma {K V : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [AddCommGroup V]
    [Module K V] {B : LinearMap.BilinForm K V} (hB : Escalar B) (P : V) {n m : V} (hn : n ≠ 0) (hm : m ≠ 0) :
    PerpE K (angB B) P n m ↔ B n m = 0 := by
  have key : angB B (P + n) P (P + m) (P + -n) P (P + m) ↔ B n m = 0 := by
    unfold angB
    simp only [add_sub_cancel_left]
    rw [hB.cos_neg, ← hB.cos_cero hn hm]
    constructor
    · intro h; linarith
    · intro h; rw [h, neg_zero]
  exact ⟨fun h => key.1 h.2.2, fun h =>
    have hi := hB.ind_de_orto hn hm h
    ⟨hi, hi.neg_left, key.2 h⟩⟩

variable {α : Type*} [Lattice α] [Valuado α] {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {R : α → α → α → α → Prop} {o Ω I O E : α}

/-- **La familia compatible da una igualdad métrica en cada ventana.** -/
theorem igualdad_en_ventana (S : EspAf o Ω I) (h1 : AxO1 R) (h2 : AxO2 R) {T : α → α → α → α}
    (hT : Compatible T) (hE : Euclid K o Ω (T o Ω)) (alt : ∃ x y, o < x ∧ x < y ∧ y < Ω) :
    ∃ (seg : Carta.Pts o Ω I → Carta.Pts o Ω I → Carta.Pts o Ω I → Carta.Pts o Ω I → Prop)
      (ang : Carta.Pts o Ω I → Carta.Pts o Ω I → Carta.Pts o Ω I → Carta.Pts o Ω I → Carta.Pts o Ω I →
        Carta.Pts o Ω I → Prop),
      HilbertIIIE (EntreP R o Ω I) (PlP o Ω I) seg ang ∧
      ∀ A P D : Carta.Pts o Ω I, P ≠ A → P ≠ D →
        (PerpP R o Ω I ang A P D ↔ (P.1 ⊔ D.1) ⊓ I ≤ T o I ((P.1 ⊔ A.1) ⊓ I)) := by
  classical
  obtain ⟨x, y, a1, a2, a3⟩ := alt
  obtain ⟨O, E, C⟩ := S.hay_coord
  have oΩ : o ≤ Ω := S.oI.trans S.hI
  obtain ⟨E1, i1, i2, i3, C1, B1, b1, d1⟩ := hE
  have d3 := C1.alto le_rfl a1 a2 a3 le_rfl
  -- `Kc` es conmutativo
  have hc : ∀ s t : Kc S C, s * t = t * s := by
    let e0 : Submodule K E1 ≃o Set.Icc o Ω :=
      { toFun := fun Z => ⟨C1.g Z, C1.lo _, C1.hi _⟩
        invFun := fun d => C1.f d.1
        left_inv := fun Z => C1.fg Z
        right_inv := fun d => Subtype.ext (C1.gf d.2.1 d.2.2)
        map_rel_iff' := fun {Z Z'} => C1.g_le }
    obtain ⟨F, -⟩ := semilineal d3 (finBasis K E1) (e0.trans (S.isoTotal C))
    intro s t
    have := congrArg F (mul_comm (F.symm s) (F.symm t))
    simpa using this
  obtain ⟨lo, hs, hp, he⟩ := S.orden_espacio C h1 h2
  letI : Field (Kc S C) := { (inferInstance : DivisionRing (Kc S C)) with mul_comm := hc }
  let CT : Marco (Kc S C) o Ω (Kc S C × Vc S C) := .ofIso (S.isoTotal C) oΩ
  have CTf : ∀ {d}, o ≤ d → d ≤ Ω → CT.f d = S.proy C d := by
    intro d a b
    show S.proy C (d ⊓ Ω ⊔ o) = _
    rw [inf_eq_left.2 b, sup_eq_left.2 a]
  obtain ⟨B, hB, hD⟩ := d1.cambia d3 b1 CT
  -- la forma en las direcciones
  let ι : Vc S C →ₗ[Kc S C] Kc S C × Vc S C := LinearMap.inr _ _ _
  let BV : LinearMap.BilinForm (Kc S C) (Vc S C) := B.compl₁₂ ι ι
  have BVa : ∀ n m : Vc S C, BV n m = B ((0 : Kc S C), n) ((0 : Kc S C), m) := fun _ _ => rfl
  have hBV : Buena BV := ⟨⟨fun n m => hB.sim _ _, fun n hn => hB.pos _ fun e => hn (congrArg Prod.snd e)⟩,
    fun n => hB.cuad _⟩
  have orto : ∀ {d}, o ≤ d → d ≤ I → ∀ m : Vc S C,
      (m ∈ S.direc C (T o I d) ↔ ∀ n ∈ S.direc C d, BV n m = 0) := by
    intro d a b m
    have bΩ := b.trans S.hI
    have t1 := hD.lo a bΩ
    have t2 := hD.hi a bΩ
    have e1 : T o I d = T o Ω d ⊓ I := by
      rw [hT.induce le_rfl S.oI S.hI a b, sup_eq_left.2 t1]
    rw [e1, ← S.mem_proy_cero t1 t2, ← CTf t1 t2, hD.f a bΩ, mem_ortoB, CTf a bΩ]
    constructor
    · intro h n hn
      exact h _ ((S.mem_proy_cero a bΩ).2 (by rw [inf_eq_left.2 b]; exact hn))
    · rintro h ⟨r, n⟩ hn
      have r0 : r = 0 := by
        by_contra r0
        have := (S.proy C d).smul_mem r⁻¹ hn
        have e : r⁻¹ • (r, n) = ((1 : Kc S C), r⁻¹ • n) := by
          rw [Prod.smul_mk, smul_eq_mul, inv_mul_cancel₀ r0]
        rw [e] at this
        have h3 := (S.mem_proy_uno a bΩ).1 this
        exact (r⁻¹ • n : Vc S C).2.2.2 (h3.trans b)
      subst r0
      exact h n (by have := (S.mem_proy_cero a bΩ).1 hn; rwa [inf_eq_left.2 b] at this)
  have M := hBV.toEscalar.metrica_III hBV.cuad
  have e : (EntreP R o Ω I : Vc S C → Vc S C → Vc S C → Prop) =
      Ent (V := Vc S C) (Kc S C) := by
    funext A B D; exact propext (he A B D)
  refine ⟨segB (V := Vc S C) BV, angB (V := Vc S C) BV, ?_, fun A P D hA hDD => ?_⟩
  · have M' := M
    rw [← EspAf.plP_eq S C, ← e] at M'
    exact M'
  have nA : (@HSub.hSub (Vc S C) (Vc S C) (Vc S C) _ A P) ≠ 0 := sub_ne_zero.2 hA.symm
  have nD : (@HSub.hSub (Vc S C) (Vc S C) (Vc S C) _ D P) ≠ 0 := sub_ne_zero.2 hDD.symm
  have hcol : ∀ A B D : Vc S C, A ≠ B → (D.1 ≤ A.1 ⊔ B.1 ↔ Col (Ent (Kc S C)) A B D) :=
    fun A B D h => (EspAf.rectasE h).trans (col_iff h).symm
  have s1 : PerpP R o Ω I (angB (V := Vc S C) BV) A P D ↔ PerpE (V := Vc S C) (Kc S C) (angB BV) P
      (@HSub.hSub (Vc S C) (Vc S C) (Vc S C) _ A P)
      (@HSub.hSub (Vc S C) (Vc S C) (Vc S C) _ D P) := by
    rw [← perpE_puntos M A P D]
    unfold PerpP
    refine and_congr_right fun h => and_congr (not_congr (hcol P A D h)) ?_
    exact exists_congr fun A' => and_congr (he A P A') Iff.rfl
  rw [s1, perpE_forma hBV.toEscalar P nA nD]
  have dA := (EspAf.dir_resta (S := S) (C := C) hA).2
  have dD := (EspAf.dir_resta (S := S) (C := C) hDD).2
  have a : o ≤ (P.1 ⊔ A.1) ⊓ I := le_inf (P.2.1.1.trans le_sup_left) S.oI
  have a' : (P.1 ⊔ A.1) ⊓ I ≤ I := inf_le_right
  have hdir : S.direc C ((P.1 ⊔ A.1) ⊓ I) = Submodule.span (Kc S C)
      {@HSub.hSub (Vc S C) (Vc S C) (Vc S C) _ A P} := by
    ext m
    rw [EspAf.mem_direc (S := S) (C := C), Submodule.mem_span_singleton, ← EspAf.linea_OE (S := S) (C := C) nA, ← dA,
      S.linea_dir C.hO (@HSub.hSub (Vc S C) (Vc S C) (Vc S C) _ A P).2
        (fun e => nA (Subtype.ext e.symm))]
  have t1 : o ≤ T o I ((P.1 ⊔ A.1) ⊓ I) := by
    rw [hT.induce le_rfl S.oI S.hI a a']; exact le_inf le_sup_right S.oI
  have t2 : T o I ((P.1 ⊔ A.1) ⊓ I) ≤ I := by
    rw [hT.induce le_rfl S.oI S.hI a a']; exact inf_le_right
  rw [← dD, ← S.mem_direc' C t1 t2 nD, orto a a', hdir]
  constructor
  · intro h n hn
    obtain ⟨k, rfl⟩ := Submodule.mem_span_singleton.1 hn
    rw [map_smul, LinearMap.smul_apply, h, smul_zero]
  · intro h
    exact h _ (Submodule.mem_span_singleton_self _)

/-- Una ventana de altura `≥ 3` tiene una cadena de tres pasos. -/
theorem cadena (S : EspAf o Ω I) : ∃ x y, o < x ∧ x < y ∧ y < Ω := by
  have oΩ : o ≤ Ω := S.oI.trans S.hI
  -- una cadena de tres pasos
  have a := S.alt
  have l1 : o < Ω := lt_of_le_of_ne oΩ fun e => by rw [e] at a; omega
  have paso : ∀ {j}, o ≤ j → j < Ω → ∃ q, j < q ∧ q ≤ Ω ∧ v q = v j + 1 := by
    intro j hj hjΩ
    obtain ⟨p, hP, hpΩ, hpj⟩ : ∃ p, Pto o p ∧ p ≤ Ω ∧ ¬ p ≤ j :=
      S.gen j hj hjΩ.le hjΩ.ne
    obtain ⟨u, -⟩ := sube_uno hj hP hpj
    exact ⟨j ⊔ p, lt_of_le_of_ne le_sup_left fun e => hpj (e ▸ le_sup_right), sup_le hjΩ.le hpΩ, u⟩
  obtain ⟨x, x1, x2, x3⟩ := paso le_rfl l1
  obtain ⟨y, y1, y2, y3⟩ := paso x1.le (lt_of_le_of_ne x2 fun e => by rw [e] at x3; omega)
  exact ⟨x, y, x1, y1, lt_of_le_of_ne y2 fun e => by rw [e] at y3; omega⟩

/-- **Congruencias compatibles en todo el modelo.** Sea un retículo valuado en el que toda ventana `[o, I]`,
sobre un fondo de cualquier nivel, es el retículo de subespacios de un `Kⁿ`, con ventanas de altura `≥ 3`, y sea
`K` pitagórico. Entonces hay una sola familia `T` de perpendicularidades, una para cada par `o ≤ I`, que se
inducen unas a otras, y para toda separación con AxO1 y AxO2 cada ventana `[o, Ω]` con hiperplano impropio
`I` tiene una igualdad métrica con III.1–III.5 cuyo dato es `T o I`. No se pide coherencia entre niveles. -/
theorem congruencias_compatibles (hp : Pitagorico K) (L : Loc K α)
    (alt : ∃ a x y b : α, a < x ∧ x < y ∧ y < b) :
    ∃ T : α → α → α → α, Compatible T ∧ (∀ o I, o ≤ I → Ortocompl o I (T o I)) ∧
      ∀ R : α → α → α → α → Prop, AxO1 R → AxO2 R → ∀ o Ω I, EspAf o Ω I →
        ∃ (seg : Carta.Pts o Ω I → Carta.Pts o Ω I → Carta.Pts o Ω I → Carta.Pts o Ω I → Prop)
          (ang : Carta.Pts o Ω I → Carta.Pts o Ω I → Carta.Pts o Ω I → Carta.Pts o Ω I → Carta.Pts o Ω I →
            Carta.Pts o Ω I → Prop),
          HilbertIIIE (EntreP R o Ω I) (PlP o Ω I) seg ang ∧
          ∀ A P D : Carta.Pts o Ω I, P ≠ A → P ≠ D →
            (PerpP R o Ω I ang A P D ↔ (P.1 ⊔ D.1) ⊓ I ≤ T o I ((P.1 ⊔ A.1) ⊓ I)) := by
  obtain ⟨T, hT, hE⟩ := compatibles hp L alt
  refine ⟨T, hT, fun o I h => ?_, fun R h1 h2 o Ω I S => ?_⟩
  · have E := hE o I h
    exact ⟨fun d a b => E.lo a b, fun d a b => E.hi a b, fun d a b => E.inv a b,
      fun d d' a b c => E.anti a b c, fun d a b => E.inf a b, fun d a b => E.sup a b⟩
  · have oΩ : o ≤ Ω := S.oI.trans S.hI
    refine igualdad_en_ventana S h1 h2 hT (hE o Ω oΩ) (cadena S)

/-- **Y al revés**: si una ventana admite igualdad métrica, `K` es conmutativo y pitagórico; con eso y la
hipótesis de las ventanas, la hay en todas y compatible. -/
theorem pitagorico_de_una (S : EspAf o Ω I) {R : α → α → α → α → Prop} (h1 : AxO1 R) (h2 : AxO2 R)
    (C : Carta.Coord o Ω I O E) (h : TieneIIIE (EntreP R o Ω I) (PlP o Ω I)) :
    (∀ s t : Kc S C, s * t = t * s) ∧ Pitagorico (Kc S C) :=
  (S.espacio_III C h1 h2).1 h

end CongruenciaGlobal
