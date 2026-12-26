import OrdenFondos.Sistema
import OrdenFondos.Planos
import FondosInternos.Witt

/-!
# Un giro de tres planos impide la coherencia entre niveles

Modelo: `M = G.Fl × Lin ℚ`, con `G` una geometría de bloques. `Giro G`: tres puntos `x, y, z`, un
punto `w` y tres ternas `p, s, t` tales que `x y pᵢ ~ x y sᵢ`, `y z sᵢ ~ y z tᵢ` y
`z x tᵢ ~ z x p_{i+1}` son coplanares. Una separación coherente se traslada de `x` a `y`, a `z` y de
nuevo a `x`, y vuelve con las tres `p` rotadas; eso contradice los axiomas de separación.

`giro_no_coherente`: **si `G` tiene un giro, ninguna relación con (O1) es coherente**, y falla con
fondos de cualquier nivel `n ∈ ℤ`.
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace OrdenFondos.SinCoh

open Orden OrdenFinal Resto Resto.Valuado Dimz Dimz.Conglomerado Dimz.EstructuraConglomerado
  Hilbert.Puente Dimz.SinEnvolvente Dimz.SinEnvolvente.GeoBloques Dimz.RedGraduada

set_option warn.classDefReducibility false in
attribute [local instance] EstructuraConglomerado.congSetoid

attribute [-instance] Quotient.instLE_mathlib Quotient.instPreorder

variable {Pt : Type*} (G : GeoBloques Pt)

/-- El modelo asociado a una geometría de bloques. -/
abbrev Mod := G.Fl × Sato.Lin ℚ

variable {G}

/-- El objeto máximo de `G`. -/
def todo (G : GeoBloques Pt) : G.Fl := ⟨Set.univ, G.flat_univ⟩

theorem rk_todo (G : GeoBloques Pt) : rk (todo G).1 = 4 := rk_univ

theorem mem_todo (x : Pt) : x ∈ (todo G).1 := Set.mem_univ x

theorem le_todo (h : G.Fl) : h ≤ todo G := fun _ _ => trivial

/-- La clase del objeto `(h, q)`. -/
noncomputable def cla (q : Sato.Lin ℚ) (h : G.Fl) : ClaseO (Mod G) := ⟦(h, q)⟧

theorem cla_le {q : Sato.Lin ℚ} {h k : G.Fl} : cla q h ≤ cla q k ↔ h ≤ k := by
  show ((h, q) : Mod G) ≤ᵤ (k, q) ↔ _
  rw [u_iff]; exact ⟨fun e => e.1, fun e => ⟨e, le_rfl⟩⟩

theorem cla_sup (q : Sato.Lin ℚ) (h k : G.Fl) : cla q h ⊔ cla q k = cla q (h ⊔ k) := by
  show (⟦(h, q)⟧ ⊔ ⟦(k, q)⟧ : ClaseO (Mod G)) = ⟦(h ⊔ k, q)⟧
  rw [mk_sup, arriba_eq']
  congr 1
  exact Prod.ext rfl (sup_idem q)

theorem cla_inj {q : Sato.Lin ℚ} {h k : G.Fl} (e : cla q h = cla q k) : h = k :=
  le_antisymm (cla_le.1 e.le) (cla_le.1 e.ge)

theorem cla_δ (q : Sato.Lin ℚ) (h : G.Fl) :
    Hilbert.EstructuraO.δ (cla q h) = rk h.1 + RedModular.δr q := rfl

/-- `(h, q)` visto sobre la cota `(pt x, q)`. -/
noncomputable def sob (q : Sato.Lin ℚ) (x : Pt) (h : G.Fl) (hx : x ∈ h.1) : Arriba (cla q (G.pt x)) :=
  ⟨cla q h, cla_le.2 (pt_le.2 hx)⟩

theorem sob_v (q : Sato.Lin ℚ) (x : Pt) (h : G.Fl) (hx : x ∈ h.1) :
    v (sob q x h hx) = rk h.1 + RedModular.δr q := by
  show Hilbert.EstructuraO.δ (cla q h) = _
  rfl

variable {S : ClaseO (Mod G) → ClaseO (Mod G) → ClaseO (Mod G) → ClaseO (Mod G) → Prop}

theorem mem_izq (a : G.Fl) (x : Pt) : x ∈ (G.pt x ⊔ a).1 := pt_le.1 le_sup_left

theorem rk_punto (x : Pt) : rk (G.pt x).1 = 1 := rk_pt x

/-- El punto `x ⊔ u` está en la recta `b` sobre el fondo `x`. -/
theorem en_recta (q : Sato.Lin ℚ) {x u : Pt} (hxu : x ≠ u) {b : G.Fl} (hx : x ∈ b.1)
    (hu : u ∈ b.1) : sob q x (G.pt x ⊔ G.pt u) (mem_izq _ _) ∈
      Ptos (sob q x (G.pt x) (pt_le.1 le_rfl)) (sob q x b hx) := by
  refine ⟨⟨cla_le.2 le_sup_left, ?_⟩, cla_le.2 (sup_le (pt_le.2 hx) (pt_le.2 hu))⟩
  rw [sob_v, sob_v, rk_recta hxu, rk_punto]; ring

/-- Coherencia al subir desde un solo fondo `o` a los puntos sobre `o`. -/
def CohFondo {α : Type*} [Lattice α] [Valuado α] (S : α → α → α → α → Prop) (o : α) : Prop :=
  ∀ P ℓ Z : α, Pla o P → Rec o ℓ → ℓ ≤ P → Pto o Z → Z ≤ P → ¬ Z ≤ ℓ →
    ∀ a b c d, SepEn S o ℓ a b c d → SepEn S Z P (Z ⊔ a) (Z ⊔ b) (Z ⊔ c) (Z ⊔ d)

theorem coherente_iff_fondo {α : Type*} [Lattice α] [Valuado α] {S : α → α → α → α → Prop} :
    Coherente S ↔ ∀ o, CohFondo S o := Iff.rfl

theorem cohFondo_iff {α : Type*} [Lattice α] [Valuado α] {S : α → α → α → α → Prop} {o P ℓ Z : α}
    (h1 : AxO1 S) (hc : CohFondo S o) (hP : Pla o P) (hℓ : Rec o ℓ) (hℓP : ℓ ≤ P) (hZ : Pto o Z)
    (hZP : Z ≤ P) (hZℓ : ¬ Z ≤ ℓ) {a b c d : α} (ha : a ∈ Ptos o ℓ) (hb : b ∈ Ptos o ℓ)
    (hc' : c ∈ Ptos o ℓ) (hd : d ∈ Ptos o ℓ) :
    SepEn S o ℓ a b c d ↔ SepEn S Z P (Z ⊔ a) (Z ⊔ b) (Z ⊔ c) (Z ⊔ d) :=
  ⟨hc P ℓ Z hP hℓ hℓP hZ hZP hZℓ a b c d,
    refleja (h1 o ℓ hℓ) (h1 Z P (rec_subir hP hZ hZP)) (fun X => Z ⊔ X)
      (fun h => hc P ℓ Z hP hℓ hℓP hZ hZP hZℓ _ _ _ _ h) ha hb hc' hd⟩

/-- Coherencia al subir desde los fondos de nivel `n` a los de nivel `n + 1`. -/
def CohNivel (S : ClaseO (Mod G) → ClaseO (Mod G) → ClaseO (Mod G) → ClaseO (Mod G) → Prop)
    (n : ℤ) : Prop :=
  ∀ (C : ClaseO (Mod G)) (o : Arriba C), Hilbert.EstructuraO.δ o.1 = n →
    CohFondo (enArr (L := C) S) o

/-- **Traslado**: la separación coherente de los puntos `x ⊔ uᵢ` de un plano `b ∌ y` es la de los
planos `y ⊔ x ⊔ uᵢ`. -/
theorem traslado (h1 : AxO1S S) (q : Sato.Lin ℚ)
    (hc : CohNivel S (1 + RedModular.δr q)) {x y : Pt} (hxy : x ≠ y)
    {b : G.Fl} (hb : b.1 ∈ G.B) (hx : x ∈ b.1) (hy : y ∉ b.1) {u₁ u₂ u₃ u₄ : Pt}
    (m₁ : u₁ ∈ b.1) (m₂ : u₂ ∈ b.1) (m₃ : u₃ ∈ b.1) (m₄ : u₄ ∈ b.1) (n₁ : x ≠ u₁) (n₂ : x ≠ u₂)
    (n₃ : x ≠ u₃) (n₄ : x ≠ u₄) :
    S (cla q (G.pt x ⊔ G.pt u₁)) (cla q (G.pt x ⊔ G.pt u₂)) (cla q (G.pt x ⊔ G.pt u₃))
        (cla q (G.pt x ⊔ G.pt u₄)) ↔
      S (cla q (G.pt y ⊔ G.pt x ⊔ G.pt u₁)) (cla q (G.pt y ⊔ G.pt x ⊔ G.pt u₂))
        (cla q (G.pt y ⊔ G.pt x ⊔ G.pt u₃)) (cla q (G.pt y ⊔ G.pt x ⊔ G.pt u₄)) := by
  set L := cla q (G.pt x) with hL
  set o := sob q x (G.pt x) (pt_le.1 le_rfl) with ho
  set ℓ := sob q x b hx with hℓ
  set P := sob q x (todo G) (mem_todo x) with hP
  have hxZ : x ∈ (G.pt y ⊔ G.pt x).1 := pt_le.1 le_sup_right
  set Z := sob q x (G.pt y ⊔ G.pt x) hxZ with hZ
  have r3 : rk b.1 = 3 := rk_tres (G.B_ne_univ hb) (G.tres_B hb)
  have pP : Pla o P := by
    refine ⟨cla_le.2 (le_todo _), ?_⟩
    rw [hP, ho, sob_v, sob_v, rk_todo, rk_punto]; ring
  have pℓ : Rec o ℓ := by
    refine ⟨cla_le.2 (pt_le.2 hx), ?_⟩
    rw [hℓ, ho, sob_v, sob_v, r3, rk_punto]; ring
  have pℓP : ℓ ≤ P := cla_le.2 (le_todo _)
  have pZ : Pto o Z := by
    refine ⟨cla_le.2 le_sup_right, ?_⟩
    rw [hZ, ho, sob_v, sob_v, rk_recta hxy.symm, rk_punto]; ring
  have pZP : Z ≤ P := cla_le.2 (le_todo _)
  have pZℓ : ¬ Z ≤ ℓ := fun h => hy (pt_le.1 (le_sup_left.trans (cla_le.1 h)))
  have e : ∀ u : Pt, (Z ⊔ sob q x (G.pt x ⊔ G.pt u) (mem_izq _ _)).1 =
      cla q (G.pt y ⊔ G.pt x ⊔ G.pt u) := by
    intro u
    rw [Arriba.coe_sup]
    show cla q (G.pt y ⊔ G.pt x) ⊔ cla q (G.pt x ⊔ G.pt u) = _
    rw [cla_sup]
    congr 1
    rw [← sup_assoc, sup_assoc (G.pt y) (G.pt x) (G.pt x), sup_idem]
  have k₁ := en_recta q n₁ hx m₁
  have k₂ := en_recta q n₂ hx m₂
  have k₃ := en_recta q n₃ hx m₃
  have k₄ := en_recta q n₄ hx m₄
  have key := cohFondo_iff (h1 L) (hc L o (by show Hilbert.EstructuraO.δ (cla q (G.pt x)) = _; rw [cla_δ, rk_punto])) pP pℓ pℓP pZ pZP pZℓ k₁ k₂ k₃ k₄
  have q' := fun {X} (hX : X ∈ Ptos o ℓ) => pto_subir pℓP pZ pZP pZℓ hX
  rw [← e u₁, ← e u₂, ← e u₃, ← e u₄]
  exact ⟨fun h => (key.1 ⟨h, k₁, k₂, k₃, k₄⟩).1,
    fun h => (key.2 ⟨h, q' k₁, q' k₂, q' k₃, q' k₄⟩).1⟩

/-- Tres planos que rotan una terna. -/
structure Giro (G : GeoBloques Pt) where
  x : Pt
  y : Pt
  z : Pt
  w : Pt
  p : Fin 3 → Pt
  s : Fin 3 → Pt
  t : Fin 3 → Pt
  bx : G.Fl
  bY : G.Fl
  bz : G.Fl
  hbx : bx.1 ∈ G.B
  hby : bY.1 ∈ G.B
  hbz : bz.1 ∈ G.B
  xy : x ≠ y
  yz : y ≠ z
  zx : z ≠ x
  inj : Function.Injective p
  pw : ∀ i, p i ≠ w
  xp : ∀ i, x ≠ p i
  ys : ∀ i, y ≠ s i
  zt : ∀ i, z ≠ t i
  xw : x ≠ w
  yw : y ≠ w
  zw : z ≠ w
  mx : x ∈ bx.1 ∧ w ∈ bx.1 ∧ ∀ i, p i ∈ bx.1
  my : y ∈ bY.1 ∧ w ∈ bY.1 ∧ ∀ i, s i ∈ bY.1
  mz : z ∈ bz.1 ∧ w ∈ bz.1 ∧ ∀ i, t i ∈ bz.1
  fx : y ∉ bx.1 ∧ z ∉ bx.1
  fy : z ∉ bY.1 ∧ x ∉ bY.1
  fz : x ∉ bz.1 ∧ y ∉ bz.1
  cxy : ∀ i, G.pt y ⊔ G.pt x ⊔ G.pt (p i) = G.pt x ⊔ G.pt y ⊔ G.pt (s i)
  cyz : ∀ i, G.pt z ⊔ G.pt y ⊔ G.pt (s i) = G.pt y ⊔ G.pt z ⊔ G.pt (t i)
  czx : ∀ i, G.pt x ⊔ G.pt z ⊔ G.pt (t i) = G.pt z ⊔ G.pt x ⊔ G.pt (p (i + 1))

/-- **El traslado por los tres planos rota la terna.** -/
theorem giro_rota (g : Giro G) (h1 : AxO1S S) (q : Sato.Lin ℚ)
    (hc : CohNivel S (1 + RedModular.δr q))
    (i j k : Fin 3) :
    S (cla q (G.pt g.x ⊔ G.pt (g.p i))) (cla q (G.pt g.x ⊔ G.pt (g.p j)))
        (cla q (G.pt g.x ⊔ G.pt (g.p k))) (cla q (G.pt g.x ⊔ G.pt g.w)) ↔
      S (cla q (G.pt g.x ⊔ G.pt (g.p (i + 1)))) (cla q (G.pt g.x ⊔ G.pt (g.p (j + 1))))
        (cla q (G.pt g.x ⊔ G.pt (g.p (k + 1)))) (cla q (G.pt g.x ⊔ G.pt g.w)) := by
  have X := fun (y : Pt) (hxy : g.x ≠ y) (hy : y ∉ g.bx.1) (i j k : Fin 3) =>
    traslado h1 q hc hxy g.hbx g.mx.1 hy (g.mx.2.2 i) (g.mx.2.2 j) (g.mx.2.2 k) g.mx.2.1
      (g.xp i) (g.xp j) (g.xp k) g.xw
  have Y := fun (y : Pt) (hxy : g.y ≠ y) (hy : y ∉ g.bY.1) (i j k : Fin 3) =>
    traslado h1 q hc hxy g.hby g.my.1 hy (g.my.2.2 i) (g.my.2.2 j) (g.my.2.2 k) g.my.2.1
      (g.ys i) (g.ys j) (g.ys k) g.yw
  have Z' := fun (y : Pt) (hxy : g.z ≠ y) (hy : y ∉ g.bz.1) (i j k : Fin 3) =>
    traslado h1 q hc hxy g.hbz g.mz.1 hy (g.mz.2.2 i) (g.mz.2.2 j) (g.mz.2.2 k) g.mz.2.1
      (g.zt i) (g.zt j) (g.zt k) g.zw
  rw [X g.y g.xy g.fx.1, g.cxy, g.cxy, g.cxy, sup_comm (G.pt g.y) (G.pt g.x),
    ← Y g.x g.xy.symm g.fy.2, Y g.z g.yz g.fy.1, g.cyz, g.cyz, g.cyz,
    sup_comm (G.pt g.z) (G.pt g.y), ← Z' g.y g.yz.symm g.fz.2, Z' g.x g.zx g.fz.1, g.czx, g.czx,
    g.czx, sup_comm (G.pt g.x) (G.pt g.z), ← X g.z g.zx.symm g.fx.2]

/-- **Con un giro, ninguna relación con (O1) es coherente al subir del nivel `n` al `n + 1`**,
para cada `n ∈ ℤ`. -/
theorem giro_no_nivel (g : Giro G) (h1 : AxO1S S) (n : ℤ) : ¬ CohNivel S n := by
  intro hc
  obtain ⟨q, hq⟩ := existe_nivel (Q := Sato.Lin ℚ) (n - 1)
  have R := giro_rota g h1 q (by rw [hq, add_sub_cancel]; exact hc)
  have r3 : rk g.bx.1 = 3 := rk_tres (G.B_ne_univ g.hbx) (G.tres_B g.hbx)
  have hrec : Rec (sob q g.x (G.pt g.x) (pt_le.1 le_rfl)) (sob q g.x g.bx g.mx.1) := by
    refine ⟨cla_le.2 (pt_le.2 g.mx.1), ?_⟩
    rw [sob_v, sob_v, r3, rk_punto]; ring
  have hS := h1 _ _ _ hrec
  have mp := fun i => en_recta q (g.xp i) g.mx.1 (g.mx.2.2 i)
  have mw := en_recta q g.xw g.mx.1 g.mx.2.1
  have ne : ∀ {u v : Pt}, g.x ≠ u → g.x ≠ v → u ≠ v →
      sob q g.x (G.pt g.x ⊔ G.pt u) (mem_izq _ _) ≠ sob q g.x (G.pt g.x ⊔ G.pt v) (mem_izq _ _) := by
    intro u v hu hv huv e
    have e' := cla_inj (congrArg Subtype.val e)
    have : u ∈ (G.pt g.x ⊔ G.pt v).1 := e' ▸ pt_le.1 le_sup_right
    rw [sup_pt_pt_val hv] at this
    rcases this with h | h
    · exact hu h.symm
    · exact huv h
  have np : ∀ {i j : Fin 3}, i ≠ j → g.p i ≠ g.p j := fun h e => h (g.inj e)
  have dp := fun {i j : Fin 3} (h : i ≠ j) => ne (g.xp i) (g.xp j) (np h)
  have dw := fun (i : Fin 3) => ne (g.xp i) g.xw (g.pw i)
  have R' : ∀ i j k : Fin 3, SepEn (enArr S) (sob q g.x (G.pt g.x) (pt_le.1 le_rfl))
      (sob q g.x g.bx g.mx.1) (sob q g.x (G.pt g.x ⊔ G.pt (g.p i)) (mem_izq _ _))
      (sob q g.x (G.pt g.x ⊔ G.pt (g.p j)) (mem_izq _ _))
      (sob q g.x (G.pt g.x ⊔ G.pt (g.p k)) (mem_izq _ _))
      (sob q g.x (G.pt g.x ⊔ G.pt g.w) (mem_izq _ _)) →
      SepEn (enArr S) (sob q g.x (G.pt g.x) (pt_le.1 le_rfl))
      (sob q g.x g.bx g.mx.1) (sob q g.x (G.pt g.x ⊔ G.pt (g.p (i + 1))) (mem_izq _ _))
      (sob q g.x (G.pt g.x ⊔ G.pt (g.p (j + 1))) (mem_izq _ _))
      (sob q g.x (G.pt g.x ⊔ G.pt (g.p (k + 1))) (mem_izq _ _))
      (sob q g.x (G.pt g.x ⊔ G.pt g.w) (mem_izq _ _)) := fun i j k h =>
    ⟨(R i j k).1 h.1, mp _, mp _, mp _, mw⟩
  rcases hS.tot (mp 0) (mp 1) (mp 2) mw (dp (by decide)) (dp (by decide)) (dw 0) (dp (by decide))
    (dw 1) (dw 2) with h | h | h
  · exact hS.excl (hS.simA h) (R' 0 1 2 h)
  · exact hS.excl (hS.simA (R' 0 2 1 h)) h
  · have h' := hS.simC h
    exact hS.excl (hS.simA h') (R' 1 2 0 h')

/-- **Con un giro, ninguna relación con (O1) es coherente entre niveles.** -/
theorem giro_no_coherente (g : Giro G) (h1 : AxO1S S) : ¬ CoherenteS S :=
  fun hc => giro_no_nivel g h1 0 fun C o _ => coherente_iff_fondo.1 (hc C) o

end OrdenFondos.SinCoh
