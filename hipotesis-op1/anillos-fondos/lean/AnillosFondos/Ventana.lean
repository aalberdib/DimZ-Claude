import AnillosFondos.Unicidad
import EspacioKn.Total

/-!
# El anillo de una ventana: unicidad, subventanas, solapes y traslados

`Coord D N o Ω`: la ventana `[o, Ω]` es isomorfa, como conjunto ordenado, al retículo de subespacios
de `D^N`. Solo se usa el orden, así que vale sobre un fondo de cualquier nivel, también negativo, y
en cualquier orden parcial (no hace falta que haya ínfimos).

* `Coord.unico`: con `N ≥ 3`, el anillo `D` de la ventana es único salvo isomorfismo.
* `Coord.sub`: toda subventana tiene el mismo anillo.
* `solape`: dos ventanas cuya parte común contiene una ventana de altura ≥ 3 tienen el mismo anillo.
* `Coord.traslado`: `[a ⊓ b, a]` y `[b, a ⊔ b]` tienen el mismo anillo.
* `Coord.altura`: en un retículo valuado, la altura de cada subventana es su dimensión.
-/

namespace AnillosFondos

open Module Resto Resto.Valuado HilbertIIIV Orden

universe u

/-- La ventana `[o, Ω]` es el retículo de subespacios de `D^N`. -/
def Coord {P : Type*} [Preorder P] (D : Type*) [DivisionRing D] (N : ℕ) (o Ω : P) : Prop :=
  Nonempty (Set.Icc o Ω ≃o Submodule D (Fin N → D))

section Orden

variable {P : Type*} [PartialOrder P] {D D' : Type*} [DivisionRing D] [DivisionRing D']

theorem i3_base {N : ℕ} (h : 3 ≤ N) : ∃ x y z : Fin N → D, I3 D x y z := by
  let i : Fin N := ⟨0, by omega⟩
  let j : Fin N := ⟨1, by omega⟩
  let k : Fin N := ⟨2, by omega⟩
  have hij : i ≠ j := by simp [i, j]
  have hik : i ≠ k := by simp [i, k]
  have hjk : j ≠ k := by simp [j, k]
  refine ⟨Pi.single i 1, Pi.single j 1, Pi.single k 1, fun a b c e => ?_⟩
  have h1 := congrFun e i
  have h2 := congrFun e j
  have h3 := congrFun e k
  simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, Pi.single_eq_same, smul_eq_mul, mul_one,
    Pi.single_eq_of_ne hij, Pi.single_eq_of_ne hik, Pi.single_eq_of_ne hjk,
    Pi.single_eq_of_ne hij.symm, Pi.single_eq_of_ne hik.symm, Pi.single_eq_of_ne hjk.symm,
    mul_zero, add_zero, zero_add] at h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-- **El anillo de una ventana de altura ≥ 3 es único** salvo isomorfismo. -/
theorem Coord.unico {o Ω : P} {N N' : ℕ} (h : Coord D N o Ω) (h' : Coord D' N' o Ω)
    (hN : 3 ≤ N) : Nonempty (D ≃+* D') := by
  obtain ⟨e⟩ := h
  obtain ⟨e'⟩ := h'
  obtain ⟨x, y, z, hI⟩ := i3_base (D := D) hN
  exact anillo_de_orden (e.symm.trans e') hI

/-- Cambiar `D` por un anillo isomorfo. -/
theorem Coord.congr {o Ω : P} {N : ℕ} (f : D ≃+* D') (h : Coord D N o Ω) : Coord D' N o Ω := by
  obtain ⟨e⟩ := h
  have := RingHomInvPair.of_ringEquiv f
  have := RingHomInvPair.of_ringEquiv f.symm
  let g : (Fin N → D) ≃ₛₗ[(f : D →+* D')] (Fin N → D') :=
    { toFun := fun x i => f (x i)
      invFun := fun x i => f.symm (x i)
      map_add' := fun x y => by ext i; simp
      map_smul' := fun a x => by ext i; simp
      left_inv := fun x => by ext i; simp
      right_inv := fun x => by ext i; simp }
  exact ⟨e.trans (Submodule.orderIsoMapComap g)⟩

/-- Ventanas de subespacios: `[U, W]` es el retículo de subespacios de `W / U`. -/
theorem intervalo_cociente {V : Type*} [AddCommGroup V] [Module D V]
    {U W : Submodule D V} (h : U ≤ W) [FiniteDimensional D (W ⧸ U.comap W.subtype)] :
    Coord D (finrank D (W ⧸ U.comap W.subtype)) U W := by
  let U' : Submodule D W := U.comap W.subtype
  have e1 : Submodule D (W ⧸ U') ≃o Set.Ici U' := Submodule.comapMkQRelIso U'
  let e2 : Set.Ici U' ≃o Set.Icc U W :=
    { toFun := fun S => ⟨S.1.map W.subtype, by
          have h1 := Submodule.map_mono (f := W.subtype) S.2
          rwa [Submodule.map_comap_subtype, inf_eq_right.2 h] at h1, Submodule.map_subtype_le _ _⟩
      invFun := fun S => ⟨S.1.comap W.subtype, Submodule.comap_mono S.2.1⟩
      left_inv := fun S => Subtype.ext (Submodule.comap_map_eq_of_injective W.injective_subtype _)
      right_inv := fun S => Subtype.ext (by
        show (S.1.comap W.subtype).map W.subtype = S.1
        rw [Submodule.map_comap_subtype, inf_eq_right.2 S.2.2])
      map_rel_iff' := fun {S T} => Submodule.map_le_map_iff_of_injective W.injective_subtype _ _ }
  refine ⟨(e1.trans e2).symm.trans (Submodule.orderIsoMapComap (LinearEquiv.ofFinrankEq _ _ ?_))⟩
  rw [finrank_fin_fun]

theorem intervalo_sub {V : Type*} [AddCommGroup V] [Module D V] [FiniteDimensional D V]
    {U W : Submodule D V} (h : U ≤ W) :
    ∃ M : ℕ, finrank D U + M = finrank D W ∧ Coord D M U W := by
  have hd := Submodule.finrank_quotient_add_finrank (U.comap W.subtype)
  have hU : finrank D (U.comap W.subtype) = finrank D U :=
    (Submodule.comapSubtypeEquivOfLe h).finrank_eq
  exact ⟨_, by omega, intervalo_cociente h⟩

/-- Un isomorfismo de orden restringido a una subventana. -/
def restringe {Q : Type*} [PartialOrder Q] {o Ω : P} (e : Set.Icc o Ω ≃o Q) {a b : P}
    (ha : o ≤ a) (hab : a ≤ b) (hb : b ≤ Ω) :
    Set.Icc a b ≃o Set.Icc (e ⟨a, ha, hab.trans hb⟩) (e ⟨b, ha.trans hab, hb⟩) where
  toFun x := ⟨e ⟨x.1, ha.trans x.2.1, x.2.2.trans hb⟩, e.monotone x.2.1, e.monotone x.2.2⟩
  invFun y := ⟨(e.symm y.1).1, e.le_symm_apply.2 y.2.1, e.symm_apply_le.2 y.2.2⟩
  left_inv x := Subtype.ext (by simp)
  right_inv y := Subtype.ext (by simp)
  map_rel_iff' := by
    intro x y
    show e _ ≤ e _ ↔ _
    rw [e.le_iff_le]; rfl

theorem Coord.trans_iso {Q : Type*} [PartialOrder Q] {o Ω : P} {a b : Q} {N : ℕ}
    (e : Set.Icc o Ω ≃o Set.Icc a b) (h : Coord D N a b) : Coord D N o Ω :=
  h.map e.trans

/-- **Subventanas**: `[a, b] ⊆ [o, Ω]` tiene el mismo anillo. -/
theorem Coord.sub {o Ω a b : P} {N : ℕ} (h : Coord D N o Ω) (ha : o ≤ a) (hab : a ≤ b)
    (hb : b ≤ Ω) : ∃ M : ℕ, Coord D M a b := by
  obtain ⟨e⟩ := h
  obtain ⟨M, -, hc⟩ := intervalo_sub (e.monotone (show (⟨a, ha, hab.trans hb⟩ : Set.Icc o Ω) ≤
    ⟨b, ha.trans hab, hb⟩ from hab))
  exact ⟨M, hc.trans_iso (restringe e ha hab hb)⟩

/-- Una cadena `a < x < y < b` obliga a que la dimensión sea ≥ 3. -/
theorem Coord.alto {a b x y : P} {M : ℕ} (h : Coord D M a b) (h1 : a < x) (h2 : x < y)
    (h3 : y < b) : 3 ≤ M := by
  obtain ⟨e⟩ := h
  let A : Set.Icc a b := ⟨a, le_rfl, (h1.trans (h2.trans h3)).le⟩
  let X : Set.Icc a b := ⟨x, h1.le, (h2.trans h3).le⟩
  let Y : Set.Icc a b := ⟨y, (h1.trans h2).le, h3.le⟩
  let B : Set.Icc a b := ⟨b, (h1.trans (h2.trans h3)).le, le_rfl⟩
  have e1 := Submodule.finrank_lt_finrank_of_lt (e.strictMono (show A < X from h1))
  have e2 := Submodule.finrank_lt_finrank_of_lt (e.strictMono (show X < Y from h2))
  have e3 := Submodule.finrank_lt_finrank_of_lt (e.strictMono (show Y < B from h3))
  have e4 := Submodule.finrank_le (e B)
  rw [finrank_fin_fun] at e4
  omega

/-- Con dimensión ≥ 3 hay una cadena `o < x < y < Ω`. -/
theorem Coord.cadena {o Ω : P} {N : ℕ} (h : Coord D N o Ω) (hN : 3 ≤ N) :
    ∃ x y, o < x ∧ x < y ∧ y < Ω := by
  obtain ⟨e⟩ := h
  obtain ⟨x, y, z, hI⟩ := i3_base (D := D) hN
  have hoΩ : o ≤ Ω := (e.symm ⊥).2.1.trans (e.symm ⊥).2.2
  have l1 : (⊥ : Submodule D (Fin N → D)) < D ∙ x := bot_lt_iff_ne_bot.2 (by simpa using hI.nx)
  have l2 : (D ∙ x) < (D ∙ x) ⊔ (D ∙ y) := by
    refine lt_of_le_of_ne le_sup_left fun E => ?_
    have : y ∈ (D ∙ x) := E ▸ (le_sup_right : (D ∙ y) ≤ (D ∙ x) ⊔ (D ∙ y))
      (Submodule.mem_span_singleton_self y)
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 this
    have := (hI a (-1) 0 (by rw [ha]; simp)).2.1
    exact one_ne_zero (neg_eq_zero.1 this)
  have l3 : (D ∙ x) ⊔ (D ∙ y) < ⊤ := by
    refine lt_top_iff_ne_top.2 fun E => ?_
    obtain ⟨a, b, ha⟩ := mem2.1 (E ▸ Submodule.mem_top : z ∈ (D ∙ x) ⊔ (D ∙ y))
    have := (hI a b (-1) (by rw [ha]; simp)).2.2
    exact one_ne_zero (neg_eq_zero.1 this)
  have hb : e.symm ⊥ = ⟨o, le_rfl, hoΩ⟩ :=
    le_antisymm (e.symm_apply_le.2 bot_le) (e.symm ⊥).2.1
  have ht : e.symm ⊤ = ⟨Ω, hoΩ, le_rfl⟩ :=
    le_antisymm (e.symm ⊤).2.2 (e.le_symm_apply.2 le_top)
  have m1 := e.symm.strictMono l1
  have m2 := e.symm.strictMono l2
  have m3 := e.symm.strictMono l3
  rw [hb] at m1
  rw [ht] at m3
  exact ⟨_, _, m1, m2, m3⟩

/-- **Solape de altura ≥ 3.** Si dos ventanas contienen una misma ventana `[a, b]` con
`a < x < y < b`, sus anillos son isomorfos. -/
theorem solape {o₁ Ω₁ o₂ Ω₂ a b x y : P} {N₁ N₂ : ℕ} (h₁ : Coord D N₁ o₁ Ω₁)
    (h₂ : Coord D' N₂ o₂ Ω₂) (ha₁ : o₁ ≤ a) (ha₂ : o₂ ≤ a) (hb₁ : b ≤ Ω₁) (hb₂ : b ≤ Ω₂)
    (hx : a < x) (hxy : x < y) (hy : y < b) : Nonempty (D ≃+* D') := by
  have hab := (hx.trans (hxy.trans hy)).le
  obtain ⟨M₁, c₁⟩ := h₁.sub ha₁ hab hb₁
  obtain ⟨M₂, c₂⟩ := h₂.sub ha₂ hab hb₂
  exact c₁.unico c₂ (c₁.alto hx hxy hy)

end Orden

section Reticulo

variable {α : Type u} [Lattice α] [Valuado α] {D : Type u} [DivisionRing D]

/-- **Traslado** (isomorfismo de Dedekind): `[a ⊓ b, a]` y `[b, a ⊔ b]` tienen el mismo anillo. -/
theorem Coord.traslado {a b : α} {N : ℕ} : Coord D N (a ⊓ b) a ↔ Coord D N b (a ⊔ b) :=
  ⟨.trans_iso (infIccOrderIsoIccSup a b).symm, .trans_iso (infIccOrderIsoIccSup a b)⟩

/-- Subventanas con su altura: en una ventana de altura `N` coordenada por `D^N`, la ventana
`[a, b]` está coordenada por `D^M` con `M` su altura. -/
theorem Coord.altura {o Ω a b : α} {N : ℕ} (h : Coord D N o Ω) (hN : v Ω = v o + N) (ha : o ≤ a)
    (hab : a ≤ b) (hb : b ≤ Ω) : ∃ M : ℕ, v b = v a + M ∧ Coord D M a b := by
  obtain ⟨e⟩ := h
  obtain ⟨M, hM, hc⟩ := intervalo_sub (e.monotone (show (⟨a, ha, hab.trans hb⟩ : Set.Icc o Ω) ≤
    ⟨b, ha.trans hab, hb⟩ from hab))
  have h1 := nivel_dim e (ha.trans (hab.trans hb)) (by rw [finrank_fin_fun]; exact hN)
  have h2 := h1 (e ⟨a, ha, hab.trans hb⟩)
  have h3 := h1 (e ⟨b, ha.trans hab, hb⟩)
  rw [e.symm_apply_apply] at h2 h3
  simp only at h2 h3
  exact ⟨M, by omega, hc.trans_iso (restringe e ha hab hb)⟩

/-- Si entre dos objetos los niveles suben de a uno, la dimensión es la altura. -/
theorem Coord.altura_eq {o Ω : α} {N : ℕ} (h : Coord D N o Ω)
    (paso : ∀ a b : α, a ≤ b → v a < v b → ∃ c, a ≤ c ∧ c ≤ b ∧ v c = v a + 1) :
    v Ω = v o + N := by
  obtain ⟨e⟩ := h
  have hoΩ : o ≤ Ω := (e.symm ⊥).2.1.trans (e.symm ⊥).2.2
  have hb : e.symm ⊥ = ⟨o, le_rfl, hoΩ⟩ :=
    le_antisymm (e.symm_apply_le.2 bot_le) (e.symm ⊥).2.1
  have ht : e.symm ⊤ = ⟨Ω, hoΩ, le_rfl⟩ :=
    le_antisymm (e.symm ⊤).2.2 (e.le_symm_apply.2 le_top)
  have h1 := nivel_cota e N ⊥ ⊤ bot_le (by rw [finrank_bot, finrank_top, finrank_fin_fun, zero_add])
  rw [hb, ht] at h1
  have key : ∀ n : ℕ, ∀ x : Set.Icc o Ω, v Ω = v x.1 + n → finrank D (e x) + n ≤ N := by
    intro n
    induction n with
    | zero =>
      intro x _
      have := Submodule.finrank_le (e x)
      rwa [finrank_fin_fun] at this
    | succ n ih =>
      intro x hx
      push_cast at hx
      obtain ⟨c, c1, c2, c3⟩ := paso x.1 Ω x.2.2 (by omega)
      have hlt : x < ⟨c, x.2.1.trans c1, c2⟩ :=
        lt_of_le_of_ne c1 fun E => by
          have E2 : x.1 = c := congrArg Subtype.val E
          rw [← E2] at c3; omega
      have := Submodule.finrank_lt_finrank_of_lt (e.strictMono hlt)
      have := ih ⟨c, x.2.1.trans c1, c2⟩ (by simp only; omega)
      omega
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 (v_mono hoΩ))
  have := key n ⟨o, le_rfl, hoΩ⟩ (by simp only; omega)
  simp only at h1
  omega

/-- Una ventana coordenada con su altura es generada y tiene tres puntos por recta. -/
theorem Coord.generada {o Ω : α} {N : ℕ} (h : Coord D N o Ω) (hN : v Ω = v o + N) :
    Generada o Ω ∧ TresPuntos o Ω := by
  obtain ⟨e⟩ := h
  exact ventana_de_subespacios e ((e.symm ⊥).2.1.trans (e.symm ⊥).2.2)
    (by rw [finrank_fin_fun]; exact hN)

/-- Recíproco (Veblen–Young): generada, tres puntos por recta y altura `N ≥ 4`. -/
theorem coord_de_ventana {o Ω : α} (hoΩ : o ≤ Ω) {N : ℕ}
    (h4 : 4 ≤ N) (hN : v Ω = v o + N) (hg : Generada o Ω) (h3 : TresPuntos o Ω) :
    ∃ (K : Type u) (_ : DivisionRing K), Coord K N o Ω :=
  (veblen_young hoΩ h4 hN).1 ⟨hg, h3⟩

end Reticulo

end AnillosFondos
