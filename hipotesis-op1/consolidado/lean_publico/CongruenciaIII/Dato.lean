import CongruenciaIII.Norma

/-!
# Qué se traduce al anillo y qué sigue siendo dato

Plano vectorial sobre un anillo de división ordenado `K`.

* `tieneIII_iff`: hay una congruencia con III.1–III.5 si y solo si `K` es conmutativo y pitagórico.
* `no_unica`, `no_invariante`: el anillo no dice **cuál** es la congruencia. Si hay una, hay otra
  distinta, y ninguna es invariante por todas las biyecciones lineales del plano.
* `perp_determina`: el dato que falta es exactamente la perpendicularidad: dos congruencias con las
  mismas perpendiculares son la misma.
-/

set_option linter.unusedSectionVars false

namespace Congruencia

variable {K : Type*} {V : Type*} [DivisionRing K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup V] [Module K V]

/-- Versión sobre un cuerpo: la congruencia del marco `e, f`. -/
theorem existe_III_cuerpo {K : Type*} {V : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [AddCommGroup V] [Module K V] (h2 : Plano2 K V)
    (hp : Pitagorico K) {e f : V} (h : Ind K e f) :
    ∃ (seg : V → V → V → V → Prop) (ang : V → V → V → V → V → V → Prop),
      HilbertIII (Ent K) seg ang ∧ Marco K seg ang e f := by
  obtain ⟨X, Y, c⟩ := existe_coo h2 h
  have xe : X e = 1 ∧ Y e = 0 := by simpa using c.eval 1 0
  have xf : X f = 0 ∧ Y f = 1 := by simpa using c.eval 0 1
  refine ⟨_, _, (c.transporte_iff h2).2 hp, ⟨h, h.neg_left, ?_⟩, ?_, ?_, ?_⟩
  · unfold angN cot pesc
    simp only [add_sub_cancel_left]
    rw [(c.neg e).1, (c.neg e).2, xe.1, xe.2, xf.1, xf.2]; simp
  · simpa using h.ne_left.symm
  · simpa using h.ne_right.symm
  · unfold segN norma
    simp only [add_sub_cancel_left]
    rw [xe.1, xe.2, xf.1, xf.2]; ring

/-- **Del anillo al grupo III**: sobre un anillo de división ordenado, conmutativo y pitagórico,
cada par de vectores independientes es marco ortonormal de una congruencia. -/
theorem existe_III (h2 : Plano2 K V) (hc : ∀ s t : K, s * t = t * s) (hp : Pitagorico K)
    {e f : V} (h : Ind K e f) :
    ∃ (seg : V → V → V → V → Prop) (ang : V → V → V → V → V → V → Prop),
      HilbertIII (Ent K) seg ang ∧ Marco K seg ang e f := by
  letI : Field K := { ‹DivisionRing K› with mul_comm := hc }
  exact existe_III_cuerpo h2 hp h

/-- Sobre un anillo ordenado conmutativo cualquiera hay congruencias con III.2–III.5. -/
theorem existe_sin_transporte (h2 : Plano2 K V) (hc : ∀ s t : K, s * t = t * s) :
    ∃ (seg : V → V → V → V → Prop) (ang : V → V → V → V → V → V → Prop),
      SinTransporte (Ent K) seg ang := by
  letI : Field K := { ‹DivisionRing K› with mul_comm := hc }
  obtain ⟨u, w, h⟩ := h2.1
  obtain ⟨X, Y, c⟩ := existe_coo (K := K) h2 h
  exact ⟨_, _, c.sin_transporte h2⟩

/-- **El grupo III en coordenadas.** -/
theorem tieneIII_iff (h2 : Plano2 K V) :
    TieneIII (Ent K (V := V)) ↔ (∀ s t : K, s * t = t * s) ∧ Pitagorico K := by
  constructor
  · rintro ⟨seg, ang, M⟩
    exact ⟨conmutativo M h2, pitagorico M h2⟩
  · rintro ⟨hc, hp⟩
    obtain ⟨u, w, h⟩ := h2.1
    obtain ⟨seg, ang, M, -⟩ := existe_III h2 hc hp h
    exact ⟨seg, ang, M⟩

section
variable {seg seg' : V → V → V → V → Prop} {ang ang' : V → V → V → V → V → V → Prop}

/-- **Ninguna congruencia es invariante por todas las biyecciones lineales**: por eso no se puede
definir desde la incidencia, el orden y los niveles. -/
theorem no_invariante (M : HilbertIII (Ent K) seg ang) (h2 : Plano2 K V) :
    ∃ g : V ≃ₗ[K] V, ∃ A B C D : V, A ≠ B ∧ C ≠ D ∧ seg A B C D ∧ ¬ seg (g A) (g B) (g C) (g D) := by
  obtain ⟨e, f, B⟩ := existe_marco M h2
  have hc := conmutativo M h2
  have hef := B.1.1
  obtain ⟨X, Y, c⟩ : ∃ X Y : V → K, ∀ v, v = X v • e + Y v • f := by
    choose X Y hXY using h2.2 e f hef
    exact ⟨X, Y, hXY⟩
  have ev : ∀ x y : K, X (x • e + y • f) = x ∧ Y (x • e + y • f) = y := fun x y => by
    have := hef.comb (c (x • e + y • f)); exact ⟨this.1.symm, this.2.symm⟩
  have add : ∀ u w, X (u + w) = X u + X w ∧ Y (u + w) = Y u + Y w := fun u w => by
    have : u + w = (X u + X w) • e + (Y u + Y w) • f := by
      conv_lhs => rw [c u, c w]
      simp only [add_smul]; abel
    rw [this]; exact ev _ _
  have sm : ∀ (k : K) u, X (k • u) = k * X u ∧ Y (k • u) = k * Y u := fun k u => by
    have : k • u = (k * X u) • e + (k * Y u) • f := by
      conv_lhs => rw [c u]
      simp only [smul_add, smul_smul]
    rw [this]; exact ev _ _
  have h22 : (2 : K) ≠ 0 := two_ne_zero
  let g : V ≃ₗ[K] V :=
    { toFun := fun v => X v • e + (Y v * 2) • f
      map_add' := fun u w => by
        rw [(add u w).1, (add u w).2, add_mul]; simp only [add_smul]; abel
      map_smul' := fun k u => by
        rw [(sm k u).1, (sm k u).2]; simp only [smul_add, smul_smul, mul_assoc, RingHom.id_apply]
      invFun := fun v => X v • e + (Y v * 2⁻¹) • f
      left_inv := fun v => by
        simp only [(ev _ _).1, (ev _ _).2, mul_assoc, mul_inv_cancel₀ h22, mul_one]; exact (c v).symm
      right_inv := fun v => by
        simp only [(ev _ _).1, (ev _ _).2, mul_assoc, inv_mul_cancel₀ h22, mul_one]; exact (c v).symm }
  have ge : g e = e := by
    show X e • e + (Y e * 2) • f = e
    have := ev 1 0; simp only [one_smul, zero_smul, add_zero] at this
    rw [this.1, this.2]; simp
  have gf : g f = (2 : K) • f := by
    show X f • e + (Y f * 2) • f = (2 : K) • f
    have := ev 0 1; simp only [one_smul, zero_smul, zero_add] at this
    rw [this.1, this.2]; simp
  have hl := B.2
  have he0 : (0 : V) ≠ e := hl.ne1.symm
  have hf0 : (0 : V) ≠ f := hl.ne2.symm
  refine ⟨g, 0, e, 0, f, he0, hf0, ?_, ?_⟩
  · have := hl.2.2; rwa [zero_add, zero_add] at this
  · rw [map_zero, ge, gf]
    intro h
    have h3 : LL seg e ((2 : K) • f) := by
      have := (LL_iff M h2 he0 (Ne.symm (smul_ne_zero h22 hl.ne2))).1 h
      simpa using this
    have := LL.unico M h2 two_pos (LL.trans M (LL.symm M hl) h3)
    exact (one_lt_two (α := K)).ne' this

/-- **El anillo no determina la congruencia**: si hay una, hay otra que compara distinto. -/
theorem no_unica (M : HilbertIII (Ent K) seg ang) (h2 : Plano2 K V) :
    ∃ (seg' : V → V → V → V → Prop) (ang' : V → V → V → V → V → V → Prop),
      HilbertIII (Ent K) seg' ang' ∧ ∃ A B C D : V, A ≠ B ∧ C ≠ D ∧ seg A B C D ∧
        ¬ seg' A B C D := by
  obtain ⟨e, f, B⟩ := existe_marco M h2
  have h22 : (2 : K) ≠ 0 := two_ne_zero
  obtain ⟨seg', ang', M', B'⟩ := existe_III h2 (conmutativo M h2) (pitagorico M h2)
    (B.1.1.smul_right h22)
  refine ⟨seg', ang', M', 0, e, 0, f, B.2.ne1.symm, B.2.ne2.symm, ?_, ?_⟩
  · have := B.2.2.2; rwa [zero_add, zero_add] at this
  · intro h
    have h3 : LL seg' e f := by
      have := (LL_iff M' h2 B.2.ne1.symm B.2.ne2.symm).1 h
      simpa using this
    have := LL.unico M' h2 two_pos (LL.trans M' (LL.symm M' h3) B'.2)
    exact (one_lt_two (α := K)).ne' this

/-- Un marco de `M` es marco de `M'` si `M'` tiene las perpendiculares de `M`. -/
theorem marco_comun (M : HilbertIII (Ent K) seg ang) (M' : HilbertIII (Ent K) seg' ang')
    (h2 : Plano2 K V) (hp : ∀ n m : V, Perp K ang n m → Perp K ang' n m) {e f : V}
    (B : Marco K seg ang e f) : Marco K seg' ang' e f := by
  refine ⟨hp _ _ B.1, ?_⟩
  have p := hp _ _ (perp_rombo M h2 B.2 B.1.1)
  have l := Perp.igual M' h2 p 1
  have e1 : e + f + (1 : K) • (e - f) = (2 : K) • e := by rw [one_smul, two_smul]; abel
  have e2 : e + f - (1 : K) • (e - f) = (2 : K) • f := by rw [one_smul, two_smul]; abel
  rw [e1, e2] at l
  have := LL.homot M' h2 l (inv_ne_zero (two_ne_zero (α := K)))
  rwa [smul_smul, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul, one_smul] at this

/-- **La perpendicularidad determina la congruencia**: dos congruencias con las mismas
perpendiculares comparan igual los segmentos y los ángulos. -/
theorem perp_determina (M : HilbertIII (Ent K) seg ang) (M' : HilbertIII (Ent K) seg' ang')
    (h2 : Plano2 K V) (hp : ∀ n m : V, Perp K ang n m → Perp K ang' n m) :
    (∀ {A B C D : V}, A ≠ B → C ≠ D → (seg A B C D ↔ seg' A B C D)) ∧
    ∀ {A O B A' O' B' : V}, O ≠ A → ¬ Col (Ent K) O A B → O' ≠ A' → ¬ Col (Ent K) O' A' B' →
      (ang A O B A' O' B' ↔ ang' A O B A' O' B') := by
  obtain ⟨e, f, B⟩ := existe_marco M h2
  have B' := marco_comun M M' h2 hp B
  have hc := conmutativo M h2
  letI : Field K := { ‹DivisionRing K› with mul_comm := hc }
  obtain ⟨X, Y, c⟩ := existe_coo (K := K) h2 B.1.1
  have r := representacion (K := K) M h2 B c
  have r' := representacion (K := K) M' h2 B' c
  exact ⟨fun h h' => (r.1 h h').trans (r'.1 h h').symm,
    fun a b c d => (r.2 a b c d).trans (r'.2 a b c d).symm⟩

/-- La perpendicularidad en coordenadas de un marco: `(x, y) ⟂ (x', y')` si y solo si
`x x' + y y' = 0`. -/
theorem perp_iff {K : Type*} {V : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [AddCommGroup V] [Module K V] {seg : V → V → V → V → Prop}
    {ang : V → V → V → V → V → V → Prop} (M : HilbertIII (Ent K) seg ang) (h2 : Plano2 K V)
    {e f : V} (B : Marco K seg ang e f) {X Y : V → K} (c : Coo e f X Y) {n m : V}
    (hi : Ind K n m) : Perp K ang n m ↔ pesc X Y n m = 0 := by
  have hr := (representacion M h2 B c).2 (A := 0 + n) (O := 0) (B := 0 + m) (A' := 0 + -n)
    (O' := 0) (B' := 0 + m) (ne_add hi.ne_left) ((nocol_iff hi.ne_left).2 hi)
    (ne_add hi.neg_left.ne_left) ((nocol_iff hi.neg_left.ne_left).2 hi.neg_left)
  have hd := abs_pos.2 (c.dete_ne.1 hi)
  have e1 : cot X Y (-n) m = - cot X Y n m := by
    unfold cot pesc dete
    rw [(c.neg n).1, (c.neg n).2, show -X n * Y m - -Y n * X m = -(X n * Y m - Y n * X m) by ring,
      abs_neg, ← neg_div]; congr 1; ring
  have e2 : cot X Y n m = 0 ↔ pesc X Y n m = 0 := by
    unfold cot; rw [div_eq_zero_iff]; exact or_iff_left hd.ne'
  rw [← e2]
  unfold angN at hr
  simp only [add_sub_cancel_left] at hr
  rw [e1] at hr
  constructor
  · intro h; have := hr.1 h.2.2; linarith
  · intro h; exact ⟨hi, hi.neg_left, hr.2 (by rw [h, neg_zero])⟩

end

/-! ## Ejemplos -/

/-- `K²` tiene dimensión 2; más en general, todo espacio con una base de dos vectores. -/
theorem plano2_de_base (b : Module.Basis (Fin 2) K V) : Plano2 K V := by
  have hfin : Module.finrank K V = 2 := by rw [Module.finrank_eq_card_basis b]; simp
  have li : ∀ {u w : V}, Ind K u w ↔ LinearIndependent K ![u, w] := by
    intro u w; rw [LinearIndependent.pair_iff]; rfl
  refine ⟨⟨b 0, b 1, li.2 ?_⟩, fun u w h v => ?_⟩
  · have := b.linearIndependent
    convert this using 1
    ext i; fin_cases i <;> rfl
  · haveI : Module.Finite K V := Module.Finite.of_basis b
    have hs := (li.1 h).span_eq_top_of_card_eq_finrank' (by simp [hfin])
    have : v ∈ Submodule.span K (Set.range ![u, w]) := hs ▸ Submodule.mem_top
    rw [Matrix.range_cons_cons_empty] at this
    obtain ⟨x, y, h⟩ := Submodule.mem_span_pair.1 this
    exact ⟨x, y, h.symm⟩

/-- En `ℚ²` **no hay ninguna congruencia** con III.1–III.5: `1 + 1` no es un cuadrado en `ℚ`. -/
theorem no_racional : ¬ TieneIII (Ent ℚ (V := Fin 2 → ℚ)) := by
  rw [tieneIII_iff (plano2_de_base (Pi.basisFun ℚ (Fin 2)))]
  rintro ⟨-, hp⟩
  obtain ⟨z, hz⟩ := hp 1 1
  have h : IsSquare (2 : ℚ) := ⟨z, by rw [← hz]; norm_num⟩
  exact (by norm_num : ¬ IsSquare (2 : ℚ)) h

theorem pitagorico_real : Pitagorico ℝ := fun x y =>
  ⟨√(x * x + y * y), (Real.mul_self_sqrt (add_nonneg (mul_self_nonneg x) (mul_self_nonneg y))).symm⟩

/-- En `ℝ²` sí hay. -/
theorem si_real : TieneIII (Ent ℝ (V := Fin 2 → ℝ)) :=
  (tieneIII_iff (plano2_de_base (Pi.basisFun ℝ (Fin 2)))).2 ⟨mul_comm, pitagorico_real⟩

end Congruencia
