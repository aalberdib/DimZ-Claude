import OrdenFondos.Planos
import OrdenFondos.LinK

/-!
# Por encima de un punto, el modelo entra en `Lin ℚ`

Se fija un punto `x`. A un objeto `h ∋ x` de la geometría le toca el subespacio `W x h ≤ ℚ³`
generado por las posiciones de sus puntos vistos desde `x`. El objeto `(h, q)` de `G.Fl × Lin ℚ` va a
`inm x (h, q)`: los vectores de `ℤ →₀ ℚ` cuyas coordenadas `0, 1, 2` están en `W x h` y cuyas demás
coordenadas, renumeradas, están en `q`.
-/

set_option linter.style.longLine false

namespace OrdenFondos.SinCoh

open Dimz.SinEnvolvente Dimz.SinEnvolvente.GeoBloques Dimz Dimz.Sato Orden OrdenFinal Resto
  Resto.Valuado Finsupp

/-! ## Renumeración: `ℤ →₀ ℚ ≅ ℚ³ × (ℤ →₀ ℚ)` -/

/-- Deja libres los índices `0, 1, 2`. -/
def tau (i : ℤ) : ℤ := if i < 0 then i else i + 3

theorem tau_inj : Function.Injective tau := by
  intro i j h; unfold tau at h; split_ifs at h <;> omega

/-- Coordenadas `0, 1, 2`. -/
def p1 : (ℤ →₀ ℚ) →ₗ[ℚ] V where
  toFun w := (w 0, w 1, w 2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Las demás coordenadas, renumeradas. -/
noncomputable def p2 : (ℤ →₀ ℚ) →ₗ[ℚ] (ℤ →₀ ℚ) := Finsupp.lcomapDomain tau tau_inj

theorem p2_apply (w : ℤ →₀ ℚ) (i : ℤ) : p2 w i = w (tau i) := rfl

/-- El vector con coordenadas dadas. -/
noncomputable def arma (a : V) (z : ℤ →₀ ℚ) : ℤ →₀ ℚ :=
  single 0 a.1 + single 1 a.2.1 + single 2 a.2.2 + mapDomain tau z

theorem tau_ne (i : ℤ) : tau i ≠ 0 ∧ tau i ≠ 1 ∧ tau i ≠ 2 := by
  unfold tau; split_ifs <;> omega

theorem p1_arma (a : V) (z : ℤ →₀ ℚ) : p1 (arma a z) = a := by
  have h0 : mapDomain tau z 0 = 0 := mapDomain_of_notMem_range _ _ fun ⟨i, hi⟩ => (tau_ne i).1 hi
  have h1 : mapDomain tau z 1 = 0 := mapDomain_of_notMem_range _ _ fun ⟨i, hi⟩ => (tau_ne i).2.1 hi
  have h2 : mapDomain tau z 2 = 0 := mapDomain_of_notMem_range _ _ fun ⟨i, hi⟩ => (tau_ne i).2.2 hi
  show ((arma a z) 0, (arma a z) 1, (arma a z) 2) = a
  simp [arma, h0, h1, h2]

theorem p2_arma (a : V) (z : ℤ →₀ ℚ) : p2 (arma a z) = z := by
  ext i
  obtain ⟨h0, h1, h2⟩ := tau_ne i
  rw [p2_apply]
  simp [arma, mapDomain_apply_of_injective tau_inj, h0.symm, h1.symm, h2.symm]

/-! ## La envoltura lineal de un objeto -/

namespace Local

variable {Pt : Type*} {L : Local Pt}

/-- Subespacio generado por las posiciones de los puntos de `h` vistos desde `x`. -/
def W (L : Local Pt) (x : Pt) (h : Set Pt) : Submodule ℚ V :=
  Submodule.span ℚ {a | ∃ u ∈ h, x ≠ u ∧ a = L.f x u}

theorem W_mono (x : Pt) {h k : Set Pt} (hk : h ⊆ k) : L.W x h ≤ L.W x k :=
  Submodule.span_mono fun _ ⟨u, hu, hx, e⟩ => ⟨u, hk hu, hx, e⟩

theorem mem_W {x u : Pt} {h : Set Pt} (hu : u ∈ h) (hx : x ≠ u) : L.f x u ∈ L.W x h :=
  Submodule.subset_span ⟨u, hu, hx, rfl⟩

theorem fne (hh : ∃ x y z : Pt, x ≠ y ∧ x ≠ z ∧ y ≠ z) {x u : Pt} (hx : x ≠ u) : L.f x u ≠ 0 := by
  obtain ⟨a, b, c, h1, h2, h3⟩ := hh
  obtain ⟨v, hv1, hv2⟩ : ∃ v, x ≠ v ∧ u ≠ v := by
    by_cases ha : x ≠ a ∧ u ≠ a
    · exact ⟨a, ha⟩
    by_cases hb : x ≠ b ∧ u ≠ b
    · exact ⟨b, hb⟩
    refine ⟨c, ?_, ?_⟩ <;> rintro rfl <;> grind
  exact ne_zero_left (L.ind hx hv1 hv2)

/-- Vectores del plano de `a, b`. -/
def plano (a b : V) : Submodule ℚ V where
  carrier := {w | dt a b w = 0}
  zero_mem' := by simp [dt]
  add_mem' := by
    intro c d hc hd
    have := dt_add_right a b c d 1
    rw [one_smul, one_mul, hc, hd, add_zero] at this
    exact this
  smul_mem' := by
    intro t c hc
    show dt a b (t • c) = 0
    rw [dt_smul_right, hc, mul_zero]

theorem rep {x u v a : Pt} (h1 : x ≠ u) (h2 : x ≠ v) (h3 : u ≠ v) (ha : a ∈ L.bl x u v) :
    ∃ s t, a ≠ s ∧ a ≠ t ∧ s ≠ t ∧ L.bl x u v = L.bl a s t := by
  by_cases hax : a = x
  · subst hax; exact ⟨u, v, h1, h2, h3, rfl⟩
  by_cases hau : a = u
  · subst hau; exact ⟨x, v, h1.symm, h3, h2, bl_base h1 h2 h3⟩
  exact ⟨x, u, hax, hau, h1, (bl_key h1 h2 h3 ha (bl_x _ _ _) (bl_u _ _ _) hax hau h1).symm⟩

variable {hh : ∃ x y z : Pt, x ≠ y ∧ x ≠ z ∧ y ≠ z}

/-- Las cuatro formas de un objeto que contiene a `x`. -/
theorem forma {x : Pt} (h : (L.geo hh).Fl) (hx : x ∈ h.1) : h.1 = {x} ∨ (∃ u, x ≠ u ∧ h.1 = {x, u}) ∨
    (∃ u v, x ≠ u ∧ x ≠ v ∧ u ≠ v ∧ h.1 = L.bl x u v) ∨ h.1 = Set.univ := by
  by_cases h3 : Tres h.1
  · rcases h.2.2 h3 with ⟨a, u, v, h1, h2, h3, e⟩ | e
    · rw [e] at hx
      obtain ⟨s, t, g1, g2, g3, e'⟩ := rep h1 h2 h3 hx
      exact Or.inr (Or.inr (Or.inl ⟨s, t, g1, g2, g3, e.trans e'⟩))
    · exact Or.inr (Or.inr (Or.inr e))
  by_cases h2 : ∃ u ∈ h.1, x ≠ u
  · obtain ⟨u, hu, hxu⟩ := h2
    refine Or.inr (Or.inl ⟨u, hxu, Set.Subset.antisymm (fun w hw => ?_) ?_⟩)
    · by_contra hc
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hc
      exact h3 ⟨x, u, w, hxu, Ne.symm hc.1, Ne.symm hc.2, hx, hu, hw⟩
    · rintro w (rfl | rfl)
      · exact hx
      · exact hu
  · push Not at h2
    exact Or.inl (Set.Subset.antisymm (fun w hw => (h2 w hw).symm) (Set.singleton_subset_iff.2 hx))

/-- **La envoltura lineal de `h` no contiene posiciones de puntos ajenos a `h`.** -/
theorem W_ex {x y : Pt} (h : (L.geo hh).Fl) (hx : x ∈ h.1) (hxy : x ≠ y)
    (hy : L.f x y ∈ L.W x h.1) : y ∈ h.1 := by
  rcases forma h hx with e | ⟨u, hxu, e⟩ | ⟨u, v, h1, h2, h3, e⟩ | e
  · exfalso
    have : L.W x h.1 ≤ ⊥ := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨u, hu, hxu, -⟩
      rw [e] at hu; exact absurd (Set.mem_singleton_iff.1 hu).symm hxu
    exact fne hh hxy ((Submodule.mem_bot ℚ).1 (this hy))
  · by_contra hyh
    have hyu : u ≠ y := fun e' => hyh (by rw [e]; exact Or.inr e'.symm)
    have : L.W x h.1 ≤ ℚ ∙ L.f x u := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨u', hu, hxu', rfl⟩
      rw [e] at hu
      rcases hu with hu | hu
      · exact absurd hu.symm hxu'
      · rw [Set.mem_singleton_iff.1 hu]; exact Submodule.mem_span_singleton_self _
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 (this hy)
    apply L.ind hxu hxy hyu
    rw [← ht, cr_smul_right, cr_self, smul_zero]
  · have : L.W x h.1 ≤ plano (L.f x u) (L.f x v) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨u', hu, hxu', rfl⟩
      rw [e] at hu
      exact hu.resolve_left hxu'.symm
    rw [e]; exact Or.inr (this hy)
  · rw [e]; trivial

/-- **Agregar el punto `y` a `h` agrega un solo vector, la posición de `y`.** -/
theorem W_sup {x y : Pt} (h : (L.geo hh).Fl) (hx : x ∈ h.1) (hy : y ∉ h.1) {w : V}
    (hw : w ∈ L.W x (h ⊔ (L.geo hh).pt y).1) : ∃ t : ℚ, w - t • L.f x y ∈ L.W x h.1 := by
  have hxy : x ≠ y := fun e => hy (e ▸ hx)
  let U : Submodule ℚ V := L.W x h.1 ⊔ ℚ ∙ L.f x y
  suffices H : w ∈ U by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 H
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hb
    exact ⟨t, by simpa using ha⟩
  have hyU : L.f x y ∈ U := Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  have huU : ∀ u ∈ h.1, x ≠ u → L.f x u ∈ U := fun u hu hxu =>
    Submodule.mem_sup_left (mem_W hu hxu)
  refine Submodule.span_le.2 ?_ hw
  rintro _ ⟨u', hu', hxu', rfl⟩
  have uno : ∀ z : Pt, ((L.geo hh).pt z).1 = {z} := fun _ => rfl
  rcases forma h hx with e | ⟨u, hxu, e⟩ | ⟨u, v, h1, h2, h3, e⟩ | e
  · have e' : h = (L.geo hh).pt x := Subtype.ext e
    rw [e', sup_pt_pt_val hxy] at hu'
    rcases hu' with hu | hu
    · exact absurd hu.symm hxu'
    · rw [Set.mem_singleton_iff.1 hu]; exact hyU
  · have e' : h = (L.geo hh).pt x ⊔ (L.geo hh).pt u := Subtype.ext (e.trans (sup_pt_pt_val hxu).symm)
    have hyu : u ≠ y := fun e' => hy (by rw [e]; exact Or.inr e'.symm)
    have huh : u ∈ h.1 := by rw [e]; exact Or.inr rfl
    rw [e', (L.geo hh).plano_eq hxu hxy hyu (bl_mem hh hxu hxy hyu) (bl_x _ _ _) (bl_u _ _ _)
      (bl_v _ _ _)] at hu'
    obtain ⟨s, t, hst⟩ := comb2 (L.ind hxu hxy hyu) (hu'.resolve_left hxu'.symm)
    rw [hst]
    exact U.add_mem (U.smul_mem _ (huU u huh hxu)) (U.smul_mem _ hyU)
  · have hd : dt (L.f x u) (L.f x v) (L.f x y) ≠ 0 := fun e' => hy (by rw [e]; exact Or.inr e')
    obtain ⟨r, s, t, hst⟩ := comb3 hd (L.f x u')
    rw [hst]
    refine U.add_mem (U.add_mem (U.smul_mem _ (huU u ?_ h1)) (U.smul_mem _ (huU v ?_ h2)))
      (U.smul_mem _ hyU)
    · rw [e]; exact bl_u _ _ _
    · rw [e]; exact bl_v _ _ _
  · exact absurd (by rw [e]; trivial) hy

end Local

/-! ## La inmersión -/

variable {Pt : Type*} {L : Local Pt} {hh : ∃ x y z : Pt, x ≠ y ∧ x ≠ z ∧ y ≠ z}

theorem conm_inm (A : Submodule ℚ V) (q : Lin ℚ) :
    Conm (A.comap p1 ⊓ q.1.comap p2) := by
  obtain ⟨a, b, hab, ha, hb⟩ := q.2
  refine ⟨min a 0, max b 0 + 3, by omega, ?_, ?_⟩
  · intro w hw
    have hz : ∀ i, min a 0 ≤ i → w i = 0 := fun i hi => apply_eq_zero_of_mem_S hw hi
    refine ⟨?_, ha ?_⟩
    · show p1 w ∈ A
      have : p1 w = 0 := by
        show (w 0, w 1, w 2) = 0
        rw [hz 0 (by omega), hz 1 (by omega), hz 2 (by omega)]; rfl
      rw [this]; exact A.zero_mem
    · refine (mem_supported ℚ _).2 fun i hi => ?_
      by_contra hc
      have hi' : a ≤ i := not_lt.1 hc
      refine (Finsupp.mem_support_iff.1 hi) ?_
      rw [p2_apply]
      exact hz _ (by unfold tau; split_ifs <;> omega)
  · rintro w ⟨-, hw⟩
    refine (mem_supported ℚ _).2 fun i hi => ?_
    by_contra hc
    have hi' : max b 0 + 3 ≤ i := not_lt.1 hc
    have h0 := apply_eq_zero_of_mem_S (hb hw) (show b ≤ i - 3 by omega)
    rw [p2_apply, show tau (i - 3) = i by unfold tau; split_ifs <;> omega] at h0
    exact Finsupp.mem_support_iff.1 hi h0

/-- La imagen de `(h, q)` en `Lin ℚ`, vista desde `x`. -/
noncomputable def inm (x : Pt) (X : (L.geo hh).Fl × Lin ℚ) : Lin ℚ :=
  ⟨(L.W x X.1.1).comap p1 ⊓ X.2.1.comap p2, conm_inm _ _⟩

theorem mem_inm {x : Pt} {X : (L.geo hh).Fl × Lin ℚ} {w : ℤ →₀ ℚ} :
    w ∈ (inm x X).1 ↔ p1 w ∈ L.W x X.1.1 ∧ p2 w ∈ X.2.1 := Iff.rfl

theorem arma_inm {x : Pt} {X : (L.geo hh).Fl × Lin ℚ} {a : V} {z : ℤ →₀ ℚ} :
    arma a z ∈ (inm x X).1 ↔ a ∈ L.W x X.1.1 ∧ z ∈ X.2.1 := by
  rw [mem_inm, p1_arma, p2_arma]

theorem inm_le {x : Pt} {X Y : (L.geo hh).Fl × Lin ℚ} (hY : x ∈ Y.1.1) :
    inm x X ≤ inm x Y ↔ X ≤ Y := by
  constructor
  · intro h
    refine ⟨fun u hu => ?_, fun z hz => ?_⟩
    · by_cases hxu : x = u
      · subst hxu; exact hY
      · have : arma (L.f x u) 0 ∈ (inm x X).1 := arma_inm.2 ⟨Local.mem_W hu hxu, X.2.1.zero_mem⟩
        exact Local.W_ex Y.1 hY hxu (arma_inm.1 (h this)).1
    · have : arma 0 z ∈ (inm x X).1 := arma_inm.2 ⟨Submodule.zero_mem _, hz⟩
      exact (arma_inm.1 (h this)).2
  · rintro ⟨h1, h2⟩ w ⟨hw1, hw2⟩
    exact ⟨Local.W_mono x h1 hw1, h2 hw2⟩

/-- Un solo vector nuevo sube el nivel en uno. -/
theorem sube_uno {X Y : Lin ℚ} (hXY : X ≤ Y) {e : ℤ →₀ ℚ} (he : e ∈ Y.1) (heX : e ∉ X.1)
    (h : ∀ w ∈ Y.1, ∃ t : ℚ, w - t • e ∈ X.1) : Pto X Y := by
  obtain ⟨Z, hZ, hZY, heZ⟩ := OK.pto_of_vec hXY he heX
  have : Y = Z := by
    refine le_antisymm (fun w hw => ?_) hZY
    obtain ⟨t, ht⟩ := h w hw
    have := Z.1.add_mem (hZ.1 ht) (Z.1.smul_mem t heZ)
    simpa using this
  rw [this]; exact hZ

/-- Dos puntos con un vector común fuera del fondo son iguales. -/
theorem pto_unico {o X Y : Lin ℚ} (hX : Pto o X) (hY : Pto o Y) {e : ℤ →₀ ℚ} (h1 : e ∈ X.1)
    (h2 : e ∈ Y.1) (h : e ∉ o.1) : X = Y :=
  Subtype.ext ((OK.pto_span hX h1 h).trans (OK.pto_span hY h2 h).symm)

/-- Un punto más en la geometría. -/
theorem pto_geo {x y : Pt} {h : (L.geo hh).Fl} (hx : x ∈ h.1) (hy : y ∉ h.1) (q : Lin ℚ) :
    Pto (inm x (h, q)) (inm x (h ⊔ (L.geo hh).pt y, q)) := by
  have hxy : x ≠ y := fun e => hy (e ▸ hx)
  have hx' : x ∈ (h ⊔ (L.geo hh).pt y).1 := (le_sup_left : h ≤ _) hx
  refine sube_uno ((inm_le (X := (h, q)) (Y := (h ⊔ (L.geo hh).pt y, q)) hx').2
    ⟨le_sup_left, le_rfl⟩) (e := arma (L.f x y) 0)
    (arma_inm.2 ⟨Local.mem_W (mem_sup_pt h y) hxy, q.1.zero_mem⟩)
    (fun h' => hy (Local.W_ex h hx hxy (arma_inm.1 h').1)) ?_
  rintro w ⟨hw1, hw2⟩
  obtain ⟨t, ht⟩ := Local.W_sup h hx hy hw1
  refine ⟨t, mem_inm.2 ⟨?_, ?_⟩⟩
  · rw [map_sub, map_smul, p1_arma]; exact ht
  · rw [map_sub, map_smul, p2_arma, smul_zero, sub_zero]; exact hw2

/-- Un punto más en `Lin ℚ`. -/
theorem pto_lin {x : Pt} {h : (L.geo hh).Fl} (hx : x ∈ h.1) {q q' : Lin ℚ} (hq : Pto q q') :
    Pto (inm x (h, q)) (inm x (h, q')) := by
  obtain ⟨z, hz, hzq⟩ := OK.rep_exists hq
  refine sube_uno ((inm_le (X := (h, q)) (Y := (h, q')) hx).2 ⟨le_rfl, hq.1⟩) (e := arma 0 z)
    (arma_inm.2 ⟨Submodule.zero_mem _, hz⟩) (fun h' => hzq (arma_inm.1 h').2) ?_
  rintro w ⟨hw1, hw2⟩
  obtain ⟨t, ht⟩ := OK.prop_rep hq hz hzq hw2
  refine ⟨t, mem_inm.2 ⟨?_, ?_⟩⟩
  · rw [map_sub, map_smul, p1_arma, smul_zero, sub_zero]; exact hw1
  · rw [map_sub, map_smul, p2_arma]; exact ht

end OrdenFondos.SinCoh
