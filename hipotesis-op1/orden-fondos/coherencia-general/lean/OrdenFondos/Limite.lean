import OrdenFondos.Inicial

/-!
# El límite: una geometría numerable donde cada punto ve un plano proyectivo racional completo

`Local Pt`: posiciones `f x u ∈ ℚ³` con `ind`, `sim` y `denso` (toda dirección se ve ocupada).
`existe_local`: existe una que contiene a los 13 puntos iniciales con sus posiciones.
-/

namespace OrdenFondos.SinCoh

/-- Geometría en la que, desde cada punto, los demás forman el plano proyectivo sobre `ℚ`. -/
structure Local (Pt : Type*) where
  f : Pt → Pt → V
  ind : ∀ {x u v : Pt}, x ≠ u → x ≠ v → u ≠ v → cr (f x u) (f x v) ≠ 0
  sim : ∀ {x u v w : Pt}, x ≠ u → x ≠ v → x ≠ w → u ≠ v → u ≠ w → v ≠ w →
    dt (f x u) (f x v) (f x w) = 0 → dt (f u x) (f u v) (f u w) = 0
  denso : ∀ (x : Pt) (p : V), p ≠ 0 → ∃ u, x ≠ u ∧ ∃ c : ℚ, c ≠ 0 ∧ f x u = c • p

/-- Una etapa: se atiende el pedido «punto en la dirección `p` vista desde `x`». -/
theorem etapa (E : Est) (o : Option (ℕ × V)) : ∃ E' : Est, E.N ≤ E'.N ∧
    (∀ a < E.N, ∀ b < E.N, E'.f a b = E.f a b) ∧
    ∀ x p, o = some (x, p) → x < E.N → p ≠ 0 →
      ∃ u < E'.N, u ≠ x ∧ ∃ c : ℚ, c ≠ 0 ∧ E'.f x u = c • p := by
  classical
  rcases o with _ | ⟨x, p⟩
  · exact ⟨E, le_rfl, fun _ _ _ _ => rfl, fun _ _ h => by simp at h⟩
  by_cases hx : x < E.N
  swap
  · refine ⟨E, le_rfl, fun _ _ _ _ => rfl, fun x' p' h hx' => ?_⟩
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    exact absurd (h.1 ▸ hx') hx
  by_cases hp : ∀ u < E.N, u ≠ x → cr (E.f x u) p ≠ 0
  · obtain ⟨E', hN, hf, hw⟩ := E.paso hx hp
    refine ⟨E', by omega, hf, fun x' p' h _ _ => ?_⟩
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨E.N, by omega, by omega, 1, one_ne_zero, by rw [hw, one_smul]⟩
  · push Not at hp
    obtain ⟨u, hu, hux, hc⟩ := hp
    refine ⟨E, le_rfl, fun _ _ _ _ => rfl, fun x' p' h _ hp0 => ?_⟩
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨t, ht⟩ := smul_of_cr (E.fne hx hu hux.symm) hc
    have ht0 : t ≠ 0 := by rintro rfl; exact hp0 (by rw [ht, zero_smul])
    exact ⟨u, hu, hux, t⁻¹, inv_ne_zero ht0, by rw [ht, smul_smul, inv_mul_cancel₀ ht0, one_smul]⟩

/-- La sucesión de etapas; la etapa `n` atiende el pedido de código `(unpair n).1`. -/
noncomputable def suc : ℕ → Est
  | 0 => ini
  | n + 1 => (etapa (suc n) (Encodable.decode n.unpair.1)).choose

theorem suc_spec (n : ℕ) : (suc n).N ≤ (suc (n + 1)).N ∧
    (∀ a < (suc n).N, ∀ b < (suc n).N, (suc (n + 1)).f a b = (suc n).f a b) ∧
    ∀ x p, (Encodable.decode n.unpair.1 : Option (ℕ × V)) = some (x, p) → x < (suc n).N → p ≠ 0 →
      ∃ u < (suc (n + 1)).N, u ≠ x ∧ ∃ c : ℚ, c ≠ 0 ∧ (suc (n + 1)).f x u = c • p :=
  (etapa (suc n) (Encodable.decode n.unpair.1)).choose_spec

theorem suc_mono {n m : ℕ} (h : n ≤ m) : (suc n).N ≤ (suc m).N ∧
    ∀ a < (suc n).N, ∀ b < (suc n).N, (suc m).f a b = (suc n).f a b := by
  induction m, h using Nat.le_induction with
  | base => exact ⟨le_rfl, fun _ _ _ _ => rfl⟩
  | succ m _ ih =>
    obtain ⟨h1, h2, -⟩ := suc_spec m
    exact ⟨ih.1.trans h1, fun a ha b hb => by
      rw [h2 a (ha.trans_le ih.1) b (hb.trans_le ih.1), ih.2 a ha b hb]⟩

/-- Los puntos: los que aparecen en alguna etapa. -/
def Pts : Type := {n : ℕ // ∃ k, n < (suc k).N}

/-- Etapa en la que ya está el punto. -/
noncomputable def et (a : Pts) : ℕ := a.2.choose

theorem et_spec (a : Pts) : a.1 < (suc (et a)).N := a.2.choose_spec

/-- Posición en el límite. -/
noncomputable def F (a b : Pts) : V := (suc (max (et a) (et b))).f a.1 b.1

theorem F_eq (a b : Pts) {k : ℕ} (ha : a.1 < (suc k).N) (hb : b.1 < (suc k).N) :
    F a b = (suc k).f a.1 b.1 := by
  set m := max (et a) (et b) with hm
  have ha' : a.1 < (suc m).N := (et_spec a).trans_le (suc_mono (le_max_left _ _)).1
  have hb' : b.1 < (suc m).N := (et_spec b).trans_le (suc_mono (le_max_right _ _)).1
  show (suc m).f a.1 b.1 = _
  rcases le_total m k with h | h
  · exact ((suc_mono h).2 _ ha' _ hb').symm
  · exact (suc_mono h).2 _ ha _ hb

/-- La geometría límite. -/
noncomputable def lim : Local Pts where
  f := F
  ind := by
    intro x u v h1 h2 h3
    set k := max (et x) (max (et u) (et v)) with hk
    have hx : x.1 < (suc k).N := (et_spec x).trans_le (suc_mono (by omega)).1
    have hu : u.1 < (suc k).N := (et_spec u).trans_le (suc_mono (by omega)).1
    have hv : v.1 < (suc k).N := (et_spec v).trans_le (suc_mono (by omega)).1
    have n : ∀ {a b : Pts}, a ≠ b → a.1 ≠ b.1 := fun h e => h (Subtype.ext e)
    rw [F_eq x u hx hu, F_eq x v hx hv]
    exact (suc k).ind _ hx _ hu _ hv (n h1) (n h2) (n h3)
  sim := by
    intro x u v w h1 h2 h3 h4 h5 h6
    set k := max (et x) (max (et u) (max (et v) (et w))) with hk
    have hx : x.1 < (suc k).N := (et_spec x).trans_le (suc_mono (by omega)).1
    have hu : u.1 < (suc k).N := (et_spec u).trans_le (suc_mono (by omega)).1
    have hv : v.1 < (suc k).N := (et_spec v).trans_le (suc_mono (by omega)).1
    have hw : w.1 < (suc k).N := (et_spec w).trans_le (suc_mono (by omega)).1
    have n : ∀ {a b : Pts}, a ≠ b → a.1 ≠ b.1 := fun h e => h (Subtype.ext e)
    rw [F_eq x u hx hu, F_eq x v hx hv, F_eq x w hx hw, F_eq u x hu hx, F_eq u v hu hv,
      F_eq u w hu hw]
    exact (suc k).sim _ hx _ hu _ hv _ hw (n h1) (n h2) (n h3) (n h4) (n h5) (n h6)
  denso := by
    intro x p hp
    set n := Nat.pair (Encodable.encode ((x.1, p) : ℕ × V)) (et x) with hn
    have hen : et x ≤ n := Nat.right_le_pair _ _
    have hx : x.1 < (suc n).N := (et_spec x).trans_le (suc_mono hen).1
    obtain ⟨h1, -, h3⟩ := suc_spec n
    obtain ⟨u, hu, hux, c, hc, hf⟩ := h3 x.1 p (by rw [hn, Nat.unpair_pair]; simp) hx hp
    refine ⟨⟨u, _, hu⟩, fun e => hux (congrArg Subtype.val e).symm, c, hc, ?_⟩
    rw [F_eq x ⟨u, _, hu⟩ (hx.trans_le h1) hu]; exact hf

/-- Los 13 puntos iniciales. -/
def pi (i : Fin 13) : Pts := ⟨i.1, 0, i.2⟩

theorem pi_inj {i j : Fin 13} (h : pi i = pi j) : i = j := Fin.ext (congrArg Subtype.val h)

theorem lim_pi (i j : Fin 13) : lim.f (pi i) (pi j) = aQ (ent i j) :=
  F_eq (pi i) (pi j) (k := 0) i.2 j.2

end OrdenFondos.SinCoh
