import OrdenFondos.Vec

/-!
# Extensión libre de una geometría finita por un punto

`Est`: `N` puntos y, para cada par, la posición `f x u ∈ ℚ³` de `u` visto desde `x`, con
* `ind`: dos puntos vistos desde un tercero tienen posiciones no proporcionales;
* `sim`: la coplanaridad de cuatro puntos no depende de desde cuál se mire.

`paso`: si la dirección `p` está libre vista desde `x`, se agrega un punto en esa dirección. Los
únicos planos que pasan por el punto nuevo son los que contienen también a `x`, más los de tres
puntos.
-/

namespace OrdenFondos.SinCoh

open Filter

/-! ## Valores genéricos -/

theorem gen_poly {q : Polynomial ℚ} (h : q ≠ 0) : ∀ᶠ t : ℚ in cofinite, q.eval t ≠ 0 := by
  have : {t : ℚ | ¬ q.eval t ≠ 0} ⊆ (q.roots.toFinset : Set ℚ) := by
    intro t ht
    simp only [Set.mem_ofPred_eq, not_not] at ht
    simp [h, ht]
  exact (Finset.finite_toSet _).subset this

theorem gen_lin {a b : ℚ} (h : ¬ (a = 0 ∧ b = 0)) : ∀ᶠ t : ℚ in cofinite, a + t * b ≠ 0 := by
  have hq : (Polynomial.C a + Polynomial.X * Polynomial.C b : Polynomial ℚ) ≠ 0 := by
    intro e
    apply h
    have h0 := congrArg (fun q : Polynomial ℚ => q.coeff 0) e
    have h1 := congrArg (fun q : Polynomial ℚ => q.coeff 1) e
    simp [Polynomial.coeff_C] at h0 h1
    exact ⟨h0, h1⟩
  filter_upwards [gen_poly hq] with t ht
  intro e; apply ht; simp; linarith

theorem gen_cuad {a b c : ℚ} (h : ¬ (a = 0 ∧ b = 0 ∧ c = 0)) :
    ∀ᶠ t : ℚ in cofinite, a + t * b + t ^ 2 * c ≠ 0 := by
  have hq : (Polynomial.C a + Polynomial.X * Polynomial.C b +
      Polynomial.X ^ 2 * Polynomial.C c : Polynomial ℚ) ≠ 0 := by
    intro e
    apply h
    have h0 := congrArg (fun q : Polynomial ℚ => q.coeff 0) e
    have h1 := congrArg (fun q : Polynomial ℚ => q.coeff 1) e
    have h2 := congrArg (fun q : Polynomial ℚ => q.coeff 2) e
    simp [Polynomial.coeff_C, Polynomial.coeff_X_pow] at h0 h1 h2
    exact ⟨h0, h1, h2⟩
  filter_upwards [gen_poly hq] with t ht
  intro e; apply ht; simp; linarith

theorem gen_tres {d a b c : ℚ} {i j k : ℕ} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (h : ¬ (a = 0 ∧ b = 0 ∧ c = 0)) :
    ∀ᶠ t : ℚ in cofinite, d + t ^ (i + 1) * a + t ^ (j + 1) * b + t ^ (k + 1) * c ≠ 0 := by
  have hq : (Polynomial.C d + Polynomial.X ^ (i + 1) * Polynomial.C a +
      Polynomial.X ^ (j + 1) * Polynomial.C b +
      Polynomial.X ^ (k + 1) * Polynomial.C c : Polynomial ℚ) ≠ 0 := by
    intro e
    apply h
    have h0 := congrArg (fun q : Polynomial ℚ => q.coeff (i + 1)) e
    have h1 := congrArg (fun q : Polynomial ℚ => q.coeff (j + 1)) e
    have h2 := congrArg (fun q : Polynomial ℚ => q.coeff (k + 1)) e
    simp [Polynomial.coeff_X_pow, hij, hik, hjk, hij.symm, hik.symm,
      hjk.symm] at h0 h1 h2
    exact ⟨h0, h1, h2⟩
  filter_upwards [gen_poly hq] with t ht
  intro e; apply ht; simp; linarith

theorem gen_dos {d a b : ℚ} {i j : ℕ} (h : d ≠ 0) :
    ∀ᶠ t : ℚ in cofinite, d + t ^ (i + 1) * a + t ^ (j + 1) * b ≠ 0 := by
  have hq : (Polynomial.C d + Polynomial.X ^ (i + 1) * Polynomial.C a +
      Polynomial.X ^ (j + 1) * Polynomial.C b : Polynomial ℚ) ≠ 0 := by
    intro e
    apply h
    have h0 := congrArg (fun q : Polynomial ℚ => q.coeff 0) e
    simp [Polynomial.coeff_C, Polynomial.coeff_X_pow] at h0
    exact h0
  filter_upwards [gen_poly hq] with t ht
  intro e; apply ht; simp; linarith

/-- Un vector con una coordenada no nula, genéricamente, no es cero genéricamente. -/
theorem gen_v {F : ℚ → V}
    (h : (∀ᶠ t in cofinite, (F t).1 ≠ 0) ∨ (∀ᶠ t in cofinite, (F t).2.1 ≠ 0) ∨
      (∀ᶠ t in cofinite, (F t).2.2 ≠ 0)) : ∀ᶠ t in cofinite, F t ≠ 0 := by
  rcases h with h | h | h <;> filter_upwards [h] with t ht e <;> rw [e] at ht <;> exact ht rfl

theorem nz {a : V} (h : a ≠ 0) : a.1 ≠ 0 ∨ a.2.1 ≠ 0 ∨ a.2.2 ≠ 0 := by
  by_contra hc; push Not at hc; exact h (v0.2 hc)

theorem gen_cr_lin {a b c : V} (h : cr a b ≠ 0) :
    ∀ᶠ t : ℚ in cofinite, cr a (b + t • c) ≠ 0 := by
  have key : ∀ t : ℚ, cr a (b + t • c) = cr a b + t • cr a c := fun t => by
    apply vext <;> simp only [cr, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] <;> ring
  simp only [key]
  apply gen_v
  rcases nz h with h | h | h
  · left; exact gen_lin fun e => h e.1
  · right; left; exact gen_lin fun e => h e.1
  · right; right; exact gen_lin fun e => h e.1

theorem gen_cr_cuad {a : V} (h : a ≠ 0) :
    ∀ᶠ t : ℚ in cofinite, cr a ((1, t, t ^ 2) : V) ≠ 0 := by
  apply gen_v
  simp only [cr]
  rcases nz h with h | h | h
  · right; right
    filter_upwards [gen_lin (a := - a.2.1) (b := a.1) fun e => h e.2] with t ht e
    exact ht (by linarith)
  · right; right
    filter_upwards [gen_lin (a := - a.2.1) (b := a.1) fun e => h (by linarith [e.1])] with t ht e
    exact ht (by linarith)
  · right; left
    filter_upwards [gen_cuad (a := a.2.2) (b := 0) (c := -a.1) fun e => h e.1] with t ht e
    exact ht (by linarith)

theorem gen_dt_cuad {a b : V} (h : cr a b ≠ 0) :
    ∀ᶠ t : ℚ in cofinite, dt a b ((1, t, t ^ 2) : V) ≠ 0 := by
  have : ¬ ((cr a b).1 = 0 ∧ (cr a b).2.1 = 0 ∧ (cr a b).2.2 = 0) := fun e => h (v0.2 e)
  filter_upwards [gen_cuad this] with t ht e
  apply ht; rw [← e]; simp only [dt, cr]; ring

theorem gen_dt_lin {a b c d : V} (h : ¬ (dt a b c = 0 ∧ dt a b d = 0)) :
    ∀ᶠ t : ℚ in cofinite, dt a b (c + t • d) ≠ 0 := by
  simp only [dt_add_right]; exact gen_lin h

theorem gen_cr_dos {a b p : V} (i j : ℕ) (h : cr a b ≠ 0) :
    ∀ᶠ t : ℚ in cofinite, cr (a + t ^ (i + 1) • p) (b + t ^ (j + 1) • p) ≠ 0 := by
  have key : ∀ t : ℚ, cr (a + t ^ (i + 1) • p) (b + t ^ (j + 1) • p) =
      cr a b + t ^ (i + 1) • cr p b + t ^ (j + 1) • cr a p := fun t => by
    apply vext <;> simp only [cr, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] <;> ring
  simp only [key]
  apply gen_v
  rcases nz h with h | h | h
  · left; exact gen_dos h
  · right; left; exact gen_dos h
  · right; right; exact gen_dos h

theorem gen_dt_tres {a b c p : V} {i j k : ℕ} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (h : ¬ (dt p b c = 0 ∧ dt a p c = 0 ∧ dt a b p = 0)) : ∀ᶠ t : ℚ in cofinite,
      dt (a + t ^ (i + 1) • p) (b + t ^ (j + 1) • p) (c + t ^ (k + 1) • p) ≠ 0 := by
  have key : ∀ t : ℚ, dt (a + t ^ (i + 1) • p) (b + t ^ (j + 1) • p) (c + t ^ (k + 1) • p) =
      dt a b c + t ^ (i + 1) * dt p b c + t ^ (j + 1) * dt a p c + t ^ (k + 1) * dt a b p :=
    fun t => by
      simp only [dt, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  simp only [key]
  exact gen_tres hij hik hjk h

/-- Un número finito de condiciones genéricas indexadas por `n < N`. -/
theorem gen_fin {N : ℕ} {q : ℕ → ℚ → Prop} (h : ∀ n < N, ∀ᶠ t in cofinite, q n t) :
    ∀ᶠ t in cofinite, ∀ n < N, q n t := by
  have := (Set.finite_lt_nat N).eventually_all (l := cofinite) (p := q)
  exact this.2 h

/-! ## Estados finitos -/

/-- Geometría parcial de `N` puntos. -/
structure Est where
  N : ℕ
  f : ℕ → ℕ → V
  tres : 3 ≤ N
  ind : ∀ x < N, ∀ u < N, ∀ v < N, x ≠ u → x ≠ v → u ≠ v → cr (f x u) (f x v) ≠ 0
  sim : ∀ x < N, ∀ u < N, ∀ v < N, ∀ w < N, x ≠ u → x ≠ v → x ≠ w → u ≠ v → u ≠ w → v ≠ w →
    dt (f x u) (f x v) (f x w) = 0 → dt (f u x) (f u v) (f u w) = 0

namespace Est

variable (E : Est)

theorem otro (x u : ℕ) : ∃ v < E.N, v ≠ x ∧ v ≠ u := by
  have h3 := E.tres
  by_cases h0 : 0 ≠ x ∧ 0 ≠ u
  · exact ⟨0, by omega, h0⟩
  by_cases h1 : 1 ≠ x ∧ 1 ≠ u
  · exact ⟨1, by omega, h1⟩
  exact ⟨2, by omega, by omega, by omega⟩

theorem fne {x u : ℕ} (hx : x < E.N) (hu : u < E.N) (h : x ≠ u) : E.f x u ≠ 0 := by
  obtain ⟨v, hv, h1, h2⟩ := E.otro x u
  exact ne_zero_left (E.ind x hx u hu v hv h h1.symm h2.symm)

variable {E}

section Paso

variable {x : ℕ} {p : V}

/-- `u, a` y el punto nuevo son coplanares con `x`. -/
def D (E : Est) (x : ℕ) (p : V) (u a : ℕ) : Prop := dt (E.f x u) (E.f x a) p = 0

theorem D_symm {u a : ℕ} (h : E.D x p u a) : E.D x p a u := dt0_sw' h

theorem D_plano {u a b : ℕ} (hp : cr (E.f x u) p ≠ 0) (ha : E.D x p u a) (hb : E.D x p u b) :
    dt (E.f x u) (E.f x a) (E.f x b) = 0 ∧ E.D x p a b :=
  ⟨dt_plano hp (dt_aab _ _ |> dt0_sw) (dt0_sw ha) (dt0_sw hb),
    dt_plano hp (dt0_sw ha) (dt0_sw hb) (dt_baa _ _)⟩

theorem D_de_plano {u a b : ℕ} (hi : cr (E.f x u) (E.f x a) ≠ 0) (ha : E.D x p u a)
    (h : dt (E.f x u) (E.f x a) (E.f x b) = 0) : E.D x p u b :=
  dt_plano hi (dt_aba _ _) h ha

/-- La relación «coplanares con el punto nuevo» para tres puntos viejos. -/
def Q (E : Est) (x : ℕ) (p : V) (a b c : ℕ) : Prop :=
  (a ≠ x → b ≠ x → E.D x p a b) ∧ (a ≠ x → c ≠ x → E.D x p a c) ∧ (b ≠ x → c ≠ x → E.D x p b c)

theorem Q_sw {a b c : ℕ} (h : E.Q x p a b c) : E.Q x p b a c :=
  ⟨fun h1 h2 => D_symm (h.1 h2 h1), h.2.2, h.2.1⟩

theorem Q_rot {a b c : ℕ} (h : E.Q x p a b c) : E.Q x p b c a :=
  ⟨h.2.2, fun h1 h2 => D_symm (h.1 h2 h1), fun h1 h2 => D_symm (h.2.1 h2 h1)⟩

/-- Posición del punto nuevo visto desde `u ≠ x`. -/
theorem elige_u (hx : x < E.N) (hp : ∀ u < E.N, u ≠ x → cr (E.f x u) p ≠ 0) {u : ℕ}
    (hu : u < E.N) (hux : u ≠ x) : ∃ q : V, (∀ a < E.N, a ≠ u → cr (E.f u a) q ≠ 0) ∧
      ∀ b < E.N, ∀ c < E.N, b ≠ u → c ≠ u → b ≠ c → (dt (E.f u b) (E.f u c) q = 0 ↔
        E.Q x p u b c) := by
  classical
  by_cases hcl : ∃ a0 < E.N, a0 ≠ u ∧ a0 ≠ x ∧ E.D x p u a0
  · obtain ⟨a0, h0, h0u, h0x, hD0⟩ := hcl
    have hi0 := E.ind x hx u hu a0 h0 hux.symm h0x.symm h0u.symm
    have hiu := E.ind u hu x hx a0 h0 hux h0u.symm h0x.symm
    -- estar en el plano de `u, x, a0`
    have mem : ∀ b < E.N, b ≠ u → b ≠ x → (dt (E.f u x) (E.f u a0) (E.f u b) = 0 ↔
        E.D x p u b) := by
      intro b hb hbu hbx
      by_cases hb0 : b = a0
      · subst hb0; exact ⟨fun _ => hD0, fun _ => dt_baa _ _⟩
      constructor
      · intro h
        exact D_de_plano hi0 hD0 (E.sim u hu x hx a0 h0 b hb hux h0u.symm hbu.symm h0x.symm
          hbx.symm (Ne.symm hb0) h)
      · intro h
        exact E.sim x hx u hu a0 h0 b hb hux.symm h0x.symm hbx.symm h0u.symm hbu.symm
          (Ne.symm hb0) (D_plano (hp u hu hux) hD0 h).1
    have g1 : ∀ᶠ t : ℚ in cofinite, ∀ a < E.N, a ≠ u →
        cr (E.f u a) (E.f u x + t • E.f u a0) ≠ 0 := by
      apply gen_fin; intro a ha
      by_cases hau : a = u
      · exact Eventually.of_forall fun t h => absurd hau h
      by_cases hax : a = x
      · subst hax
        have : ∀ᶠ t : ℚ in cofinite, (0 : ℚ) + t * 1 ≠ 0 := gen_lin fun e => one_ne_zero e.2
        filter_upwards [this] with t ht _
        have ht' : t ≠ 0 := by simpa using ht
        have e : cr (E.f u a) (E.f u a + t • E.f u a0) = t • cr (E.f u a) (E.f u a0) := by
          apply vext <;> simp only [cr, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
            smul_eq_mul] <;> ring
        rw [e]; exact smul_ne_zero ht' hiu
      · filter_upwards [gen_cr_lin (c := E.f u a0)
          (E.ind u hu a ha x hx (Ne.symm hau) hux hax)] with t ht _
        exact ht
    have g2 : ∀ᶠ t : ℚ in cofinite, ∀ b < E.N, ∀ c < E.N, b ≠ u → c ≠ u → b ≠ c → b ≠ x →
        c ≠ x → ¬ (E.D x p u b ∧ E.D x p u c) →
        dt (E.f u b) (E.f u c) (E.f u x + t • E.f u a0) ≠ 0 := by
      apply gen_fin; intro b hb; apply gen_fin; intro c hc
      by_cases hh : b ≠ u ∧ c ≠ u ∧ b ≠ c ∧ b ≠ x ∧ c ≠ x ∧ ¬ (E.D x p u b ∧ E.D x p u c)
      · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hh
        have hbc := E.ind u hu b hb c hc h1.symm h2.symm h3
        have : ¬ (dt (E.f u b) (E.f u c) (E.f u x) = 0 ∧
            dt (E.f u b) (E.f u c) (E.f u a0) = 0) := by
          rintro ⟨e1, e2⟩
          apply h6
          exact ⟨(mem b hb h1 h4).1 (dt_plano hbc e1 e2 (dt_aba _ _)),
            (mem c hc h2 h5).1 (dt_plano hbc e1 e2 (dt_baa _ _))⟩
        filter_upwards [gen_dt_lin this] with t ht _ _ _ _ _ _
        exact ht
      · exact Eventually.of_forall fun t h1 h2 h3 h4 h5 h6 => absurd ⟨h1, h2, h3, h4, h5, h6⟩ hh
    obtain ⟨t, ht1, ht2, ht0⟩ := (g1.and (g2.and
      (gen_lin (a := 0) (b := 1) fun e => one_ne_zero e.2))).exists
    have ht0' : t ≠ 0 := by simpa using ht0
    refine ⟨E.f u x + t • E.f u a0, ht1, fun b hb c hc hbu hcu hbc => ?_⟩
    have one : ∀ c < E.N, c ≠ u → c ≠ x →
        (dt (E.f u x) (E.f u c) (E.f u x + t • E.f u a0) = 0 ↔ E.D x p u c) := by
      intro c hc hcu hcx
      rw [dt_add_right, dt_aba, zero_add, mul_eq_zero, or_iff_right ht0', ← mem c hc hcu hcx]
      exact ⟨dt0_sw, dt0_sw⟩
    by_cases hbx : b = x
    · subst hbx
      rw [one c hc hcu hbc.symm]
      exact ⟨fun h => ⟨fun _ h2 => absurd rfl h2, fun _ _ => h, fun h1 => absurd rfl h1⟩,
        fun h => h.2.1 hux hbc.symm⟩
    by_cases hcx : c = x
    · subst hcx
      have := one b hb hbu hbx
      constructor
      · intro h
        exact ⟨fun _ _ => this.1 (dt0_sw' h), fun _ h2 => absurd rfl h2, fun _ h2 => absurd rfl h2⟩
      · intro h; exact dt0_sw' (this.2 (h.1 hux hbx))
    constructor
    · intro h
      by_contra hn
      refine ht2 b hb c hc hbu hcu hbc hbx hcx (fun hh => hn ?_) h
      exact ⟨fun _ _ => hh.1, fun _ _ => hh.2, fun _ _ => (D_plano (hp u hu hux) hh.1 hh.2).2⟩
    · intro h
      have hb' := (mem b hb hbu hbx).2 (h.1 hux hbx)
      have hc' := (mem c hc hcu hcx).2 (h.2.1 hux hcx)
      exact dt_plano hiu hb' hc' (dt_comb' _ _ t)
  · push Not at hcl
    have g1 : ∀ᶠ t : ℚ in cofinite, ∀ a < E.N, a ≠ u → cr (E.f u a) ((1, t, t ^ 2) : V) ≠ 0 := by
      apply gen_fin; intro a ha
      by_cases hau : a = u
      · exact Eventually.of_forall fun t h => absurd hau h
      filter_upwards [gen_cr_cuad (E.fne hu ha (Ne.symm hau))] with t ht _
      exact ht
    have g2 : ∀ᶠ t : ℚ in cofinite, ∀ b < E.N, ∀ c < E.N, b ≠ u → c ≠ u → b ≠ c →
        dt (E.f u b) (E.f u c) ((1, t, t ^ 2) : V) ≠ 0 := by
      apply gen_fin; intro b hb; apply gen_fin; intro c hc
      by_cases hh : b ≠ u ∧ c ≠ u ∧ b ≠ c
      · filter_upwards [gen_dt_cuad (E.ind u hu b hb c hc hh.1.symm hh.2.1.symm hh.2.2)]
          with t ht _ _ _
        exact ht
      · exact Eventually.of_forall fun t h1 h2 h3 => absurd ⟨h1, h2, h3⟩ hh
    obtain ⟨t, ht1, ht2⟩ := (g1.and g2).exists
    refine ⟨(1, t, t ^ 2), ht1, fun b hb c hc hbu hcu hbc => ?_⟩
    refine ⟨fun h => absurd h (ht2 b hb c hc hbu hcu hbc), fun h => ?_⟩
    exfalso
    by_cases hbx : b = x
    · exact hcl c hc hcu (fun e => hbc (hbx.trans e.symm)) (h.2.1 hux
        (fun e => hbc (hbx.trans e.symm)))
    · exact hcl b hb hbu hbx (h.1 hux hbx)

/-- Posiciones de los puntos viejos vistos desde el nuevo. -/
theorem elige_N (hx : x < E.N) (hp : ∀ u < E.N, u ≠ x → cr (E.f x u) p ≠ 0) :
    ∃ g : ℕ → V, (∀ a < E.N, ∀ b < E.N, a ≠ b → cr (g a) (g b) ≠ 0) ∧
      ∀ a < E.N, ∀ b < E.N, ∀ c < E.N, a ≠ b → a ≠ c → b ≠ c →
        (dt (g a) (g b) (g c) = 0 ↔ E.Q x p a b c) := by
  classical
  have g1 : ∀ᶠ t : ℚ in cofinite, ∀ a < E.N, ∀ b < E.N, a ≠ b → a ≠ x → b ≠ x →
      cr (E.f x a + t ^ (a + 1) • p) (E.f x b + t ^ (b + 1) • p) ≠ 0 := by
    apply gen_fin; intro a ha; apply gen_fin; intro b hb
    by_cases hh : a ≠ b ∧ a ≠ x ∧ b ≠ x
    · filter_upwards [gen_cr_dos (p := p) a b
        (E.ind x hx a ha b hb hh.2.1.symm hh.2.2.symm hh.1)] with t ht _ _ _
      exact ht
    · exact Eventually.of_forall fun t h1 h2 h3 => absurd ⟨h1, h2, h3⟩ hh
  have g2 : ∀ᶠ t : ℚ in cofinite, ∀ a < E.N, ∀ b < E.N, ∀ c < E.N, a ≠ b → a ≠ c → b ≠ c →
      a ≠ x → b ≠ x → c ≠ x → ¬ E.Q x p a b c →
      dt (E.f x a + t ^ (a + 1) • p) (E.f x b + t ^ (b + 1) • p)
        (E.f x c + t ^ (c + 1) • p) ≠ 0 := by
    apply gen_fin; intro a ha; apply gen_fin; intro b hb; apply gen_fin; intro c hc
    by_cases hh : a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ a ≠ x ∧ b ≠ x ∧ c ≠ x ∧ ¬ E.Q x p a b c
    · obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hh
      have : ¬ (dt p (E.f x b) (E.f x c) = 0 ∧ dt (E.f x a) p (E.f x c) = 0 ∧
          dt (E.f x a) (E.f x b) p = 0) := by
        rintro ⟨e1, e2, e3⟩
        exact h7 ⟨fun _ _ => e3, fun _ _ => dt0_sw e2, fun _ _ => dt0_rot e1⟩
      filter_upwards [gen_dt_tres h1 h2 h3 this] with t ht _ _ _ _ _ _ _
      exact ht
    · exact Eventually.of_forall fun t h1 h2 h3 h4 h5 h6 h7 =>
        absurd ⟨h1, h2, h3, h4, h5, h6, h7⟩ hh
  obtain ⟨t, ht1, ht2⟩ := (g1.and g2).exists
  have ecr : ∀ a : V, ∀ s : ℚ, cr p (a + s • p) = cr p a := fun a s => by
    apply vext <;> simp only [cr, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] <;> ring
  have edt : ∀ a b : V, ∀ s r : ℚ, dt p (a + s • p) (b + r • p) = dt a b p := fun a b s r => by
    simp only [dt, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  set g : ℕ → V := fun a => if a = x then p else E.f x a + t ^ (a + 1) • p with hg
  have gx : g x = p := by simp [hg]
  have ga : ∀ a, a ≠ x → g a = E.f x a + t ^ (a + 1) • p := fun a h => by simp [hg, h]
  have crx : ∀ b < E.N, b ≠ x → cr (g x) (g b) ≠ 0 := fun b hb hbx => by
    rw [gx, ga b hbx, ecr]; exact cr_ne_comm (hp b hb hbx)
  have dx : ∀ b c, b ≠ x → c ≠ x → (dt (g x) (g b) (g c) = 0 ↔ E.Q x p x b c) :=
    fun b c hb hc => by
      rw [gx, ga b hb, ga c hc, edt]
      exact ⟨fun h => ⟨fun h1 => absurd rfl h1, fun h1 => absurd rfl h1, fun _ _ => h⟩,
        fun h => h.2.2 hb hc⟩
  refine ⟨g, fun a ha b hb hab => ?_, fun a ha b hb c hc hab hac hbc => ?_⟩
  · by_cases hax : a = x
    · subst hax; exact crx b hb hab.symm
    by_cases hbx : b = x
    · subst hbx; exact cr_ne_comm (crx a ha hab)
    rw [ga a hax, ga b hbx]; exact ht1 a ha b hb hab hax hbx
  · by_cases hax : a = x
    · subst hax; exact dx b c hab.symm hac.symm
    by_cases hbx : b = x
    · subst hbx
      have := dx a c hab hbc.symm
      exact ⟨fun h => Q_sw (this.1 (dt0_sw' h)), fun h => dt0_sw' (this.2 (Q_sw h))⟩
    by_cases hcx : c = x
    · subst hcx
      have := dx a b hac hbc
      exact ⟨fun h => Q_rot (this.1 (dt0_rot (dt0_rot h))), fun h =>
        dt0_rot (this.2 (Q_rot (Q_rot h)))⟩
    constructor
    · intro h; by_contra hn
      rw [ga a hax, ga b hbx, ga c hcx] at h
      exact ht2 a ha b hb c hc hab hac hbc hax hbx hcx hn h
    · intro h
      have e1 := h.1 hax hbx
      have e2 := h.2.1 hax hcx
      have hpa := hp a ha hax
      rw [ga a hax, ga b hbx, ga c hcx]
      refine dt_plano hpa ?_ ?_ ?_
      · rw [dt_add_right, dt_aba, dt_baa]; ring
      · rw [dt_add_right, dt0_sw e1, dt_baa]; ring
      · rw [dt_add_right, dt0_sw e2, dt_baa]; ring

/-- **Paso**: se agrega un punto en la dirección `p` vista desde `x`. -/
theorem paso (E : Est) (hx : x < E.N) (hp : ∀ u < E.N, u ≠ x → cr (E.f x u) p ≠ 0) :
    ∃ E' : Est, E'.N = E.N + 1 ∧ (∀ a < E.N, ∀ b < E.N, E'.f a b = E.f a b) ∧
      E'.f x E.N = p := by
  classical
  obtain ⟨g, gc, gd⟩ := elige_N hx hp
  have hu : ∀ u, ∃ q : V, u < E.N → u ≠ x → (∀ a < E.N, a ≠ u → cr (E.f u a) q ≠ 0) ∧
      ∀ b < E.N, ∀ c < E.N, b ≠ u → c ≠ u → b ≠ c → (dt (E.f u b) (E.f u c) q = 0 ↔
        E.Q x p u b c) := fun u => by
    by_cases h : u < E.N ∧ u ≠ x
    · obtain ⟨q, hq⟩ := elige_u hx hp h.1 h.2
      exact ⟨q, fun _ _ => hq⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose q hq using hu
  set k : ℕ → V := fun u => if u = x then p else q u with hk
  have hkx : k x = p := by simp [hk]
  have k1 : ∀ u < E.N, ∀ a < E.N, a ≠ u → cr (E.f u a) (k u) ≠ 0 := fun u hu a ha hau => by
    by_cases hux : u = x
    · subst hux; rw [hkx]; exact hp a ha hau
    · simp only [hk, hux, ite_false]; exact (hq u hu hux).1 a ha hau
  have k2 : ∀ u < E.N, ∀ b < E.N, ∀ c < E.N, b ≠ u → c ≠ u → b ≠ c →
      (dt (E.f u b) (E.f u c) (k u) = 0 ↔ E.Q x p u b c) := fun u hu b hb c hc hbu hcu hbc => by
    by_cases hux : u = x
    · subst hux; rw [hkx]
      exact ⟨fun h => ⟨fun h1 => absurd rfl h1, fun h1 => absurd rfl h1, fun _ _ => h⟩,
        fun h => h.2.2 hbu hcu⟩
    · simp only [hk, hux, ite_false]; exact (hq u hu hux).2 b hb c hc hbu hcu hbc
  set F : ℕ → ℕ → V := fun a b => if a = E.N then g b else if b = E.N then k a else E.f a b
    with hF
  have F0 : ∀ a < E.N, ∀ b < E.N, F a b = E.f a b := fun a ha b hb => by
    simp [hF, ha.ne, hb.ne]
  have F1 : ∀ b, F E.N b = g b := fun b => by simp [hF]
  have F2 : ∀ a < E.N, F a E.N = k a := fun a ha => by simp [hF, ha.ne]
  refine ⟨⟨E.N + 1, F, by have := E.tres; omega, ?_, ?_⟩, rfl, F0, ?_⟩
  · intro a ha u hu v hv hau hav huv
    rcases Nat.lt_succ_iff_lt_or_eq.1 ha with ha | rfl
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hu with hu | rfl
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hv with hv | rfl
        · rw [F0 a ha u hu, F0 a ha v hv]; exact E.ind a ha u hu v hv hau hav huv
        · rw [F0 a ha u hu, F2 a ha]; exact k1 a ha u hu hau.symm
      · have hv : v < E.N := by omega
        rw [F0 a ha v hv, F2 a ha]; exact cr_ne_comm (k1 a ha v hv hav.symm)
    · rw [F1, F1]; exact gc u (by omega) v (by omega) huv
  · intro a ha u hu v hv w hw hau hav haw huv huw hvw h
    rcases Nat.lt_succ_iff_lt_or_eq.1 ha with ha | rfl
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hu with hu | rfl
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hv with hv | rfl
        · rcases Nat.lt_succ_iff_lt_or_eq.1 hw with hw | rfl
          · rw [F0 a ha u hu, F0 a ha v hv, F0 a ha w hw] at h
            rw [F0 u hu a ha, F0 u hu v hv, F0 u hu w hw]
            exact E.sim a ha u hu v hv w hw hau hav haw huv huw hvw h
          · rw [F0 a ha u hu, F0 a ha v hv, F2 a ha, k2 a ha u hu v hv hau.symm hav.symm huv] at h
            rw [F0 u hu a ha, F0 u hu v hv, F2 u hu, k2 u hu a ha v hv hau huv.symm hav]
            exact Q_sw h
        · have hw : w < E.N := by omega
          rw [F0 a ha u hu, F0 a ha w hw, F2 a ha] at h
          rw [F0 u hu a ha, F0 u hu w hw, F2 u hu]
          have h := (k2 a ha u hu w hw hau.symm haw.symm huw).1 (dt0_sw h)
          exact dt0_sw ((k2 u hu a ha w hw hau huw.symm haw).2 (Q_sw h))
      · have hv : v < E.N := by omega
        have hw : w < E.N := by omega
        rw [F0 a ha v hv, F0 a ha w hw, F2 a ha] at h
        rw [F1, F1, F1]
        exact (gd a ha v hv w hw hav haw hvw).2
          ((k2 a ha v hv w hw hav.symm haw.symm hvw).1 (dt0_rot h))
    · have hu : u < E.N := by omega
      have hv : v < E.N := by omega
      have hw : w < E.N := by omega
      rw [F1, F1, F1] at h
      rw [F0 u hu v hv, F0 u hu w hw, F2 u hu]
      exact dt0_rot (dt0_rot ((k2 u hu v hv w hw huv.symm huw.symm hvw).2
        ((gd u hu v hv w hw huv huw hvw).1 h)))
  · show F x E.N = p
    rw [F2 x hx, hkx]

end Paso

end Est

end OrdenFondos.SinCoh
