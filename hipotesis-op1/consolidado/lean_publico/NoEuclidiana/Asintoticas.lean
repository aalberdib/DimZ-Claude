import NoEuclidiana.KleinFondo

/-!
# Asintóticas y ultraparalelas, solo con incidencia

Dos rectas `ℓ, m` de un plano `π` sobre un fondo `F` que no se cortan sobre `F` se cortan en un
**punto ideal**, que no es un objeto. Las rectas de `π` que pasan por ese punto ideal se reconocen
desde un punto `O` de `F` fuera de `π`, sin agregar axiomas ni usar el orden:

* `k` **concurre** con `ℓ` y `m` vista desde `O` (`Concurre`) si todo objeto debajo de `O ⇧ ℓ` y de
  `O ⇧ m` está debajo de `O ⇧ k` (en un modelo lineal: `k` contiene a `ℓ ∩ m`);
* el punto ideal es **ultraideal** desde `O` (`UltraEn`) si una recta `n` de `π` (su *polar*) corta
  sobre `F` a todas las rectas de `π` que concurren con `ℓ` y `m`;
* `ℓ, m` son **ultraparalelas** si son no secantes y el punto ideal es ultraideal desde todo punto
  exterior a `π` (y hay alguno), y **asintóticas** si no lo es desde ninguno.

En Klein, sobre el fondo ideal `S a` (`a ≤ 0`), la concurrencia vista desde cualquier punto
exterior es exactamente «`k ⊇ ℓ ∩ m`» (`concurre_iff`), y con las rectas del ejemplo
`klein_plano_hiperbolico`:
* `ℓ` y `ℓ₁` se cortan en el punto ideal `⟨e₂⟩`, con polar `⟨e₀, e₁⟩`: **ultraparalelas**;
* `ℓ` y `ℓ₂` se cortan en el punto ideal `⟨5e₀ + 3e₁ + 4e₂⟩`, del borde: ninguna recta del plano
  corta a todas las que pasan por él, así que son **asintóticas** (`klein_asintoticas_ultraparalelas`).
-/

set_option linter.style.show false
set_option linter.deprecated false
set_option linter.style.longLine false
set_option linter.unusedSectionVars false

namespace Dimz

open Conglomerado EstructuraConglomerado

namespace EstructuraConglomerado

namespace Fondo

variable {𝒞 : Type*} [EstructuraConglomerado 𝒞]

/-- `A` y `B` se cortan sobre `F`: hay un punto sobre `F` debajo de los dos. -/
def Corta (F : Fondo 𝒞) (A B : 𝒞) : Prop := ∃ p, F.Punto p ∧ p ≤ᵤ A ∧ p ≤ᵤ B

variable [Ax2O 𝒞]

/-- Vista desde `O`, la recta `k` pasa por el punto (quizá ideal) común de `ℓ` y `m`: todo objeto
debajo de `O ⇧ ℓ` y de `O ⇧ m` está debajo de `O ⇧ k`. -/
def Concurre (O ℓ m k : 𝒞) : Prop := ∀ t, t ≤ᵤ O ⇧ ℓ → t ≤ᵤ O ⇧ m → t ≤ᵤ O ⇧ k

/-- Vista desde `O`, el punto común de `ℓ` y `m` es **ultraideal** en `π`: una recta `n` de `π`
(la polar) corta sobre `F` a todas las rectas de `π` que concurren con `ℓ` y `m`. -/
def UltraEn (F : Fondo 𝒞) (O π ℓ m : 𝒞) : Prop :=
  ∃ n, F.Recta n ∧ n ≤ᵤ π ∧ ∀ k, F.Recta k → k ≤ᵤ π → Concurre O ℓ m k → F.Corta n k

/-- `ℓ` y `m` son rectas distintas de `π` que no se cortan sobre `F`. -/
def NoSecantesEn (F : Fondo 𝒞) (π ℓ m : 𝒞) : Prop :=
  F.Recta ℓ ∧ F.Recta m ∧ ℓ ≤ᵤ π ∧ m ≤ᵤ π ∧ ¬ ℓ ≅ₜ m ∧ ¬ F.Corta ℓ m

/-- `O` es un punto sobre `F` fuera de `π`. -/
def Exterior (F : Fondo 𝒞) (π O : 𝒞) : Prop := F.Punto O ∧ ¬ O ≤ᵤ π

/-- **Ultraparalelas**: no secantes, y su punto común es ultraideal desde todo punto exterior. -/
def Ultraparalelas (F : Fondo 𝒞) (π ℓ m : 𝒞) : Prop :=
  F.NoSecantesEn π ℓ m ∧ (∃ O, F.Exterior π O) ∧ ∀ O, F.Exterior π O → F.UltraEn O π ℓ m

/-- **Asintóticas**: no secantes, y su punto común no es ultraideal desde ningún punto exterior
(está en el borde). -/
def Asintoticas (F : Fondo 𝒞) (π ℓ m : 𝒞) : Prop :=
  F.NoSecantesEn π ℓ m ∧ (∃ O, F.Exterior π O) ∧ ∀ O, F.Exterior π O → ¬ F.UltraEn O π ℓ m

/-- Las dos nociones se excluyen. -/
theorem no_ambas {F : Fondo 𝒞} {π ℓ m : 𝒞} :
    ¬ (F.Ultraparalelas π ℓ m ∧ F.Asintoticas π ℓ m) := by
  rintro ⟨⟨-, ⟨O, hO⟩, hu⟩, ⟨-, -, ha⟩⟩
  exact ha O hO (hu O hO)

end Fondo

end EstructuraConglomerado

namespace Sato

open Finsupp Module

/-! ## Herramientas de coordenadas -/

theorem Wd03_eq {f : ℤ →₀ ℚ} (hf : f ∈ Wd ℚ 0 3) :
    f = f 0 • E 0 + f 1 • E 1 + f 2 • E 2 := by
  ext i
  simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    E, Finsupp.single_apply]
  by_cases h0 : i = 0
  · subst h0; simp
  by_cases h1 : i = 1
  · subst h1; simp
  by_cases h2 : i = 2
  · subst h2; simp
  have hs := supp3 hf
  have : i ∉ f.support := fun hi => by
    have := hs hi; simp only [Finset.mem_insert, Finset.mem_singleton] at this; omega
  rw [Finsupp.notMem_support_iff] at this
  simp [this, h0, h1, h2]

theorem qL_ge3 (g : ℤ →₀ ℚ) : g 1 ^ 2 + g 2 ^ 2 - g 0 ^ 2 ≤ qL g := by
  have := sq3 g; unfold qL; linarith

/-- Coordenadas de un vector de `S a + ⟨v⟩`. -/
theorem coord_sup {a : ℤ} (ha : a ≤ 0) {g v : ℤ →₀ ℚ} (hg : g ∈ S ℚ a ⊔ ℚ ∙ v) :
    ∃ μ : ℚ, g 0 = μ * v 0 ∧ g 1 = μ * v 1 ∧ g 2 = μ * v 2 := by
  obtain ⟨s, hs, w, hw, rfl⟩ := Submodule.mem_sup.1 hg
  obtain ⟨μ, rfl⟩ := Submodule.mem_span_singleton.1 hw
  have h0 := apply_eq_zero_of_mem_S hs ha
  have h1 := apply_eq_zero_of_mem_S hs (show a ≤ 1 by omega)
  have h2 := apply_eq_zero_of_mem_S hs (show a ≤ 2 by omega)
  exact ⟨μ, by simp [h0], by simp [h1], by simp [h2]⟩

/-- Ningún vector de `S a + ⟨v⟩` es temporal si `v` no lo es en las coordenadas `0, 1, 2`. -/
theorem sin_temporal {a : ℤ} (ha : a ≤ 0) {v : ℤ →₀ ℚ} (hv : v 0 ^ 2 ≤ v 1 ^ 2 + v 2 ^ 2)
    {g : ℤ →₀ ℚ} (hg : g ∈ S ℚ a ⊔ ℚ ∙ v) : ¬ qL g < 0 := by
  obtain ⟨μ, h0, h1, h2⟩ := coord_sup ha hg
  refine not_lt.2 (qL_nonneg ?_)
  rw [h0, h1, h2]
  nlinarith [sq_nonneg μ, mul_le_mul_of_nonneg_left hv (sq_nonneg μ)]

/-- Parte en la ventana `[0,3)` de un vector del plano `S a + Wd 0 3`. -/
theorem parte_ventana {a : ℤ} (ha : a ≤ 0) {g : ℤ →₀ ℚ} (hg : g ∈ S ℚ a ⊔ Wd ℚ 0 3) :
    ∃ s ∈ S ℚ a, ∃ y ∈ Wd ℚ 0 3, g = s + y ∧ y 0 = g 0 ∧ y 1 = g 1 ∧ y 2 = g 2 := by
  obtain ⟨s, hs, y, hy, rfl⟩ := Submodule.mem_sup.1 hg
  have h0 := apply_eq_zero_of_mem_S hs ha
  have h1 := apply_eq_zero_of_mem_S hs (show a ≤ 1 by omega)
  have h2 := apply_eq_zero_of_mem_S hs (show a ≤ 2 by omega)
  exact ⟨s, hs, y, hy, rfl, by simp [h0], by simp [h1], by simp [h2]⟩

/-! ## El plano y sus objetos -/

/-- `c = 5e₀ + 3e₁ + 4e₂`, vector nulo (`q c = 0`), en el borde del disco. -/
noncomputable abbrev cB : ℤ →₀ ℚ := (5 : ℚ) • E 0 + (3 : ℚ) • E 1 + (4 : ℚ) • E 2

theorem E_Wd' (i : ℤ) (h0 : 0 ≤ i) (h3 : i < 3) : E i ∈ Wd ℚ 0 3 := E_Wd h0 h3

theorem cB_Wd : cB ∈ Wd ℚ 0 3 :=
  add_mem (add_mem (Submodule.smul_mem _ _ (E_Wd' 0 le_rfl (by norm_num)))
    (Submodule.smul_mem _ _ (E_Wd' 1 (by norm_num) (by norm_num))))
    (Submodule.smul_mem _ _ (E_Wd' 2 (by norm_num) (by norm_num)))

/-- La forma `B(c, ·) = −5x₀ + 3x₁ + 4x₂`; su núcleo es el plano tangente en `c`. -/
noncomputable abbrev Bc (f : ℤ →₀ ℚ) : ℚ := -5 * f 0 + 3 * f 1 + 4 * f 2

theorem tangente_no_temporal {f : ℤ →₀ ℚ} (h : Bc f = 0) : f 0 ^ 2 ≤ f 1 ^ 2 + f 2 ^ 2 := by
  have h5 : f 0 = (3 * f 1 + 4 * f 2) / 5 := by simp only [Bc] at h; linarith
  rw [h5]; nlinarith [sq_nonneg (4 * f 1 - 3 * f 2)]

theorem Bc_temporal {f : ℤ →₀ ℚ} (h : f 1 ^ 2 + f 2 ^ 2 < f 0 ^ 2) : Bc f ≠ 0 :=
  fun h' => absurd (tangente_no_temporal h') (not_le.2 h)

section Plano

variable {a : ℤ} (ha : a ≤ 0)
include ha

theorem vSc : Ventana (S ℚ a ⊔ ℚ ∙ cB) a 3 ∧ dimRel (S ℚ a ⊔ ℚ ∙ cB) = a + 1 := by
  obtain ⟨hv, hd⟩ := paso (vS ha) (Wd_mono_a ha cB_Wd)
    (not_mem_of_le_Pl (S_le_Pl ha 1 0 0) (by simp))
  exact ⟨hv, by rw [hd, dimRel_S]⟩

theorem vSe2 : Ventana (S ℚ a ⊔ ℚ ∙ E 2) a 3 ∧ dimRel (S ℚ a ⊔ ℚ ∙ E 2) = a + 1 := by
  obtain ⟨hv, hd⟩ := paso (vS ha) (Wd_mono_a ha (E_Wd' 2 (by norm_num) (by norm_num)))
    (not_mem_of_le_Pl (S_le_Pl ha 0 0 1) (by simp))
  exact ⟨hv, by rw [hd, dimRel_S]⟩

/-- `L₂ = S a + ⟨c⟩` no tiene vectores temporales. -/
theorem L2_oculto : ∀ g ∈ S ℚ a ⊔ ℚ ∙ cB, ¬ qL g < 0 :=
  fun _ hg => sin_temporal ha (by simp; norm_num) hg

/-- `L₁ = S a + ⟨e₂⟩` no tiene vectores temporales. -/
theorem L1_oculto : ∀ g ∈ S ℚ a ⊔ ℚ ∙ E 2, ¬ qL g < 0 :=
  fun _ hg => sin_temporal ha (by simp) hg

/-- La polar `n₀ = S a + ⟨e₀, e₁⟩`, de nivel `a + 2`. -/
theorem vN0 : Ventana (S ℚ a ⊔ ℚ ∙ E 0 ⊔ ℚ ∙ E 1) a 3 ∧
    dimRel (S ℚ a ⊔ ℚ ∙ E 0 ⊔ ℚ ∙ E 1) = a + 2 := by
  obtain ⟨hv1, hd1⟩ := vP ha
  obtain ⟨hv2, hd2⟩ := paso hv1 (Wd_mono_a ha (E_Wd' 1 (by norm_num) (by norm_num)))
    (not_mem_of_le_Pl (sup_le (S_le_Pl ha 0 1 0) (span_le_Pl (by simp))) (by simp))
  exact ⟨hv2, by rw [hd2, hd1]; ring⟩

end Plano

/-! ## Ultraparalelas: el punto ideal `⟨e₂⟩` tiene polar -/

theorem polar_e2 {a : ℤ} (ha : a ≤ 0) {k n₀ Pn : Klein}
    (hn₀ : n₀.1 = S ℚ a ⊔ ℚ ∙ E 0 ⊔ ℚ ∙ E 1) (hPn : Pn.1 = S ℚ a ⊔ Wd ℚ 0 3)
    (hk : S ℚ a ⊔ ℚ ∙ E 2 ≤ k.1) (hkP : k ≤ Pn) : (fondoKlein ha).Corta n₀ k := by
  obtain ⟨w, hwk, hwΩ⟩ := k.2.2
  have hwP : w ∈ S ℚ a ⊔ Wd ℚ 0 3 := by rw [← hPn]; exact LinOmega.le_def.1 hkP hwk
  obtain ⟨s, hs, y, hy, rfl, hy0, hy1, hy2⟩ := parte_ventana ha hwP
  have hSk : S ℚ a ≤ k.1 := le_sup_left.trans hk
  have hE2k : E 2 ∈ k.1 := hk (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
  have hyk : y ∈ k.1 := by simpa using sub_mem hwk (hSk hs)
  set y' := y - y 2 • E 2 with hy'
  have hy'k : y' ∈ k.1 := sub_mem hyk (Submodule.smul_mem _ _ hE2k)
  have hy'W : y' ∈ Wd ℚ 0 3 := sub_mem hy (Submodule.smul_mem _ _ (E_Wd' 2 (by norm_num) (by norm_num)))
  have c0 : y' 0 = y 0 := by simp [hy']
  have c1 : y' 1 = y 1 := by simp [hy']
  have c2 : y' 2 = 0 := by simp [hy']
  have hq : qL (s + y) < 0 := hwΩ
  have hq' : qL y' < 0 := by
    rw [qL_Wd hy'W, c0, c1, c2]
    have := qL_ge3 (s + y)
    rw [← hy0, ← hy1, ← hy2] at this
    nlinarith [sq_nonneg (y 2)]
  have hy'n : y' ∈ n₀.1 := by
    rw [hn₀, Wd03_eq hy'W, c2, zero_smul, add_zero]
    exact add_mem (Submodule.mem_sup_left (Submodule.mem_sup_right
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))))
      (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))
  obtain ⟨p, hp, hd⟩ := punto_de ha k.2.2 hSk hy'k hq'
  have hSn : S ℚ a ≤ n₀.1 := by rw [hn₀]; exact le_sup_left.trans le_sup_left
  refine ⟨p, ⟨(mem_fondoKlein ha).2 (by rw [hp]; exact le_sup_left), hd⟩,
    RedGraduada.u_iff.2 (LinOmega.le_def.2 ?_), RedGraduada.u_iff.2 (LinOmega.le_def.2 ?_)⟩
  · rw [hp]; exact sup_le hSn ((Submodule.span_singleton_le_iff_mem _ _).2 hy'n)
  · rw [hp]; exact sup_le hSk ((Submodule.span_singleton_le_iff_mem _ _).2 hy'k)

/-! ## Asintóticas: el punto ideal `⟨c⟩` no tiene polar -/

/-- Recta por `c` y por `r`, con `B(c, r) ≠ 0` y `q r ≥ 0`: es un objeto de nivel `a + 2`. -/
theorem recta_por_c {a : ℤ} (ha : a ≤ 0) {r : ℤ →₀ ℚ} (hr : r ∈ Wd ℚ 0 3) (hB : Bc r ≠ 0)
    {Pn : Klein} (hPn : Pn.1 = S ℚ a ⊔ Wd ℚ 0 3) :
    ∃ k : Klein, k.1 = S ℚ a ⊔ ℚ ∙ cB ⊔ ℚ ∙ r ∧ dimRel k.1 = a + 2 ∧ k ≤ Pn := by
  obtain ⟨hv1, hd1⟩ := vSc ha
  obtain ⟨hv2, hd2⟩ := paso hv1 (Wd_mono_a ha hr)
    (not_mem_of_le_Pl (sup_le (S_le_Pl ha (-5) 3 4) (span_le_Pl (by simp; norm_num)))
      (by simp; exact fun h => hB (by simp only [Bc]; linarith)))
  set t : ℚ := -(qL r + 1) / (2 * Bc r) with ht
  have hvW : r + t • cB ∈ Wd ℚ 0 3 := add_mem hr (Submodule.smul_mem _ _ cB_Wd)
  have hvΩ : r + t • cB ∈ OmegaH := by
    show qL _ < 0
    rw [qL_Wd hvW]
    have hq := qL_Wd hr
    simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, cB,
      E, Finsupp.single_apply]
    norm_num
    have key : (r 1 + t * 3) ^ 2 + (r 2 + t * 4) ^ 2 - (r 0 + t * 5) ^ 2 = qL r + 2 * t * Bc r := by
      rw [hq]; simp only [Bc]; ring
    have h2 : 2 * t * Bc r = -(qL r + 1) := by
      rw [ht]; generalize Bc r = b at hB ⊢; field_simp
    nlinarith [key, h2]
  have hvk : r + t • cB ∈ S ℚ a ⊔ ℚ ∙ cB ⊔ ℚ ∙ r :=
    add_mem (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
      (Submodule.mem_sup_left (Submodule.mem_sup_right
        (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))))
  refine ⟨⟨_, ⟨a, 3, hv2⟩, _, hvk, hvΩ⟩, rfl, by rw [hd2, hd1]; ring, LinOmega.le_def.2 ?_⟩
  rw [hPn]
  exact sup_le (sup_le le_sup_left (le_Pi cB_Wd)) (le_Pi hr)

/-- Si `k ⊓ n` se reduce a `S a + ⟨v⟩` con `v` no temporal, `k` y `n` no se cortan sobre `S a`. -/
theorem no_corta {a : ℤ} (ha : a ≤ 0) {k n : Klein} {v : ℤ →₀ ℚ}
    (hv : v 0 ^ 2 ≤ v 1 ^ 2 + v 2 ^ 2) (hkn : k.1 ⊓ n.1 ≤ S ℚ a ⊔ ℚ ∙ v) :
    ¬ (fondoKlein ha).Corta n k := by
  rintro ⟨p, -, hpn, hpk⟩
  obtain ⟨g, hg, hgΩ⟩ := p.2.2
  have hgn := LinOmega.le_def.1 (RedGraduada.u_iff.1 hpn) hg
  have hgk := LinOmega.le_def.1 (RedGraduada.u_iff.1 hpk) hg
  exact sin_temporal ha hv (hkn (Submodule.mem_inf.2 ⟨hgk, hgn⟩)) hgΩ

/-- Dimensiones: si `M ≤ k ⊓ n`, `M` tiene nivel `a + 1`, `k` nivel `a + 2` y `k ⊄ n`, entonces
`k ⊓ n = M`. -/
theorem inter_eq {a : ℤ} {k n : Klein} {M : Submodule ℚ (ℤ →₀ ℚ)} (hM : Conm M)
    (dM : dimRel M = a + 1) (dk : dimRel k.1 = a + 2) (hle : M ≤ k.1 ⊓ n.1)
    {x : ℤ →₀ ℚ} (hxk : x ∈ k.1) (hxn : x ∉ n.1) : k.1 ⊓ n.1 ≤ M := by
  have hc : Conm (k.1 ⊓ n.1) := LinOmega.conm_inf k n
  have hlt : k.1 ⊓ n.1 < k.1 := lt_of_le_of_ne inf_le_left fun h => hxn (by
    rw [← h] at hxk; exact (Submodule.mem_inf.1 hxk).2)
  have d1 := dimRel_lt_of hc k.2.1 hlt
  have d2 := dimRel_le_of hM hc hle
  obtain ⟨a', b, -, h1, h2⟩ := ventana2 hM hc
  exact (eq_of_le_dimRel h1 h2 hle (by omega)).symm.le

/-- **El punto ideal `⟨c⟩` del borde no es ultraideal**: ninguna recta del plano corta a todas
las rectas del plano que pasan por él. -/
theorem borde_c {a : ℤ} (ha : a ≤ 0) {Pn : Klein} (hPn : Pn.1 = S ℚ a ⊔ Wd ℚ 0 3)
    (dPn : dimRel Pn.1 = a + 3) {n : Klein} (hnr : (fondoKlein ha).Recta n) (hnP : n ≤ᵤ Pn)
    (hall : ∀ k : Klein, S ℚ a ⊔ ℚ ∙ cB ≤ k.1 → dimRel k.1 = a + 2 → k ≤ Pn →
      (fondoKlein ha).Corta n k) : False := by
  obtain ⟨hnF, dn⟩ := hnr
  have hSn : S ℚ a ≤ n.1 := hnF
  have dn' : dimRel n.1 = a + 2 := dn
  have hnPn : n.1 ≤ S ℚ a ⊔ Wd ℚ 0 3 := by rw [← hPn]; exact LinOmega.le_def.1 (RedGraduada.u_iff.1 hnP)
  -- con una recta `k` por `c`, objeto del plano, que no corta a `n`, se llega a una contradicción
  have fin : ∀ r : ℤ →₀ ℚ, r ∈ Wd ℚ 0 3 → Bc r ≠ 0 →
      (∀ k : Klein, k.1 = S ℚ a ⊔ ℚ ∙ cB ⊔ ℚ ∙ r → dimRel k.1 = a + 2 → ¬ (fondoKlein ha).Corta n k) →
      False := by
    intro r hr hB hno
    obtain ⟨k, hk, dk, hkP⟩ := recta_por_c ha hr hB hPn
    exact hno k hk dk (hall k (by rw [hk]; exact le_sup_left) dk hkP)
  have hcW := cB_Wd
  by_cases hc : cB ∈ n.1
  · -- caso `c ∈ n`: una de `e₁, e₂` no está en `n`
    have hcn : S ℚ a ⊔ ℚ ∙ cB ≤ n.1 := sup_le hSn ((Submodule.span_singleton_le_iff_mem _ _).2 hc)
    have caso : ∀ r : ℤ →₀ ℚ, r ∈ Wd ℚ 0 3 → Bc r ≠ 0 → r ∉ n.1 → False := by
      intro r hr hB hrn
      refine fin r hr hB fun k hk dk => no_corta ha (v := cB) (by simp; norm_num) ?_
      exact inter_eq ⟨a, 3, (vSc ha).1⟩ (vSc ha).2 dk
        (le_inf (by rw [hk]; exact le_sup_left) hcn)
        (show r ∈ k.1 by rw [hk]; exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)) hrn
    by_cases h1 : E 1 ∈ n.1
    · by_cases h2 : E 2 ∈ n.1
      · -- e₀, e₁, e₂ ∈ n: el plano entero estaría en `n`
        have h0 : E 0 ∈ n.1 := by
          have : E 0 = (1 / 5 : ℚ) • (cB - (3 : ℚ) • E 1 - (4 : ℚ) • E 2) := by
            simp only [cB]; module
          rw [this]
          exact Submodule.smul_mem _ _ (sub_mem (sub_mem hc (Submodule.smul_mem _ _ h1))
            (Submodule.smul_mem _ _ h2))
        have hW : Wd ℚ 0 3 ≤ n.1 := fun f hf => by
          rw [Wd03_eq hf]
          exact add_mem (add_mem (Submodule.smul_mem _ _ h0) (Submodule.smul_mem _ _ h1))
            (Submodule.smul_mem _ _ h2)
        have := dimRel_le_of Pn.2.1 n.2.1 (by rw [hPn]; exact sup_le hSn hW)
        omega
      · exact caso (E 2) (E_Wd' 2 (by norm_num) (by norm_num)) (by norm_num [Bc, E, Finsupp.single_apply]) h2
    · exact caso (E 1) (E_Wd' 1 (by norm_num) (by norm_num)) (by norm_num [Bc, E, Finsupp.single_apply]) h1
  · -- caso `c ∉ n`: hay `r ∈ n` con `q r > 0` y `B(c, r) ≠ 0`
    -- un vector temporal `y` de `n` en la ventana
    obtain ⟨w, hwn, hwΩ⟩ := n.2.2
    obtain ⟨s, hs, y, hy, rfl, hy0, hy1, hy2⟩ := parte_ventana ha (hnPn hwn)
    have hyn : y ∈ n.1 := by simpa using sub_mem hwn (hSn hs)
    have hqy : qL y < 0 := by
      have := qL_ge3 (s + y); rw [← hy0, ← hy1, ← hy2] at this
      rw [qL_Wd hy]; have : qL (s + y) < 0 := hwΩ; linarith
    have hqy' : y 1 ^ 2 + y 2 ^ 2 - y 0 ^ 2 < 0 := by rw [← qL_Wd hy]; exact hqy
    have hBy : Bc y ≠ 0 := Bc_temporal (by linarith)
    -- un segundo vector `x` de `n` en la ventana, fuera de `S a + ⟨y⟩`
    obtain ⟨hvy, dvy⟩ := paso (vS ha) (Wd_mono_a ha hy)
      (fun h => by
        have h0 : y 0 = 0 := apply_eq_zero_of_mem_S h ha
        rw [h0] at hqy'; nlinarith [sq_nonneg (y 1), sq_nonneg (y 2)])
    rw [dimRel_S] at dvy
    have hlt : S ℚ a ⊔ ℚ ∙ y < n.1 := lt_of_le_of_ne
      (sup_le hSn ((Submodule.span_singleton_le_iff_mem _ _).2 hyn)) fun h => by
        have := congrArg dimRel h; omega
    obtain ⟨x₀, hx₀n, hx₀⟩ := SetLike.exists_of_lt hlt
    obtain ⟨s', hs', x, hx, rfl, -, -, -⟩ := parte_ventana ha (hnPn hx₀n)
    have hxn : x ∈ n.1 := by simpa using sub_mem hx₀n (hSn hs')
    have hxy : x ∉ S ℚ a ⊔ ℚ ∙ y := fun h => hx₀ (add_mem (Submodule.mem_sup_left hs') h)
    -- `z = B(c,y) x − B(c,x) y`: en `n`, en el plano tangente, no nulo
    obtain ⟨z, hz⟩ : ∃ z : ℤ →₀ ℚ, z = Bc y • x - Bc x • y := ⟨_, rfl⟩
    have hzn : z ∈ n.1 := by
      rw [hz]; exact sub_mem (Submodule.smul_mem _ _ hxn) (Submodule.smul_mem _ _ hyn)
    have hzW : z ∈ Wd ℚ 0 3 := by
      rw [hz]; exact sub_mem (Submodule.smul_mem _ _ hx) (Submodule.smul_mem _ _ hy)
    have hBz : Bc z = 0 := by
      rw [hz]; simp only [Bc, Finsupp.coe_sub, Finsupp.coe_smul, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul]; ring
    have hz0 : z ≠ 0 := fun h => hxy (by
      have : x = (Bc x / Bc y) • y := by
        have e : Bc y • x = Bc x • y := sub_eq_zero.1 (by rw [← hz]; exact h)
        rw [div_eq_mul_inv, mul_comm, mul_smul, ← e, smul_smul, inv_mul_cancel₀ hBy, one_smul]
      rw [this]
      exact Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))
    have hzT := tangente_no_temporal hBz
    -- `z` es espacial: si fuera nulo, sería múltiplo de `c` y `c` estaría en `n`
    have hzpos : z 0 ^ 2 < z 1 ^ 2 + z 2 ^ 2 := by
      rcases lt_or_eq_of_le hzT with h | h
      · exact h
      · exfalso
        have hB' : -5 * z 0 + 3 * z 1 + 4 * z 2 = 0 := hBz
        have hsq : (4 * z 1 - 3 * z 2) ^ 2 = 0 := by
          linear_combination (-25) * h + (-(5 * z 0 + 3 * z 1 + 4 * z 2)) * hB'
        have e2 : z 2 = 4 / 3 * z 1 := by have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hsq; linarith
        have e0 : z 0 = 5 / 3 * z 1 := by linarith
        have hz1 : z 1 ≠ 0 := fun h1 => hz0 (by
          rw [Wd03_eq hzW, e0, e2, h1]; simp)
        apply hc
        have k0 : 3 / z 1 * (5 / 3 * z 1) = 5 := by field_simp <;> ring
        have k1 : 3 / z 1 * z 1 = 3 := by field_simp
        have k2 : 3 / z 1 * (4 / 3 * z 1) = 4 := by field_simp <;> ring
        have : (3 / z 1) • z = cB := by
          calc (3 / z 1) • z = (3 / z 1) • (z 0 • E 0 + z 1 • E 1 + z 2 • E 2) :=
                congrArg _ (Wd03_eq hzW)
            _ = cB := by rw [e0, e2]; simp only [cB, smul_add, smul_smul]; rw [k0, k1, k2]
        rw [← this]; exact Submodule.smul_mem _ _ hzn
    -- `r = z + t y` con `t > 0` chico: `q r > 0` y `B(c,r) = t B(c,y) ≠ 0`
    set Q := z 1 ^ 2 + z 2 ^ 2 - z 0 ^ 2 with hQ
    set P := z 1 * y 1 + z 2 * y 2 - z 0 * y 0 with hP
    set R := y 1 ^ 2 + y 2 ^ 2 - y 0 ^ 2 with hR
    have hQ0 : 0 < Q := by linarith
    set K := 2 * |P| + |R| + Q with hK
    have hK0 : 0 < K := by have := abs_nonneg P; have := abs_nonneg R; linarith
    set t := Q / (2 * K) with ht
    have ht0 : 0 < t := div_pos hQ0 (by linarith)
    have htK : t * K = Q / 2 := by rw [ht]; field_simp
    have ht1 : t ≤ 1 := by
      rw [ht, div_le_one (by linarith)]; have := abs_nonneg P; have := abs_nonneg R; linarith
    obtain ⟨r, hr⟩ : ∃ r : ℤ →₀ ℚ, r = z + t • y := ⟨_, rfl⟩
    have hrW : r ∈ Wd ℚ 0 3 := by rw [hr]; exact add_mem hzW (Submodule.smul_mem _ _ hy)
    have hrn : r ∈ n.1 := by rw [hr]; exact add_mem hzn (Submodule.smul_mem _ _ hyn)
    have hr0 : r 0 = z 0 + t * y 0 := by rw [hr]; simp
    have hr1 : r 1 = z 1 + t * y 1 := by rw [hr]; simp
    have hr2 : r 2 = z 2 + t * y 2 := by rw [hr]; simp
    have hBr : Bc r ≠ 0 := by
      have : Bc r = t * Bc y := by
        simp only [Bc] at hBz ⊢; rw [hr0, hr1, hr2]; linarith
      rw [this]; exact mul_ne_zero ht0.ne' hBy
    have hrq : r 0 ^ 2 ≤ r 1 ^ 2 + r 2 ^ 2 := by
      rw [hr0, hr1, hr2]
      have e : (z 1 + t * y 1) ^ 2 + (z 2 + t * y 2) ^ 2 - (z 0 + t * y 0) ^ 2
          = Q + 2 * t * P + t ^ 2 * R := by rw [hQ, hP, hR]; ring
      have h1 : -(2 * t * |P|) ≤ 2 * t * P := by
        have := neg_abs_le P; nlinarith
      have h2 : -(t ^ 2 * |R|) ≤ t ^ 2 * R := by
        have := neg_abs_le R; nlinarith [sq_nonneg t]
      have h3 : t ^ 2 * |R| ≤ t * |R| := by
        have : t ^ 2 ≤ t := by nlinarith
        exact mul_le_mul_of_nonneg_right this (abs_nonneg R)
      have h4 : t * (2 * |P| + |R|) = t * K - t * Q := by rw [hK]; ring
      have h5 : 0 ≤ t * Q := mul_nonneg ht0.le hQ0.le
      linarith
    refine fin r hrW hBr fun k hk dk => no_corta ha (v := r) hrq ?_
    have hcr : S ℚ a ⊔ ℚ ∙ r ≤ k.1 ⊓ n.1 := le_inf
      (by rw [hk]; exact sup_le (le_sup_left.trans le_sup_left) (le_sup_right))
      (sup_le hSn ((Submodule.span_singleton_le_iff_mem _ _).2 hrn))
    obtain ⟨hvr, dvr⟩ := paso (vS ha) (Wd_mono_a ha hrW)
      (not_mem_of_le_Pl (S_le_Pl ha (-5) 3 4) (by simp; exact fun h => hBr (by simp only [Bc]; linarith)))
    exact inter_eq ⟨a, 3, hvr⟩ (by rw [dvr, dimRel_S]) dk hcr
      (show cB ∈ k.1 by rw [hk]; exact Submodule.mem_sup_left (Submodule.mem_sup_right
        (Submodule.mem_span_singleton_self _))) hc

/-! ## Concurrencia vista desde un punto exterior -/

theorem sup_klein (X Y : Klein) : X ⇧ Y = X ⊔ Y := by
  obtain ⟨-, h1, h2⟩ := arriba_specO X Y
  apply le_antisymm
  · exact RedGraduada.u_iff.1
      (prop34aO (RedGraduada.u_iff.2 le_sup_left) (RedGraduada.u_iff.2 le_sup_right))
  · exact sup_le (RedGraduada.u_iff.1 h1) (RedGraduada.u_iff.1 h2)

theorem sup_coe (X Y : Klein) : (X ⇧ Y).1 = X.1 ⊔ Y.1 := by rw [sup_klein]; rfl

/-- Un punto de `F_a` fuera de `Pn` corta a `Pn` solo en `S a`. -/
theorem ext_inf {a : ℤ} (ha : a ≤ 0) {O Pn : Klein} (hO : (fondoKlein ha).Punto O)
    (hOP : ¬ O ≤ Pn) (hSP : S ℚ a ≤ Pn.1) : O.1 ⊓ Pn.1 ≤ S ℚ a := by
  obtain ⟨hOF, dO⟩ := hO
  have hSO : S ℚ a ≤ O.1 := hOF
  have dO' : dimRel O.1 = a + 1 := dO
  have hc := LinOmega.conm_inf O Pn
  have hlt : O.1 ⊓ Pn.1 < O.1 := lt_of_le_of_ne inf_le_left fun h =>
    hOP (LinOmega.le_def.2 (by rw [← h]; exact inf_le_right))
  have d1 := dimRel_lt_of hc O.2.1 hlt
  have d2 := dimRel_le_of (conm_S a) hc (le_inf hSO hSP)
  rw [dimRel_S] at d2
  obtain ⟨a', b, -, h1, h2⟩ := ventana2 (conm_S a) hc
  exact (eq_of_le_dimRel h1 h2 (le_inf hSO hSP) (by rw [dimRel_S]; omega)).symm.le

/-- **Concurrencia en Klein.** Vista desde cualquier punto `O` de `F_a` fuera del plano `Pn`, una
recta `k` de `Pn` concurre con `ℓ` y `m` si y solo si contiene a `L = ℓ ∩ m`. -/
theorem concurre_iff {a : ℤ} (ha : a ≤ 0) {O Pn ℓ m k : Klein} {L : Submodule ℚ (ℤ →₀ ℚ)}
    (hL : Conm L) (hO : (fondoKlein ha).Punto O) (hOP : ¬ O ≤ Pn) (hSP : S ℚ a ≤ Pn.1)
    (hSk : S ℚ a ≤ k.1) (hSm : S ℚ a ≤ m.1) (hlP : ℓ ≤ Pn) (hmP : m ≤ Pn) (hkP : k ≤ Pn)
    (hLl : L ≤ ℓ.1) (hLm : L ≤ m.1) (hlm : ℓ.1 ⊓ m.1 ≤ L) :
    Fondo.Concurre O ℓ m k ↔ L ≤ k.1 := by
  have hOS := ext_inf ha hO hOP hSP
  have hm := LinOmega.le_def.1 hmP
  have hk := LinOmega.le_def.1 hkP
  have hl := LinOmega.le_def.1 hlP
  constructor
  · intro h
    obtain ⟨g, hg, hgΩ⟩ := O.2.2
    obtain ⟨T, hT⟩ : ∃ T : Klein, T.1 = O.1 ⊔ L :=
      ⟨⟨_, conm_sup (K := ℚ) O.2.1 hL, g, Submodule.mem_sup_left hg, hgΩ⟩, rfl⟩
    have h1 : T ≤ᵤ O ⇧ ℓ := RedGraduada.u_iff.2 (LinOmega.le_def.2 (by
      rw [hT, sup_coe]; exact sup_le_sup_left hLl _))
    have h2 : T ≤ᵤ O ⇧ m := RedGraduada.u_iff.2 (LinOmega.le_def.2 (by
      rw [hT, sup_coe]; exact sup_le_sup_left hLm _))
    have h3 := LinOmega.le_def.1 (RedGraduada.u_iff.1 (h T h1 h2))
    rw [hT, sup_coe] at h3
    intro x hx
    have hxO : x ∈ O.1 ⊔ k.1 := h3 (Submodule.mem_sup_right hx)
    have hxP : x ∈ Pn.1 := hm (hLm hx)
    have e : (k.1 ⊔ O.1) ⊓ Pn.1 = k.1 ⊔ O.1 ⊓ Pn.1 := sup_inf_assoc_of_le O.1 hk
    have hx2 : x ∈ k.1 ⊔ O.1 ⊓ Pn.1 := by
      rw [← e]; exact Submodule.mem_inf.2 ⟨by rwa [sup_comm], hxP⟩
    exact (sup_le le_rfl (hOS.trans hSk) : k.1 ⊔ O.1 ⊓ Pn.1 ≤ k.1) hx2
  · intro hLk t h1 h2
    have e1 := LinOmega.le_def.1 (RedGraduada.u_iff.1 h1)
    have e2 := LinOmega.le_def.1 (RedGraduada.u_iff.1 h2)
    rw [sup_coe] at e1 e2
    refine RedGraduada.u_iff.2 (LinOmega.le_def.2 ?_)
    rw [sup_coe]
    have hmO : (m.1 ⊔ O.1) ⊓ Pn.1 = m.1 ⊔ O.1 ⊓ Pn.1 := sup_inf_assoc_of_le O.1 hm
    have key : ℓ.1 ⊓ (O.1 ⊔ m.1) ≤ L :=
      calc ℓ.1 ⊓ (O.1 ⊔ m.1) ≤ ℓ.1 ⊓ ((m.1 ⊔ O.1) ⊓ Pn.1) :=
            le_inf inf_le_left (le_inf (by rw [sup_comm]; exact inf_le_right) (inf_le_left.trans hl))
        _ ≤ ℓ.1 ⊓ m.1 := by rw [hmO]; exact inf_le_inf_left _ (sup_le le_rfl (hOS.trans hSm))
        _ ≤ L := hlm
    have hmod : (O.1 ⊔ ℓ.1) ⊓ (O.1 ⊔ m.1) = O.1 ⊔ ℓ.1 ⊓ (O.1 ⊔ m.1) :=
      sup_inf_assoc_of_le ℓ.1 le_sup_left
    calc t.1 ≤ (O.1 ⊔ ℓ.1) ⊓ (O.1 ⊔ m.1) := le_inf e1 e2
      _ = O.1 ⊔ ℓ.1 ⊓ (O.1 ⊔ m.1) := hmod
      _ ≤ O.1 ⊔ k.1 := sup_le_sup_left (key.trans hLk) _

/-- `v = 2e₀ + e₃`, temporal y fuera del plano. -/
noncomputable abbrev vO : ℤ →₀ ℚ := (2 : ℚ) • E 0 + E 3

/-- Hay un punto de `F_a` fuera del plano `Pn`. -/
theorem exterior_existe {a : ℤ} (ha : a ≤ 0) {Pn : Klein} (hPn : Pn.1 = S ℚ a ⊔ Wd ℚ 0 3) :
    ∃ O : Klein, (fondoKlein ha).Exterior Pn O := by
  have hv4 : vO ∈ Wd ℚ a 4 :=
    add_mem (Submodule.smul_mem _ _ (single_mem_supported ℚ _ ⟨ha, by norm_num⟩))
      (single_mem_supported ℚ _ ⟨by omega, by norm_num⟩)
  have v3 : vO 3 = 1 := by simp [vO, E, Finsupp.single_apply]
  have hnS : vO ∉ S ℚ a := fun h => by
    have := apply_eq_zero_of_mem_S h (show a ≤ 3 by omega)
    rw [v3] at this; exact one_ne_zero this
  obtain ⟨hv, hd⟩ := paso ((vS ha).ext le_rfl (by norm_num)) hv4 hnS
  have hs : vO.support ⊆ ({0, 3} : Finset ℤ) := by
    intro i hi
    rw [Finsupp.mem_support_iff] at hi
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_contra h
    push_neg at h
    apply hi
    simp [vO, E, Finsupp.single_apply, h.1, h.2, Ne.symm h.1, Ne.symm h.2]
  have hq : vO ∈ OmegaH := by
    show qL vO < 0
    rw [qL_eq_sum hs]; simp [vO, E, Finsupp.single_apply]; norm_num
  refine ⟨⟨S ℚ a ⊔ ℚ ∙ vO, ⟨a, 4, hv⟩, vO,
    Submodule.mem_sup_right (Submodule.mem_span_singleton_self _), hq⟩,
    ⟨(mem_fondoKlein ha).2 (show S ℚ a ≤ S ℚ a ⊔ ℚ ∙ vO from le_sup_left), ?_⟩, fun h => ?_⟩
  · show dimRel (S ℚ a ⊔ ℚ ∙ vO) = a + 1; rw [hd, dimRel_S]
  · have hm : vO ∈ S ℚ a ⊔ Wd ℚ 0 3 := by
      rw [← hPn]
      exact LinOmega.le_def.1 (RedGraduada.u_iff.1 h)
        (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
    obtain ⟨s', hs', w, hw, hsw⟩ := Submodule.mem_sup.1 hm
    have h1 := apply_eq_zero_of_mem_S hs' (show a ≤ 3 by omega)
    have h2 : w 3 = 0 := by
      by_contra hne
      have := (mem_supported ℚ w).1 hw (Finsupp.mem_support_iff.2 hne)
      simp at this
    have := congrArg (· 3) hsw
    simp only [Finsupp.coe_add, Pi.add_apply, h1, h2, v3] at this
    norm_num at this

/-! ## El teorema: en Klein hay ultraparalelas y asintóticas, en niveles negativos -/

theorem cB_eq : cB = (5 : ℚ) • E 0 + y := by simp only [cB, y]; abel

/-- **Asintóticas y ultraparalelas en Klein, con niveles negativos.** Sobre el fondo ideal
`S a` (`a ≤ 0`), en el plano `Pn = S a + ⟨e₀, e₁, e₂⟩`, con `ℓ = S a + ⟨5e₀+3e₁, e₂⟩`,
`ℓ₁ = S a + ⟨e₀, e₂⟩` y `ℓ₂ = S a + ⟨e₀, 3e₁+4e₂⟩`: `ℓ` y `ℓ₁` son **ultraparalelas** (punto
ideal `⟨e₂⟩`, polar `⟨e₀, e₁⟩`) y `ℓ` y `ℓ₂` son **asintóticas** (punto ideal
`⟨5e₀+3e₁+4e₂⟩`, del borde). Solo incidencia: sin orden y sin axiomas nuevos. -/
theorem klein_asint_ultra_de {a : ℤ} (ha : a ≤ 0) {ℓ ℓ₁ ℓ₂ Pn : Klein}
    (hℓ : ℓ.1 = S ℚ a ⊔ ℚ ∙ u ⊔ ℚ ∙ E 2) (hℓ₁ : ℓ₁.1 = S ℚ a ⊔ ℚ ∙ E 0 ⊔ ℚ ∙ E 2)
    (hℓ₂ : ℓ₂.1 = S ℚ a ⊔ ℚ ∙ E 0 ⊔ ℚ ∙ y) (hPn : Pn.1 = S ℚ a ⊔ Wd ℚ 0 3) :
    (fondoKlein ha).Plano Pn ∧
      (fondoKlein ha).Ultraparalelas Pn ℓ ℓ₁ ∧ (fondoKlein ha).Asintoticas Pn ℓ ℓ₂ := by
  obtain ⟨vL, dL, pL⟩ := vℓ ha
  obtain ⟨vL1, dL1, -⟩ := vℓ1 ha
  obtain ⟨vL2, dL2, -⟩ := vℓ2 ha
  obtain ⟨vPi', dPi⟩ := vPi ha
  obtain ⟨vN, dN⟩ := vN0 ha
  have e0Ω := E0_omega
  have hE0 : E 0 ∈ Wd ℚ 0 3 := E_Wd' 0 le_rfl (by norm_num)
  have hE1 : E 1 ∈ Wd ℚ 0 3 := E_Wd' 1 (by norm_num) (by norm_num)
  have E2W : E 2 ∈ Wd ℚ 0 3 := E_Wd' 2 (by norm_num) (by norm_num)
  have mE2 : ∀ {W : Submodule ℚ (ℤ →₀ ℚ)}, E 2 ∈ W ⊔ ℚ ∙ E 2 :=
    Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  have mu : u ∈ S ℚ a ⊔ ℚ ∙ u ⊔ ℚ ∙ E 2 :=
    Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
  have m0 : ∀ {v : ℤ →₀ ℚ}, E 0 ∈ S ℚ a ⊔ ℚ ∙ E 0 ⊔ ℚ ∙ v :=
    Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
  obtain ⟨n₀, hn₀⟩ : ∃ n₀ : Klein, n₀.1 = S ℚ a ⊔ ℚ ∙ E 0 ⊔ ℚ ∙ E 1 :=
    ⟨⟨_, ⟨a, 3, vN⟩, _, m0, e0Ω⟩, rfl⟩
  have SL : ∀ {v w : ℤ →₀ ℚ}, S ℚ a ≤ S ℚ a ⊔ ℚ ∙ v ⊔ ℚ ∙ w := by
    intro v w; exact le_sup_left.trans le_sup_left
  have mkRec : ∀ {X : Klein} {v w : ℤ →₀ ℚ}, X.1 = S ℚ a ⊔ ℚ ∙ v ⊔ ℚ ∙ w →
      dimRel X.1 = a + 2 → (fondoKlein ha).Recta X := fun h d =>
    ⟨(mem_fondoKlein ha).2 (by rw [h]; exact SL), d⟩
  have rℓ := mkRec hℓ (by rw [hℓ, dL])
  have rℓ₁ := mkRec hℓ₁ (by rw [hℓ₁, dL1])
  have rℓ₂ := mkRec hℓ₂ (by rw [hℓ₂, dL2])
  have rn₀ := mkRec hn₀ (by rw [hn₀, dN])
  have le_Pn : ∀ {X : Klein} {v w : ℤ →₀ ℚ}, X.1 = S ℚ a ⊔ ℚ ∙ v ⊔ ℚ ∙ w →
      v ∈ Wd ℚ 0 3 → w ∈ Wd ℚ 0 3 → X ≤ Pn := fun h hv hw =>
    LinOmega.le_def.2 (by
      rw [h, hPn]; exact sup_le (sup_le le_sup_left (le_Pi hv)) (le_Pi hw))
  have ℓP := le_Pn hℓ u_Wd E2W
  have ℓ₁P := le_Pn hℓ₁ hE0 E2W
  have ℓ₂P := le_Pn hℓ₂ hE0 y_Wd
  have hSP : S ℚ a ≤ Pn.1 := by rw [hPn]; exact le_sup_left
  have e0ℓ : E 0 ∉ ℓ.1 := by rw [hℓ]; exact not_mem_of_le_Pl pL (by simp)
  have L1ℓ : S ℚ a ⊔ ℚ ∙ E 2 ≤ ℓ.1 := by rw [hℓ]; exact sup_le SL le_sup_right
  have L1ℓ₁ : S ℚ a ⊔ ℚ ∙ E 2 ≤ ℓ₁.1 := by rw [hℓ₁]; exact sup_le SL le_sup_right
  have cBℓ : cB ∈ ℓ.1 := by
    rw [hℓ]; exact add_mem mu (Submodule.smul_mem _ _ mE2)
  have cBℓ₂ : cB ∈ ℓ₂.1 := by
    rw [hℓ₂, cB_eq]
    exact add_mem (Submodule.smul_mem _ _ m0)
      (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
  have L2ℓ : S ℚ a ⊔ ℚ ∙ cB ≤ ℓ.1 :=
    sup_le (by rw [hℓ]; exact SL) ((Submodule.span_singleton_le_iff_mem _ _).2 cBℓ)
  have L2ℓ₂ : S ℚ a ⊔ ℚ ∙ cB ≤ ℓ₂.1 :=
    sup_le (by rw [hℓ₂]; exact SL) ((Submodule.span_singleton_le_iff_mem _ _).2 cBℓ₂)
  have I1 : ℓ₁.1 ⊓ ℓ.1 ≤ S ℚ a ⊔ ℚ ∙ E 2 :=
    inter_eq ⟨a, 3, (vSe2 ha).1⟩ (vSe2 ha).2 (by rw [hℓ₁, dL1]) (le_inf L1ℓ₁ L1ℓ)
      (by rw [hℓ₁]; exact m0) e0ℓ
  have I2 : ℓ₂.1 ⊓ ℓ.1 ≤ S ℚ a ⊔ ℚ ∙ cB :=
    inter_eq ⟨a, 3, (vSc ha).1⟩ (vSc ha).2 (by rw [hℓ₂, dL2]) (le_inf L2ℓ₂ L2ℓ)
      (by rw [hℓ₂]; exact m0) e0ℓ
  have ne1 : ¬ ℓ ≅ₜ ℓ₁ := fun h => e0ℓ (by
    rw [RedGraduada.cong_iff.1 h, hℓ₁]; exact m0)
  have ne2 : ¬ ℓ ≅ₜ ℓ₂ := fun h => e0ℓ (by
    rw [RedGraduada.cong_iff.1 h, hℓ₂]; exact m0)
  have ext := exterior_existe ha hPn
  have nP : ∀ {O : Klein}, ¬ O ≤ᵤ Pn → ¬ O ≤ Pn := fun h h' => h (RedGraduada.u_iff.2 h')
  refine ⟨
    ⟨(mem_fondoKlein ha).2 hSP, by show dimRel Pn.1 = a + 3; rw [hPn, dPi]⟩,
    ⟨⟨rℓ, rℓ₁, RedGraduada.u_iff.2 ℓP, RedGraduada.u_iff.2 ℓ₁P, ne1,
      no_corta ha (v := E 2) (by simp) I1⟩, ext, ?_⟩,
    ⟨⟨rℓ, rℓ₂, RedGraduada.u_iff.2 ℓP, RedGraduada.u_iff.2 ℓ₂P, ne2,
      no_corta ha (v := cB) (by simp; norm_num) I2⟩, ext, ?_⟩⟩
  · rintro O ⟨hO, hOP⟩
    refine ⟨n₀, rn₀, RedGraduada.u_iff.2 (le_Pn hn₀ hE0 hE1), fun k hk hkP hc => ?_⟩
    have hkP' := RedGraduada.u_iff.1 hkP
    have hL := (concurre_iff ha ⟨a, 3, (vSe2 ha).1⟩ hO (nP hOP) hSP hk.1
      (by rw [hℓ₁]; exact SL) ℓP ℓ₁P hkP' L1ℓ L1ℓ₁ (by rw [inf_comm]; exact I1)).1 hc
    exact polar_e2 ha hn₀ hPn hL hkP'
  · rintro O ⟨hO, hOP⟩ ⟨n, hn, hnP, hall⟩
    refine borde_c ha hPn (by rw [hPn, dPi]) hn hnP fun k hLk dk hkP => ?_
    have hSk : S ℚ a ≤ k.1 := le_sup_left.trans hLk
    exact hall k ⟨(mem_fondoKlein ha).2 hSk, dk⟩ (RedGraduada.u_iff.2 hkP)
      ((concurre_iff ha ⟨a, 3, (vSc ha).1⟩ hO (nP hOP) hSP hSk (by rw [hℓ₂]; exact SL)
        ℓP ℓ₂P hkP L2ℓ L2ℓ₂ (by rw [inf_comm]; exact I2)).2 hLk)

theorem klein_asintoticas_ultraparalelas {a : ℤ} (ha : a ≤ 0) :
    ∃ ℓ ℓ₁ ℓ₂ Pn : Klein, (fondoKlein ha).Plano Pn ∧
      (fondoKlein ha).Ultraparalelas Pn ℓ ℓ₁ ∧ (fondoKlein ha).Asintoticas Pn ℓ ℓ₂ := by
  obtain ⟨vL, -, -⟩ := vℓ ha
  obtain ⟨vL1, -, -⟩ := vℓ1 ha
  obtain ⟨vL2, -, -⟩ := vℓ2 ha
  obtain ⟨vPi', -⟩ := vPi ha
  have m0 : ∀ {v : ℤ →₀ ℚ}, E 0 ∈ S ℚ a ⊔ ℚ ∙ E 0 ⊔ ℚ ∙ v :=
    Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
  have mu : u ∈ S ℚ a ⊔ ℚ ∙ u ⊔ ℚ ∙ E 2 :=
    Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
  exact ⟨⟨_, ⟨a, 3, vL⟩, _, mu, u_omega⟩, ⟨_, ⟨a, 3, vL1⟩, _, m0, E0_omega⟩,
    ⟨_, ⟨a, 3, vL2⟩, _, m0, E0_omega⟩,
    ⟨_, ⟨a, 3, vPi'⟩, _, Submodule.mem_sup_right (E_Wd' 0 le_rfl (by norm_num)), E0_omega⟩,
    klein_asint_ultra_de ha rfl rfl rfl rfl⟩

/-- El mismo resultado con `a = −4`: puntos en el nivel `−3`, rectas en `−2`, plano en `−1`. -/
theorem klein_asintoticas_negativo :
    ∃ ℓ ℓ₁ ℓ₂ Pn : Klein, δ ℓ = -2 ∧ δ Pn = -1 ∧
      (fondoKlein (show (-4 : ℤ) ≤ 0 by norm_num)).Ultraparalelas Pn ℓ ℓ₁ ∧
      (fondoKlein (show (-4 : ℤ) ≤ 0 by norm_num)).Asintoticas Pn ℓ ℓ₂ := by
  obtain ⟨ℓ, ℓ₁, ℓ₂, Pn, pP, hu, has⟩ :=
    klein_asintoticas_ultraparalelas (show (-4 : ℤ) ≤ 0 by norm_num)
  exact ⟨ℓ, ℓ₁, ℓ₂, Pn, by rw [hu.1.1.2]; rfl, by rw [pP.2]; rfl, hu, has⟩

end Sato

end Dimz
