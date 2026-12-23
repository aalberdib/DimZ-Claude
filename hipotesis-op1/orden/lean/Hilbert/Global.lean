import Hilbert.Estructura

/-!
# Primer grupo de Hilbert (I1–I8, numeración del paper) en lectura global

Lectura global: "punto" = cualquier objeto de nivel 0, "recta" = nivel 1, "plano" = nivel 2,
"yace en" = `≤` (relaciones t/u del paper, en el cociente).
-/

namespace Hilbert

open EstructuraO

variable {P : Type*} [EstructuraO P]

/-- Para cada punto `a` y cada `k ≥ 1` hay otro punto cuyo supremo con `a` tiene nivel `k`.
Solo usa `arriba` (prop16a) y Ax3.a de la opción 1. Es la versión opción 1 de
`puntos_con_supremo_alto` de `dimz`. -/
theorem punto_con_supremo {a : P} (ha : δ a = 0) (k : ℤ) (hk : 1 ≤ k) :
    ∃ c, δ c = 0 ∧ c ≠ a ∧ δ (a ⊔ c) = k := by
  obtain ⟨b, hab, hb⟩ := arriba a k (by omega)
  obtain ⟨c, hc, hsup⟩ := ax3a a b (lt_of_le_of_δ hab (by omega)) 0 (by omega)
  refine ⟨c, hc, ?_, by rw [hsup, hb]⟩
  rintro rfl
  rw [sup_idem] at hsup
  rw [hsup] at ha
  omega

/-! ## I1 (existencia): refutado -/

/-- **I1 (existencia) es falso bajo la opción 1**: hay dos puntos distintos sin recta común. -/
theorem no_hilbert_I1 [Nonempty P] :
    ¬ ∀ a b : P, δ a = 0 → δ b = 0 → a ≠ b → ∃ r, δ r = 1 ∧ a ≤ r ∧ b ≤ r := by
  intro h
  obtain ⟨x⟩ := ‹Nonempty P›
  obtain ⟨a, ha⟩ := existe_punto x
  obtain ⟨c, hc, hne, hsup⟩ := punto_con_supremo ha 2 (by norm_num)
  obtain ⟨r, hr, har, hcr⟩ := h a c ha hc hne.symm
  exact no_ambos_bajo (by omega) ⟨har, hcr⟩

/-! ## I1 (unicidad) e I2: probados -/

/-- Si dos puntos distintos yacen en una recta, esa recta es su supremo. -/
theorem recta_eq_sup {a b r : P} (ha : δ a = 0) (hb : δ b = 0) (hne : a ≠ b)
    (hr : δ r = 1) (har : a ≤ r) (hbr : b ≤ r) : a ⊔ b = r :=
  eq_of_le_of_δ (sup_le har hbr) (by have := uno_le_δ_sup ha hb hne; omega)

/-- **I1 (unicidad) / I2**: dos puntos distintos determinan a lo sumo una recta. -/
theorem hilbert_I2 {a b r s : P} (ha : δ a = 0) (hb : δ b = 0) (hne : a ≠ b)
    (hr : δ r = 1) (har : a ≤ r) (hbr : b ≤ r)
    (hs : δ s = 1) (has : a ≤ s) (hbs : b ≤ s) : r = s := by
  rw [← recta_eq_sup ha hb hne hr har hbr, recta_eq_sup ha hb hne hs has hbs]

/-! ## I3 (existencia): refutado; versión relativizada: probada con Ax4 -/

/-- **I3 es falso bajo la opción 1**: hay tres puntos distintos no colineales sin plano común. -/
theorem no_hilbert_I3 [Nonempty P] :
    ¬ ∀ a b c : P, δ a = 0 → δ b = 0 → δ c = 0 → a ≠ b → a ≠ c → b ≠ c →
      ¬ Colineales a b c → ∃ k, δ k = 2 ∧ a ≤ k ∧ b ≤ k ∧ c ≤ k := by
  intro h
  obtain ⟨x⟩ := ‹Nonempty P›
  obtain ⟨a, ha⟩ := existe_punto x
  obtain ⟨c, hc, hca, hac⟩ := punto_con_supremo ha 3 (by norm_num)
  obtain ⟨b, hb, hba, hab⟩ := punto_con_supremo ha 1 le_rfl
  have hbc : b ≠ c := by rintro rfl; omega
  have hnc : ¬ Colineales a b c := by
    rintro ⟨r, hr, har, -, hcr⟩
    exact no_ambos_bajo (by omega) ⟨har, hcr⟩
  obtain ⟨k, hk, hak, -, hck⟩ := h a b c ha hb hc hba.symm hca.symm hbc hnc
  exact no_ambos_bajo (by omega) ⟨hak, hck⟩

lemma sup_rectas_eq {a b c : P} : a ⊔ b ⊔ (a ⊔ c) = a ⊔ b ⊔ c :=
  le_antisymm (sup_le le_sup_left (sup_le (le_sup_left.trans le_sup_left) le_sup_right))
    (sup_le le_sup_left (le_sup_right.trans le_sup_right))

/-- **I3 relativizado (interpretación d del paper)**: si `A↑B` y `A↑C` son rectas distintas,
`(A↑B)↑(A↑C)` es un plano. Usa Ax2.a (existe `m`) y Ax4 modular. -/
theorem hilbert_I3_rel [ModularO P] {a b c : P} (ha : δ a = 0)
    (hab : δ (a ⊔ b) = 1) (hac : δ (a ⊔ c) = 1) (hne : a ⊔ b ≠ a ⊔ c) :
    δ (a ⊔ b ⊔ c) = 2 := by
  obtain ⟨d, hd⟩ := inf_ex (a ⊔ b) (a ⊔ c) a le_sup_left le_sup_left
  have had : a ≤ d := le_glb hd le_sup_left le_sup_left
  have hd1 : δ d < 1 := by
    by_contra h
    have e1 := eq_of_le_of_δ (glb_le_left hd) (by omega)
    have e2 := eq_of_le_of_δ (glb_le_right hd) (by omega)
    exact hne (e1.symm.trans e2)
  have h0 := δ_mono had
  have hm := ModularO.modular _ _ _ hd
  rw [sup_rectas_eq] at hm
  omega

/-! ## I4 (unicidad del plano): probado -/

lemma sup3_eq_plano {a b c k : P} (hnc : ¬ Colineales a b c)
    (hk : δ k = 2) (hak : a ≤ k) (hbk : b ≤ k) (hck : c ≤ k) : a ⊔ b ⊔ c = k := by
  have h1 : a ≤ a ⊔ b ⊔ c := le_sup_left.trans le_sup_left
  have h2 : b ≤ a ⊔ b ⊔ c := le_sup_right.trans le_sup_left
  have h3 : c ≤ a ⊔ b ⊔ c := le_sup_right
  apply eq_of_le_of_δ (sup_le (sup_le hak hbk) hck)
  by_contra hlt
  have : δ (a ⊔ b ⊔ c) ≤ 1 := by omega
  obtain ⟨r, hjr, hr⟩ := arriba (a ⊔ b ⊔ c) 1 this
  exact hnc ⟨r, hr, h1.trans hjr, h2.trans hjr, h3.trans hjr⟩

/-- **I4**: tres puntos no colineales de un plano lo determinan (no requiere Ax3 ni Ax4). -/
theorem hilbert_I4 {a b c k l : P} (_ha : δ a = 0) (hnc : ¬ Colineales a b c)
    (hk : δ k = 2) (hak : a ≤ k) (hbk : b ≤ k) (hck : c ≤ k)
    (hl : δ l = 2) (hal : a ≤ l) (hbl : b ≤ l) (hcl : c ≤ l) : k = l := by
  rw [← sup3_eq_plano hnc hk hak hbk hck, sup3_eq_plano hnc hl hal hbl hcl]

/-! ## I5: probado -/

/-- **I5**: si dos puntos de una recta están en un plano, la recta está en el plano. -/
theorem hilbert_I5 {a b r k : P} (ha : δ a = 0) (hb : δ b = 0) (hne : a ≠ b)
    (hr : δ r = 1) (har : a ≤ r) (hbr : b ≤ r) (hak : a ≤ k) (hbk : b ≤ k) : r ≤ k := by
  rw [← recta_eq_sup ha hb hne hr har hbr]
  exact sup_le hak hbk

/-! ## I6: refutado globalmente; probado dentro de un espacio de nivel 3 con Ax4 -/

/-- **I6 es falso bajo la opción 1**: hay dos planos distintos con un único punto común.
Solo usa `arriba` y Ax3.b. (La salida del paper, "no hay objetos en [4]", es inconsistente:
ver `sin_nivel_cuatro_imposible` en dimz.) -/
theorem no_hilbert_I6 [Nonempty P] :
    ¬ ∀ k l a : P, δ k = 2 → δ l = 2 → k ≠ l → δ a = 0 → a ≤ k → a ≤ l →
      ∃ b, δ b = 0 ∧ b ≠ a ∧ b ≤ k ∧ b ≤ l := by
  intro h
  obtain ⟨x⟩ := ‹Nonempty P›
  obtain ⟨a, ha⟩ := existe_punto x
  obtain ⟨k, hak, hk⟩ := arriba a 2 (by omega)
  obtain ⟨d, hd, hg⟩ := ax3b a k (lt_of_le_of_δ hak (by omega)) 2 (by omega)
  have hkd : k ≠ d := by
    rintro rfl
    have := δ_mono (le_glb hg le_rfl le_rfl)
    omega
  obtain ⟨b, hb, hba, hbk, hbd⟩ := h k d a hk hd hkd ha hak (glb_le_right hg)
  exact hba (eq_of_le_of_δ (le_glb hg hbk hbd) (by omega))

/-- **I6 dentro de un espacio de nivel 3**: si dos planos distintos están bajo `Ω` (nivel 3)
y tienen un punto común, su intersección es una recta y tienen otro punto común. -/
theorem hilbert_I6_en_espacio [ModularO P] {k l a Ω : P}
    (hk : δ k = 2) (hl : δ l = 2) (hkl : k ≠ l) (ha : δ a = 0) (hak : a ≤ k) (hal : a ≤ l)
    (hΩ : δ Ω = 3) (hkΩ : k ≤ Ω) (hlΩ : l ≤ Ω) :
    ∃ g, IsGLB {k, l} g ∧ δ g = 1 ∧ ∃ b, δ b = 0 ∧ b ≠ a ∧ b ≤ k ∧ b ≤ l := by
  have hsup : δ (k ⊔ l) = 3 := by
    have h1 := δ_mono (sup_le hkΩ hlΩ)
    have h2 : k < k ⊔ l := by
      refine lt_of_le_of_ne le_sup_left (fun he => hkl ?_)
      have hlk : l ≤ k := calc l ≤ k ⊔ l := le_sup_right
        _ = k := he.symm
      exact (eq_of_le_of_δ hlk (by omega)).symm
    have := δ_lt h2
    omega
  obtain ⟨g, hg⟩ := inf_ex k l a hak hal
  have hm := ModularO.modular _ _ _ hg
  have hg1 : δ g = 1 := by omega
  have hag : a ≤ g := le_glb hg hak hal
  obtain ⟨c, hc, hsupc⟩ := ax3a a g (lt_of_le_of_δ hag (by omega)) 0 (by omega)
  have hcg : c ≤ g := hsupc ▸ le_sup_right
  refine ⟨g, hg, hg1, c, hc, ?_, hcg.trans (glb_le_left hg), hcg.trans (glb_le_right hg)⟩
  rintro rfl
  rw [sup_idem] at hsupc
  rw [← hsupc] at hg1
  omega

/-! ## I7: probado -/

/-- **I7 (rectas)**: toda recta tiene dos puntos distintos, y es su supremo. -/
theorem hilbert_I7_recta {r : P} (hr : δ r = 1) :
    ∃ a b, δ a = 0 ∧ δ b = 0 ∧ a ≠ b ∧ a ⊔ b = r := by
  obtain ⟨a, har, ha⟩ := abajo r 0 (by omega)
  obtain ⟨b, hb, hsup⟩ := ax3a a r (lt_of_le_of_δ har (by omega)) 0 (by omega)
  refine ⟨a, b, ha, hb, ?_, hsup⟩
  rintro rfl
  rw [sup_idem] at hsup
  rw [hsup] at ha
  omega

/-- **I7 (planos)**: todo plano tiene tres puntos no colineales. -/
theorem hilbert_I7_plano {k : P} (hk : δ k = 2) :
    ∃ a b c, δ a = 0 ∧ δ b = 0 ∧ δ c = 0 ∧ a ≤ k ∧ b ≤ k ∧ c ≤ k ∧ ¬ Colineales a b c := by
  obtain ⟨r, hrk, hr⟩ := abajo k 1 (by omega)
  obtain ⟨a, b, ha, hb, hab, hsup⟩ := hilbert_I7_recta hr
  obtain ⟨c, hc, hrc⟩ := ax3a r k (lt_of_le_of_δ hrk (by omega)) 0 (by omega)
  have har : a ≤ r := hsup ▸ le_sup_left
  have hbr : b ≤ r := hsup ▸ le_sup_right
  refine ⟨a, b, c, ha, hb, hc, har.trans hrk, hbr.trans hrk, hrc ▸ le_sup_right, ?_⟩
  rintro ⟨s, hs, has, hbs, hcs⟩
  have hrs : r = s := by rw [← hsup]; exact recta_eq_sup ha hb hab hs has hbs
  subst hrs
  have : r ⊔ c = r := sup_eq_left.mpr hcs
  rw [this] at hrc
  rw [hrc] at hr
  omega

/-! ## I8: probado -/

/-- **I8**: hay cuatro puntos distintos dos a dos que no están en ningún plano.
(En lectura global es casi trivial: dos de ellos ya tienen supremo de nivel 3.) -/
theorem hilbert_I8 [Nonempty P] :
    ∃ a b c d : P, δ a = 0 ∧ δ b = 0 ∧ δ c = 0 ∧ δ d = 0 ∧
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ ¬ Coplanarios a b c d := by
  obtain ⟨x⟩ := ‹Nonempty P›
  obtain ⟨a, ha⟩ := existe_punto x
  obtain ⟨b, hb, hba, hab⟩ := punto_con_supremo ha 1 le_rfl
  obtain ⟨c, hc, hca, hac⟩ := punto_con_supremo ha 2 (by norm_num)
  obtain ⟨d, hd, hda, had⟩ := punto_con_supremo ha 3 (by norm_num)
  refine ⟨a, b, c, d, ha, hb, hc, hd, hba.symm, hca.symm, hda.symm, ?_, ?_, ?_, ?_⟩
  · rintro rfl; omega
  · rintro rfl; omega
  · rintro rfl; omega
  · rintro ⟨k, hk, hak, -, -, hdk⟩
    exact no_ambos_bajo (by omega) ⟨hak, hdk⟩

/-! ## Noción a del paper: "puntos distintos" y `m = −1` -/

/-- Hay pares de puntos con `m` tan profundo como se quiera (`m = −k`). Solo usa `abajo` y
Ax3.b (versión abstracta de `pares_corte_profundoO`). -/
theorem pares_corte_profundo {a : P} (ha : δ a = 0) (k : ℤ) (hk : 1 ≤ k) :
    ∃ d g, δ d = 0 ∧ IsGLB {a, d} g ∧ δ g = -k := by
  obtain ⟨x, hxa, hx⟩ := abajo a (-k) (by omega)
  obtain ⟨d, hd, hg⟩ := ax3b x a (lt_of_le_of_δ hxa (by omega)) 0 (by omega)
  exact ⟨d, x, hd, hg, hx⟩

/-- Con Ax4: para dos puntos con `m`, `δ(A ⇧ B) = −m(A,B)`. -/
theorem δ_sup_puntos [ModularO P] {a b g : P} (ha : δ a = 0) (hb : δ b = 0)
    (hg : IsGLB {a, b} g) : δ (a ⊔ b) = - δ g := by
  have := ModularO.modular _ _ _ hg
  omega

/-- Con Ax4: dos puntos distintos con `m` están en una recta si y solo si `m(A,B) = −1`.
Es exactamente la interpretación a del paper, que por tanto no puede valer para todos los
pares de puntos (`pares_corte_profundo`). -/
theorem recta_iff_m [ModularO P] {a b g : P} (ha : δ a = 0) (hb : δ b = 0) (hne : a ≠ b)
    (hg : IsGLB {a, b} g) : (∃ r, δ r = 1 ∧ a ≤ r ∧ b ≤ r) ↔ δ g = -1 := by
  have h := δ_sup_puntos ha hb hg
  constructor
  · rintro ⟨r, hr, har, hbr⟩
    rw [recta_eq_sup ha hb hne hr har hbr] at h
    omega
  · intro hg1
    exact ⟨a ⊔ b, by omega, le_sup_left, le_sup_right⟩

end Hilbert
