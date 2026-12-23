import NoEuclidiana.KleinFondo
import NoEuclidiana.AfinPlayfair

/-!
# Playfair completo pide exactamente un hiperplano quitado

`LinΩ ℚ Ω` con una región `Ω` que **no corta a dos hiperplanos**: `f 0 ≠ 0` y `f 1 ≠ 0` para
todo `f ∈ Ω`. Es el caso de `DosH` (`Ω = {f 0 ≠ 0, f 1 ≠ 0}`) y de toda región con dos o más
hiperplanos coordenados quitados (`Ω_k = {f i ≠ 0 para 0 ≤ i < k}`, `k ≥ 2`).

Teorema (`dos_hiperplanos_no_playfair`): para todo `a ≤ 0`, la cola `S a` es un **fondo ideal**
de nivel `a` (`fondoOmega`, `fondoOmega_ideal`) sobre el que **falla la existencia de Playfair**:
hay un plano, una recta y un punto fuera de ella, todos sobre el fondo, tales que por el punto pasan
dos rectas distintas no secantes con la recta, y por eso ninguna paralela por dirección
(`ninguna_paralela_por_P`). Vale en los niveles `a + 1, a + 2, a + 3` con `a ≤ 0` cualquiera.

Junto con `afin_playfair_existencia` (un hiperplano: Playfair completo) y con el hecho de que sin
hiperplanos quitados todo par tiene `m` (no hay paralelas distintas), queda: en la familia de
hiperplanos coordenados quitados, **Playfair completo sobre el fondo ideal `S a` vale si y solo si
se quita exactamente un hiperplano** (`playfair_kH`).

Coordenadas del ejemplo en el plano `⟨e₀, e₁, z⟩` (con `z` de coordenadas `0, 0, 1` en `0, 1, 2`):
`P = ⟨e₀ + e₁ + 2z⟩`, `ℓ = ⟨2e₁ + z, 2e₀ + z⟩`, `ℓ₁ = ⟨P, 2e₁ + z⟩`, `ℓ₂ = ⟨P, 2e₀ + z⟩`;
`ℓ₁ ∩ ℓ` tiene `x₀ = 0` y `ℓ₂ ∩ ℓ` tiene `x₁ = 0`: los dos cortes caen en los hiperplanos quitados.
-/

set_option linter.style.show false
set_option linter.deprecated false
set_option linter.style.longLine false
set_option linter.unusedSectionVars false

namespace Dimz

namespace Sato

open Finsupp Module
open Conglomerado EstructuraConglomerado

section General

variable {Ω : Set (ℤ →₀ ℚ)} [Fact Ω.Nonempty]

theorem delta_omega (X : LinOmega ℚ Ω) : δ X = dimRel X.1 := rfl

/-- Criterio de «no secantes» en `LinΩ`. -/
theorem ns_omega {C D Pn : LinOmega ℚ Ω} (hδ : dimRel C.1 = dimRel D.1)
    (hPn : dimRel Pn.1 = dimRel D.1 + 1) (hCP : C ≤ Pn) (hDP : D ≤ Pn) (hx : ∃ x ∈ D.1, x ∉ C.1)
    (hq : ∀ g ∈ C.1 ⊓ D.1, g ∉ Ω) : ParaleloO C D := by
  refine ⟨by rw [delta_omega, delta_omega, hδ], Or.inr ⟨fun hm => ?_, ?_⟩⟩
  · obtain ⟨X, hXC, hXD⟩ := RedGraduada.mExiste_iff.1 hm
    obtain ⟨g, hg, hgΩ⟩ := X.2.2
    exact hq g (Submodule.mem_inf.2 ⟨hXC hg, hXD hg⟩) hgΩ
  · rw [RedGraduada.MValO_eq, delta_omega]
    show dimRel (C.1 ⊔ D.1) = dimRel C.1 + 1
    obtain ⟨a', b', -, hC', hD', hP'⟩ := ventana3 C.2.1 D.2.1 Pn.2.1
    obtain ⟨x, hxD, hxC⟩ := hx
    have hne : C.1 ≠ C.1 ⊔ D.1 := fun h => hxC (by rw [h]; exact Submodule.mem_sup_right hxD)
    have hlt : dimRel C.1 < dimRel (C.1 ⊔ D.1) :=
      dimRel_lt hC' (hC'.sup hD') (lt_of_le_of_ne le_sup_left hne)
    have hle : dimRel (C.1 ⊔ D.1) ≤ dimRel Pn.1 :=
      dimRel_le (hC'.sup hD') hP' (sup_le hCP hDP)
    omega

/-- El punto `S a + ⟨v⟩` sobre la cola, si `S a` no tiene vectores de `Ω`. -/
theorem punto_de_omega {a : ℤ} (hS : ∀ g ∈ S ℚ a, g ∉ Ω) {W : LinOmega ℚ Ω}
    (hSW : S ℚ a ≤ W.1) {v : ℤ →₀ ℚ} (hvW : v ∈ W.1) (hvΩ : v ∈ Ω) :
    ∃ p : LinOmega ℚ Ω, p.1 = S ℚ a ⊔ ℚ ∙ v ∧ dimRel p.1 = a + 1 := by
  obtain ⟨a₀, b, -, hS', hWv⟩ := ventana2 (conm_S a) W.2.1
  obtain ⟨a', ha', -, hvd⟩ := ventana_vec hWv hvW
  obtain ⟨hvp, hd⟩ := paso (hS'.ext ha' le_rfl) hvd (fun h => hS v h hvΩ)
  refine ⟨⟨S ℚ a ⊔ ℚ ∙ v, ⟨a', b, hvp⟩, v,
    Submodule.mem_sup_right (Submodule.mem_span_singleton_self _), hvΩ⟩, rfl, ?_⟩
  rw [hd, dimRel_S]

/-- **El fondo `F_a` de `LinΩ`**: los objetos que contienen a la cola `S a`, cuando `S a` no tiene
vectores de `Ω`. -/
noncomputable def fondoOmega {a : ℤ} (hS : ∀ g ∈ S ℚ a, g ∉ Ω) : Fondo (LinOmega ℚ Ω) where
  sobre := {W | S ℚ a ≤ W.1}
  nivel := a
  arriba := fun {_ _} hX hXY => by
    simp only [Set.mem_setOf_eq] at hX ⊢
    exact hX.trans (LinOmega.le_def.1 (RedGraduada.u_iff.1 hXY))
  encima := by
    intro X hX
    simp only [Set.mem_setOf_eq] at hX
    have hlt : S ℚ a < X.1 := lt_of_le_of_ne hX fun h => by
      obtain ⟨g, hg, hgΩ⟩ := X.2.2
      exact hS g (h ▸ hg) hgΩ
    have := dimRel_lt_of (conm_S a) X.2.1 hlt
    rw [dimRel_S] at this
    show a + 1 ≤ dimRel X.1
    omega
  mu_ge := by
    intro X Y hX hY
    simp only [Set.mem_setOf_eq] at hX hY
    rw [RedGraduada.infimoIdeal_eq_mu]
    show a ≤ dimRel (X.1 ⊓ Y.1)
    have := dimRel_le_of (conm_S a) (LinOmega.conm_inf X Y) (le_inf hX hY)
    rwa [dimRel_S] at this
  punto_bajo := by
    intro X hX
    simp only [Set.mem_setOf_eq] at hX ⊢
    obtain ⟨v, hvX, hvΩ⟩ := X.2.2
    obtain ⟨p, hp, hd⟩ := punto_de_omega hS hX hvX hvΩ
    refine ⟨p, by rw [hp]; exact le_sup_left, hd, RedGraduada.u_iff.2 ?_⟩
    exact LinOmega.le_def.2 (by
      rw [hp]; exact sup_le hX ((Submodule.span_singleton_le_iff_mem _ _).2 hvX))

end General

/-! ## Dos hiperplanos quitados -/

section DosH

variable {Ω : Set (ℤ →₀ ℚ)} [Fact Ω.Nonempty]
  (hΩ0 : ∀ f ∈ Ω, f 0 ≠ 0) (hΩ1 : ∀ f ∈ Ω, f 1 ≠ 0)
  {z : ℤ →₀ ℚ} {b : ℤ} (hb : 3 ≤ b) (hzW : z ∈ Wd ℚ 0 b)
  (hz0 : z 0 = 0) (hz1 : z 1 = 0) (hz2 : z 2 = 1)

/-- `p = e₀ + e₁ + 2z`. -/
noncomputable abbrev vp (z : ℤ →₀ ℚ) : ℤ →₀ ℚ := E 0 + E 1 + (2 : ℚ) • z
/-- `w₁ = 2e₁ + z` (en `x₀ = 0`). -/
noncomputable abbrev w1 (z : ℤ →₀ ℚ) : ℤ →₀ ℚ := (2 : ℚ) • E 1 + z
/-- `w₂ = 2e₀ + z` (en `x₁ = 0`). -/
noncomputable abbrev w2 (z : ℤ →₀ ℚ) : ℤ →₀ ℚ := (2 : ℚ) • E 0 + z

include hb hzW in
theorem E_Wdb {i : ℤ} (h0 : 0 ≤ i) (h3 : i < 3) : E i ∈ Wd ℚ 0 b :=
  supported_mono (Set.Ico_subset_Ico le_rfl hb) (E_Wd h0 h3)

include hb hzW in
theorem vecs_Wd : vp z ∈ Wd ℚ 0 b ∧ w1 z ∈ Wd ℚ 0 b ∧ w2 z ∈ Wd ℚ 0 b := by
  have e0 := E_Wdb hb hzW (i := 0) le_rfl (by norm_num)
  have e1 := E_Wdb hb hzW (i := 1) (by norm_num) (by norm_num)
  exact ⟨add_mem (add_mem e0 e1) (Submodule.smul_mem _ _ hzW),
    add_mem (Submodule.smul_mem _ _ e1) hzW, add_mem (Submodule.smul_mem _ _ e0) hzW⟩

include hz0 hz1 hz2 in
theorem coords :
    (vp z 0 = 1 ∧ vp z 1 = 1 ∧ vp z 2 = 2) ∧ (w1 z 0 = 0 ∧ w1 z 1 = 2 ∧ w1 z 2 = 1) ∧
      (w2 z 0 = 2 ∧ w2 z 1 = 0 ∧ w2 z 2 = 1) := by
  simp [E, Finsupp.single_apply, hz0, hz1, hz2]

include hΩ0 in
theorem S_sin_omega {a : ℤ} (ha : a ≤ 0) : ∀ g ∈ S ℚ a, g ∉ Ω := fun g hg hgΩ =>
  hΩ0 g hgΩ (apply_eq_zero_of_mem_S hg ha)

include hΩ0 hΩ1 hb hzW hz0 hz1 hz2 in
/-- **El plano con dos hiperplanos quitados**, en los niveles `a + 1, a + 2, a + 3`, `a ≤ 0`. -/
theorem dos_hiperplanos_plano {a : ℤ} (ha : a ≤ 0) (hp : vp z ∈ Ω) (hr : w1 z + w2 z ∈ Ω) :
    ∃ P ℓ ℓ₁ ℓ₂ Pn : LinOmega ℚ Ω,
      δ P = a + 1 ∧ δ ℓ = a + 2 ∧ δ ℓ₁ = a + 2 ∧ δ ℓ₂ = a + 2 ∧ δ Pn = a + 3 ∧
      S ℚ a ≤ P.1 ∧ S ℚ a ≤ ℓ.1 ∧
      ℓ ≤ Pn ∧ ℓ₁ ≤ Pn ∧ ℓ₂ ≤ Pn ∧ P ≤ ℓ₁ ∧ P ≤ ℓ₂ ∧ ¬ P ≤ ℓ ∧ ℓ₁ ≠ ℓ₂ ∧
      ParaleloO ℓ₁ ℓ ∧ ParaleloO ℓ₂ ℓ ∧ (∀ X : LinOmega ℚ Ω, P ≤ X → ¬ ParaleloDir X ℓ) ∧
      vp z ∈ Pn.1 ∧ w1 z + w2 z ∈ Pn.1 := by
  obtain ⟨⟨p0, p1, p2⟩, ⟨a0, a1, a2⟩, ⟨b0, b1, b2⟩⟩ := coords hz0 hz1 hz2
  obtain ⟨pW, aW, bW⟩ := vecs_Wd hb hzW
  have pW' := Wd_mono_left ha pW
  have aW' := Wd_mono_left ha aW
  have bW' := Wd_mono_left ha bW
  have vS : Ventana (S ℚ a) a b := ⟨by omega, le_rfl, S_mono (by omega)⟩
  -- P
  obtain ⟨vP, dP⟩ := paso vS pW' (not_mem_of_le_Pl (S_le_Pl ha 1 0 0) (by rw [p0, p1, p2]; norm_num))
  -- ℓ = S ⊔ w1 ⊔ w2
  obtain ⟨vA, dA⟩ := paso vS aW' (not_mem_of_le_Pl (S_le_Pl ha 0 1 0) (by rw [a0, a1, a2]; norm_num))
  obtain ⟨vL, dL⟩ := paso vA bW' (not_mem_of_le_Pl (sup_le (S_le_Pl ha 1 0 0)
    (span_le_Pl (by rw [a0, a1, a2]; norm_num))) (by rw [b0, b1, b2]; norm_num))
  have pL : S ℚ a ⊔ ℚ ∙ w1 z ⊔ ℚ ∙ w2 z ≤ Pl 1 1 (-2) :=
    sup_le (sup_le (S_le_Pl ha _ _ _) (span_le_Pl (by rw [a0, a1, a2]; norm_num)))
      (span_le_Pl (by rw [b0, b1, b2]; norm_num))
  -- ℓ₁ = S ⊔ p ⊔ w1, ℓ₂ = S ⊔ p ⊔ w2
  obtain ⟨vL1, dL1⟩ := paso vP aW' (not_mem_of_le_Pl (sup_le (S_le_Pl ha 1 (-1) 0)
    (span_le_Pl (by rw [p0, p1, p2]; norm_num))) (by rw [a0, a1, a2]; norm_num))
  obtain ⟨vL2, dL2⟩ := paso vP bW' (not_mem_of_le_Pl (sup_le (S_le_Pl ha 1 (-1) 0)
    (span_le_Pl (by rw [p0, p1, p2]; norm_num))) (by rw [b0, b1, b2]; norm_num))
  have pL1 : S ℚ a ⊔ ℚ ∙ vp z ⊔ ℚ ∙ w1 z ≤ Pl 3 1 (-2) :=
    sup_le (sup_le (S_le_Pl ha _ _ _) (span_le_Pl (by rw [p0, p1, p2]; norm_num)))
      (span_le_Pl (by rw [a0, a1, a2]; norm_num))
  have pL2 : S ℚ a ⊔ ℚ ∙ vp z ⊔ ℚ ∙ w2 z ≤ Pl 1 3 (-2) :=
    sup_le (sup_le (S_le_Pl ha _ _ _) (span_le_Pl (by rw [p0, p1, p2]; norm_num)))
      (span_le_Pl (by rw [b0, b1, b2]; norm_num))
  -- Π = ℓ ⊔ p
  obtain ⟨vPi, dPi⟩ := paso vL pW' (not_mem_of_le_Pl pL (by rw [p0, p1, p2]; norm_num))
  -- vectores en cada subespacio
  have mpP : vp z ∈ S ℚ a ⊔ ℚ ∙ vp z := Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  have m1L : w1 z ∈ S ℚ a ⊔ ℚ ∙ w1 z ⊔ ℚ ∙ w2 z :=
    Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
  have m2L : w2 z ∈ S ℚ a ⊔ ℚ ∙ w1 z ⊔ ℚ ∙ w2 z :=
    Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  have mrL : w1 z + w2 z ∈ S ℚ a ⊔ ℚ ∙ w1 z ⊔ ℚ ∙ w2 z := add_mem m1L m2L
  have mpL1 : vp z ∈ S ℚ a ⊔ ℚ ∙ vp z ⊔ ℚ ∙ w1 z := Submodule.mem_sup_left mpP
  have mpL2 : vp z ∈ S ℚ a ⊔ ℚ ∙ vp z ⊔ ℚ ∙ w2 z := Submodule.mem_sup_left mpP
  have m1L1 : w1 z ∈ S ℚ a ⊔ ℚ ∙ vp z ⊔ ℚ ∙ w1 z :=
    Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  have m2L2 : w2 z ∈ S ℚ a ⊔ ℚ ∙ vp z ⊔ ℚ ∙ w2 z :=
    Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  set Lv := S ℚ a ⊔ ℚ ∙ w1 z ⊔ ℚ ∙ w2 z with hLv
  have mpPi : vp z ∈ Lv ⊔ ℚ ∙ vp z := Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  have hLPi : Lv ≤ Lv ⊔ ℚ ∙ vp z := le_sup_left
  -- los objetos
  let P : LinOmega ℚ Ω := ⟨_, ⟨a, b, vP⟩, _, mpP, hp⟩
  let ℓ : LinOmega ℚ Ω := ⟨_, ⟨a, b, vL⟩, _, mrL, hr⟩
  let ℓ₁ : LinOmega ℚ Ω := ⟨_, ⟨a, b, vL1⟩, _, mpL1, hp⟩
  let ℓ₂ : LinOmega ℚ Ω := ⟨_, ⟨a, b, vL2⟩, _, mpL2, hp⟩
  let Pn : LinOmega ℚ Ω := ⟨_, ⟨a, b, vPi⟩, _, mpPi, hp⟩
  have sS : S ℚ a ≤ Lv ⊔ ℚ ∙ vp z := le_sup_left.trans (le_sup_left.trans hLPi) |>.trans le_rfl
  have spPi : ℚ ∙ vp z ≤ Lv ⊔ ℚ ∙ vp z := le_sup_right
  have s1Pi : ℚ ∙ w1 z ≤ Lv ⊔ ℚ ∙ vp z := (Submodule.span_singleton_le_iff_mem _ _).2 (hLPi m1L)
  have s2Pi : ℚ ∙ w2 z ≤ Lv ⊔ ℚ ∙ vp z := (Submodule.span_singleton_le_iff_mem _ _).2 (hLPi m2L)
  have lP : ℓ ≤ Pn := LinOmega.le_def.2 hLPi
  have l1P : ℓ₁ ≤ Pn := LinOmega.le_def.2 (sup_le (sup_le sS spPi) s1Pi)
  have l2P : ℓ₂ ≤ Pn := LinOmega.le_def.2 (sup_le (sup_le sS spPi) s2Pi)
  have P1 : P ≤ ℓ₁ := LinOmega.le_def.2 le_sup_left
  have P2 : P ≤ ℓ₂ := LinOmega.le_def.2 le_sup_left
  have w2n1 : w2 z ∉ ℓ₁.1 := not_mem_of_le_Pl pL1 (by rw [b0, b1, b2]; norm_num)
  have w1n2 : w1 z ∉ ℓ₂.1 := not_mem_of_le_Pl pL2 (by rw [a0, a1, a2]; norm_num)
  have Pl' : ¬ P ≤ ℓ := fun h =>
    not_mem_of_le_Pl pL (x := vp z) (by rw [p0, p1, p2]; norm_num) (LinOmega.le_def.1 h mpP)
  have hne : ℓ₁ ≠ ℓ₂ := fun h => w2n1 (by rw [h]; exact m2L2)
  have dPn : dimRel Pn.1 = dimRel ℓ.1 + 1 := by
    show dimRel (Lv ⊔ ℚ ∙ vp z) = dimRel Lv + 1
    exact dPi
  have p1 : ParaleloO ℓ₁ ℓ := by
    refine ns_omega (Pn := Pn) (by show dimRel _ = dimRel _; rw [dL1, dP, dL, dA]) dPn
      l1P lP ⟨w2 z, m2L, w2n1⟩ fun g hg hgΩ => ?_
    have h1 := mem_Pl.1 (pL1 (Submodule.mem_inf.1 hg).1)
    have h2 := mem_Pl.1 (pL (Submodule.mem_inf.1 hg).2)
    exact hΩ0 g hgΩ (by linarith)
  have p2 : ParaleloO ℓ₂ ℓ := by
    refine ns_omega (Pn := Pn) (by show dimRel _ = dimRel _; rw [dL2, dP, dL, dA]) dPn
      l2P lP ⟨w1 z, m1L, w1n2⟩ fun g hg hgΩ => ?_
    have h1 := mem_Pl.1 (pL2 (Submodule.mem_inf.1 hg).1)
    have h2 := mem_Pl.1 (pL (Submodule.mem_inf.1 hg).2)
    exact hΩ1 g hgΩ (by linarith)
  refine ⟨P, ℓ, ℓ₁, ℓ₂, Pn, ?_, ?_, ?_, ?_, ?_, le_sup_left, le_sup_left.trans le_sup_left,
    lP, l1P, l2P, P1, P2, Pl', hne, p1, p2, fun X hX => ?_, mpPi, hLPi mrL⟩
  · show dimRel _ = _; rw [dP, dimRel_S]
  · show dimRel _ = _; rw [dL, dA, dimRel_S]; ring
  · show dimRel _ = _; rw [dL1, dP, dimRel_S]; ring
  · show dimRel _ = _; rw [dL2, dP, dimRel_S]; ring
  · show dimRel _ = _; rw [dPi, dL, dA, dimRel_S]; ring
  · exact ninguna_paralela_por_P (RedGraduada.u_iff.2 P1) (RedGraduada.u_iff.2 P2) p1 p2
      (fun h => hne (RedGraduada.cong_iff.1 h)) (RedGraduada.u_iff.2 hX)

include hΩ0 hΩ1 hb hzW hz0 hz1 hz2 in
/-- **Con dos hiperplanos quitados, el fondo `F_a` es ideal y falla la existencia de Playfair.**
Para todo `a ≤ 0` (niveles `a + 1, a + 2, a + 3`; por ejemplo `a = −4`: `−3, −2, −1`). -/
theorem dos_hiperplanos_no_playfair {a : ℤ} (ha : a ≤ 0) (hp : vp z ∈ Ω) (hr : w1 z + w2 z ∈ Ω) :
    (fondoOmega (S_sin_omega hΩ0 ha)).Ideal ∧ ¬ (fondoOmega (S_sin_omega hΩ0 ha)).PlayfairExiste := by
  obtain ⟨P, ℓ, ℓ₁, -, Pn, dP, dℓ, -, -, dPn, hSP, hSℓ, hℓPn, hℓ₁Pn, -, hP1, -, hPℓ, -, -, -,
    hnone, hpPn, hrPn⟩ := dos_hiperplanos_plano hΩ0 hΩ1 hb hzW hz0 hz1 hz2 ha hp hr
  have mPn : S ℚ a ≤ Pn.1 := hSℓ.trans (LinOmega.le_def.1 hℓPn)
  have hS := S_sin_omega hΩ0 ha
  constructor
  · -- ideal: dos puntos sobre la cola sin vector de `Ω` común
    rintro ⟨o, ho⟩
    obtain ⟨⟨p0, p1, p2⟩, ⟨a0, a1, a2⟩, ⟨b0, b1, b2⟩⟩ := coords hz0 hz1 hz2
    obtain ⟨Q1, hQ1, -⟩ := punto_de_omega hS mPn hpPn hp
    obtain ⟨Q2, hQ2, -⟩ := punto_de_omega hS mPn hrPn hr
    have h1 := LinOmega.le_def.1 (RedGraduada.u_iff.1 (ho Q1 (show S ℚ a ≤ Q1.1 by
      rw [hQ1]; exact le_sup_left)))
    have h2 := LinOmega.le_def.1 (RedGraduada.u_iff.1 (ho Q2 (show S ℚ a ≤ Q2.1 by
      rw [hQ2]; exact le_sup_left)))
    obtain ⟨g, hg, hgΩ⟩ := o.2.2
    have g1 := h1 hg
    have g2 := h2 hg
    rw [hQ1] at g1
    rw [hQ2] at g2
    have e1 := mem_Pl.1 ((sup_le (S_le_Pl ha 2 0 (-1))
      (span_le_Pl (by rw [p0, p1, p2]; norm_num))) g1)
    have e2 := mem_Pl.1 ((sup_le (S_le_Pl ha 1 0 (-1))
      (span_le_Pl (by
        simp [E, Finsupp.single_apply, hz0, hz1, hz2]; norm_num))) g2)
    exact hΩ0 g hgΩ (by linarith)
  · intro hpf
    obtain ⟨ℓ', -, hPℓ', -, hd⟩ := hpf Pn ℓ P ⟨mPn, dPn⟩ ⟨hSℓ, dℓ⟩ ⟨hSP, dP⟩
      (RedGraduada.u_iff.2 hℓPn) (RedGraduada.u_iff.2 (hP1.trans hℓ₁Pn))
      (fun h => hPℓ (RedGraduada.u_iff.1 h))
    exact hnone ℓ' (RedGraduada.u_iff.1 hPℓ') hd

end DosH

end Sato

end Dimz

namespace Dimz

namespace Sato

open Finsupp Module
open Conglomerado EstructuraConglomerado

/-! ## La familia `Ω_k`: `k` hiperplanos coordenados quitados -/

/-- `Ω_k = {f : f i ≠ 0 para 0 ≤ i < k}`: se quitan los hiperplanos `x₀ = 0, …, x_{k−1} = 0`. -/
def OmegaK (k : ℤ) : Set (ℤ →₀ ℚ) := {f | ∀ i : ℤ, 0 ≤ i → i < k → f i ≠ 0}

/-- `z_k = e₂ + ⋯ + e_k`. -/
noncomputable def zK (k : ℤ) : ℤ →₀ ℚ := ∑ i ∈ Finset.Ico (2 : ℤ) (k + 1), E i

theorem zK_apply (k j : ℤ) : zK k j = if 2 ≤ j ∧ j < k + 1 then 1 else 0 := by
  classical
  unfold zK
  rw [_root_.sum_apply]
  simp only [E, Finsupp.single_apply]
  rw [Finset.sum_ite_eq (Finset.Ico (2 : ℤ) (k + 1)) j (fun _ => (1 : ℚ))]
  simp [Finset.mem_Ico]

theorem zK_Wd (k : ℤ) : zK k ∈ Wd ℚ 0 (k + 1) := by
  unfold zK
  refine Submodule.sum_mem _ fun i hi => ?_
  rw [Finset.mem_Ico] at hi
  exact single_mem_supported ℚ _ (Set.mem_Ico.2 ⟨by omega, hi.2⟩)

theorem vp_omegaK (k : ℤ) : vp (zK k) ∈ OmegaK k := by
  intro i h0 hk
  simp only [vp, E, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply, zK_apply,
    smul_eq_mul]
  by_cases h1 : i = 0
  · subst h1; norm_num
  by_cases h2 : i = 1
  · subst h2; norm_num
  · rw [if_neg h1, if_neg h2, if_pos ⟨by omega, by omega⟩]; norm_num

theorem r_omegaK (k : ℤ) : w1 (zK k) + w2 (zK k) ∈ OmegaK k := by
  intro i h0 hk
  simp only [w1, w2, E, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply, zK_apply,
    smul_eq_mul]
  by_cases h1 : i = 0
  · subst h1; norm_num
  by_cases h2 : i = 1
  · subst h2; norm_num
  · rw [if_neg h1, if_neg h2, if_pos ⟨by omega, by omega⟩]; norm_num

instance factOmegaK (k : ℤ) : Fact (OmegaK k).Nonempty := ⟨⟨_, vp_omegaK k⟩⟩

/-- **Con `k ≥ 2` hiperplanos coordenados quitados, falla la existencia de Playfair** sobre el
fondo ideal `S a`, para todo `a ≤ 0`. -/
theorem omegaK_no_playfair {k : ℤ} (hk : 2 ≤ k) {a : ℤ} (ha : a ≤ 0) :
    ∃ hS : ∀ g ∈ S ℚ a, g ∉ OmegaK k,
      (fondoOmega hS).Ideal ∧ ¬ (fondoOmega hS).PlayfairExiste := by
  have h0 : ∀ f ∈ OmegaK k, f 0 ≠ 0 := fun f hf => hf 0 le_rfl (by omega)
  have h1 : ∀ f ∈ OmegaK k, f 1 ≠ 0 := fun f hf => hf 1 (by norm_num) (by omega)
  have z0 : zK k 0 = 0 := by rw [zK_apply]; simp
  have z1 : zK k 1 = 0 := by rw [zK_apply]; simp
  have z2 : zK k 2 = 1 := by rw [zK_apply]; simp; omega
  exact ⟨S_sin_omega h0 ha, dos_hiperplanos_no_playfair h0 h1 (by omega : (3 : ℤ) ≤ k + 1)
    (zK_Wd k) z0 z1 z2 ha (vp_omegaK k) (r_omegaK k)⟩

/-- Caso `k = 2`: `DosH ℚ` como `LinΩ`, con el ejemplo en los niveles `−3, −2, −1` (`a = −4`). -/
theorem dosH_no_playfair_negativo :
    ∃ hS : ∀ g ∈ S ℚ (-4), g ∉ OmegaK 2,
      (fondoOmega hS).Ideal ∧ ¬ (fondoOmega hS).PlayfairExiste :=
  omegaK_no_playfair le_rfl (by norm_num)

/-! ## Sin hiperplanos quitados: no hay paralelas distintas -/

instance factUniv : Fact (Set.univ : Set (ℤ →₀ ℚ)).Nonempty := ⟨⟨0, trivial⟩⟩

/-- **`k = 0` (`Lin ℚ`)**: todo par tiene `m`, así que dos paralelas por dirección son
congruentes; por un punto fuera de una recta no pasa ninguna paralela. -/
theorem lin_sin_paralelas (C D : LinOmega ℚ (Set.univ : Set (ℤ →₀ ℚ))) (h : ParaleloDir C D) :
    C ≅ₜ D := by
  refine (paraleloDir_iff_cong (fun A B => ?_)).1 h
  exact RedGraduada.mExiste_iff.2 ⟨⟨A.1 ⊓ B.1, LinOmega.conm_inf A B, 0, zero_mem _, trivial⟩,
    LinOmega.le_def.2 inf_le_left, LinOmega.le_def.2 inf_le_right⟩

end Sato

end Dimz
