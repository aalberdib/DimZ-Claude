import CongruenciaGlobal.Semilineal
import OrdenCongruenciaKn.Orto

/-!
# Formas con raíces y coordenadas de una ventana

* `Buena B`: producto escalar (simétrico, definido positivo) cuyos valores `B v v` son cuadrados.
* `cambio`: un isomorfismo de orden entre los subespacios de `E` y los de `E'`, con `dim E ≥ 3`, lleva la
  perpendicularidad de una forma buena a la de otra forma buena.
* `suma`: suma ortogonal de una forma buena en `H` y una recta.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CongruenciaGlobal

open Module Congruencia

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {E E' : Type*} [AddCommGroup E] [Module K E] [AddCommGroup E'] [Module K E']

/-- Producto escalar cuyos valores `B v v` son cuadrados en `K`. -/
structure Buena (B : LinearMap.BilinForm K E) : Prop extends Escalar B where
  cuad : ∀ v, ∃ z, B v v = z * z

theorem Buena.restrict {B : LinearMap.BilinForm K E} (h : Buena B) (W : Submodule K E) :
    Buena (B.restrict W) where
  sim u w := h.sim u.1 w.1
  pos v hv := h.pos v.1 fun e => hv (Subtype.ext e)
  cuad v := h.cuad v.1

theorem ortoB_eq_of {B B' : LinearMap.BilinForm K E} {c : K} (hc : c ≠ 0)
    (h : ∀ u w, B' u w = c * B u w) (S : Submodule K E) : ortoB B' S = ortoB B S := by
  ext m
  simp only [mem_ortoB, h, mul_eq_zero, hc, false_or]

/-- Dos formas buenas con los mismos ortogonales son proporcionales. -/
theorem Buena.factor {B B' : LinearMap.BilinForm K E} (h : Buena B) (h' : Buena B')
    (e : ∀ S, ortoB B S = ortoB B' S) : ∃ c : K, 0 < c ∧ ∀ u w, B' u w = c * B u w := by
  refine h.toEscalar.orto_factor h.cuad h'.toEscalar fun n m hnm => ?_
  have : m ∈ ortoB B (K ∙ n) := fun x hx => by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
    rw [map_smul, LinearMap.smul_apply, hnm, smul_zero]
  rw [e] at this
  exact this n (Submodule.mem_span_singleton_self n)

/-- **Cambio de coordenadas**: usa el teorema fundamental de la geometría proyectiva. -/
theorem cambio {K' : Type*} [Field K'] [LinearOrder K'] [IsStrictOrderedRing K'] {E' : Type*}
    [AddCommGroup E'] [Module K' E'] [FiniteDimensional K E] (h3 : 3 ≤ finrank K E)
    (e : Submodule K E ≃o Submodule K' E') {B : LinearMap.BilinForm K E} (hB : Buena B) :
    ∃ B' : LinearMap.BilinForm K' E', Buena B' ∧ ∀ S, e (ortoB B S) = ortoB B' (e S) := by
  obtain ⟨F, f, fa, fs, fb, fe⟩ := semilineal h3 (finBasis K E) e
  let g := Equiv.ofBijective f fb
  have gf : ∀ v, g.symm (f v) = v := fun v => g.symm_apply_apply v
  have fg : ∀ v, f (g.symm v) = v := fun v => g.apply_symm_apply v
  have ga : ∀ u v, g.symm (u + v) = g.symm u + g.symm v := fun u v =>
    fb.1 (by rw [fa, fg, fg, fg])
  have gs : ∀ (a : K') v, g.symm (a • v) = F.symm a • g.symm v := fun a v =>
    fb.1 (by rw [fs, fg, fg, F.apply_symm_apply])
  have f0 : f 0 = 0 := by simpa using fs 0 0
  let B' : LinearMap.BilinForm K' E' := LinearMap.mk₂ K' (fun u w => F (B (g.symm u) (g.symm w)))
    (fun u u' w => by rw [ga, map_add, LinearMap.add_apply, map_add])
    (fun a u w => by rw [gs, map_smul, LinearMap.smul_apply, smul_eq_mul, map_mul, F.apply_symm_apply]; rfl)
    (fun u w w' => by rw [ga, map_add, map_add])
    (fun a u w => by rw [gs, map_smul, smul_eq_mul, map_mul, F.apply_symm_apply]; rfl)
  have B'a : ∀ u w, B' u w = F (B (g.symm u) (g.symm w)) := fun _ _ => rfl
  have mem : ∀ v S, f v ∈ e S ↔ v ∈ S := fun v S => by
    rw [← Submodule.span_singleton_le_iff_mem, ← fe, e.le_iff_le, Submodule.span_singleton_le_iff_mem]
  have cu : ∀ v, ∃ z, B' v v = z * z := fun v => by
    obtain ⟨z, hz⟩ := hB.cuad (g.symm v)
    exact ⟨F z, by rw [B'a, hz, map_mul]⟩
  refine ⟨B', ⟨⟨fun u w => by rw [B'a, B'a, hB.sim], fun v hv => ?_⟩, cu⟩, fun S => ?_⟩
  · obtain ⟨z, hz⟩ := cu v
    rw [hz]
    refine lt_of_le_of_ne (mul_self_nonneg z) fun h0 => ?_
    have h1 : B' v v = 0 := by rw [hz, ← h0]
    rw [B'a, map_eq_zero_iff F F.injective] at h1
    refine (hB.pos (g.symm v) fun h2 => hv ?_).ne' h1
    rw [← fg v, h2, f0]
  · ext w
    obtain ⟨v, rfl⟩ := fb.2 w
    rw [mem, mem_ortoB, mem_ortoB]
    constructor
    · intro h n hn
      obtain ⟨u, rfl⟩ := fb.2 n
      rw [B'a, gf, gf, h u ((mem u S).1 hn), map_zero]
    · intro h n hn
      have := h (f n) ((mem n S).2 hn)
      rwa [B'a, gf, gf, map_eq_zero_iff F F.injective] at this

/-- Suma ortogonal de una forma buena en `H` y la recta de un complemento, con `B u u = c²`. -/
theorem suma (hp : Pitagorico K) {H : Submodule K E} {u : E} (hu : u ∉ H) (hs : H ⊔ (K ∙ u) = ⊤)
    {BH : LinearMap.BilinForm K H} (hB : Buena BH) {c : K} (hc : c ≠ 0) :
    ∃ B : LinearMap.BilinForm K E, Buena B ∧ (∀ x y : H, B x.1 y.1 = BH x y) ∧ (∀ x : H, B x.1 u = 0) ∧
      B u u = c * c := by
  have u0 : u ≠ 0 := fun e => hu (e ▸ H.zero_mem)
  have hd : IsCompl H (K ∙ u) :=
    ⟨(Submodule.disjoint_span_singleton' u0).2 hu, codisjoint_iff.2 hs⟩
  let p := H.projectionOnto (K ∙ u) hd
  let q := (K ∙ u).projectionOnto H hd.symm
  let a : E →ₗ[K] K := (LinearEquiv.toSpanNonzeroSingleton K E u u0).symm.toLinearMap ∘ₗ q
  have pH : ∀ x : H, p x.1 = x := fun x => Submodule.projectionOnto_apply_left hd x
  have pu : p u = 0 := Submodule.projectionOnto_apply_right hd ⟨u, Submodule.mem_span_singleton_self u⟩
  have aH : ∀ x : H, a x.1 = 0 := fun x => by
    show (LinearEquiv.toSpanNonzeroSingleton K E u u0).symm (q x.1) = 0
    rw [Submodule.projectionOnto_apply_right hd.symm x, map_zero]
  have au : a u = 1 := by
    show (LinearEquiv.toSpanNonzeroSingleton K E u u0).symm (q u) = 1
    rw [LinearEquiv.symm_apply_eq]
    have := Submodule.projectionOnto_apply_left hd.symm ⟨u, Submodule.mem_span_singleton_self u⟩
    refine this.trans (Subtype.ext ?_)
    simp
  have dec : ∀ v, p v = 0 → a v = 0 → v = 0 := fun v h1 h2 => by
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 (hs ▸ Submodule.mem_top : v ∈ H ⊔ (K ∙ u))
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hy
    rw [map_add, map_smul, pu, smul_zero, add_zero, pH ⟨x, hx⟩] at h1
    rw [map_add, map_smul, au, aH ⟨x, hx⟩, zero_add, smul_eq_mul, mul_one] at h2
    rw [h2, zero_smul, add_zero]; exact congrArg Subtype.val h1
  let B : LinearMap.BilinForm K E := BH.compl₁₂ p p + (LinearMap.mul K K).compl₁₂ (c • a) (c • a)
  have Ba : ∀ x y, B x y = BH (p x) (p y) + c * a x * (c * a y) := fun x y => rfl
  have cu : ∀ v, ∃ z, B v v = z * z := fun v => by
    obtain ⟨z, hz⟩ := hB.cuad (p v)
    obtain ⟨t, ht⟩ := hp z (c * a v)
    exact ⟨t, by rw [Ba, hz, ht]⟩
  refine ⟨B, ⟨⟨fun x y => ?_, fun v hv => ?_⟩, cu⟩, fun x y => ?_, fun x => ?_, ?_⟩
  · rw [Ba, Ba, hB.sim]; ring
  · rw [Ba]
    by_cases h1 : p v = 0
    · have h2 : a v ≠ 0 := fun h2 => hv (dec v h1 h2)
      rw [h1, map_zero, zero_add]; exact mul_self_pos.2 (mul_ne_zero hc h2)
    · exact add_pos_of_pos_of_nonneg (hB.pos _ h1) (mul_self_nonneg _)
  · rw [Ba, pH, pH, aH, aH]; ring
  · rw [Ba, pu, map_zero, aH]; ring
  · rw [Ba, pu, map_zero, au]; ring

end CongruenciaGlobal
