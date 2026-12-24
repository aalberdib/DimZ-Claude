import Mathlib

/-!
# El anillo de una ventana está determinado por su orden

Si los retículos de subespacios de `V` (sobre `D`) y de `V'` (sobre `D'`) son isomorfos como
conjuntos ordenados y `V` tiene tres vectores independientes, los anillos de división `D` y `D'` son
isomorfos (`anillo_de_orden`). Es la parte del teorema fundamental de la geometría proyectiva que
hace falta para hablar **del** anillo de una ventana. No se supone conmutatividad ni dimensión finita.

Prueba: con `e⟨x⟩ = ⟨x'⟩` fijo, a cada `y` independiente de `x` le corresponde un solo `y'` con
`e⟨y⟩ = ⟨y'⟩` y `e⟨x + y⟩ = ⟨x' + y'⟩` (`Par`). Esa correspondencia es aditiva, y
`a • y ↦ σ(a) • y'` define el isomorfismo `σ`.
-/

namespace AnillosFondos

/-- Igualdades lineales sobre un anillo no conmutativo. -/
macro "modu" : tactic => `(tactic| ((try simp only [smul_add, add_smul, sub_smul, smul_sub, one_smul,
  zero_smul, neg_smul, smul_neg, smul_zero, mul_smul]); try abel))

open Submodule

variable {D D' V V' : Type*} [DivisionRing D] [DivisionRing D'] [AddCommGroup V] [AddCommGroup V']
  [Module D V] [Module D' V']

/-- Tres vectores independientes, en coeficientes. -/
def I3 (D : Type*) {V : Type*} [DivisionRing D] [AddCommGroup V] [Module D V] (x y z : V) : Prop :=
  ∀ a b c : D, a • x + b • y + c • z = 0 → a = 0 ∧ b = 0 ∧ c = 0

namespace I3

variable {x y z : V}

theorem nx (h : I3 D x y z) : x ≠ 0 := by
  rintro rfl; exact one_ne_zero (h 1 0 0 (by simp)).1

theorem ny (h : I3 D x y z) : y ≠ 0 := by
  rintro rfl; exact one_ne_zero (h 0 1 0 (by simp)).2.1

theorem nz (h : I3 D x y z) : z ≠ 0 := by
  rintro rfl; exact one_ne_zero (h 0 0 1 (by simp)).2.2

theorem swap (h : I3 D x y z) : I3 D x z y := fun a b c e => by
  obtain ⟨h1, h2, h3⟩ := h a c b (by rw [← e]; abel)
  exact ⟨h1, h3, h2⟩

theorem smul_y (h : I3 D x y z) {r : D} (hr : r ≠ 0) : I3 D x (r • y) z := fun a b c e => by
  obtain ⟨h1, h2, h3⟩ := h a (b * r) c (by rw [← e, mul_smul])
  exact ⟨h1, (mul_eq_zero.1 h2).resolve_right hr, h3⟩

theorem smul_z (h : I3 D x y z) {r : D} (hr : r ≠ 0) : I3 D x y (r • z) := (h.swap.smul_y hr).swap

end I3

theorem mem2 {u v w : V} : w ∈ (D ∙ u) ⊔ (D ∙ v) ↔ ∃ a b : D, a • u + b • v = w := by
  simp only [mem_sup, mem_span_singleton]
  constructor
  · rintro ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, h⟩; exact ⟨a, b, h⟩
  · rintro ⟨a, b, h⟩; exact ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, h⟩

theorem span_smul {r : D} (hr : r ≠ 0) (v : V) : (D ∙ (r • v)) = D ∙ v :=
  span_singleton_smul_eq (IsUnit.mk0 r hr) v

section

variable (e : Submodule D V ≃o Submodule D' V')

/-- La imagen de un punto es un punto. -/
theorem gen {v : V} (hv : v ≠ 0) : ∃ w : V', w ≠ 0 ∧ e (D ∙ v) = D' ∙ w := by
  have h := (e.isAtom_iff (D ∙ v)).2 (nonzero_span_atom v hv)
  obtain ⟨w, hw, h⟩ := (atom_iff_nonzero_span _).1 h
  exact ⟨w, hw, h⟩

variable {e}

theorem ne_im {v : V} {w : V'} (hv : v ≠ 0) (h : e (D ∙ v) = D' ∙ w) : w ≠ 0 := by
  rintro rfl
  rw [span_zero_singleton, ← BotHomClass.map_bot e] at h
  exact hv (span_singleton_eq_bot.1 (e.injective h))

theorem mem1_im {u v : V} {u' v' : V'} (hu : e (D ∙ u) = D' ∙ u') (hv : e (D ∙ v) = D' ∙ v') :
    v' ∈ (D' ∙ u') ↔ v ∈ (D ∙ u) := by
  rw [← span_singleton_le_iff_mem, ← span_singleton_le_iff_mem, ← hu, ← hv, e.le_iff_le]

theorem mem2_im {u v w : V} {u' v' w' : V'} (hu : e (D ∙ u) = D' ∙ u') (hv : e (D ∙ v) = D' ∙ v')
    (hw : e (D ∙ w) = D' ∙ w') : w' ∈ (D' ∙ u') ⊔ (D' ∙ v') ↔ w ∈ (D ∙ u) ⊔ (D ∙ v) := by
  rw [← span_singleton_le_iff_mem, ← span_singleton_le_iff_mem, ← hu, ← hv, ← hw, ← SupHomClass.map_sup,
    e.le_iff_le]

theorem I3.im {x y z : V} {x' y' z' : V'} (h : I3 D x y z) (hx : e (D ∙ x) = D' ∙ x')
    (hy : e (D ∙ y) = D' ∙ y') (hz : e (D ∙ z) = D' ∙ z') : I3 D' x' y' z' := by
  intro a b c E
  have hc : c = 0 := by
    by_contra hc
    have h1 : z' ∈ (D' ∙ x') ⊔ (D' ∙ y') := by
      refine mem2.2 ⟨-(c⁻¹ * a), -(c⁻¹ * b), ?_⟩
      have : c⁻¹ • (a • x' + b • y' + c • z') = 0 := by rw [E, smul_zero]
      rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, inv_mul_cancel₀ hc, one_smul] at this
      rw [neg_smul, neg_smul, ← neg_add]
      exact neg_eq_of_add_eq_zero_right this
    obtain ⟨p, q, h2⟩ := mem2.1 ((mem2_im hx hy hz).1 h1)
    have := (h p q (-1) (by rw [h2, neg_one_smul, add_neg_cancel])).2.2
    exact one_ne_zero (neg_eq_zero.1 this)
  subst hc
  rw [zero_smul, add_zero] at E
  have hb : b = 0 := by
    by_contra hb
    have h1 : y' ∈ (D' ∙ x') := by
      refine mem_span_singleton.2 ⟨-(b⁻¹ * a), ?_⟩
      have : b⁻¹ • (a • x' + b • y') = 0 := by rw [E, smul_zero]
      rw [smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hb, one_smul] at this
      rw [neg_smul]
      exact neg_eq_of_add_eq_zero_right this
    obtain ⟨p, h2⟩ := mem_span_singleton.1 ((mem1_im hx hy).1 h1)
    have := (h p (-1) 0 (by rw [h2, neg_one_smul, zero_smul, add_neg_cancel, add_zero])).2.1
    exact one_ne_zero (neg_eq_zero.1 this)
  subst hb
  rw [zero_smul, add_zero] at E
  exact ⟨(smul_eq_zero.1 E).resolve_right (ne_im h.nx hx), rfl, rfl⟩

variable (e) in
/-- `y'` corresponde a `y` cuando `x ↦ x'`. -/
def Par (x : V) (x' : V') (y : V) (y' : V') : Prop :=
  e (D ∙ y) = D' ∙ y' ∧ e (D ∙ (x + y)) = D' ∙ (x' + y')

variable {x : V} {x' : V'} (hx : e (D ∙ x) = D' ∙ x')
include hx

theorem Par.ex {y z : V} (h : I3 D x y z) : ∃ y', Par e x x' y y' := by
  have hxy : x + y ≠ 0 := fun E => one_ne_zero (h 1 1 0 (by simpa using E)).1
  obtain ⟨y0, hy0, e0⟩ := gen e h.ny
  obtain ⟨s, hs, es⟩ := gen e hxy
  obtain ⟨a, b, hab⟩ := mem2.1 ((mem2_im hx e0 es).2 (mem2.2 ⟨1, 1, by simp⟩))
  have ha : a ≠ 0 := by
    rintro rfl
    have h1 : s ∈ D' ∙ y0 := mem_span_singleton.2 ⟨b, by simpa using hab⟩
    obtain ⟨c, hc⟩ := mem_span_singleton.1 ((mem1_im e0 es).1 h1)
    exact one_ne_zero (h 1 (1 - c) 0 (by rw [sub_smul, hc]; modu)).1
  have hb : b ≠ 0 := by
    rintro rfl
    have h1 : s ∈ D' ∙ x' := mem_span_singleton.2 ⟨a, by simpa using hab⟩
    obtain ⟨c, hc⟩ := mem_span_singleton.1 ((mem1_im hx es).1 h1)
    exact one_ne_zero (h (1 - c) 1 0 (by rw [sub_smul, hc]; modu)).2.1
  refine ⟨(a⁻¹ * b) • y0, ?_, ?_⟩
  · rw [span_smul (mul_ne_zero (inv_ne_zero ha) hb), e0]
  · have : x' + (a⁻¹ * b) • y0 = a⁻¹ • s := by
      rw [← hab, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ ha, one_smul]
    rw [this, span_smul (inv_ne_zero ha), es]

theorem Par.uniq {y z : V} (h : I3 D x y z) {y1 y2 : V'} (h1 : Par e x x' y y1)
    (h2 : Par e x x' y y2) : y1 = y2 := by
  obtain ⟨w, -, ew⟩ := gen e h.nz
  have J := h.im hx h1.1 ew
  obtain ⟨c, hc⟩ := mem_span_singleton.1 (h1.1.symm.trans h2.1 ▸ mem_span_singleton_self y2 :
    y2 ∈ D' ∙ y1)
  obtain ⟨d, hd⟩ := mem_span_singleton.1 (h1.2.symm.trans h2.2 ▸ mem_span_singleton_self (x' + y2) :
    x' + y2 ∈ D' ∙ (x' + y1))
  obtain ⟨e1, e2, -⟩ := J (d - 1) (d - c) 0 (by
    rw [sub_smul, sub_smul, hc]
    have : d • x' + d • y1 = x' + y2 := by rw [← smul_add, hd]
    rw [zero_smul, one_smul, add_zero, sub_add_sub_comm, this, sub_self])
  have : c = 1 := by rw [← sub_eq_zero.1 e2, sub_eq_zero.1 e1]
  rw [← hc, this, one_smul]

theorem Par.add {y z : V} (h : I3 D x y z) {y' z' : V'} (hy : Par e x x' y y')
    (hz : Par e x x' z z') : Par e x x' (y + z) (y' + z') := by
  have J := h.im hx hy.1 hz.1
  have n1 : x + (y + z) ≠ 0 := fun E => one_ne_zero (h 1 1 1 (by rw [← E]; modu)).1
  have n2 : y + z ≠ 0 := fun E => one_ne_zero (h 0 1 1 (by rw [← E]; modu)).2.1
  obtain ⟨s, hs, es⟩ := gen e n1
  obtain ⟨t, ht, et⟩ := gen e n2
  have key : e (D ∙ (x + (y + z))) = D' ∙ (x' + (y' + z')) := by
    obtain ⟨a, b, h1⟩ := mem2.1 ((mem2_im hy.2 hz.1 es).2 (mem2.2 ⟨1, 1, by modu⟩))
    obtain ⟨c, d, h2⟩ := mem2.1 ((mem2_im hz.2 hy.1 es).2 (mem2.2 ⟨1, 1, by modu⟩))
    obtain ⟨e1, e2, e3⟩ := J (a - c) (a - d) (b - c) (by
      have h3 := h1.trans h2.symm
      rw [← sub_eq_zero] at h3
      rw [← h3]; simp only [sub_smul, smul_add]; abel)
    have hb : b = a := (sub_eq_zero.1 e3).trans (sub_eq_zero.1 e1).symm
    have hsa : s = a • (x' + (y' + z')) := by rw [← h1, hb]; simp only [smul_add]; abel
    have ha : a ≠ 0 := by rintro rfl; exact hs (by rw [hsa, zero_smul])
    rw [es, hsa, span_smul ha]
  refine ⟨?_, key⟩
  obtain ⟨a, b, h1⟩ := mem2.1 ((mem2_im hy.1 hz.1 et).2 (mem2.2 ⟨1, 1, by modu⟩))
  obtain ⟨c, d, h2⟩ := mem2.1 ((mem2_im key hx et).2 (mem2.2 ⟨1, -1, by modu⟩))
  obtain ⟨-, e2, e3⟩ := J (c + d) (c - a) (c - b) (by
    have h3 := h2.trans h1.symm
    rw [← sub_eq_zero] at h3
    rw [← h3]; simp only [sub_smul, smul_add, add_smul]; abel)
  have hb : b = a := (sub_eq_zero.1 e3).symm.trans (sub_eq_zero.1 e2)
  have hta : t = a • (y' + z') := by rw [← h1, hb, smul_add]
  have ha : a ≠ 0 := by rintro rfl; exact ht (by rw [hta, zero_smul])
  rw [et, hta, span_smul ha]

theorem Par.neg {y z : V} (h : I3 D x y z) {z' : V'} (hz : Par e x x' z z') :
    Par e x x' (-z) (-z') := by
  have h' : I3 D x y (-z) := by simpa using h.smul_z (neg_ne_zero.2 one_ne_zero)
  have h'' : I3 D x z (y + -z) := fun a b c E => by
    obtain ⟨h1, h2, h3⟩ := h a c (b - c) (by rw [← E]; modu)
    exact ⟨h1, by rw [h2, sub_zero] at h3; exact h3, h2⟩
  obtain ⟨y', hy⟩ := Par.ex hx h
  obtain ⟨n, hn⟩ := Par.ex hx h'.swap
  have h1 := Par.add hx h'' hz (Par.add hx h' hy hn)
  rw [show z + (y + -z) = y by abel] at h1
  have h2 := Par.uniq hx h h1 hy
  have : n = -z' := by
    have h3 : y' + (z' + n) = y' + 0 := by rw [add_zero, ← add_left_comm, h2]
    exact (neg_eq_of_add_eq_zero_right (add_left_cancel h3)).symm
  exact this ▸ hn

/-- Los coeficientes de dos direcciones independientes coinciden. -/
theorem Par.comp {y z : V} (h : I3 D x y z) {y' z' : V'} (hy : Par e x x' y y')
    (hz : Par e x x' z z') {a : D} (ha : a ≠ 0) {s t : D'} (hs : Par e x x' (a • y) (s • y'))
    (ht : Par e x x' (a • z) (t • z')) : s = t := by
  have J := h.im hx hy.1 hz.1
  have h1 := (Par.add hx ((h.smul_y ha).smul_z ha) hs ht).1
  rw [← smul_add, span_smul ha, (Par.add hx h hy hz).1] at h1
  obtain ⟨c, hc⟩ := mem_span_singleton.1 (h1 ▸ mem_span_singleton_self (s • y' + t • z') :
    s • y' + t • z' ∈ D' ∙ (y' + z'))
  obtain ⟨-, e2, e3⟩ := J 0 (c - s) (c - t) (by
    rw [← sub_eq_zero] at hc; rw [← hc]; simp only [sub_smul, smul_add, zero_smul]; abel)
  exact (sub_eq_zero.1 e2).symm.trans (sub_eq_zero.1 e3)

theorem Par.coef {y z : V} (h : I3 D x y z) {y' : V'} (hy : Par e x x' y y') {a : D} (ha : a ≠ 0) :
    ∃ s : D', Par e x x' (a • y) (s • y') := by
  obtain ⟨w, hw⟩ := Par.ex hx (h.smul_y ha)
  have h1 := hw.1
  rw [span_smul ha, hy.1] at h1
  obtain ⟨s, rfl⟩ := mem_span_singleton.1 (h1 ▸ mem_span_singleton_self w : w ∈ D' ∙ y')
  exact ⟨s, hw⟩

end

/-- **El orden determina el anillo.** Si los retículos de subespacios son isomorfos y hay tres
vectores independientes, los anillos de división son isomorfos. -/
theorem anillo_de_orden (e : Submodule D V ≃o Submodule D' V') {x y z : V} (h : I3 D x y z) :
    Nonempty (D ≃+* D') := by
  classical
  obtain ⟨x', -, hx⟩ := gen e h.nx
  obtain ⟨y', hy⟩ := Par.ex hx h
  obtain ⟨z', hz⟩ := Par.ex hx h.swap
  have hy0 : y' ≠ 0 := ne_im h.ny hy.1
  choose! σ hσ using fun (a : D) (ha : a ≠ 0) => Par.coef hx h hy ha
  choose! τ hτ using fun (a : D) (ha : a ≠ 0) => Par.coef hx h.swap hz ha
  have στ (a : D) (ha : a ≠ 0) : σ a = τ a := Par.comp hx h hy hz ha (hσ a ha) (hτ a ha)
  let f : D → D' := fun a => if a = 0 then 0 else σ a
  have f0 : f 0 = 0 := ite_eq_left rfl
  have fa {a : D} (ha : a ≠ 0) : f a = σ a := ite_eq_right ha
  have uni {a : D} (ha : a ≠ 0) {s : D'} (hs : Par e x x' (a • y) (s • y')) : f a = s := by
    rw [fa ha]
    exact smul_left_injective D' hy0 (Par.uniq hx (h.smul_y ha) (hσ a ha) hs)
  have fneg (a : D) : f (-a) = -f a := by
    by_cases ha : a = 0
    · subst ha; rw [neg_zero, f0, neg_zero]
    refine uni (neg_ne_zero.2 ha) ?_
    rw [neg_smul, neg_smul, fa ha]
    exact Par.neg hx (h.smul_y ha).swap (hσ a ha)
  let F : D →+* D' :=
    { toFun := f
      map_zero' := f0
      map_one' := uni one_ne_zero (by simpa using hy)
      map_add' := by
        intro a b
        by_cases ha : a = 0
        · subst ha; rw [zero_add, f0, zero_add]
        by_cases hb : b = 0
        · subst hb; rw [add_zero, f0, add_zero]
        by_cases hab : a + b = 0
        · obtain rfl : b = -a := (neg_eq_of_add_eq_zero_right hab).symm
          rw [hab, f0, fneg, add_neg_cancel]
        refine uni hab ?_
        have h1 : I3 D x (b • y) (-z) := by
          simpa using (h.smul_y hb).smul_z (neg_ne_zero.2 one_ne_zero)
        have h2 : I3 D x (a • y + z) (b • y + -z) := fun p q r E => by
          obtain ⟨e1, e2, e3⟩ := h p (q * a + r * b) (q - r) (by
            rw [← E]; simp only [smul_add, add_smul, sub_smul, mul_smul, smul_neg]; abel)
          have hqr : q = r := sub_eq_zero.1 e3
          subst hqr
          rw [← mul_add] at e2
          have := (mul_eq_zero.1 e2).resolve_right hab
          exact ⟨e1, this, this⟩
        have h3 := Par.add hx h2 (Par.add hx (h.smul_y ha) (hσ a ha) hz)
          (Par.add hx h1 (hσ b hb) (Par.neg hx h hz))
        rw [fa ha, fa hb]
        convert h3 using 1
        · rw [add_smul]; abel
        · rw [add_smul]; abel
      map_mul' := by
        intro a b
        by_cases ha : a = 0
        · subst ha; rw [zero_mul, f0, zero_mul]
        by_cases hb : b = 0
        · subst hb; rw [mul_zero, f0, mul_zero]
        refine uni (mul_ne_zero ha hb) ?_
        have h1 := h.smul_y hb
        obtain ⟨s, hs⟩ := Par.coef hx h1 (hσ b hb) ha
        have h2 := Par.comp hx h1 (hσ b hb) hz ha hs (hτ a ha)
        rw [fa ha, fa hb, στ a ha, ← h2, mul_smul, mul_smul]
        exact hs }
  refine ⟨RingEquiv.ofBijective F ⟨F.injective, fun c => ?_⟩⟩
  by_cases hc : c = 0
  · exact ⟨0, by rw [hc]; exact f0⟩
  have hx0 := ne_im h.nx hx
  have J := h.im hx hy.1 hz.1
  have n1 : x' + c • y' ≠ 0 := fun E => one_ne_zero (J 1 c 0 (by simpa using E)).1
  obtain ⟨s, hs, es⟩ := gen e.symm n1
  have es' : e (D ∙ s) = D' ∙ (x' + c • y') := by rw [← es, e.apply_symm_apply]
  obtain ⟨a, b, hab⟩ := mem2.1 ((mem2_im hx hy.1 es').1 (mem2.2 ⟨1, c, by simp⟩))
  have ha : a ≠ 0 := by
    rintro rfl
    obtain ⟨d, hd⟩ := mem_span_singleton.1 ((mem1_im hy.1 es').2
      (mem_span_singleton.2 ⟨b, by simpa using hab⟩))
    exact one_ne_zero (J 1 (c - d) 0 (by rw [sub_smul, hd]; modu)).1
  have hb : b ≠ 0 := by
    rintro rfl
    obtain ⟨d, hd⟩ := mem_span_singleton.1 ((mem1_im hx es').2
      (mem_span_singleton.2 ⟨a, by simpa using hab⟩))
    exact hc (J (1 - d) c 0 (by rw [sub_smul, hd]; modu)).2.1
  have hab0 : a⁻¹ * b ≠ 0 := mul_ne_zero (inv_ne_zero ha) hb
  refine ⟨a⁻¹ * b, uni hab0 ⟨?_, ?_⟩⟩
  · rw [span_smul hab0, span_smul hc, hy.1]
  · have : x + (a⁻¹ * b) • y = a⁻¹ • s := by
      rw [← hab, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ ha, one_smul]
    rw [this, span_smul (inv_ne_zero ha), es']

end AnillosFondos
