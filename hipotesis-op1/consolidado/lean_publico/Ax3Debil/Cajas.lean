import Ax3Debil.Equivalencia

/-!
# Pedir el Ax3 solo entre pares cercanos no basta

`CajaK k G`: vectores de `ℤ^(ℕ)` con las coordenadas `0, …, k+1` libres y las demás en `G`
(generaliza `Caja`, que es el caso `k = 0`).

* `CajaMas k` (`G v ↔ 0 ≤ v`): cumple Ax1, Ax2, Ax4, Ax5, Ax3.b completa y **Ax3.a en todo nivel
  para los pares con `δB − δA ≤ k + 1`**, y falla Ax3.a entre niveles consecutivos.
* `CajaMenos k` (`G v ↔ v ≤ 0`): lo dual para Ax3.b.

Con `k = 0`: pedir Ax3.a (o b) solo cuando `B` cubre a `A` no basta. Todos los niveles enteros
están ocupados.
-/

set_option linter.style.show false
set_option linter.style.numericProjections false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace Dimz

open Conglomerado EstructuraConglomerado OrdenGrad LibreN

def CajaK (k : ℕ) (G : ℤ → Prop) : Type := {x : ℕ →₀ ℤ // ∀ i, k + 2 ≤ i → G (x i)}

namespace CajaK

variable {k : ℕ} {G : ℤ → Prop} [CondCaja G]

omit [CondCaja G] in
theorem G_max {a b : ℤ} (ha : G a) (hb : G b) : G (max a b) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h]; exact hb
  · rw [max_eq_left h]; exact ha

omit [CondCaja G] in
theorem G_min {a b : ℤ} (ha : G a) (hb : G b) : G (min a b) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h]; exact ha
  · rw [min_eq_right h]; exact hb

instance : PartialOrder (CajaK k G) :=
  inferInstanceAs (PartialOrder {x : ℕ →₀ ℤ // ∀ i, k + 2 ≤ i → G (x i)})

theorem le_def (x y : CajaK k G) : x ≤ y ↔ x.1 ≤ y.1 := Iff.rfl

/-- Cambiar las coordenadas `0` y `1` no saca de la caja. -/
theorem mem_mod01 (x : CajaK k G) (v : ℕ →₀ ℤ) (hv : ∀ i, k + 2 ≤ i → v i = 0) :
    ∀ i, k + 2 ≤ i → G ((x.1 + v) i) := by
  intro i hi
  simp only [Finsupp.add_apply, hv i hi, add_zero]
  exact x.2 i hi

theorem e0_zero (i : ℕ) (hi : 2 ≤ i) : (e 0) i = 0 := by
  simp only [e, single_ap]; split_ifs <;> omega

theorem e1_zero (i : ℕ) (hi : 2 ≤ i) : (e 1) i = 0 := by
  simp only [e, single_ap]; split_ifs <;> omega

/-- Mover las coordenadas libres. -/
noncomputable def mv (x : CajaK k G) (a b : ℤ) : CajaK k G :=
  ⟨x.1 + (Finsupp.single 0 a + Finsupp.single 1 b), mem_mod01 x _ fun i hi => by
    simp only [Finsupp.add_apply, single_ap]; split_ifs <;> omega⟩

theorem mv_val (x : CajaK k G) (a b : ℤ) :
    (mv x a b).1 = x.1 + (Finsupp.single 0 a + Finsupp.single 1 b) := rfl

theorem deg_mv (x : CajaK k G) (a b : ℤ) : deg (mv x a b).1 = deg x.1 + a + b := by
  rw [mv_val, map_add, map_add, deg_single, deg_single]; ring

theorem mv_ap0 (x : CajaK k G) (a b : ℤ) : (mv x a b).1 0 = x.1 0 + a := by
  simp [mv_val, single_ap]

theorem mv_ap1 (x : CajaK k G) (a b : ℤ) : (mv x a b).1 1 = x.1 1 + b := by
  simp [mv_val, single_ap]

theorem mv_le (x : CajaK k G) {a b : ℤ} (ha : a ≤ 0) (hb : b ≤ 0) : mv x a b ≤ x := by
  rw [le_def, le_iff]; intro j
  simp only [mv_val, Finsupp.add_apply, single_ap]; split_ifs <;> omega

theorem le_mv (x : CajaK k G) {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) : x ≤ mv x a b := by
  rw [le_def, le_iff]; intro j
  simp only [mv_val, Finsupp.add_apply, single_ap]; split_ifs <;> omega

theorem mono' (a b : CajaK k G) (h : a < b) : deg a.1 < deg b.1 := deg_lt h

theorem inter' (a b : CajaK k G) (h : a < b) : ∃ c : CajaK k G, a ≤ c ∧ deg c.1 = deg a.1 + 1 ∧ c ≤ b := by
  have hle : a.1 ≤ b.1 := h.le
  have hne : a.1 ≠ b.1 := fun e => h.ne (Subtype.ext e)
  obtain ⟨i, hi⟩ := exists_lt_of_le_of_ne hle hne
  refine ⟨⟨a.1 + e i, fun j hj => ?_⟩, le_add_e _ _, deg_add_e _ _, le_add_single hle hi⟩
  have ha := a.2 j hj; have hb := b.2 j hj
  have hab := (le_iff _ _).1 hle j
  have hj' := (le_iff _ _).1 (le_add_single hle hi) j
  simp only [Finsupp.add_apply, e, single_ap] at hj' ⊢
  split_ifs with h'
  · subst h'; exact CondCaja.conv _ _ _ ha hb (by omega) (by simpa using hj')
  · simpa using ha

noncomputable instance : OrdenGrad (CajaK k G) where
  r x := deg x.1
  ne := ⟨⟨0, fun _ _ => by simpa using CondCaja.cero (G := G)⟩⟩
  mono := mono'
  inter := inter'
  arriba a := ⟨mv a 1 0, le_mv a (by norm_num) le_rfl, by rw [deg_mv]; ring⟩
  abajo a := ⟨mv a (-1) 0, mv_le a (by norm_num) le_rfl, by rw [deg_mv]; ring⟩
  noarriba a := ⟨mv a (-1) 2, by rw [deg_mv]; ring, fun h => by
    have := (le_iff _ _).1 h 0; rw [mv_ap0] at this; omega⟩
  noabajo a := ⟨mv a 1 (-2), by rw [deg_mv]; ring, fun h => by
    have := (le_iff _ _).1 h 0; rw [mv_ap0] at this; omega⟩
  sep a a' _ h := by
    have h0 := h (mv a (-1) 0) (mv_le a (by norm_num) le_rfl) (by rw [deg_mv]; ring)
    have h1 := h (mv a 0 (-1)) (mv_le a le_rfl (by norm_num)) (by rw [deg_mv]; ring)
    rw [le_def, le_iff] at h0 h1 ⊢
    intro j
    have a0 := h0 j; have a1 := h1 j
    simp only [mv_val, Finsupp.add_apply, single_ap] at a0 a1
    split_ifs at a0 a1 <;> omega

theorem r_eq (x : CajaK k G) : OrdenGrad.r x = deg x.1 := rfl

/-- Supremo e ínfimo coordenada a coordenada. -/
noncomputable def sup (x y : CajaK k G) : CajaK k G :=
  ⟨x.1 ⊔ y.1, fun i hi => by rw [supAp]; exact G_max (x.2 i hi) (y.2 i hi)⟩

noncomputable def inf (x y : CajaK k G) : CajaK k G :=
  ⟨x.1 ⊓ y.1, fun i hi => by rw [infAp]; exact G_min (x.2 i hi) (y.2 i hi)⟩

theorem sup_spec (x y : CajaK k G) : EsSupU (sup x y) x y := by
  rw [esSupU_iff]
  exact ⟨show x.1 ≤ x.1 ⊔ y.1 from le_sup_left, show y.1 ≤ x.1 ⊔ y.1 from le_sup_right,
    fun X h1 h2 => show x.1 ⊔ y.1 ≤ X.1 from sup_le h1 h2⟩

theorem inf_spec (x y : CajaK k G) : EsInfU (inf x y) x y := by
  rw [esInfU_iff]
  exact ⟨show x.1 ⊓ y.1 ≤ x.1 from inf_le_left, show x.1 ⊓ y.1 ≤ y.1 from inf_le_right,
    fun X h1 h2 => show X.1 ≤ x.1 ⊓ y.1 from le_inf h1 h2⟩

instance : Ax2O (CajaK k G) := ax2O_of (fun A B => ⟨_, sup_spec A B⟩) (fun A B _ => ⟨_, inf_spec A B⟩)

instance : ModularO (CajaK k G) where
  modular A B _ := by
    rw [MValO_of_sup (sup_spec A B), mVal_of_inf (inf_spec A B)]
    show deg (A.1 ⊔ B.1) = deg A.1 + deg B.1 - deg (A.1 ⊓ B.1)
    have := deg_sup_add_inf A.1 B.1; omega

theorem todos_m (A B : CajaK k G) : mExiste A B :=
  (mExiste_iff A B).2 ⟨inf A B, ((esInfU_iff _ _ _).1 (inf_spec A B)).1,
    ((esInfU_iff _ _ _).1 (inf_spec A B)).2.1⟩

instance : AxDireccion (CajaK k G) := axDireccion_de_todos_m todos_m

end CajaK

abbrev CajaMas (k : ℕ) := CajaK k (fun v : ℤ => 0 ≤ v)
abbrev CajaMenos (k : ℕ) := CajaK k (fun v : ℤ => v ≤ 0)

open CajaK

/-- `e₀ + ⋯ + e_{k+1}`. -/
noncomputable def unos (k : ℕ) : ℕ →₀ ℤ := ∑ i ∈ Finset.range (k + 2), Finsupp.single i 1

theorem unos_ap (k j : ℕ) : unos k j = if j < k + 2 then 1 else 0 := by
  show Finsupp.applyAddHom j (∑ i ∈ Finset.range (k + 2), Finsupp.single i (1 : ℤ)) = _
  rw [map_sum]
  simp only [Finsupp.applyAddHom_apply, single_ap, Finset.sum_ite_eq, Finset.mem_range]

theorem deg_unos (k : ℕ) : deg (unos k) = k + 2 := by
  simp only [unos, map_sum, deg_single, Finset.sum_const, Finset.card_range]
  simp

/-- Un par con `deg w − deg v ≤ k + 1` coincide en alguna coordenada libre. -/
theorem hay_igual {k : ℕ} {v w : ℕ →₀ ℤ} (h : v ≤ w) (hd : deg w ≤ deg v + (k + 1)) :
    ∃ i, i < k + 2 ∧ v i = w i := by
  by_contra hc
  push Not at hc
  have : v + unos k ≤ w := by
    rw [le_iff] at h ⊢
    intro j
    have := h j
    rw [Finsupp.add_apply, unos_ap]
    split_ifs with hj
    · have := hc j hj; omega
    · omega
  have := deg_mono this
  rw [map_add, deg_unos] at this
  omega

theorem fresco' (k : ℕ) (v w : ℕ →₀ ℤ) : ∃ p : ℕ, k + 2 ≤ p ∧ v p = 0 ∧ w p = 0 := by
  obtain ⟨p, hp⟩ := Infinite.exists_notMem_finset (v.support ∪ w.support ∪ Finset.range (k + 2))
  simp only [Finset.mem_union, Finsupp.mem_support_iff, Finset.mem_range, not_or, not_not] at hp
  exact ⟨p, by omega, hp.1.1, hp.1.2⟩

/-- Bajar `B` por una coordenada en la que `A` y `B` coinciden da el `C` del Ax3.a. -/
theorem baja {k : ℕ} {G : ℤ → Prop} [CondCaja G] {A B : CajaK k G} (hAB : A ≤ B) (p : ℕ)
    (hp : A.1 p = B.1 p) (z : ℤ) (hz : z < deg B.1)
    (hG : ∀ i, k + 2 ≤ i → G ((B.1 - Finsupp.single p (deg B.1 - z)) i)) :
    ∃ C : CajaK k G, δ C = z ∧ C ≤ᵤ B ∧ ∀ X, A ≤ᵤ X → C ≤ᵤ X → B ≤ᵤ X := by
  let C : CajaK k G := ⟨B.1 - Finsupp.single p (deg B.1 - z), hG⟩
  refine ⟨C, ?_, (u_iff _ _).2 ?_, fun X hAX hCX => ?_⟩
  · show deg (B.1 - Finsupp.single p (deg B.1 - z)) = z
    rw [map_sub, deg_single]; ring
  · show B.1 - Finsupp.single p (deg B.1 - z) ≤ B.1
    rw [le_iff]; intro j; simp only [Finsupp.sub_apply, single_ap]; split_ifs <;> omega
  · rw [u_iff] at hAX hCX ⊢
    rw [le_def, le_iff] at hAX hCX ⊢
    intro j
    have a1 := hAX j; have a2 := hCX j
    simp only [C, Finsupp.sub_apply, single_ap] at a2
    by_cases hj : j = p
    · subst hj; omega
    · simp only [hj, ite_false] at a2; omega

/-- Subir `A` por una coordenada en la que `A` y `B` coinciden da el `D` del Ax3.b. -/
theorem sube {k : ℕ} {G : ℤ → Prop} [CondCaja G] {A B : CajaK k G} (hAB : A ≤ B) (p : ℕ)
    (hp : A.1 p = B.1 p) (w : ℤ) (hw : deg A.1 < w)
    (hG : ∀ i, k + 2 ≤ i → G ((A.1 + Finsupp.single p (w - deg A.1)) i)) :
    ∃ D : CajaK k G, δ D = w ∧ A ≤ᵤ D ∧ ∀ X, X ≤ᵤ B → X ≤ᵤ D → X ≤ᵤ A := by
  let D : CajaK k G := ⟨A.1 + Finsupp.single p (w - deg A.1), hG⟩
  refine ⟨D, ?_, (u_iff _ _).2 ?_, fun X hXB hXD => ?_⟩
  · show deg (A.1 + Finsupp.single p (w - deg A.1)) = w
    rw [map_add, deg_single]; ring
  · show A.1 ≤ A.1 + Finsupp.single p (w - deg A.1)
    rw [le_iff]; intro j; simp only [Finsupp.add_apply, single_ap]; split_ifs <;> omega
  · rw [u_iff] at hXB hXD ⊢
    rw [le_def, le_iff] at hXB hXD ⊢
    intro j
    have a1 := hXB j; have a2 := hXD j
    simp only [D, Finsupp.add_apply, single_ap] at a2
    by_cases hj : j = p
    · subst hj; omega
    · simp only [hj, ite_false] at a2; omega

/-- **Ax3.a en todo nivel para pares cercanos**, en toda caja. -/
theorem caja_cerca_a {k : ℕ} {G : ℤ → Prop} [CondCaja G] : Ax3aCerca (CajaK k G) (k + 1) := by
  intro A B hlt hd hAB z hz
  rw [u_iff] at hAB
  obtain ⟨p, hp, he⟩ := hay_igual (k := k) hAB hd
  refine baja hAB p he z hz fun i hi => ?_
  rw [Finsupp.sub_apply, single_ap, if_neg (by omega), sub_zero]
  exact B.2 i hi

/-- **Ax3.b en todo nivel para pares cercanos**, en toda caja. -/
theorem caja_cerca_b {k : ℕ} {G : ℤ → Prop} [CondCaja G] : Ax3bCerca (CajaK k G) (k + 1) := by
  intro A B hlt hd hAB w hw
  rw [u_iff] at hAB
  obtain ⟨p, hp, he⟩ := hay_igual (k := k) hAB hd
  refine sube hAB p he w hw fun i hi => ?_
  rw [Finsupp.add_apply, single_ap, if_neg (by omega), add_zero]
  exact A.2 i hi

theorem cajaMas_b (k : ℕ) : Ax3b (CajaMas k) := by
  intro A B hlt hAB w hw
  rw [u_iff] at hAB
  obtain ⟨p, hp, hA, hB⟩ := fresco' k A.1 B.1
  have hw' : deg A.1 < w := hw
  refine sube hAB p (by omega) w hw fun i hi => ?_
  have := A.2 i hi
  simp only [Finsupp.add_apply, single_ap]; split_ifs <;> omega

theorem cajaMenos_a (k : ℕ) : Ax3a (CajaMenos k) := by
  intro A B hlt hAB z hz
  rw [u_iff] at hAB
  obtain ⟨p, hp, hA, hB⟩ := fresco' k A.1 B.1
  have hz' : z < deg B.1 := hz
  refine baja hAB p (by omega) z hz fun i hi => ?_
  have := B.2 i hi
  simp only [Finsupp.sub_apply, single_ap]; split_ifs <;> omega

/-- `0` y `e₀ + ⋯ + e_{k+1}` como objetos de una caja. -/
noncomputable def oK {k : ℕ} {G : ℤ → Prop} [CondCaja G] : CajaK k G :=
  ⟨0, fun _ _ => by simpa using CondCaja.cero (G := G)⟩

noncomputable def uK {k : ℕ} {G : ℤ → Prop} [CondCaja G] : CajaK k G :=
  ⟨unos k, fun i hi => by rw [unos_ap, if_neg (by omega)]; exact CondCaja.cero⟩

theorem oK_le_uK {k : ℕ} {G : ℤ → Prop} [CondCaja G] : (oK : CajaK k G) ≤ uK := by
  rw [le_def, le_iff]; intro j
  show (0 : ℤ) ≤ unos k j
  rw [unos_ap]; split_ifs <;> omega

theorem oK_ne_uK {k : ℕ} {G : ℤ → Prop} [CondCaja G] : (oK : CajaK k G) ≠ uK := fun h => by
  have : (0 : ℕ →₀ ℤ) 0 = unos k 0 := by rw [← show (uK : CajaK k G).1 = unos k from rfl, ← h]; rfl
  rw [unos_ap] at this; simp at this

/-- `CajaMas k` falla el Ax3.a entre niveles consecutivos. -/
theorem cajaMas_falla (k : ℕ) : ¬ Ax3aUno (CajaMas k) := by
  rw [uno_iff_libre]
  intro h
  obtain ⟨C, hCB, hn, hX⟩ := h oK uK ((u_iff _ _).2 oK_le_uK)
    (by rw [OrdenGrad.cong_iff]; exact oK_ne_uK)
  rw [u_iff] at hCB
  rw [OrdenGrad.cong_iff] at hn
  have hS := sup_spec (oK : CajaMas k) C
  have hB := hX _ hS.1 hS.2.1
  rw [u_iff, le_def, le_iff] at hB
  rw [le_def, le_iff] at hCB
  refine hn (Subtype.ext (Finsupp.ext fun j => ?_))
  have h1 := hB j; have h2 := hCB j
  simp only [sup, supAp, oK, uK, Finsupp.coe_zero, Pi.zero_apply] at h1 h2 ⊢
  rw [unos_ap] at h1 h2 ⊢
  split_ifs at h1 h2 ⊢ with hj
  · omega
  · have := C.2 j (by omega); omega

/-- `CajaMenos k` falla el Ax3.b entre niveles consecutivos. -/
theorem cajaMenos_falla (k : ℕ) : ¬ Ax3bUno (CajaMenos k) := by
  rw [unob_iff_libre]
  intro h
  obtain ⟨D, hAD, hn, hX⟩ := h oK uK ((u_iff _ _).2 oK_le_uK)
    (by rw [OrdenGrad.cong_iff]; exact oK_ne_uK)
  rw [u_iff] at hAD
  rw [OrdenGrad.cong_iff] at hn
  have hI := inf_spec (uK : CajaMenos k) D
  have hA := hX _ hI.1 hI.2.1
  rw [u_iff, le_def, le_iff] at hA
  rw [le_def, le_iff] at hAD
  refine hn (Subtype.ext (Finsupp.ext fun j => ?_))
  have h1 := hA j; have h2 := hAD j
  simp only [inf, infAp, oK, uK, Finsupp.coe_zero, Pi.zero_apply] at h1 h2 ⊢
  rw [unos_ap] at h1
  split_ifs at h1 with hj
  · omega
  · have := D.2 j (by omega); omega

/-- **Pares cercanos no bastan, parte a).** Para todo `n ≥ 1` hay un modelo de Ax1, Ax2, Ax3.b, Ax4
y Ax5 que cumple Ax3.a en todo nivel para los pares con `δB − δA ≤ n` y falla Ax3.a. -/
theorem cercanos_no_bastan_a (n : ℕ) (hn : 1 ≤ n) :
    ∃ (𝒞 : Type) (_ : EstructuraConglomerado 𝒞), Ax1 𝒞 ∧ Ax2O 𝒞 ∧ Ax3b 𝒞 ∧ ModularO 𝒞 ∧
      AxDireccion 𝒞 ∧ Ax3aCerca 𝒞 n ∧ ¬ Ax3aUno 𝒞 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  refine ⟨CajaMas k, inferInstance, inferInstance, inferInstance, cajaMas_b k, inferInstance,
    inferInstance, ?_, cajaMas_falla k⟩
  push_cast; exact caja_cerca_a

/-- **Pares cercanos no bastan, parte b).** -/
theorem cercanos_no_bastan_b (n : ℕ) (hn : 1 ≤ n) :
    ∃ (𝒞 : Type) (_ : EstructuraConglomerado 𝒞), Ax1 𝒞 ∧ Ax2O 𝒞 ∧ Ax3a 𝒞 ∧ ModularO 𝒞 ∧
      AxDireccion 𝒞 ∧ Ax3bCerca 𝒞 n ∧ ¬ Ax3bUno 𝒞 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  refine ⟨CajaMenos k, inferInstance, inferInstance, inferInstance, cajaMenos_a k, inferInstance,
    inferInstance, ?_, cajaMenos_falla k⟩
  push_cast; exact caja_cerca_b

end Dimz
