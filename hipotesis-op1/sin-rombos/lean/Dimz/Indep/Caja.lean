import Dimz.Indep.SepProducto

/-!
# Modelos «caja»: separan Ax3.a y Ax3.b

`Caja G = {x ∈ ℤ^(ℕ) : G (x i) para todo i ≥ 2}`, con el orden coordenada a coordenada y rango
`deg`. Las coordenadas `0` y `1` son libres. Si `G` contiene a `0` y es un intervalo, la caja es un
retículo modular graduado: cumple D0–D2, Ax1, Ax2, Ax4 y Ax5 (toda pareja tiene `m`).

* `SMas` (`G v ↔ 0 ≤ v`): falla **Ax3.a** (con `A = 0`, `B = e₀ + e₁`, `z = 0`) y cumple Ax3.b.
* `SMenos` (`G v ↔ v ≤ 0`): falla **Ax3.b** (con `A = 0`, `B = e₀ + e₁`, `w = 1`) y cumple Ax3.a.
-/

set_option linter.style.show false
set_option linter.style.numericProjections false

namespace Dimz

open Conglomerado EstructuraConglomerado OrdenGrad LibreN

/-! ## Las dos mitades de Ax3 (forma de orden) -/

section Mitades

variable (𝒞 : Type*) [EstructuraConglomerado 𝒞]

/-- **Ax3.a** en forma de orden. -/
def Ax3a : Prop := ∀ A B : 𝒞, δ A < δ B → A ≤ᵤ B → ∀ z, z < δ B →
  ∃ C, δ C = z ∧ C ≤ᵤ B ∧ ∀ X, A ≤ᵤ X → C ≤ᵤ X → B ≤ᵤ X

/-- **Ax3.b** en forma de orden. -/
def Ax3b : Prop := ∀ A B : 𝒞, δ A < δ B → A ≤ᵤ B → ∀ w, δ A < w →
  ∃ D, δ D = w ∧ A ≤ᵤ D ∧ ∀ X, X ≤ᵤ B → X ≤ᵤ D → X ≤ᵤ A

theorem ax3Orden_iff : Ax3Orden 𝒞 ↔ Ax3a 𝒞 ∧ Ax3b 𝒞 :=
  ⟨fun h => ⟨h.ax3a, h.ax3b⟩, fun h => ⟨h.1, h.2⟩⟩

end Mitades

/-! ## Cajas -/

/-- Condición sobre las coordenadas restringidas: contiene a `0` y es un intervalo. -/
class CondCaja (G : ℤ → Prop) : Prop where
  cero : G 0
  conv : ∀ a b c : ℤ, G a → G b → a ≤ c → c ≤ b → G c

def Caja (G : ℤ → Prop) : Type := {x : ℕ →₀ ℤ // ∀ i, 2 ≤ i → G (x i)}

namespace Caja

variable {G : ℤ → Prop} [CondCaja G]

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

instance : PartialOrder (Caja G) :=
  inferInstanceAs (PartialOrder {x : ℕ →₀ ℤ // ∀ i, 2 ≤ i → G (x i)})

theorem le_def (x y : Caja G) : x ≤ y ↔ x.1 ≤ y.1 := Iff.rfl

/-- Cambiar las coordenadas `0` y `1` no saca de la caja. -/
theorem mem_mod01 (x : Caja G) (v : ℕ →₀ ℤ) (hv : ∀ i, 2 ≤ i → v i = 0) :
    ∀ i, 2 ≤ i → G ((x.1 + v) i) := by
  intro i hi
  simp only [Finsupp.add_apply, hv i hi, add_zero]
  exact x.2 i hi

theorem e0_zero (i : ℕ) (hi : 2 ≤ i) : (e 0) i = 0 := by
  simp only [e, single_ap]; split_ifs <;> omega

theorem e1_zero (i : ℕ) (hi : 2 ≤ i) : (e 1) i = 0 := by
  simp only [e, single_ap]; split_ifs <;> omega

/-- Mover las coordenadas libres. -/
noncomputable def mv (x : Caja G) (a b : ℤ) : Caja G :=
  ⟨x.1 + (Finsupp.single 0 a + Finsupp.single 1 b), mem_mod01 x _ fun i hi => by
    simp only [Finsupp.add_apply, single_ap]; split_ifs <;> omega⟩

theorem mv_val (x : Caja G) (a b : ℤ) :
    (mv x a b).1 = x.1 + (Finsupp.single 0 a + Finsupp.single 1 b) := rfl

theorem deg_mv (x : Caja G) (a b : ℤ) : deg (mv x a b).1 = deg x.1 + a + b := by
  rw [mv_val, map_add, map_add, deg_single, deg_single]; ring

theorem mv_ap0 (x : Caja G) (a b : ℤ) : (mv x a b).1 0 = x.1 0 + a := by
  simp [mv_val, single_ap]

theorem mv_ap1 (x : Caja G) (a b : ℤ) : (mv x a b).1 1 = x.1 1 + b := by
  simp [mv_val, single_ap]

theorem mv_le (x : Caja G) {a b : ℤ} (ha : a ≤ 0) (hb : b ≤ 0) : mv x a b ≤ x := by
  rw [le_def, le_iff]; intro j
  simp only [mv_val, Finsupp.add_apply, single_ap]; split_ifs <;> omega

theorem le_mv (x : Caja G) {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) : x ≤ mv x a b := by
  rw [le_def, le_iff]; intro j
  simp only [mv_val, Finsupp.add_apply, single_ap]; split_ifs <;> omega

theorem mono' (a b : Caja G) (h : a < b) : deg a.1 < deg b.1 := deg_lt h

theorem inter' (a b : Caja G) (h : a < b) : ∃ c : Caja G, a ≤ c ∧ deg c.1 = deg a.1 + 1 ∧ c ≤ b := by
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

noncomputable instance : OrdenGrad (Caja G) where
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

theorem r_eq (x : Caja G) : OrdenGrad.r x = deg x.1 := rfl

/-- Supremo e ínfimo coordenada a coordenada. -/
noncomputable def sup (x y : Caja G) : Caja G :=
  ⟨x.1 ⊔ y.1, fun i hi => by rw [supAp]; exact G_max (x.2 i hi) (y.2 i hi)⟩

noncomputable def inf (x y : Caja G) : Caja G :=
  ⟨x.1 ⊓ y.1, fun i hi => by rw [infAp]; exact G_min (x.2 i hi) (y.2 i hi)⟩

theorem sup_spec (x y : Caja G) : EsSupU (sup x y) x y := by
  rw [esSupU_iff]
  exact ⟨show x.1 ≤ x.1 ⊔ y.1 from le_sup_left, show y.1 ≤ x.1 ⊔ y.1 from le_sup_right,
    fun X h1 h2 => show x.1 ⊔ y.1 ≤ X.1 from sup_le h1 h2⟩

theorem inf_spec (x y : Caja G) : EsInfU (inf x y) x y := by
  rw [esInfU_iff]
  exact ⟨show x.1 ⊓ y.1 ≤ x.1 from inf_le_left, show x.1 ⊓ y.1 ≤ y.1 from inf_le_right,
    fun X h1 h2 => show X.1 ≤ x.1 ⊓ y.1 from le_inf h1 h2⟩

instance : Ax2O (Caja G) := ax2O_of (fun A B => ⟨_, sup_spec A B⟩) (fun A B _ => ⟨_, inf_spec A B⟩)

instance : ModularO (Caja G) where
  modular A B _ := by
    rw [MValO_of_sup (sup_spec A B), mVal_of_inf (inf_spec A B)]
    show deg (A.1 ⊔ B.1) = deg A.1 + deg B.1 - deg (A.1 ⊓ B.1)
    have := deg_sup_add_inf A.1 B.1; omega

theorem todos_m (A B : Caja G) : mExiste A B :=
  (mExiste_iff A B).2 ⟨inf A B, ((esInfU_iff _ _ _).1 (inf_spec A B)).1,
    ((esInfU_iff _ _ _).1 (inf_spec A B)).2.1⟩

instance : AxDireccion (Caja G) := axDireccion_de_todos_m todos_m

end Caja

/-! ## `SMas` y `SMenos` -/

instance : CondCaja (fun v : ℤ => 0 ≤ v) where
  cero := le_rfl
  conv _ _ _ ha _ hac _ := le_trans ha hac

instance : CondCaja (fun v : ℤ => v ≤ 0) where
  cero := le_rfl
  conv _ _ _ _ hb _ hcb := le_trans hcb hb

abbrev SMas := Caja (fun v : ℤ => 0 ≤ v)
abbrev SMenos := Caja (fun v : ℤ => v ≤ 0)

open Caja

/-- En `SMas` vale Ax3.b: se sube por una coordenada fresca, que puede crecer. -/
theorem sMas_ax3b : Ax3b SMas := by
  intro A B hlt hAB w hw
  rw [u_iff] at hAB
  obtain ⟨p, hp2, hpA, hpB⟩ := fresco A.1 B.1
  have hk : 0 < w - deg A.1 := by have : δ A = deg A.1 := rfl; omega
  let D : SMas := ⟨A.1 + Finsupp.single p (w - deg A.1), fun i hi => by
    have := A.2 i hi
    simp only [Finsupp.add_apply, single_ap]; split_ifs <;> omega⟩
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

/-- En `SMenos` vale Ax3.a: se baja por una coordenada fresca, que puede decrecer. -/
theorem sMenos_ax3a : Ax3a SMenos := by
  intro A B hlt hAB z hz
  rw [u_iff] at hAB
  obtain ⟨p, hp2, hpA, hpB⟩ := fresco A.1 B.1
  have hk : 0 < deg B.1 - z := by have : δ B = deg B.1 := rfl; omega
  let C : SMenos := ⟨B.1 - Finsupp.single p (deg B.1 - z), fun i hi => by
    have := B.2 i hi
    simp only [Finsupp.sub_apply, single_ap]; split_ifs <;> omega⟩
  refine ⟨C, ?_, (u_iff _ _).2 ?_, fun X hAX hCX => ?_⟩
  · show deg (B.1 - Finsupp.single p (deg B.1 - z)) = z
    rw [map_sub, deg_single]; ring
  · show B.1 - Finsupp.single p (deg B.1 - z) ≤ B.1
    rw [le_iff]; intro j; simp only [Finsupp.sub_apply, single_ap]; split_ifs <;> omega
  · rw [u_iff] at hAX hCX ⊢
    rw [le_def, le_iff] at hAX hCX ⊢
    have hAB' := (le_iff _ _).1 hAB
    intro j
    have a1 := hAX j; have a2 := hCX j
    simp only [C, Finsupp.sub_apply, single_ap] at a2
    by_cases hj : j = p
    · subst hj; omega
    · simp only [hj, ite_false] at a2; omega

/-- El punto `e₀ + e₁` (coordenadas restringidas en `0`). -/
noncomputable def e01 {G : ℤ → Prop} [CondCaja G] : Caja G :=
  ⟨Finsupp.single 0 1 + Finsupp.single 1 1, fun i hi => by
    have : (Finsupp.single 0 1 + Finsupp.single 1 1 : ℕ →₀ ℤ) i = 0 := by
      simp only [Finsupp.add_apply, single_ap]; split_ifs <;> omega
    rw [this]; exact CondCaja.cero⟩

noncomputable def cero {G : ℤ → Prop} [CondCaja G] : Caja G := ⟨0, fun _ _ => by
  simpa using CondCaja.cero (G := G)⟩

theorem e01_val {G : ℤ → Prop} [CondCaja G] (j : ℕ) :
    (e01 : Caja G).1 j = if j = 0 then 1 else if j = 1 then 1 else 0 := by
  show (Finsupp.single 0 1 + Finsupp.single 1 1 : ℕ →₀ ℤ) j = _
  simp only [Finsupp.add_apply, single_ap]
  split_ifs <;> omega

theorem deg_e01 {G : ℤ → Prop} [CondCaja G] : deg (e01 : Caja G).1 = 2 := by
  show deg (Finsupp.single 0 1 + Finsupp.single 1 1 : ℕ →₀ ℤ) = 2
  rw [map_add, deg_single, deg_single]; norm_num

theorem cero_le_e01 {G : ℤ → Prop} [CondCaja G] : (cero : Caja G) ≤ e01 := by
  rw [le_def, le_iff]; intro j; rw [e01_val]; show (0 : ℤ) ≤ _; split_ifs <;> omega

/-- Si `v ≥ 0` en todas las coordenadas `≥ 2`, entonces `deg v ≥ v 0 + v 1`. -/
theorem deg_ge01 {v : ℕ →₀ ℤ} (h : ∀ i, 2 ≤ i → 0 ≤ v i) : v 0 + v 1 ≤ deg v := by
  have hle : Finsupp.single 0 (v 0) + Finsupp.single 1 (v 1) ≤ v := by
    rw [le_iff]; intro j
    simp only [Finsupp.add_apply, single_ap]
    split_ifs with h0 h1 h1
    · omega
    · subst h0; omega
    · subst h1; omega
    · have := h j (by omega); omega
  have := deg_mono hle
  rwa [map_add, deg_single, deg_single] at this

/-- **`SMas` falla Ax3.a**: con `A = 0`, `B = e₀ + e₁`, `z = 0` no hay `C`. -/
theorem sMas_falla_ax3a : ¬ Ax3a SMas := by
  intro h
  have hlt : δ (cero : SMas) < δ (e01 : SMas) := by
    show deg (0 : ℕ →₀ ℤ) < deg (e01 : SMas).1; rw [deg_e01, map_zero]; norm_num
  obtain ⟨C, hC, -, hX⟩ := h cero e01 hlt ((u_iff _ _).2 cero_le_e01) 0
    (by show (0 : ℤ) < deg (e01 : SMas).1; rw [deg_e01]; norm_num)
  have hS := (sup_spec (cero : SMas) C)
  have hB := hX _ hS.1 hS.2.1
  rw [u_iff, le_def, le_iff] at hB
  have b0 := hB 0; have b1 := hB 1
  rw [e01_val] at b0 b1
  simp only [sup, supAp, cero, Finsupp.coe_zero, Pi.zero_apply] at b0 b1
  simp only [ite_true] at b0
  simp only [show (1 : ℕ) ≠ 0 from by norm_num, ite_false, ite_true] at b1
  have hdeg := deg_ge01 (v := C.1) C.2
  have hC' : deg C.1 = 0 := hC
  omega

/-- **`SMenos` falla Ax3.b**: con `A = 0`, `B = e₀ + e₁`, `w = 1` no hay `D`. -/
theorem sMenos_falla_ax3b : ¬ Ax3b SMenos := by
  intro h
  have hlt : δ (cero : SMenos) < δ (e01 : SMenos) := by
    show deg (0 : ℕ →₀ ℤ) < deg (e01 : SMenos).1; rw [deg_e01, map_zero]; norm_num
  obtain ⟨D, hD, hAD, hX⟩ := h cero e01 hlt ((u_iff _ _).2 cero_le_e01) 1
    (by show deg (0 : ℕ →₀ ℤ) < 1; rw [map_zero]; norm_num)
  have hI := inf_spec (e01 : SMenos) D
  have hA := hX _ hI.1 hI.2.1
  rw [u_iff, le_def, le_iff] at hA hAD
  have hD0 : D.1 = 0 := by
    ext j
    have a := hA j; have b := hAD j
    simp only [inf, infAp, e01_val, cero, Finsupp.coe_zero, Pi.zero_apply] at a b
    simp only [Finsupp.coe_zero, Pi.zero_apply]
    by_cases h0 : j = 0
    · subst h0; simp only [ite_true] at a; omega
    · by_cases h1 : j = 1
      · subst h1; simp only [show (1 : ℕ) ≠ 0 from by norm_num, ite_false, ite_true] at a; omega
      · have := D.2 j (by omega); omega
  have : deg D.1 = 1 := hD
  rw [hD0, map_zero] at this
  omega

theorem sMas_resto : Ax1 SMas ∧ Ax2O SMas ∧ Ax3b SMas ∧ ModularO SMas ∧ AxDireccion SMas :=
  ⟨inferInstance, inferInstance, sMas_ax3b, inferInstance, inferInstance⟩

theorem sMenos_resto : Ax1 SMenos ∧ Ax2O SMenos ∧ Ax3a SMenos ∧ ModularO SMenos ∧
    AxDireccion SMenos :=
  ⟨inferInstance, inferInstance, sMenos_ax3a, inferInstance, inferInstance⟩

end Dimz
