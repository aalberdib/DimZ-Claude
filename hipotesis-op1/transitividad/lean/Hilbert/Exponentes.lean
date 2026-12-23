import Hilbert.Ventana

/-!
# Modelo de exponentes `ℕ →₀ ℤ` (≅ Canedo ℚ₊ por factorización en primos)

Instancia de `EstructuraO` y `ModularO`: el modelo de exponentes cumple el sistema abstracto
de la opción 1 (sin dirección). Sirve para:

* comprobar que la clase abstracta no es vacía (consistencia de lo que se usa);
* mostrar que I7 e I8 dentro de una ventana dependen de la ventana: valen en las ventanas
  "libres de cuadrados" (por ejemplo el tetraedro) y fallan en ventanas degeneradas.
-/

namespace Hilbert.Exponentes

open Finsupp

abbrev E := ℕ →₀ ℤ

/-- Vector unitario `e i` (el primo `p_i` en ℚ₊). -/
noncomputable def e (i : ℕ) : E := Finsupp.single i 1

lemma sup_app (f g : E) (i : ℕ) : (f ⊔ g) i = max (f i) (g i) := rfl
lemma inf_app (f g : E) (i : ℕ) : (f ⊓ g) i = min (f i) (g i) := rfl

lemma degree_pos {v : E} (h0 : 0 ≤ v) (hne : v ≠ 0) : 0 < degree v := by
  rw [degree_apply]
  apply Finset.sum_pos
  · intro i hi
    have h1 := Finsupp.le_def.mp h0 i
    have h2 : v i ≠ 0 := Finsupp.mem_support_iff.mp hi
    simp only [coe_zero, Pi.zero_apply] at h1
    omega
  · exact Finsupp.support_nonempty_iff.mpr hne

lemma degree_lt {a b : E} (h : a < b) : degree a < degree b := by
  have h0 : (0 : E) ≤ b - a := Finsupp.le_def.mpr fun i => by
    have := Finsupp.le_def.mp h.le i
    simp only [coe_zero, Pi.zero_apply, coe_sub, Pi.sub_apply]
    omega
  have hne : b - a ≠ 0 := sub_ne_zero.mpr (ne_of_gt h)
  have := degree_pos h0 hne
  rw [map_sub] at this
  omega

lemma le_add_single {a : E} {j : ℕ} {n : ℤ} (hn : 0 ≤ n) : a ≤ a + single j n :=
  Finsupp.le_def.mpr fun i => by
    simp only [coe_add, Pi.add_apply, single_apply]
    split_ifs <;> omega

lemma sub_single_le {a : E} {j : ℕ} {n : ℤ} (hn : 0 ≤ n) : a - single j n ≤ a :=
  Finsupp.le_def.mpr fun i => by
    simp only [coe_sub, Pi.sub_apply, single_apply]
    split_ifs <;> omega

/-- Coordenada libre: fuera del soporte de `b − a`, `a` y `b` coinciden. -/
lemma coord_libre (a b : E) : ∃ j, a j = b j := by
  obtain ⟨j, hj⟩ := Infinite.exists_notMem_finset (b - a).support
  refine ⟨j, ?_⟩
  have := Finsupp.notMem_support_iff.mp hj
  simp only [coe_sub, Pi.sub_apply] at this
  omega

noncomputable instance : EstructuraO E where
  δ := fun v => degree v
  δ_lt := degree_lt
  arriba a k hk := ⟨a + single 0 (k - degree a), le_add_single (by omega),
    by simp only [map_add, degree_single]; omega⟩
  abajo a k hk := ⟨a - single 0 (degree a - k), sub_single_le (by omega),
    by simp only [map_sub, degree_single]; omega⟩
  inf_ex a b _ _ _ := ⟨a ⊓ b, isGLB_pair⟩
  ax3a a b hab z hz := by
    obtain ⟨j, hj⟩ := coord_libre a b
    refine ⟨b - single j (degree b - z), by simp only [map_sub, degree_single]; omega, ?_⟩
    ext i
    have hi := Finsupp.le_def.mp hab.le i
    rw [sup_app]
    simp only [coe_sub, Pi.sub_apply, single_apply]
    split_ifs with h
    · subst h; omega
    · omega
  ax3b a b hab w hw := by
    obtain ⟨j, hj⟩ := coord_libre a b
    refine ⟨a + single j (w - degree a), by simp only [map_add, degree_single]; omega, ?_⟩
    have : b ⊓ (a + single j (w - degree a)) = a := by
      ext i
      have hi := Finsupp.le_def.mp hab.le i
      rw [inf_app]
      simp only [coe_add, Pi.add_apply, single_apply]
      split_ifs with h
      · subst h; omega
      · omega
    have key : IsGLB {b, a + single j (w - degree a)} (b ⊓ (a + single j (w - degree a))) :=
      isGLB_pair
    rwa [this] at key

lemma δ_eq (v : E) : EstructuraO.δ v = degree v := rfl

instance : ModularO E where
  modular a b d hd := by
    have hd' : d = a ⊓ b := hd.unique (isGLB_pair : IsGLB {a, b} (a ⊓ b))
    subst hd'
    simp only [δ_eq]
    rw [← map_add, ← map_add]
    congr 1
    ext i
    simp only [coe_add, Pi.add_apply, sup_app, inf_app]
    omega

/-! ## Vectores 0/1 -/

lemma degree_01 {v : E} (h : ∀ i, 0 ≤ v i ∧ v i ≤ 1) : degree v = v.support.card := by
  rw [degree_apply, Finset.card_eq_sum_ones, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have := Finsupp.mem_support_iff.mp hi
  have := h i
  simp only [Nat.cast_one]
  omega

lemma e_le {v : E} {x : ℕ} (h0 : 0 ≤ v) (hx : 1 ≤ v x) : e x ≤ v :=
  Finsupp.le_def.mpr fun m => by
    have := Finsupp.le_def.mp h0 m
    simp only [e, single_apply, coe_zero, Pi.zero_apply] at this ⊢
    split_ifs with h
    · subst h; exact hx
    · exact this

lemma degree_o_e (o : E) (x : ℕ) : degree (o + e x) = degree o + 1 := by
  simp [e, map_add, degree_single]

lemma o_e_ne {o : E} {x y : ℕ} (hxy : x ≠ y) : o + e x ≠ o + e y := by
  intro h
  have := congrArg (fun f : E => f x) h
  simp [e, single_apply, hxy] at this

/-! ## Ventanas "libres de cuadrados": cumplen I7 -/

open Ventana

/-- Datos de un objeto `r` de la ventana: `r − o` es un vector 0/1 de grado `δr + 1`. -/
lemma datos_en (W : Ventana E) (hW : ∀ i, (W.Ω - W.o) i ≤ 1) {r : E} (hr : W.En r) :
    (∀ i, 0 ≤ (r - W.o) i ∧ (r - W.o) i ≤ 1) ∧ 0 ≤ r - W.o ∧
      degree (r - W.o) = degree r + 1 := by
  have ho : degree W.o = -1 := W.ho
  have h01 : ∀ i, 0 ≤ (r - W.o) i ∧ (r - W.o) i ≤ 1 := fun i => by
    have h1 := Finsupp.le_def.mp hr.1 i
    have h2 := Finsupp.le_def.mp hr.2 i
    have h3 := hW i
    simp only [coe_sub, Pi.sub_apply] at h3 ⊢
    omega
  refine ⟨h01, Finsupp.le_def.mpr fun i => (h01 i).1, ?_⟩
  rw [map_sub]
  omega

lemma punto_en (W : Ventana E) {r : E} (hr : W.En r) {x : ℕ} (hx : 1 ≤ (r - W.o) x)
    (h0 : 0 ≤ r - W.o) :
    W.En (W.o + e x) ∧ W.o + e x ≤ r ∧ EstructuraO.δ (W.o + e x) = 0 := by
  have ho : degree W.o = -1 := W.ho
  have hle : W.o + e x ≤ r := by
    have := e_le h0 hx
    calc W.o + e x ≤ W.o + (r - W.o) := add_le_add_right this _
      _ = r := by abel
  refine ⟨⟨le_add_single (by norm_num), hle.trans hr.2⟩, hle, ?_⟩
  rw [δ_eq, degree_o_e]
  omega

/-- **I7 (rectas) en toda ventana libre de cuadrados** (`Ω − o` con coordenadas 0 o 1). -/
theorem I7_rectas_libre (W : Ventana E) (hW : ∀ i, (W.Ω - W.o) i ≤ 1) : W.I7Rectas := by
  intro r hr hWr
  obtain ⟨h01, h0, hdeg⟩ := datos_en W hW hWr
  rw [δ_eq] at hr
  have hcard : (r - W.o).support.card = 2 := by
    have := degree_01 h01
    omega
  obtain ⟨x, y, hxy, hs⟩ := Finset.card_eq_two.mp hcard
  have hx : 1 ≤ (r - W.o) x := by
    have := Finsupp.mem_support_iff.mp (show x ∈ (r - W.o).support by rw [hs]; simp)
    have := h01 x; omega
  have hy : 1 ≤ (r - W.o) y := by
    have := Finsupp.mem_support_iff.mp (show y ∈ (r - W.o).support by rw [hs]; simp)
    have := h01 y; omega
  obtain ⟨hWa, har, ha⟩ := punto_en W hWr hx h0
  obtain ⟨hWb, hbr, hb⟩ := punto_en W hWr hy h0
  exact ⟨_, _, ha, hb, o_e_ne hxy, hWa, hWb, har, hbr⟩

/-- **I7 (planos) en toda ventana libre de cuadrados**: cada plano de la ventana tiene tres
puntos de la ventana no colineales. -/
theorem I7_planos_libre (W : Ventana E) (hW : ∀ i, (W.Ω - W.o) i ≤ 1) {k : E}
    (hk : EstructuraO.δ k = 2) (hWk : W.En k) :
    ∃ a b c, EstructuraO.δ a = 0 ∧ EstructuraO.δ b = 0 ∧ EstructuraO.δ c = 0 ∧
      W.En a ∧ W.En b ∧ W.En c ∧ a ≤ k ∧ b ≤ k ∧ c ≤ k ∧ ¬ Colineales a b c := by
  obtain ⟨h01, h0, hdeg⟩ := datos_en W hW hWk
  rw [δ_eq] at hk
  have hcard : (k - W.o).support.card = 3 := by
    have := degree_01 h01
    omega
  obtain ⟨x, y, z, hxy, hxz, hyz, hs⟩ := Finset.card_eq_three.mp hcard
  have hmem : ∀ t ∈ ({x, y, z} : Finset ℕ), 1 ≤ (k - W.o) t := by
    intro t ht
    have := Finsupp.mem_support_iff.mp (show t ∈ (k - W.o).support by rw [hs]; exact ht)
    have := h01 t; omega
  obtain ⟨hWa, hak, ha⟩ := punto_en W hWk (hmem x (by simp)) h0
  obtain ⟨hWb, hbk, hb⟩ := punto_en W hWk (hmem y (by simp)) h0
  obtain ⟨hWc, hck, hc⟩ := punto_en W hWk (hmem z (by simp)) h0
  refine ⟨_, _, _, ha, hb, hc, hWa, hWb, hWc, hak, hbk, hck, ?_⟩
  rintro ⟨s, hs1, has, hbs, hcs⟩
  have hsup := recta_eq_sup ha hb (o_e_ne hxy) hs1 has hbs
  rw [← hsup] at hcs
  have := Finsupp.le_def.mp hcs z
  rw [sup_app] at this
  simp [e, single_apply, hxz, hyz, Ne.symm hxz, Ne.symm hyz] at this

/-! ## El tetraedro: la ventana mínima que cumple I1–I8 -/

/-- Fondo del tetraedro: `o = −e₀` (en ℚ₊: `1/2`). -/
noncomputable def oT : E := -e 0
/-- Espacio del tetraedro: `Ω = o + e₁ + e₂ + e₃ + e₄` (en ℚ₊: `3·5·7·11/2`). -/
noncomputable def ΩT : E := oT + e 1 + e 2 + e 3 + e 4

noncomputable def tetraedro : Ventana E where
  o := oT
  Ω := ΩT
  hoΩ := Finsupp.le_def.mpr fun i => by
    simp only [ΩT, e, coe_add, Pi.add_apply, single_apply]
    split_ifs <;> omega
  ho := by simp [δ_eq, oT, e, degree_single]
  hΩ := by simp only [δ_eq, ΩT, oT, e, map_add, map_neg, degree_single]; norm_num

lemma tetraedro_libre : ∀ i, (tetraedro.Ω - tetraedro.o) i ≤ 1 := fun i => by
  simp only [tetraedro, ΩT, oT, e, coe_sub, coe_add, coe_neg, Pi.sub_apply, Pi.add_apply,
    Pi.neg_apply, single_apply]
  split_ifs <;> omega

/-- **I8 en el tetraedro**: sus cuatro vértices `o + eᵢ` (i = 1..4) están en la ventana,
son distintos dos a dos y no hay plano (en ninguna parte) que los contenga. -/
theorem I8_tetraedro :
    (∀ i ∈ ({1, 2, 3, 4} : Finset ℕ), tetraedro.En (oT + e i) ∧ EstructuraO.δ (oT + e i) = 0) ∧
    ¬ Coplanarios (oT + e 1) (oT + e 2) (oT + e 3) (oT + e 4) := by
  constructor
  · intro i hi
    have hr : tetraedro.En ΩT := ⟨tetraedro.hoΩ, le_rfl⟩
    have h0 := (datos_en tetraedro tetraedro_libre hr).2.1
    have hx : 1 ≤ (ΩT - oT) i := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      simp only [ΩT, oT, e, coe_sub, coe_add, coe_neg, Pi.sub_apply, Pi.add_apply,
        Pi.neg_apply, single_apply]
      rcases hi with rfl | rfl | rfl | rfl <;> simp
    obtain ⟨hW, -, hδ⟩ := punto_en tetraedro hr hx h0
    exact ⟨hW, hδ⟩
  · rintro ⟨k, hk, h1, h2, h3, h4⟩
    have hΩk : ΩT ≤ k := Finsupp.le_def.mpr fun m => by
      have g1 := Finsupp.le_def.mp h1 m
      have g2 := Finsupp.le_def.mp h2 m
      have g3 := Finsupp.le_def.mp h3 m
      have g4 := Finsupp.le_def.mp h4 m
      simp only [ΩT, oT, e, coe_add, coe_neg, Pi.add_apply, Pi.neg_apply,
        single_apply] at g1 g2 g3 g4 ⊢
      split_ifs at g1 g2 g3 g4 ⊢ <;> omega
    have := δ_mono hΩk
    have h3' : EstructuraO.δ ΩT = 3 := tetraedro.hΩ
    omega

/-- **I6 en el tetraedro**: dos planos distintos del tetraedro con un punto común tienen otro
punto común en el tetraedro (consecuencia de `Ventana.I6` e I7 en ventanas libres). -/
theorem I6_tetraedro {k l a : E} (hk : EstructuraO.δ k = 2) (hl : EstructuraO.δ l = 2)
    (hkl : k ≠ l) (hWk : tetraedro.En k) (hWl : tetraedro.En l) (ha : EstructuraO.δ a = 0)
    (hak : a ≤ k) (hal : a ≤ l) :
    ∃ b, EstructuraO.δ b = 0 ∧ b ≠ a ∧ tetraedro.En b ∧ b ≤ k ∧ b ≤ l :=
  Ventana.I6 (I7_rectas_libre tetraedro tetraedro_libre) hk hl hkl hWk hWl ha hak hal

/-! ## Una ventana degenerada: I7 e I8 fallan -/

/-- Ventana degenerada: `o = −e₀`, `Ω = o + 4·e₁` (en ℚ₊: `[1/2, 3⁴/2]`, una cadena). -/
noncomputable def degenerada : Ventana E where
  o := oT
  Ω := oT + single 1 4
  hoΩ := le_add_single (by norm_num)
  ho := tetraedro.ho
  hΩ := by simp only [δ_eq, oT, e, map_add, map_neg, degree_single]; norm_num

/-- En `[o, o + n·e₁]` el único punto es `o + e₁`. -/
lemma punto_unico {x : E} {n : ℤ} (h1 : oT ≤ x) (h2 : x ≤ oT + single 1 n)
    (hx : EstructuraO.δ x = 0) : x = oT + e 1 := by
  have ho : degree oT = -1 := tetraedro.ho
  rw [δ_eq] at hx
  have hv : x - oT = single 1 ((x - oT) 1) := by
    ext m
    by_cases hm : m = 1
    · subst hm; simp
    · have g1 := Finsupp.le_def.mp h1 m
      have g2 := Finsupp.le_def.mp h2 m
      simp only [coe_add, Pi.add_apply, single_apply] at g2
      simp only [coe_sub, Pi.sub_apply, single_apply]
      omega
  have hd : degree (x - oT) = 1 := by rw [map_sub]; omega
  rw [hv, degree_single] at hd
  rw [hd] at hv
  calc x = oT + (x - oT) := by abel
    _ = oT + e 1 := by rw [hv]; rfl

/-- **I7 falla en la ventana degenerada**: la recta `o + 2·e₁` tiene un solo punto de la
ventana. -/
theorem no_I7_degenerada : ¬ degenerada.I7Rectas := by
  intro h
  have hWr : degenerada.En (oT + single 1 2) :=
    ⟨le_add_single (by norm_num), Finsupp.le_def.mpr fun i => by
      simp only [degenerada, coe_add, Pi.add_apply, single_apply]; split_ifs <;> omega⟩
  have hr : EstructuraO.δ (oT + single 1 2) = 1 := by
    simp only [δ_eq, oT, e, map_add, map_neg, degree_single]; norm_num
  obtain ⟨a, b, ha, hb, hab, hWa, hWb, har, hbr⟩ := h _ hr hWr
  exact hab ((punto_unico hWa.1 har ha).trans (punto_unico hWb.1 hbr hb).symm)

/-- **I8 falla en la ventana degenerada**: tiene un único punto. -/
theorem no_I8_degenerada {a b : E} (ha : EstructuraO.δ a = 0) (hb : EstructuraO.δ b = 0)
    (hWa : degenerada.En a) (hWb : degenerada.En b) : a = b :=
  (punto_unico hWa.1 hWa.2 ha).trans (punto_unico hWb.1 hWb.2 hb).symm

end Hilbert.Exponentes
