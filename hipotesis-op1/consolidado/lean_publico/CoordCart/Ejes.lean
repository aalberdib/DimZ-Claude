import CoordCart.Completo

/-!
# De los ejes a las coordenadas

* `Baja.marco`, `coordenadas_de_ejes`: los ejes `A i` por `B` de cualquier modelo son los ejes
  `b ⊔ U i` de un `Marco`, así que el teorema `Marco.coordenadas` se aplica a ellos.
* `cambioEje`: un objeto `c` transversal a dos direcciones (un tercer punto de la recta que las une)
  identifica las coordenadas de un eje con las del otro y deja fijo el origen. Con uno por eje, todas
  las coordenadas se leen en un solo eje.
* `coo_todo`: un objeto que genera `D` con `Ĥ i` se proyecta sobre todo el eje `i`; por eso las
  proyecciones no determinan a los objetos que no son transversales.
* `unico_distrib`: en un retículo distributivo el origen es el único objeto transversal.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false

namespace CoordCart

open Resto Resto.Valuado Incidencia

section Modelo

variable {P : Type*} [Incidencia P] {ι : Type*} [DecidableEq ι] [Fintype ι]

/-- Al bajar un sistema de ejes se obtiene un marco: el origen es la base `o` y las direcciones son
los `A' i`; los ejes `o ⊔ A' i` son los `A i`. -/
theorem Baja.marco {o o' : P} {A A' : ι → P} (hE : Ejes o A Finset.univ)
    (h : Baja o A Finset.univ o' A') :
    Marco (bs (le_refl o')) (bs h.1 : Sobre o') (fam o' o' le_rfl A') ∧
      (∀ i, (bs h.1 ⊔ fam o' o' le_rfl A' i : Sobre o').1 = A i) ∧
      (bs h.1 ⊔ Hh (bs (le_refl o')) (fam o' o' le_rfl A') : Sobre o').1 = J o A Finset.univ := by
  have hA' : ∀ i, o' ⊔ A' i = A' i := fun i =>
    sup_eq_right.2 (h.2.2.1.1 i (Finset.mem_univ i)).1
  have hD : (bs h.1 ⊔ J (bs (le_refl o')) (fam o' o' le_rfl A') Finset.univ : Sobre o').1
      = J o A Finset.univ := by
    rw [Sobre.coe_sup, coe_J_fam _ fun i hi => (h.2.2.1.1 i hi).1]
    exact h.J_eq (Finset.Subset.refl _)
  refine ⟨⟨h.1, fun i => (le_sup_left : o' ≤ o' ⊔ A' i), ?_⟩, fun i => ?_, hD⟩
  · rw [Sobre.v_eq, hD]
    rw [hE.2]
    have : ∑ i, (v (fam o' o' le_rfl A' i) - v (bs (le_refl o'))) = (Finset.univ : Finset ι).card := by
      rw [Finset.sum_congr rfl fun i _ => show v (fam o' o' le_rfl A' i) - v (bs (le_refl o')) = 1 by
        change δ (o' ⊔ A' i) - δ o' = 1
        rw [hA', (h.2.2.1.1 i (Finset.mem_univ i)).2]; ring]
      simp
    rw [this]; rfl
  · change o ⊔ (o' ⊔ A' i) = A i
    rw [hA', sup_comm]; exact h.2.2.2.2 i (Finset.mem_univ i)

/-- **Coordenadas de cualquier sistema de ejes.** En un modelo con el predecesor secante, dados los
ejes `A i` por `B`, hay un fondo `o` un nivel más abajo y direcciones `a i` sobre `o` que forman un
marco con ejes `A i`: los objetos de `D = ⋁ A i` transversales a `H = ⋁ a i` son las familias de
objetos transversales, una por eje. -/
theorem coordenadas_de_ejes (h3 : Sec P) {B : P} {A : ι → P} (hE : Ejes B A Finset.univ) :
    ∃ (o : P) (ho : o ≤ B) (a : ι → Sobre o),
      δ B = δ o + 1 ∧ (∀ i, δ (a i).1 = δ B) ∧ Marco (bs (le_refl o)) (bs ho) a ∧
      (∀ i, (bs ho ⊔ a i : Sobre o).1 = A i) ∧
      (bs ho ⊔ Hh (bs (le_refl o)) a : Sobre o).1 = J B A Finset.univ := by
  obtain ⟨o, A', hB⟩ := baja h3 hE
  obtain ⟨h1, h2, h4⟩ := hB.marco hE
  refine ⟨o, hB.1, _, hB.2.1, fun i => ?_, h1, h2, h4⟩
  change δ (o ⊔ A' i) = δ B
  have := hB.2.2.1.1 i (Finset.mem_univ i)
  rw [sup_eq_right.2 this.1, this.2, hB.2.1]

/-- **Elegir los ejes**: con solo Ax2, Ax3.b y Ax4, por cada `B` de nivel `δ o + 1` sobre `o` y para
cada `n` hay un marco de origen `B` con `n` direcciones de nivel `δ B`. -/
theorem existe_marco (h3 : Suc P) {o B : P} (ho : o ≤ B) (hB : δ B = δ o + 1) (n : ℕ) :
    ∃ a : Fin n → Sobre o, (∀ i, δ (a i).1 = δ B) ∧ Marco (bs (le_refl o)) (bs ho) a := by
  have key : ∀ n : ℕ, ∃ A : ℕ → P, A n = B ∧ Ejes o A (insert n (Finset.range n)) := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun _ => B, rfl, fun i _ => ⟨ho, hB⟩, ?_⟩
      rw [J_insert _ _ (by simp)]
      simp [sup_eq_left.2 ho, hB]
    | succ n ih =>
      obtain ⟨A, hA, hE⟩ := ih
      obtain ⟨p, hop, hp, hn, -⟩ := sube h3 hE (j := n + 1) (by simp)
      have hE' := hE.agrega (j := n + 1) (by simp) hop hp hn
      -- se intercambian los lugares `n` y `n + 1`
      let A' : ℕ → P := fun i => if i = n + 1 then B else if i = n then p else A i
      refine ⟨A', by simp [A'], fun i _ => ?_, ?_⟩
      · by_cases h1 : i = n + 1
        · simp only [A', h1, ite_true]; exact ⟨ho, hB⟩
        · by_cases h2 : i = n
          · simp only [A', h2, ite_true]; rw [ite_eq_right (by omega)]; exact ⟨hop, hp⟩
          · have := hE.1 i (by simp at *; omega)
            simpa only [A', h1, h2, ite_false] using this
      · have e : J o A' (insert (n + 1) (Finset.range (n + 1))) =
            J o (Function.update A (n + 1) p) (insert (n + 1) (insert n (Finset.range n))) := by
          have e0 : J o A' (Finset.range n) = J o A (Finset.range n) :=
            J_congr fun i hi => by
              have := Finset.mem_range.1 hi
              simp only [A']; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
          have e1 : J o (Function.update A (n + 1) p) (Finset.range n) = J o A (Finset.range n) :=
            J_congr fun i hi => Function.update_of_ne (by rintro rfl; simp at hi) _ _
          rw [Finset.range_add_one, J_insert _ _ (by simp), J_insert _ _ (by simp),
            J_insert _ _ (by simp), J_insert _ _ (by simp), e0, e1, Function.update_self,
            Function.update_of_ne (by omega), hA]
          simp only [A', ite_true]
          rw [ite_eq_right (by omega), sup_left_comm]
        rw [e, hE'.2]; simp
  obtain ⟨A, hA, hE⟩ := key n
  have hAi : ∀ i : Fin n, o ≤ A i ∧ δ (A i) = δ o + 1 := fun i => hE.1 i (by simp)
  have hu : J o (fun i : Fin n => A i) Finset.univ = J o A (Finset.range n) := by
    apply le_antisymm
    · exact J_le (base_le _ _ _) fun i _ => le_J o A (Finset.mem_range.2 i.2)
    · exact J_le (base_le _ _ _) fun i hi =>
        le_J o (fun i : Fin n => A i) (Finset.mem_univ ⟨i, Finset.mem_range.1 hi⟩)
  refine ⟨fun i => ⟨A i, (hAi i).1⟩, fun i => by rw [(hAi i).2, hB], ho, fun i => (hAi i).1, ?_⟩
  have h1 := hE.2
  rw [J_insert _ _ (by simp), hA, Finset.card_insert_of_notMem (by simp), Finset.card_range] at h1
  have hc : (J (bs (le_refl o)) (fun i : Fin n => (⟨A i, (hAi i).1⟩ : Sobre o)) Finset.univ).1
      = J o (fun i : Fin n => A i) Finset.univ := Sobre.coe_J _ _ _
  change δ (B ⊔ (J (bs (le_refl o)) (fun i : Fin n => (⟨A i, (hAi i).1⟩ : Sobre o)) Finset.univ).1)
    = δ B + ∑ i : Fin n, (δ (A i) - δ o)
  rw [hc]
  have hs : ∑ i : Fin n, (δ (A i) - δ o) = n := by
    rw [Finset.sum_congr rfl fun (i : Fin n) _ => show δ (A i) - δ o = 1 by
      rw [(hAi i).2]; ring]
    simp
  rw [hu, h1, hs, hB]; push_cast; ring

end Modelo

/-! ## Un mismo conjunto de coordenadas para todos los ejes -/

section Retic

variable {α : Type*} [Lattice α] [Valuado α]

/-- `c` une las direcciones `p` y `q`: es transversal a las dos en `p ⊔ q` (en una recta, un tercer
punto). `b` es el origen, fuera de `p ⊔ q`. -/
structure Une (o b p q c : α) : Prop where
  ob : o ≤ b
  bpq : b ⊓ (p ⊔ q) = o
  pq : p ⊓ q = o
  cp : Trans o (p ⊔ q) p c
  cq : Trans o (p ⊔ q) q c

theorem Une.symm {o b p q c : α} (h : Une o b p q c) : Une o b q p c :=
  ⟨h.ob, by rw [sup_comm]; exact h.bpq, by rw [inf_comm]; exact h.pq,
    by rw [sup_comm]; exact h.cq, by rw [sup_comm]; exact h.cp⟩

namespace Une

variable {o b p q c : α} (h : Une o b p q c)
include h

theorem v_pq : v (p ⊔ q) = v p + v q - v o := by have := v_mod p q; rw [h.pq] at this; linarith

theorem v_c : v c = v p ∧ v c = v q := by
  have h1 := v_mod c p
  have h2 := v_mod c q
  rw [h.cp.1, h.cp.2, h.v_pq] at h1
  rw [h.cq.1, h.cq.2, h.v_pq] at h2
  constructor <;> linarith

theorem o_le_pq : o ≤ p ⊔ q := by rw [← h.pq]; exact inf_le_left.trans le_sup_left

theorem v_eje : v (b ⊔ p) = v b + v p - v o := by
  have e : b ⊓ p = o := le_antisymm ((inf_le_inf_left _ le_sup_left).trans_eq h.bpq)
    (le_inf h.ob (by rw [← h.pq]; exact inf_le_left))
  have := v_mod b p; rw [e] at this; linarith

/-- El valor de `x` llevado al eje `b ⊔ q` desde `c`. -/
theorem lleva {x : α} (hx : Trans o (b ⊔ p) p x) : Trans o (b ⊔ q) q ((x ⊔ c) ⊓ (b ⊔ q)) := by
  have hxv : v x = v b := by
    have := v_mod x p; rw [hx.1, hx.2, h.v_eje] at this; linarith
  have hox : o ≤ x := by rw [← hx.1]; exact inf_le_left
  have hoc : o ≤ c := by rw [← h.cp.1]; exact inf_le_left
  have hoq : o ≤ q := by rw [← h.pq]; exact inf_le_right
  have hcpq : c ≤ p ⊔ q := by rw [← h.cp.2]; exact le_sup_left
  have hxe : x ≤ b ⊔ p := by rw [← hx.2]; exact le_sup_left
  -- `x` corta a `p ⊔ q` solo en `o`
  have hxi : x ⊓ (p ⊔ q) = o := by
    refine le_antisymm ?_ (le_inf hox h.o_le_pq)
    have e : (b ⊔ p) ⊓ (p ⊔ q) = p := by
      rw [sup_comm b p, modular b (le_sup_left : p ≤ p ⊔ q), h.bpq,
        sup_eq_left.2 (by rw [← h.pq]; exact inf_le_left)]
    refine (le_inf inf_le_left ?_).trans_eq hx.1
    exact (inf_le_inf_right _ hxe).trans_eq e
  have hxc : x ⊓ c = o := le_antisymm ((inf_le_inf_left _ hcpq).trans_eq hxi) (le_inf hox hoc)
  have v1 : v (x ⊔ c) = v b + v p - v o := by
    have := v_mod x c; rw [hxc, hxv, h.v_c.1] at this; linarith
  have v2 : v (b ⊔ (p ⊔ q)) = v b + v p + v q - 2 * v o := by
    have := v_mod b (p ⊔ q); rw [h.bpq, h.v_pq] at this; linarith
  have e2 : (x ⊔ c) ⊔ (b ⊔ q) = b ⊔ (p ⊔ q) := by
    apply le_antisymm
    · exact sup_le (sup_le (hxe.trans (sup_le_sup_left le_sup_left _)) (hcpq.trans le_sup_right))
        (sup_le_sup_left le_sup_right _)
    · refine sup_le (le_sup_left.trans le_sup_right) ?_
      rw [← h.cq.2]
      exact sup_le (le_sup_right.trans le_sup_left) (le_sup_right.trans le_sup_right)
  have v3 := v_mod (x ⊔ c) (b ⊔ q)
  rw [e2, v2, v1, h.symm.v_eje] at v3
  refine trans_of_v (sup_le inf_le_right le_sup_right) (le_antisymm ?_ ?_) ?_
  · have e : (x ⊔ c) ⊓ (p ⊔ q) = c := by
      rw [sup_comm, modular x hcpq, hxi, sup_eq_left.2 hoc]
    refine (le_inf ?_ inf_le_right).trans_eq h.cq.1
    exact (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans le_sup_right)).trans_eq e
  · exact le_inf (le_inf (hox.trans le_sup_left) (h.ob.trans le_sup_left)) hoq
  · rw [h.symm.v_eje]; linarith

theorem vuelve {x : α} (hx : Trans o (b ⊔ p) p x) :
    ((x ⊔ c) ⊓ (b ⊔ q) ⊔ c) ⊓ (b ⊔ p) = x := by
  have h1 := h.lleva hx
  have h2 := h.symm.lleva h1
  have hle : (x ⊔ c) ⊓ (b ⊔ q) ⊔ c ≤ x ⊔ c := sup_le inf_le_left le_sup_right
  have e : (x ⊔ c) ⊓ (b ⊔ q) ⊔ c = x ⊔ c := by
    refine eq_of_le_v hle ?_
    have hcpq : c ≤ p ⊔ q := by rw [← h.cp.2]; exact le_sup_left
    have hoc : o ≤ c := by rw [← h.cp.1]; exact inf_le_left
    have i1 := v_mod ((x ⊔ c) ⊓ (b ⊔ q)) c
    have i2 := v_mod x c
    have j1 : v x = v b := by
      have := v_mod x p; rw [hx.1, hx.2, h.v_eje] at this; linarith
    have j2 : v ((x ⊔ c) ⊓ (b ⊔ q)) = v b := by
      have := v_mod ((x ⊔ c) ⊓ (b ⊔ q)) q; rw [h1.1, h1.2, h.symm.v_eje] at this; linarith
    have k : ((x ⊔ c) ⊓ (b ⊔ q)) ⊓ c = o := by
      have hbc : (b ⊔ q) ⊓ c = o := by
        refine le_antisymm ?_ (le_inf (h.ob.trans le_sup_left) hoc)
        have e : (b ⊔ q) ⊓ (p ⊔ q) = q := by
          rw [sup_comm b q, modular b (le_sup_right : q ≤ p ⊔ q), h.bpq,
            sup_eq_left.2 (by rw [← h.pq]; exact inf_le_right)]
        refine (le_inf inf_le_right ?_).trans_eq h.cq.1
        exact (inf_le_inf_left _ hcpq).trans_eq e
      refine le_antisymm ((inf_le_inf_right _ inf_le_right).trans_eq hbc) (le_inf ?_ hoc)
      rw [← h1.1]; exact inf_le_left
    have k' : o ≤ x ⊓ c := le_inf (by rw [← hx.1]; exact inf_le_left) hoc
    have k'' := v_mono k'
    have := v_mono hle
    rw [k] at i1
    linarith
  refine (eq_of_le_v ?_ ?_).symm
  · rw [e]; exact le_inf le_sup_left (by rw [← hx.2]; exact le_sup_left)
  · have j1 : v x = v b := by
      have := v_mod x p; rw [hx.1, hx.2, h.v_eje] at this; linarith
    have := v_mod (((x ⊔ c) ⊓ (b ⊔ q) ⊔ c) ⊓ (b ⊔ p)) p
    rw [h2.1, h2.2, h.v_eje] at this
    linarith

/-- **Cambio de eje**: las coordenadas del eje `b ⊔ p` son las del eje `b ⊔ q`. -/
def cambioEje : {x // Trans o (b ⊔ p) p x} ≃ {x // Trans o (b ⊔ q) q x} where
  toFun x := ⟨(x.1 ⊔ c) ⊓ (b ⊔ q), h.lleva x.2⟩
  invFun x := ⟨(x.1 ⊔ c) ⊓ (b ⊔ p), h.symm.lleva x.2⟩
  left_inv x := Subtype.ext (h.vuelve x.2)
  right_inv x := Subtype.ext (h.symm.vuelve x.2)

/-- El cambio de eje deja fijo el origen. -/
theorem cambio_origen : (b ⊔ c) ⊓ (b ⊔ q) = b := by
  have hb : Trans o (b ⊔ p) p b :=
    ⟨le_antisymm ((inf_le_inf_left _ le_sup_left).trans_eq h.bpq)
      (le_inf h.ob (by rw [← h.pq]; exact inf_le_left)), rfl⟩
  have h1 := h.lleva hb
  refine (eq_of_le_v (le_inf le_sup_left le_sup_left) ?_).symm
  have := v_mod ((b ⊔ c) ⊓ (b ⊔ q)) q; rw [h1.1, h1.2, h.symm.v_eje] at this; linarith

end Une

/-- **Coordenadas en un solo conjunto.** Si desde el eje `i₀` hay un objeto `c i` que une su
dirección con la de cada uno de los demás, los objetos transversales se corresponden uno a uno con
`ι → Kc`, donde `Kc` son los objetos transversales del eje `i₀`. -/
noncomputable def Marco.coordenadasK {ι : Type*} [DecidableEq ι] [Fintype ι] {o b : α} {U : ι → α}
    (h : Marco o b U) (i₀ : ι) (c : ι → α) (hc : ∀ i, i ≠ i₀ → Une o b (U i₀) (U i) (c i)) :
    {Q // Trans o (b ⊔ Hh o U) (Hh o U) Q} ≃ (ι → {q // Trans o (b ⊔ U i₀) (U i₀) q}) :=
  h.coordenadas.trans (Equiv.piCongrRight fun i =>
    if hi : i = i₀ then Equiv.subtypeEquivRight (fun q => by rw [hi]) else (hc i hi).cambioEje.symm)

/-! ## Qué objetos no determina -/

/-- Si `Y` genera `D` con `Ĥ i`, su proyección es el eje entero. -/
theorem coo_todo {ι : Type*} [DecidableEq ι] [Fintype ι] {o b : α} {U : ι → α} {Y : α} {i : ι}
    (hY : Y ⊔ Hs o U i = b ⊔ Hh o U) : coo o b U Y i = b ⊔ U i := by
  unfold coo
  rw [hY]
  exact inf_eq_right.2 (sup_le_sup_left (le_J _ _ (Finset.mem_univ i)) _)

/-- En un retículo distributivo solo el origen es transversal: las coordenadas son triviales. -/
theorem unico_distrib {β : Type*} [DistribLattice β] {o D H x y : β} (hx : Trans o D H x)
    (hy : Trans o D H y) : x = y :=
  eq_of_inf_eq_sup_eq (hx.1.trans hy.1.symm) (hx.2.trans hy.2.symm)

end Retic

end CoordCart
