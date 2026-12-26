import CoordCart.Puente
import Ax3Debil.Ramillete
import Ax3Debil.Cajas
import SinRombos.Modelos

/-!
# Ejemplos y contraejemplos

* `tres_por_un_punto`: en `Lin K`, sobre todo `L` de cualquier nivel, tres objetos que de a dos solo
  tienen `L` en común y que no son ejes: su supremo sube `2` niveles y no `3`.
* `dos_objetos_mismas_proyecciones`: en `Lin K`, sobre todo `L`, un marco con dos direcciones y dos
  objetos distintos con las mismas proyecciones (los dos ejes enteros).
* `caja_no_prolonga`: sin el Ax3.b hay sistemas de ejes que no se prolongan.
* `ram_no_baja`: sin el Ax5 (con los demás axiomas, y el Ax3.a) hay sistemas de ejes que no se bajan.
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false
set_option linter.deprecated false

namespace CoordCart

open Resto Resto.Valuado Dimz Dimz.Conglomerado Dimz.EstructuraConglomerado Dimz.Sato Finsupp Hilbert.Puente

section Lineal

variable {K : Type*} [Field K]

/-- Tres puntos de una recta: de a dos solo comparten `L`, pero no son independientes. -/
theorem tres_por_un_punto (L : Lin K) : ∃ A : Fin 3 → Lin K,
    (∀ i, L ≤ A i ∧ v (A i) = v L + 1) ∧ (∀ i j, i ≠ j → A i ⊓ A j = L) ∧
    v (J L A Finset.univ) = v L + 2 ∧ ¬ Indep L A Finset.univ := by
  obtain ⟨p, q, r, hp, hq, hr, hd, hv, -⟩ := Resto.SinRombos.rombo_sobre L
  have hJ : J L ![p, q, r] Finset.univ = p ⊔ q := by
    apply le_antisymm
    · refine J_le (hp.1.trans le_sup_left) fun i _ => ?_
      fin_cases i
      · exact le_sup_left
      · exact le_sup_right
      · change r ≤ p ⊔ q
        rw [← hd.sup_xz]; exact le_sup_right
    · exact sup_le (le_J L ![p, q, r] (Finset.mem_univ 0)) (le_J L ![p, q, r] (Finset.mem_univ 1))
  refine ⟨![p, q, r], fun i => ?_, fun i j hij => ?_, ?_, fun h => ?_⟩
  · fin_cases i
    exacts [hp, hq, hr]
  · have h1 := hd.inf_xy
    have h2 := hd.inf_xz
    have h3 := hd.inf_yz
    fin_cases i <;> fin_cases j <;> simp_all [inf_comm]
  · rw [hJ, hv]
  · have := h.2
    rw [hJ, hv, Fin.sum_univ_three] at this
    have e1 := hp.2; have e2 := hq.2; have e3 := hr.2
    simp at this
    linarith

/-- **Las proyecciones no determinan a los objetos no transversales.** Sobre todo `L` de `Lin K`, de
cualquier nivel, hay un marco con dos direcciones y dos objetos distintos de nivel `v L + 2` (las
rectas `y = x` y `x + y = 1`) cuya proyección en cada eje es el eje entero. -/
theorem dos_objetos_mismas_proyecciones (L : Lin K) : ∃ (b : Lin K) (U : Fin 2 → Lin K),
    Marco L b U ∧ ∃ Y Y' : Lin K, Y ≠ Y' ∧ v Y = v L + 2 ∧ v Y' = v L + 2 ∧
      Y ≤ b ⊔ Hh L U ∧ Y' ≤ b ⊔ Hh L U ∧ ∀ i, coo L b U Y i = b ⊔ U i ∧ coo L b U Y' i = b ⊔ U i := by
  classical
  obtain ⟨a, n, hv⟩ := L.2
  have hw : Ventana L.1 a (n + 3) := hv.ext le_rfl (by omega)
  have han := hv.1
  have hLS : L.1 ≤ S K n := hv.2.2
  have z0 : ∀ f ∈ L.1, ∀ j, n ≤ j → f j = 0 := fun f hf j hj =>
    apply_eq_zero_of_mem_S (hLS hf) hj
  have m0 : e n ∈ Wd K a (n + 3) := single_mem_supported K _ ⟨by omega, by omega⟩
  have m1 : e (n + 1) ∈ Wd K a (n + 3) := single_mem_supported K _ ⟨by omega, by omega⟩
  have m2 : e (n + 2) ∈ Wd K a (n + 3) := single_mem_supported K _ ⟨by omega, by omega⟩
  have ap : ∀ i j : ℤ, (e i : ℤ →₀ K) j = if i = j then 1 else 0 := fun i j => by
    rw [e, Finsupp.single_apply]; simp only [eq_comm]
  -- un punto sobre `L` por cada vector con alguna de las coordenadas `n, n+1, n+2` no nula
  have pt : ∀ x : ℤ →₀ K, x ∈ Wd K a (n + 3) → (x n ≠ 0 ∨ x (n + 1) ≠ 0 ∨ x (n + 2) ≠ 0) →
      ∃ p : Lin K, p.1 = L.1 ⊔ K ∙ x ∧ L ≤ p ∧ v p = v L + 1 := fun x hx h => by
    have hn : x ∉ L.1 := fun hf => by
      rcases h with h | h | h
      · exact h (z0 x hf _ le_rfl)
      · exact h (z0 x hf _ (by omega))
      · exact h (z0 x hf _ (by omega))
    exact ⟨L.mas hw hx hn, rfl, L.le_mas hw hx hn, L.mas_dim hw hx hn⟩
  obtain ⟨b, eb, hLb, vb⟩ := pt (e n) m0 (Or.inl (by simp [ap]))
  obtain ⟨p, ep, hLp, vp⟩ := pt (e (n + 1)) m1 (Or.inr (Or.inl (by simp [ap])))
  obtain ⟨q, eq, hLq, vq⟩ := pt (e (n + 2)) m2 (Or.inr (Or.inr (by simp [ap])))
  obtain ⟨r, er, hLr, vr⟩ := pt (e (n + 1) + e (n + 2)) (Submodule.add_mem _ m1 m2)
    (Or.inr (Or.inl (by simp [ap])))
  obtain ⟨s, es, hLs, vs⟩ := pt (e n + e (n + 1)) (Submodule.add_mem _ m0 m1)
    (Or.inl (by simp [ap]))
  obtain ⟨t, et, hLt, vt⟩ := pt (e n + e (n + 2)) (Submodule.add_mem _ m0 m2)
    (Or.inl (by simp [ap]))
  -- una forma lineal que se anula en `L`, `x`, `y` y no en `z` separa
  have sep : ∀ (c0 c1 c2 : K) (x y z : ℤ →₀ K) (X Y Z : Lin K),
      X.1 = L.1 ⊔ K ∙ x → Y.1 = L.1 ⊔ K ∙ y → Z.1 = L.1 ⊔ K ∙ z →
      c0 * x n + c1 * x (n + 1) + c2 * x (n + 2) = 0 →
      c0 * y n + c1 * y (n + 1) + c2 * y (n + 2) = 0 →
      c0 * z n + c1 * z (n + 1) + c2 * z (n + 2) ≠ 0 → ¬ Z ≤ X ⊔ Y := by
    intro c0 c1 c2 x y z X Y Z hX hY hZ hx hy hz hle
    let φ : (ℤ →₀ K) →ₗ[K] K := c0 • Finsupp.lapply n + c1 • Finsupp.lapply (n + 1)
      + c2 • Finsupp.lapply (n + 2)
    have hφ : ∀ f, φ f = c0 * f n + c1 * f (n + 1) + c2 * f (n + 2) := fun f => rfl
    have hL0 : L.1 ≤ LinearMap.ker φ := fun f hf => by
      rw [LinearMap.mem_ker, hφ, z0 f hf n le_rfl, z0 f hf (n + 1) (by omega),
        z0 f hf (n + 2) (by omega)]; ring
    have h1 : X.1 ⊔ Y.1 ≤ LinearMap.ker φ := by
      rw [hX, hY]
      refine sup_le (sup_le hL0 ?_) (sup_le hL0 ?_) <;>
        rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker, hφ]
      exacts [hx, hy]
    have h2 : z ∈ Z.1 := by
      rw [hZ]; exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self z)
    have h3 : z ∈ X.1 ⊔ Y.1 := hle h2
    have h4 := LinearMap.mem_ker.1 (h1 h3)
    rw [hφ] at h4
    exact hz h4
  have mem : ∀ {x : ℤ →₀ K} {X : Lin K}, X.1 = L.1 ⊔ K ∙ x → x ∈ X.1 := fun h => by
    rw [h]; exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  have le_of : ∀ {x : ℤ →₀ K} {X Y : Lin K}, X.1 = L.1 ⊔ K ∙ x → L ≤ Y → x ∈ Y.1 → X ≤ Y :=
    fun h hL hx => by
      rw [Lin.le_iff, h]
      exact sup_le hL ((Submodule.span_singleton_le_iff_mem _ _).2 hx)
  have pto : ∀ {X Y : Lin K}, L ≤ X → v X = v L + 1 → L ≤ Y → ¬ X ≤ Y → v (Y ⊔ X) = v Y + 1 :=
    fun h1 h2 h3 h4 => Resto.SinRombos.v_sup_punto_fuera ⟨h1, h2⟩ h3 h4
  -- niveles
  have n1 : ¬ q ≤ p ⊔ p := sep 0 0 1 _ _ _ p p q ep ep eq (by simp [ap]) (by simp [ap]) (by simp [ap])
  rw [sup_idem] at n1
  have n2 : ¬ b ≤ p ⊔ q := sep 1 0 0 _ _ _ p q b ep eq eb (by simp [ap]) (by simp [ap]) (by simp [ap])
  have vpq := pto hLq vq hLp n1
  have vD' := pto hLb vb (hLp.trans le_sup_left) n2
  have hH : Hh L ![p, q] = p ⊔ q := by
    apply le_antisymm
    · refine J_le (hLp.trans le_sup_left) fun i _ => ?_
      fin_cases i
      exacts [le_sup_left, le_sup_right]
    · exact sup_le (le_J L ![p, q] (Finset.mem_univ 0)) (le_J L ![p, q] (Finset.mem_univ 1))
  have hs0 : Hs L ![p, q] 0 = q := by
    have : (Finset.univ.erase 0 : Finset (Fin 2)) = insert 1 ∅ := by decide
    unfold Hs
    rw [this, J_insert _ _ (by simp), J_empty]; exact sup_eq_left.2 hLq
  have hs1 : Hs L ![p, q] 1 = p := by
    have : (Finset.univ.erase 1 : Finset (Fin 2)) = insert 0 ∅ := by decide
    unfold Hs
    rw [this, J_insert _ _ (by simp), J_empty]; exact sup_eq_left.2 hLp
  have vD : v (b ⊔ (p ⊔ q)) = v L + 3 := by rw [sup_comm]; linarith
  have pD : p ≤ b ⊔ (p ⊔ q) := le_sup_left.trans le_sup_right
  have qD : q ≤ b ⊔ (p ⊔ q) := le_sup_right.trans le_sup_right
  have bD : b ≤ b ⊔ (p ⊔ q) := le_sup_left
  have LD : L ≤ b ⊔ (p ⊔ q) := hLb.trans bD
  have e0D := bD (mem eb)
  have e1D := pD (mem ep)
  have e2D := qD (mem eq)
  -- las dos rectas
  have rD : r ≤ b ⊔ (p ⊔ q) := le_of er LD (Submodule.add_mem _ e1D e2D)
  have sD : s ≤ b ⊔ (p ⊔ q) := le_of es LD (Submodule.add_mem _ e0D e1D)
  have tD : t ≤ b ⊔ (p ⊔ q) := le_of et LD (Submodule.add_mem _ e0D e2D)
  have k1 : ¬ r ≤ b ⊔ b := sep 0 1 0 _ _ _ b b r eb eb er (by simp [ap]) (by simp [ap]) (by simp [ap])
  have k2 : ¬ t ≤ s ⊔ s := sep 0 0 1 _ _ _ s s t es es et (by simp [ap]) (by simp [ap]) (by simp [ap])
  rw [sup_idem] at k1 k2
  have vY := pto hLr vr hLb k1
  have vY' := pto hLt vt hLs k2
  have j1 : ¬ p ≤ b ⊔ r := sep 0 1 (-1) _ _ _ b r p eb er ep (by simp [ap]) (by simp [ap]) (by simp [ap])
  have j2 : ¬ q ≤ b ⊔ r := sep 0 1 (-1) _ _ _ b r q eb er eq (by simp [ap]) (by simp [ap]) (by simp [ap])
  have j3 : ¬ p ≤ s ⊔ t := sep 1 (-1) (-1) _ _ _ s t p es et ep (by simp [ap]) (by simp [ap]) (by simp [ap])
  have j4 : ¬ q ≤ s ⊔ t := sep 1 (-1) (-1) _ _ _ s t q es et eq (by simp [ap]) (by simp [ap]) (by simp [ap])
  have j5 : ¬ b ≤ s ⊔ t := sep 1 (-1) (-1) _ _ _ s t b es et eb (by simp [ap]) (by simp [ap]) (by simp [ap])
  have lleno : ∀ {Y Z : Lin K}, L ≤ Y → v Y = v L + 2 → Y ≤ b ⊔ (p ⊔ q) → L ≤ Z → v Z = v L + 1 →
      Z ≤ b ⊔ (p ⊔ q) → ¬ Z ≤ Y → Y ⊔ Z = b ⊔ (p ⊔ q) := fun h1 h2 h3 h4 h5 h6 h7 =>
    eq_of_le_v (sup_le h3 h6) (by rw [pto h4 h5 h1 h7]; linarith)
  refine ⟨b, ![p, q], ⟨hLb, fun i => ?_, ?_⟩, b ⊔ r, s ⊔ t, ?_, by linarith, by linarith, ?_, ?_, ?_⟩
  · fin_cases i
    exacts [hLp, hLq]
  · change v (b ⊔ Hh L ![p, q]) = _
    rw [hH, Fin.sum_univ_two]
    change v (b ⊔ (p ⊔ q)) = v b + (v p - v L + (v q - v L))
    linarith
  · intro h; exact j5 (h ▸ le_sup_left)
  · rw [hH]; exact sup_le bD rD
  · rw [hH]; exact sup_le sD tD
  · intro i
    fin_cases i
    · constructor <;> refine coo_todo ?_ <;> rw [hH]
      · change _ ⊔ Hs L ![p, q] 0 = _
        rw [hs0]
        exact lleno (hLb.trans le_sup_left) (by linarith) (sup_le bD rD) hLq vq qD j2
      · change _ ⊔ Hs L ![p, q] 0 = _
        rw [hs0]
        exact lleno (hLs.trans le_sup_left) (by linarith) (sup_le sD tD) hLq vq qD j4
    · constructor <;> refine coo_todo ?_ <;> rw [hH]
      · change _ ⊔ Hs L ![p, q] 1 = _
        rw [hs1]
        exact lleno (hLb.trans le_sup_left) (by linarith) (sup_le bD rD) hLp vp pD j1
      · change _ ⊔ Hs L ![p, q] 1 = _
        rw [hs1]
        exact lleno (hLs.trans le_sup_left) (by linarith) (sup_le sD tD) hLp vp pD j3

end Lineal

/-! ## El Ax3.b y el Ax5 hacen falta -/

/-- **Sin el Ax3.b no siempre se prolonga**: hay un modelo de Ax1, Ax2, Ax3.a, Ax4 y Ax5 con un
sistema de ejes al que no se le puede agregar otro. -/
theorem caja_no_prolonga : ∃ (𝒞 : Type) (_ : EstructuraConglomerado 𝒞) (_ : Ax2O 𝒞)
    (_ : ModularO 𝒞), Ax1 𝒞 ∧ Ax3a 𝒞 ∧ AxDireccion 𝒞 ∧ ¬ ProlongaArriba (ClaseO 𝒞) := by
  refine ⟨CajaMenos 0, inferInstance, inferInstance, inferInstance, inferInstance, cajaMenos_a 0,
    inferInstance, fun h => cajaMenos_falla 0 (unob_de_suc (prolonga_arriba_iff_ax3b.1 h))⟩

/-- **Sin el Ax5 no siempre se baja**: `Ram RPos` cumple Ax1, Ax2, Ax3.a, Ax3.b y Ax4, y tiene un
sistema de un solo eje que no se puede bajar. -/
theorem ram_no_baja : Ax1 (Ram RPos) ∧ Ax3aPred (Ram RPos) ∧ Ax3bSuc (Ram RPos) ∧
    ¬ ProlongaAbajo (ClaseO (Ram RPos)) := by
  refine ⟨inferInstance, pred_de_uno Ram.ram_a1, suc_de_uno (ax3b_iff_uno.1 Ram.ram_b), fun h => ?_⟩
  have le_iff' := fun x y : Ram RPos => (le_clase x y).trans (OrdenGrad.u_iff x y)
  let o : Ram RPos := Ram.pt 0 0
  let A0 : Ram RPos := ⟨({0, 1}, 0), by simp, fun _ => (le_refl _ : (0 : ℕ →₀ ℤ) ≤ 0)⟩
  have hoA := (le_iff' o A0).2 ⟨by simp [o, A0, Ram.pt], le_rfl⟩
  have do' : δ o = 0 := by
    rw [Ram.delta_rk]; change Ram.rk (Ram.pt 0 0) = 0; rw [Ram.rk_pt, map_zero]
  have dA : δ A0 = 1 := by rw [Ram.delta_rk]; simp [Ram.rk, A0]
  have hJ1 : ∀ (x : ClaseO (Ram RPos)) (B : ℕ → ClaseO (Ram RPos)),
      J x B (Finset.range 1) = B 0 ⊔ x := fun x B => by
    rw [Finset.range_one, ← insert_empty_eq, J_insert _ _ (by simp), J_empty]
  have hE : Ejes (⟦o⟧ : ClaseO (Ram RPos)) (fun _ => ⟦A0⟧) (Finset.range 1) := by
    refine ⟨fun i _ => ⟨hoA, ?_⟩, ?_⟩
    · change δ A0 = δ o + 1; omega
    · rw [hJ1, sup_eq_left.2 hoA]
      change δ A0 = δ o + _
      simp [dA, do']
  obtain ⟨o', A', hB⟩ := h _ 1 _ hE
  have hle := hB.le_eje (i := 0) (by simp)
  obtain ⟨h1, h2, h3, h4, h5⟩ := hB
  rw [hJ1, sup_eq_left.2 (h3.1 0 (by simp)).1] at h4
  have hA0 := (h3.1 0 (by simp))
  generalize A' 0 = a at *
  induction a using Quotient.inductionOn with
  | h Q =>
  induction o' using Quotient.inductionOn with
  | h W =>
    have hWo := (le_iff' _ _).1 h1
    have hWQ := (le_iff' _ _).1 hA0.1
    have hQA := (le_iff' _ _).1 hle
    have hdW : δ o = δ W + 1 := h2
    have hdQ : δ Q = δ W + 1 := hA0.2
    have h0W : (0 : ℕ) ∈ W.1.1 := by
      obtain ⟨j, hj⟩ := W.2.1
      have : j ∈ ({0} : Finset ℕ) := hWo.1 hj
      rw [Finset.mem_singleton] at this
      exact this ▸ hj
    have h0Q := hWQ.1 h0W
    apply h4
    refine (le_iff' _ _).2 ⟨by simpa [o, Ram.pt] using h0Q, ?_⟩
    by_cases hc : 2 ≤ Q.1.1.card
    · exact Q.2.2 hc
    · have hc1 : Q.1.1.card = 1 := by have := Finset.card_pos.2 Q.2.1; omega
      have hr : Ram.rk Q = 0 := by rw [← Ram.delta_rk]; omega
      unfold Ram.rk at hr
      rw [hc1] at hr
      have hle2 : Q.1.2 ≤ 0 := hQA.2
      by_contra hne
      have hlt : Q.1.2 < 0 := lt_of_le_of_ne hle2 fun e => hne (by rw [e]; exact le_rfl)
      have := LibreN.deg_lt hlt
      rw [map_zero] at this
      push_cast at hr
      omega

end CoordCart
