import Morfismos.Transporte
import Dimz.Indep.Tabla

/-!
# Contraejemplos: todos dentro de `ℚ₊` y en todo nivel de `ℤ`

`enQ k c (q, v)`: a `q ∈ Q` se le asignan los exponentes `c q i` en los primeros `k` primos, y `v`
se escribe en los primos siguientes. Con `Q` finito, todo se reduce a comprobar una tabla. El modelo
`Q × ℤ^(ℕ)` tiene todos los niveles de `ℤ`.

En números, con `s` racional positivo sin los primeros `k` primos:
* hexágono: `s, 2s, 3s, 10s, 15s, 30s`; y con `6s` en lugar de `10s`;
* gancho: `s, 2s, 6s, (6/5)s`; y con `3s` en lugar de `(6/5)s`;
* dos cadenas sin techo: `s, 2s` y `s, (6/5)s`;
* sin el 5: `s, 2s, 3s, 6s, 10s, 15s, 30s`.
-/

set_option linter.style.show false
set_option linter.style.numericProjections false
set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Dimz.Morfismos

open Conglomerado EstructuraConglomerado OrdenGrad Producto

/-! ## La inclusión en `ℚ₊` -/

/-- `ℚ₊` como modelo de exponentes. -/
abbrev Qpos := Libre ℕ Unit

section EnQ

variable {Q : Type*} [PartialOrder Q] [QGrad Q]

/-- Exponentes de la imagen de `(q, v)`. -/
noncomputable def vecQ (k : ℕ) (c : Q → ℕ → ℤ) (p : Q × (ℕ →₀ ℤ)) : ℕ →₀ ℤ :=
  (∑ i ∈ Finset.range k, Finsupp.single i (c p.1 i)) + p.2.embDomain (addRightEmbedding k)

noncomputable def enQ (k : ℕ) (c : Q → ℕ → ℤ) (p : Q × (ℕ →₀ ℤ)) : Qpos := ⟨vecQ k c p, ()⟩

theorem sum_ap (k : ℕ) (g : ℕ → ℤ) (i : ℕ) :
    (∑ j ∈ Finset.range k, Finsupp.single j (g j)) i = ∑ j ∈ Finset.range k, (Finsupp.single j (g j)) i :=
  map_sum (Finsupp.applyAddHom i) _ _

theorem vecQ_lt {k : ℕ} (c : Q → ℕ → ℤ) (p : Q × (ℕ →₀ ℤ)) {i : ℕ} (hi : i < k) :
    vecQ k c p i = c p.1 i := by
  have h2 : (p.2.embDomain (addRightEmbedding k)) i = 0 := by
    apply Finsupp.embDomain_of_notMem_range
    rintro ⟨j, hj⟩
    simp at hj; omega
  rw [vecQ, Finsupp.add_apply, h2, sum_ap]
  simp [Finsupp.single_apply, hi]

theorem vecQ_ge {k : ℕ} (c : Q → ℕ → ℤ) (p : Q × (ℕ →₀ ℤ)) (j : ℕ) :
    vecQ k c p (j + k) = p.2 j := by
  have h2 : (p.2.embDomain (addRightEmbedding k)) (j + k) = p.2 j :=
    Finsupp.embDomain_apply_self (addRightEmbedding k) p.2 j
  rw [vecQ, Finsupp.add_apply, h2, sum_ap]
  simp [Finsupp.single_apply]

theorem deg_vecQ (k : ℕ) (c : Q → ℕ → ℤ) (p : Q × (ℕ →₀ ℤ)) :
    Libre.deg (vecQ k c p) = (∑ i ∈ Finset.range k, c p.1 i) + LibreN.deg p.2 := by
  rw [vecQ, map_add, map_sum]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => Libre.deg_single _ _
  · induction p.2 using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => rw [Finsupp.embDomain_add, map_add, map_add, hf, hg]
    | single i a => rw [Finsupp.embDomain_single, Libre.deg_single, LibreN.deg_single]

theorem vecQ_le_iff {k : ℕ} (c : Q → ℕ → ℤ) (p p' : Q × (ℕ →₀ ℤ)) :
    vecQ k c p ≤ vecQ k c p' ↔ (∀ i < k, c p.1 i ≤ c p'.1 i) ∧ p.2 ≤ p'.2 := by
  rw [Finsupp.le_def, Finsupp.le_def]
  constructor
  · intro h
    refine ⟨fun i hi => ?_, fun j => ?_⟩
    · have := h i; rwa [vecQ_lt c p hi, vecQ_lt c p' hi] at this
    · have := h (j + k); rwa [vecQ_ge, vecQ_ge] at this
  · rintro ⟨h1, h2⟩ i
    by_cases hi : i < k
    · rw [vecQ_lt c p hi, vecQ_lt c p' hi]; exact h1 i hi
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + k := ⟨i - k, by omega⟩
      rw [vecQ_ge, vecQ_ge]; exact h2 j

variable {k : ℕ} {c : Q → ℕ → ℤ}

/-- Conserva el nivel si la tabla lo hace. -/
theorem enQ_nivel {s : ℤ} (h : ∀ q, ∑ i ∈ Finset.range k, c q i = QGrad.rq q + s) :
    Traslada (enQ k c) s := fun p => by
  show Libre.deg (vecQ k c p) = _
  rw [deg_vecQ, h, delta_eqP]; ring

theorem enQ_u (p p' : Q × (ℕ →₀ ℤ)) :
    enQ k c p ≤ᵤ enQ k c p' ↔ (∀ i < k, c p.1 i ≤ c p'.1 i) ∧ p.2 ≤ p'.2 := by
  rw [Libre.u_iff]; exact vecQ_le_iff c p p'

theorem enQ_mono (h : ∀ q q' : Q, q ≤ q' → ∀ i < k, c q i ≤ c q' i) : Mono (enQ k c) :=
  fun p p' e => by
    have := Prod.le_def.1 ((OrdenGrad.u_iff _ _).1 e)
    exact (enQ_u p p').2 ⟨h _ _ this.1, this.2⟩

theorem enQ_encaje {s : ℤ} (hn : ∀ q, ∑ i ∈ Finset.range k, c q i = QGrad.rq q + s)
    (h : ∀ q q' : Q, q ≤ q' ↔ ∀ i < k, c q i ≤ c q' i) : Encaje (enQ k c) s where
  nivel := enQ_nivel hn
  u_iff p p' := by
    rw [enQ_u, OrdenGrad.u_iff, Prod.le_def, h]

theorem enQ_cIny (h : ∀ q q' : Q, (∀ i < k, c q i = c q' i) → q = q') : CIny (enQ k c) :=
  fun p p' e => by
    have e' := Libre.cong_iff.1 e
    have h1 : p.1 = p'.1 := h _ _ fun i hi => by
      have := congrArg (· i) e'
      simpa [enQ, vecQ_lt _ _ hi] using this
    have h2 : p.2 = p'.2 := Finsupp.ext fun j => by
      have := congrArg (· (j + k)) e'
      simpa [enQ, vecQ_ge] using this
    exact (OrdenGrad.cong_iff _ _).2 (Prod.ext h1 h2)

/-- Encaje de `ℚ₊` en sí mismo o de cualquier tabla: relación-T y c-función. -/
theorem enQ_T {s : ℤ} (hn : ∀ q, ∑ i ∈ Finset.range k, c q i = QGrad.rq q + s)
    (h : ∀ q q' : Q, q ≤ q' → ∀ i < k, c q i ≤ c q' i) : EsT (enQ k c) :=
  t_de_mono (enQ_mono h) (enQ_nivel hn)

end EnQ

/-- Tabla de exponentes a partir de una lista. -/
def tab (l : List (List ℤ)) {n : ℕ} (q : Fin n) (i : ℕ) : ℤ := (l.getD q.val []).getD i 0

/-- Elementos por su lugar en la tabla. -/
def eH (i : Fin 6) : Hexagono := i
def eG (i : Fin 4) : Gancho := i
def eC (i : Fin 6) : Corbata := i

/-! ## 1. Hexágono: falla Ax4 en el dominio -/

/-- `s, 2s, 3s, 15s, 10s, 30s`. (Los elementos `0, a₁, b₁, b₂, a₂, 1`.) -/
def hexC : Hexagono → ℕ → ℤ :=
  tab (n := 6) [[0,0,0],[1,0,0],[0,1,0],[0,1,1],[1,0,1],[1,1,1]]
/-- `s, 2s, 3s, 15s, 6s, 30s`. -/
def hexD : Hexagono → ℕ → ℤ :=
  tab (n := 6) [[0,0,0],[1,0,0],[0,1,0],[0,1,1],[1,1,0],[1,1,1]]

theorem hexC_nivel : ∀ q : Hexagono, ∑ i ∈ Finset.range 3, hexC q i = QGrad.rq q + 0 := by decide
theorem hexC_iff : ∀ q q' : Hexagono, q ≤ q' ↔ ∀ i < 3, hexC q i ≤ hexC q' i := by decide
theorem hexD_nivel : ∀ q : Hexagono, ∑ i ∈ Finset.range 3, hexD q i = QGrad.rq q + 0 := by decide
theorem hexD_mono : ∀ q q' : Hexagono, q ≤ q' → ∀ i < 3, hexD q i ≤ hexD q' i := by decide
theorem hexD_iny : ∀ q q' : Hexagono, (∀ i < 3, hexD q i = hexD q' i) → q = q' := by decide

/-- **Sin Ax4 en el dominio, un encaje no conserva `↑`**: el hexágono está dentro de `ℚ₊` con el
mismo `u` y los mismos niveles, y `M(2,3) = 3` ahí (el `30`) mientras que en `ℚ₊` es `2` (el `6`).
Ax4 vale en `ℚ₊` y falla en el subconjunto: un encaje no refleja Ax4. -/
theorem hex_encaja : Encaje (enQ 3 hexC) 0 ∧ ¬ ModularO MHex ∧
    ¬ ∀ A B : MHex, MValO (enQ 3 hexC A) (enQ 3 hexC B) = MValO A B + 0 := by
  have h := enQ_encaje hexC_nivel hexC_iff
  refine ⟨h, hex_falla_ax4, fun hM => ?_⟩
  have := hM (Hexagono.a1, 0) (Hexagono.b1, 0)
  rw [hex_M] at this
  have h2 : MValO (enQ 3 hexC (Hexagono.a1, 0)) (enQ 3 hexC (Hexagono.b1, 0)) ≤ 2 := by
    have k1 : enQ 3 hexC (Hexagono.a1, 0) ≤ᵤ enQ 3 hexD (eH 4, 0) := by
      rw [Libre.u_iff]
      refine Finsupp.le_def.2 fun i => ?_
      show vecQ 3 hexC _ i ≤ vecQ 3 hexD _ i
      by_cases hi : i < 3
      · rw [vecQ_lt _ _ hi, vecQ_lt _ _ hi]; revert i; decide
      · obtain ⟨j, rfl⟩ : ∃ j, i = j + 3 := ⟨i - 3, by omega⟩
        rw [vecQ_ge, vecQ_ge]
    have k2 : enQ 3 hexC (Hexagono.b1, 0) ≤ᵤ enQ 3 hexD (eH 4, 0) := by
      rw [Libre.u_iff]
      refine Finsupp.le_def.2 fun i => ?_
      show vecQ 3 hexC _ i ≤ vecQ 3 hexD _ i
      by_cases hi : i < 3
      · rw [vecQ_lt _ _ hi, vecQ_lt _ _ hi]; revert i; decide
      · obtain ⟨j, rfl⟩ : ∃ j, i = j + 3 := ⟨i - 3, by omega⟩
        rw [vecQ_ge, vecQ_ge]
    refine (MValO_le k1 k2).trans (le_of_eq ?_)
    rw [enQ_nivel hexD_nivel, delta_eqP]
    show QGrad.rq (eH 4) + LibreN.deg 0 + 0 = 2
    rw [map_zero]; decide
  omega

/-- **Sin Ax4 en el dominio, relación-T y c-inyectiva no obliga a reflejar `u`**:
`b₁ ↦ 3` divide a `a₂ ↦ 6` y `b₁` no está debajo de `a₂`. -/
theorem hex_no_refleja : Incrustacion (enQ 3 hexD) ∧ ¬ Refleja (enQ 3 hexD) := by
  refine ⟨⟨enQ_T hexD_nivel hexD_mono, (enQ_mono hexD_mono).esC, enQ_cIny hexD_iny⟩, fun h => ?_⟩
  have := h (eH 2, 0) (eH 4, 0) ((enQ_u _ _).2 ⟨by decide, le_rfl⟩)
  have := (Prod.le_def.1 ((OrdenGrad.u_iff _ _).1 this)).1
  revert this; decide

/-! ## 2. Gancho: falla Ax5 en el dominio -/

/-- `s, 2s, (6/5)s, 6s`. -/
def ganC : Gancho → ℕ → ℤ := tab (n := 4) [[0,0,0],[1,0,0],[1,1,-1],[1,1,0]]
/-- `s, 2s, 3s, 6s`. -/
def ganD : Gancho → ℕ → ℤ := tab (n := 4) [[0,0,0],[1,0,0],[0,1,0],[1,1,0]]

theorem ganC_nivel : ∀ q : Gancho, ∑ i ∈ Finset.range 3, ganC q i = QGrad.rq q + 0 := by decide
theorem ganC_iff : ∀ q q' : Gancho, q ≤ q' ↔ ∀ i < 3, ganC q i ≤ ganC q' i := by decide
theorem ganD_nivel : ∀ q : Gancho, ∑ i ∈ Finset.range 3, ganD q i = QGrad.rq q + 0 := by decide
theorem ganD_mono : ∀ q q' : Gancho, q ≤ q' → ∀ i < 3, ganD q i ≤ ganD q' i := by decide
theorem ganD_iny : ∀ q q' : Gancho, (∀ i < 3, ganD q i = ganD q' i) → q = q' := by decide

/-- **Un encaje no refleja Ax5**: `ℚ₊` lo cumple y el gancho no. -/
theorem gancho_encaja : Encaje (enQ 3 ganC) 0 ∧ ¬ Ax5i MGancho ∧ Ax2O MGancho ∧ ModularO MGancho :=
  ⟨enQ_encaje ganC_nivel ganC_iff, gancho_falla_ax5i, inferInstance, inferInstance⟩

/-- **La rigidez necesita Ax5 en el dominio**: `0 ↦ 1` divide a `y ↦ 3` y no hay `0 u y`. -/
theorem gancho_no_refleja : Incrustacion (enQ 3 ganD) ∧ ¬ Refleja (enQ 3 ganD) := by
  refine ⟨⟨enQ_T ganD_nivel ganD_mono, (enQ_mono ganD_mono).esC, enQ_cIny ganD_iny⟩, fun h => ?_⟩
  have := h (eG 0, 0) (eG 2, 0) ((enQ_u _ _).2 ⟨by decide, le_rfl⟩)
  have := (Prod.le_def.1 ((OrdenGrad.u_iff _ _).1 this)).1
  revert this; decide

/-! ## 3. Dos piezas sin cota común: falla Ax2 en el dominio -/

/-- Dos elementos incomparables, de rangos `0` y `1`. -/
def Suelto : Type := Fin 2
namespace Suelto
def rk (a : Suelto) : ℤ := rkT [0,1] (n := 2) a
instance : Fintype Suelto := inferInstanceAs (Fintype (Fin 2))
instance : DecidableEq Suelto := inferInstanceAs (DecidableEq (Fin 2))
instance : PartialOrder Suelto := ordenTabla 2 [] (by decide) (by decide)
instance : DecidableRel (α := Suelto) (· ≤ ·) :=
  fun a b => inferInstanceAs (Decidable (leT [] a b = true))
theorem mono' : ∀ a b : Suelto, a ≤ b → ¬ b ≤ a → rk a < rk b := by decide
theorem inter' : ∀ a b : Suelto, a ≤ b → ¬ b ≤ a →
    ∃ c, a ≤ c ∧ rk c = rk a + 1 ∧ c ≤ b := by decide
instance : QGrad Suelto where
  rq := rk
  ne := ⟨(0 : Fin 2)⟩
  mono a b h := mono' a b (lt_dec h).1 (lt_dec h).2
  inter a b h := inter' a b (lt_dec h).1 (lt_dec h).2
/-- Elemento por su lugar en la tabla. -/
def el (i : Fin 2) : Suelto := i
theorem sin_cota : ¬ ∃ e : Suelto, el 0 ≤ e ∧ el 1 ≤ e := by decide
end Suelto

abbrev MSuelto := Suelto × (ℕ →₀ ℤ)

theorem suelto_no_ax2 : ¬ Ax2O MSuelto := fun h => by
  obtain ⟨X, hX⟩ := h.cota (Suelto.el 0, 0) (Suelto.el 1, 0)
  obtain ⟨h1, h2⟩ := mem_orbSup2.1 hX
  exact Suelto.sin_cota ⟨X.1, (Prod.le_def.1 ((OrdenGrad.u_iff _ _).1 h1)).1,
    (Prod.le_def.1 ((OrdenGrad.u_iff _ _).1 h2)).1⟩

/-- `s` y `(6/5)s`. -/
def sueC : Suelto → ℕ → ℤ := tab (n := 2) [[0,0,0],[1,1,-1]]
/-- `s` y `2s`. -/
def sueD : Suelto → ℕ → ℤ := tab (n := 2) [[0,0,0],[1,0,0]]
theorem sueC_nivel : ∀ q : Suelto, ∑ i ∈ Finset.range 3, sueC q i = QGrad.rq q + 0 := by decide
theorem sueC_iff : ∀ q q' : Suelto, q ≤ q' ↔ ∀ i < 3, sueC q i ≤ sueC q' i := by decide
theorem sueD_nivel : ∀ q : Suelto, ∑ i ∈ Finset.range 3, sueD q i = QGrad.rq q + 0 := by decide
theorem sueD_mono : ∀ q q' : Suelto, q ≤ q' → ∀ i < 3, sueD q i ≤ sueD q' i := by decide
theorem sueD_iny : ∀ q q' : Suelto, (∀ i < 3, sueD q i = sueD q' i) → q = q' := by decide

/-- **Un encaje no refleja Ax2.** -/
theorem suelto_encaja : Encaje (enQ 3 sueC) 0 ∧ ¬ Ax2O MSuelto :=
  ⟨enQ_encaje sueC_nivel sueC_iff, suelto_no_ax2⟩

/-- **La rigidez necesita Ax2 en el dominio.** -/
theorem suelto_no_refleja : Incrustacion (enQ 3 sueD) ∧ ¬ Refleja (enQ 3 sueD) := by
  refine ⟨⟨enQ_T sueD_nivel sueD_mono, (enQ_mono sueD_mono).esC, enQ_cIny sueD_iny⟩, fun h => ?_⟩
  have := h (Suelto.el 0, 0) (Suelto.el 1, 0) ((enQ_u _ _).2 ⟨by decide, le_rfl⟩)
  have := (Prod.le_def.1 ((OrdenGrad.u_iff _ _).1 this)).1
  revert this; decide

/-! ## 4. La meta necesita Ax2: rejilla en corbata -/

/-- `0 < a, b`, `a, b < c`, `a < d`, `c, d < 1`: la rejilla `3 × 2`, retículo distributivo. -/
def Rejilla : Type := Fin 6
namespace Rejilla
def p : List (ℕ × ℕ) :=
  [(0,1),(0,2),(0,3),(0,4),(0,5),(1,3),(1,4),(1,5),(2,3),(2,5),(3,5),(4,5)]
def rk (a : Rejilla) : ℤ := rkT [0,1,1,2,2,3] (n := 6) a
instance : Fintype Rejilla := inferInstanceAs (Fintype (Fin 6))
instance : DecidableEq Rejilla := inferInstanceAs (DecidableEq (Fin 6))
instance : PartialOrder Rejilla := ordenTabla 6 p (by decide) (by decide)
instance : DecidableRel (α := Rejilla) (· ≤ ·) :=
  fun a b => inferInstanceAs (Decidable (leT p a b = true))
theorem mono' : ∀ a b : Rejilla, a ≤ b → ¬ b ≤ a → rk a < rk b := by decide
theorem inter' : ∀ a b : Rejilla, a ≤ b → ¬ b ≤ a →
    ∃ c, a ≤ c ∧ rk c = rk a + 1 ∧ c ≤ b := by decide
instance : QGrad Rejilla where
  rq := rk
  ne := ⟨(0 : Fin 6)⟩
  mono a b h := mono' a b (lt_dec h).1 (lt_dec h).2
  inter a b h := inter' a b (lt_dec h).1 (lt_dec h).2
theorem supQ : SupQ Rejilla := by unfold SupQ; decide
theorem infQ : InfQ Rejilla := by unfold InfQ; decide
theorem modQ : ModQ Rejilla := by unfold ModQ; decide
theorem fondo : ∀ x y : Rejilla, ∃ c, c ≤ x ∧ c ≤ y := by decide
/-- Elemento por su lugar en la tabla. -/
def el (i : Fin 6) : Rejilla := i
end Rejilla

abbrev MRejilla := Rejilla × (ℕ →₀ ℤ)

/-- La rejilla por `ℤ^(ℕ)` es modelo del sistema. -/
theorem rejilla_modelo : Ax1 MRejilla ∧ Ax2O MRejilla ∧ Ax3Orden MRejilla ∧ ModularO MRejilla ∧
    Ax5i MRejilla :=
  ⟨inferInstance, Producto.ax2O Rejilla.supQ Rejilla.infQ, inferInstance,
    Producto.modularO Rejilla.modQ, Producto.ax5i (parQ_of_fondo Rejilla.fondo)⟩

/-- La identidad de las tablas, de la rejilla a la corbata. -/
def aCor (q : Rejilla) : Corbata := eC q

/-- La misma, en los modelos producto. -/
def rejCor (x : MRejilla) : MCorbata := (aCor x.1, x.2)

theorem rejCor_mono' : ∀ q q' : Rejilla, q ≤ q' → aCor q ≤ aCor q' := by
  decide

/-- **La rigidez necesita Ax2 en la meta**: relación-T, c-biyectiva, del mismo nivel, desde un modelo
del sistema; no refleja `u` (`b` y `d`). -/
theorem rejilla_corbata : Incrustacion rejCor ∧ CSobre rejCor ∧ EsPdim rejCor ∧ ¬ Refleja rejCor ∧
    ¬ Ax2O MCorbata := by
  have hn : EsPdim rejCor := fun x => rfl
  have hm : Mono rejCor := fun x y e => by
    have := Prod.le_def.1 ((OrdenGrad.u_iff _ _).1 e)
    exact (OrdenGrad.u_iff _ _).2 (Prod.le_def.2 ⟨rejCor_mono' _ _ this.1, this.2⟩)
  refine ⟨⟨t_de_mono hm (s := 0) fun x => by rw [hn, add_zero], hm.esC, fun x y e => ?_⟩,
    fun X => ⟨(Rejilla.el X.1, X.2), cong_refl _⟩, hn, fun h => ?_, corbata_no_ax2O⟩
  · have := (OrdenGrad.cong_iff _ _).1 e
    exact (OrdenGrad.cong_iff _ _).2 (Prod.ext (congrArg (fun z : MCorbata => z.1) this)
      (congrArg (fun z : MCorbata => z.2) this))
  · have := h (Rejilla.el 2, 0) (Rejilla.el 4, 0)
      ((OrdenGrad.u_iff _ _).2 (Prod.le_def.2 ⟨by decide, le_rfl⟩))
    have := (Prod.le_def.1 ((OrdenGrad.u_iff _ _).1 this)).1
    revert this; decide

/-! ## 5. Cerrado por `↑` y no por `↓`: los divisores de 30 sin el 5 -/

/-- `s, 2s, 3s, 6s, 10s, 15s, 30s`. -/
def SinCinco : Type := Fin 7
namespace SinCinco
def p : List (ℕ × ℕ) :=
  [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(1,3),(1,4),(1,6),(2,3),(2,5),(2,6),(3,6),(4,6),(5,6)]
def rk (a : SinCinco) : ℤ := rkT [0,1,1,2,2,2,3] (n := 7) a
instance : Fintype SinCinco := inferInstanceAs (Fintype (Fin 7))
instance : DecidableEq SinCinco := inferInstanceAs (DecidableEq (Fin 7))
instance : PartialOrder SinCinco := ordenTabla 7 p (by decide) (by decide)
instance : DecidableRel (α := SinCinco) (· ≤ ·) :=
  fun a b => inferInstanceAs (Decidable (leT p a b = true))
theorem mono' : ∀ a b : SinCinco, a ≤ b → ¬ b ≤ a → rk a < rk b := by decide
theorem inter' : ∀ a b : SinCinco, a ≤ b → ¬ b ≤ a →
    ∃ c, a ≤ c ∧ rk c = rk a + 1 ∧ c ≤ b := by decide
instance : QGrad SinCinco where
  rq := rk
  ne := ⟨(0 : Fin 7)⟩
  mono a b h := mono' a b (lt_dec h).1 (lt_dec h).2
  inter a b h := inter' a b (lt_dec h).1 (lt_dec h).2
theorem supQ : SupQ SinCinco := by unfold SupQ; decide
theorem infQ : InfQ SinCinco := by unfold InfQ; decide
/-- Elemento por su lugar en la tabla. -/
def el (i : Fin 7) : SinCinco := i
end SinCinco

abbrev MSinCinco := SinCinco × (ℕ →₀ ℤ)
instance : Ax2O MSinCinco := Producto.ax2O SinCinco.supQ SinCinco.infQ

def cincoC : SinCinco → ℕ → ℤ :=
  tab (n := 7) [[0,0,0],[1,0,0],[0,1,0],[1,1,0],[1,0,1],[0,1,1],[1,1,1]]
theorem cincoC_nivel : ∀ q : SinCinco, ∑ i ∈ Finset.range 3, cincoC q i = QGrad.rq q + 0 := by
  decide
theorem cincoC_iff : ∀ q q' : SinCinco, q ≤ q' ↔ ∀ i < 3, cincoC q i ≤ cincoC q' i := by decide
/-- La tabla lleva supremos en máximos coordenada a coordenada. -/
theorem cincoC_sup : ∀ a b : SinCinco, ∃ e, a ≤ e ∧ b ≤ e ∧
    ∀ i < 3, cincoC e i = max (cincoC a i) (cincoC b i) := by decide

/-- **La imagen es cerrada por `↑`** (así que Ax2 se refleja), **pero falla Ax4**: `10` y `15` tienen
`m = 0` en el subconjunto y mcd `5` en `ℚ₊`. Para Ax4 hace falta cerrar también por `↓`. -/
theorem sin_cinco : Encaje (enQ 3 cincoC) 0 ∧
    (∀ A B, ∃ E, EsSupU (enQ 3 cincoC E) (enQ 3 cincoC A) (enQ 3 cincoC B)) ∧
    ¬ ModularO MSinCinco := by
  refine ⟨enQ_encaje cincoC_nivel cincoC_iff, fun A B => ?_, fun h => ?_⟩
  · obtain ⟨e, h1, h2, h3⟩ := cincoC_sup A.1 B.1
    refine ⟨(e, A.2 ⊔ B.2), (enQ_u _ _).2 ⟨(cincoC_iff _ _).1 h1, le_sup_left⟩,
      (enQ_u _ _).2 ⟨(cincoC_iff _ _).1 h2, le_sup_right⟩, fun X hA hB => ?_⟩
    rw [Libre.u_iff] at hA hB ⊢
    refine Finsupp.le_def.2 fun i => ?_
    have a1 := Finsupp.le_def.1 hA i
    have a2 := Finsupp.le_def.1 hB i
    by_cases hi : i < 3
    · simp only [enQ, vecQ_lt _ _ hi] at a1 a2 ⊢
      rw [h3 i hi]; exact max_le a1 a2
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 3 := ⟨i - 3, by omega⟩
      simp only [enQ, vecQ_ge] at a1 a2 ⊢
      rw [Finsupp.sup_apply]; exact max_le a1 a2
  · have hex : mExiste ((SinCinco.el 4, 0) : MSinCinco) (SinCinco.el 5, 0) :=
      (mExiste_iffP _ _).2 ⟨(SinCinco.el 0), by decide, by decide⟩
    have e := h.modular _ _ hex
    have hM : MValO ((SinCinco.el 4, 0) : MSinCinco) (SinCinco.el 5, 0) = 3 := by
      rw [MValO_eq_of (A := ((SinCinco.el 4, 0) : MSinCinco)) (B := ((SinCinco.el 5, 0) : MSinCinco))
        (E := ((SinCinco.el 6, 0) : MSinCinco)) (Prod.le_def.2 ⟨by decide, le_rfl⟩)
        (Prod.le_def.2 ⟨by decide, le_rfl⟩)]
      · show SinCinco.rk (SinCinco.el 6) + LibreN.deg 0 = 3
        rw [map_zero]; decide
      · intro X h1 h2
        have a : ∀ q : SinCinco, SinCinco.el 4 ≤ q → SinCinco.el 5 ≤ q →
          SinCinco.rk (SinCinco.el 6) ≤ SinCinco.rk q := by decide
        have b := LibreN.deg_mono (Prod.le_def.1 h1).2
        have c := a X.1 (Prod.le_def.1 h1).1 (Prod.le_def.1 h2).1
        show SinCinco.rk (SinCinco.el 6) + LibreN.deg 0 ≤ SinCinco.rk X.1 + LibreN.deg X.2
        simp only [map_zero] at b ⊢; omega
    have hm : mVal ((SinCinco.el 4, 0) : MSinCinco) (SinCinco.el 5, 0) = 0 := by
      rw [mVal_eq_of (A := ((SinCinco.el 4, 0) : MSinCinco)) (B := ((SinCinco.el 5, 0) : MSinCinco))
        (I := ((SinCinco.el 0, 0) : MSinCinco)) (Prod.le_def.2 ⟨by decide, le_rfl⟩)
        (Prod.le_def.2 ⟨by decide, le_rfl⟩)]
      · show SinCinco.rk (SinCinco.el 0) + LibreN.deg 0 = 0
        rw [map_zero]; decide
      · intro X h1 h2
        have a : ∀ q : SinCinco, q ≤ SinCinco.el 4 → q ≤ SinCinco.el 5 →
          SinCinco.rk q ≤ SinCinco.rk (SinCinco.el 0) := by decide
        have b := LibreN.deg_mono (Prod.le_def.1 h1).2
        have c := a X.1 (Prod.le_def.1 h1).1 (Prod.le_def.1 h2).1
        show SinCinco.rk X.1 + LibreN.deg X.2 ≤ SinCinco.rk (SinCinco.el 0) + LibreN.deg 0
        simp only [map_zero] at b ⊢; omega
    rw [hM, hm] at e
    have d1 : δ ((SinCinco.el 4, 0) : MSinCinco) = 2 := by
      show SinCinco.rk (SinCinco.el 4) + LibreN.deg 0 = 2; rw [map_zero]; decide
    have d2 : δ ((SinCinco.el 5, 0) : MSinCinco) = 2 := by
      show SinCinco.rk (SinCinco.el 5) + LibreN.deg 0 = 2; rw [map_zero]; decide
    rw [d1, d2] at e
    omega

/-! ## 6. Ax3 no se refleja: las cajas -/

/-- La inclusión de una caja en `ℤ^(ℕ)`. -/
def incCaja {G : ℤ → Prop} [CondCaja G] (x : Caja G) : Qpos := ⟨x.1, ()⟩

theorem deg_LL (v : ℕ →₀ ℤ) : Libre.deg v = LibreN.deg v := rfl

/-- **Un encaje que conserva `↑` y `↓` no refleja Ax3**: `Caja_≥` falla Ax3.a y `Caja_≤` falla Ax3.b,
las dos dentro de `ℤ^(ℕ)`. -/
theorem caja_encaja {G : ℤ → Prop} [CondCaja G] : Encaje (incCaja (G := G)) 0 ∧
    (∀ A B E : Caja G, EsSupU E A B → EsSupU (incCaja E) (incCaja A) (incCaja B)) := by
  have h : Encaje (incCaja (G := G)) 0 :=
    ⟨fun A B => by rw [OrdenGrad.u_iff, Libre.u_iff]; rfl, fun A => by
      show Libre.deg A.1 = LibreN.deg A.1 + 0
      rw [add_zero, deg_LL]⟩
  refine ⟨h, fun A B E hE => ?_⟩
  exact sup_de_refleja (axDireccion_iff_ax5i.1 inferInstance) (fun A B => (h.u_iff A B).1) h.nivel
    (fun A B => (h.u_iff A B).2) hE

theorem caja_no_refleja_ax3 : ¬ Ax3a SMas ∧ ¬ Ax3b SMenos :=
  ⟨sMas_falla_ax3a, sMenos_falla_ax3b⟩

/-! ## 7. Ax1: el duplicado -/

open Separador1 in
/-- **La proyección del duplicado es relación-T, c-biyectiva y encaje del mismo nivel; la meta cumple
Ax1 y el dominio no.** Lo que falta es reflejar `t`. -/
theorem duplicado_ax1 : EsT (Dup.π : MDup → MPunto) ∧ Encaje (Dup.π : MDup → MPunto) 0 ∧
    Function.Surjective (Dup.π : MDup → MPunto) ∧ Ax1 MPunto ∧ ¬ Ax1 MDup :=
  ⟨fun _ _ h => Dup.piT h, ⟨Dup.u_iff OrdenGrad.cong_iff, fun x => by rw [Dup.hδ, add_zero]⟩,
    Dup.sobre, inferInstance, dup_falla_ax1⟩

/-! ## 8. LibreP: `m` se conserva y no basta; y `LibreP ⊂ ℚ₊` -/

/-- `a, b < 1`, con `a` y `b` sin cota inferior: `LibreP` es `Uve × ℤ^(ℕ)` (`2s, 3s, 6s`). -/
def Uve : Type := Fin 3
namespace Uve
def p : List (ℕ × ℕ) := [(0,2),(1,2)]
def rk (a : Uve) : ℤ := rkT [0,0,1] (n := 3) a
instance : Fintype Uve := inferInstanceAs (Fintype (Fin 3))
instance : DecidableEq Uve := inferInstanceAs (DecidableEq (Fin 3))
instance : PartialOrder Uve := ordenTabla 3 p (by decide) (by decide)
instance : DecidableRel (α := Uve) (· ≤ ·) :=
  fun a b => inferInstanceAs (Decidable (leT p a b = true))
theorem mono' : ∀ a b : Uve, a ≤ b → ¬ b ≤ a → rk a < rk b := by decide
theorem inter' : ∀ a b : Uve, a ≤ b → ¬ b ≤ a →
    ∃ c, a ≤ c ∧ rk c = rk a + 1 ∧ c ≤ b := by decide
instance : QGrad Uve where
  rq := rk
  ne := ⟨(0 : Fin 3)⟩
  mono a b h := mono' a b (lt_dec h).1 (lt_dec h).2
  inter a b h := inter' a b (lt_dec h).1 (lt_dec h).2
theorem supQ : SupQ Uve := by unfold SupQ; decide
theorem infQ : InfQ Uve := by unfold InfQ; decide
theorem modQ : ModQ Uve := by unfold ModQ; decide
theorem parQ : ParQ Uve := by unfold ParQ; decide
/-- Elemento por su lugar en la tabla. -/
def el (i : Fin 3) : Uve := i
end Uve

abbrev MUve := Uve × (ℕ →₀ ℤ)
instance : Ax2O MUve := Producto.ax2O Uve.supQ Uve.infQ
instance : ModularO MUve := Producto.modularO Uve.modQ
theorem uve_ax5 : Ax5i MUve := Producto.ax5i Uve.parQ
instance : AxDireccion MUve := axDireccion_iff_ax5i.2 uve_ax5

/-- `2s, 3s, 6s`. -/
def uveC : Uve → ℕ → ℤ := tab (n := 3) [[1,0],[0,1],[1,1]]
/-- `s, s, 2s`: se pierde la diferencia entre `2s` y `3s`. -/
def uveD : Uve → ℕ → ℤ := tab (n := 3) [[0,0],[0,0],[1,0]]
theorem uveC_nivel : ∀ q : Uve, ∑ i ∈ Finset.range 2, uveC q i = QGrad.rq q + 1 := by decide
theorem uveC_iff : ∀ q q' : Uve, q ≤ q' ↔ ∀ i < 2, uveC q i ≤ uveC q' i := by decide
theorem uveD_nivel : ∀ q : Uve, ∑ i ∈ Finset.range 2, uveD q i = QGrad.rq q + 0 := by decide
theorem uveD_mono : ∀ q q' : Uve, q ≤ q' → ∀ i < 2, uveD q i ≤ uveD q' i := by decide
theorem uveD_inf : ∀ a b : Uve, (∃ c, c ≤ a ∧ c ≤ b) → ∃ i, i ≤ a ∧ i ≤ b ∧
    (∀ q, q ≤ a → q ≤ b → q ≤ i) ∧ ∀ j < 2, uveD i j = min (uveD a j) (uveD b j) := by decide

/-- **La inclusión `LibreP ⊂ ℚ₊` es un encaje que no refleja `m`**: `2` y `3` no tienen cota inferior
en `LibreP` y en `ℚ₊` su mcd es `1`. -/
theorem uve_encaja : Encaje (enQ 2 uveC) 1 ∧ ¬ mExiste ((Uve.el 0, 0) : MUve) (Uve.el 1, 0) ∧
    ∀ A B : MUve, mExiste (enQ 2 uveC A) (enQ 2 uveC B) :=
  ⟨enQ_encaje uveC_nivel uveC_iff,
    fun h => absurd ((mExiste_iffP _ _).1 h) (by decide), fun _ _ => (Libre.mExiste_mVal _ _).1⟩

/-- **Conservar `↓` y `m` no obliga a ser inyectiva**: `2s, 3s ↦ s`, `6s ↦ 2s` es relación-T, c-función,
lleva ínfimos en ínfimos, y no es c-inyectiva ni conserva `↑`. (Con `↑` no pasa: `rigidez`.) -/
theorem uve_infimos : EsT (enQ 2 uveD) ∧ EsC (enQ 2 uveD) ∧
    (∀ A B I : MUve, EsInfU I A B → EsInfU (enQ 2 uveD I) (enQ 2 uveD A) (enQ 2 uveD B)) ∧
    ¬ CIny (enQ 2 uveD) := by
  have hm := enQ_mono uveD_mono
  refine ⟨enQ_T uveD_nivel uveD_mono, hm.esC, fun A B I hI => ?_, fun h => ?_⟩
  · have hex := prop22c hI.1 hI.2.1
    obtain ⟨i, h1, h2, h3, h4⟩ := uveD_inf A.1 B.1 ((mExiste_iffP A B).1 hex)
    have hJ : EsInfU ((i, A.2 ⊓ B.2) : MUve) A B :=
      (esInfU_iff _ _ _).2 ⟨Prod.le_def.2 ⟨h1, inf_le_left⟩, Prod.le_def.2 ⟨h2, inf_le_right⟩,
        fun X k1 k2 => Prod.le_def.2 ⟨h3 _ (Prod.le_def.1 k1).1 (Prod.le_def.1 k2).1,
          le_inf (Prod.le_def.1 k1).2 (Prod.le_def.1 k2).2⟩⟩
    have c : I = (i, A.2 ⊓ B.2) := (OrdenGrad.cong_iff _ _).1
      (prop13d.1 ⟨hJ.2.2 _ hI.1 hI.2.1, hI.2.2 _ hJ.1 hJ.2.1⟩)
    subst c
    refine ⟨hm _ _ hJ.1, hm _ _ hJ.2.1, fun X k1 k2 => ?_⟩
    rw [Libre.u_iff] at k1 k2 ⊢
    refine Finsupp.le_def.2 fun j => ?_
    have a1 := Finsupp.le_def.1 k1 j
    have a2 := Finsupp.le_def.1 k2 j
    by_cases hj : j < 2
    · simp only [enQ, vecQ_lt _ _ hj] at a1 a2 ⊢
      rw [h4 j hj]; exact le_min a1 a2
    · obtain ⟨l, rfl⟩ : ∃ l, j = l + 2 := ⟨j - 2, by omega⟩
      simp only [enQ, vecQ_ge] at a1 a2 ⊢
      rw [Finsupp.inf_apply]; exact le_min a1 a2
  · have := h (Uve.el 0, 0) (Uve.el 1, 0) (Libre.cong_iff.2 (Finsupp.ext fun j => by
      by_cases hj : j < 2
      · simp only [enQ, vecQ_lt _ _ hj]; revert j; decide
      · obtain ⟨l, rfl⟩ : ∃ l, j = l + 2 := ⟨j - 2, by omega⟩
        simp only [enQ, vecQ_ge]))
    have := congrArg (fun z : MUve => z.1) ((OrdenGrad.cong_iff _ _).1 this)
    revert this; decide

end Dimz.Morfismos
