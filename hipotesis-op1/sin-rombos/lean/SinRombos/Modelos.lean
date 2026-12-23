import SinRombos.Caracterizacion
import Transitividad.Modelo

/-!
# Subretículos sin rombos en `Lin K`, `Afin K` y `DosH K`, en todo nivel

* **Reducción.** Si `L` es un objeto de `Afin K` (o de `DosH K`), todo subespacio conmensurable
  que contiene a `L` es objeto del modelo (`esAfin_of_le`, `esDosH_of_le`). Por eso los objetos
  sobre `L` del modelo y los de `Lin K` sobre `L` son los mismos, con el mismo orden
  (`arribaAfin`, `arribaDosH`: isomorfismos de orden), el mismo `⊔`, el mismo `m` (la
  intersección: `glb_afin`, `glb_dosH`) y el mismo nivel.
* **Rombos sobre cualquier cota.** Sobre todo objeto `L` de `Lin K` hay un rombo de altura 2
  (`rombo_sobre`), así que ningún `Arriba L` de `Lin K`, `Afin K` o `DosH K` es distributivo
  (`afin_rombo_sobre`, `dosH_rombo_sobre`).
* **Caracterización** (`caracterizacion_lin`): un subretículo sobre `L` no tiene rombos si y solo
  si es localmente coordenado (puntos independientes sobre `L`).
* **Niveles negativos** (`ejemplo_negativo`): `L = S₋₅ + ⟨e₀ + e₁⟩` es objeto de `DosH K` (y de
  `Afin K`) de nivel `−4`; sobre él hay un rombo con puntos de nivel `−3` y techo de nivel `−2`,
  y dos de sus puntos forman un conjunto independiente.
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace Resto.SinRombos

open Valuado Classical

section Abstracto

variable {α : Type*} [Lattice α] [Valuado α]

/-- **Tres puntos de una recta forman un rombo.** Si `p, q, r` son puntos sobre `L`, distintos
dos a dos y `r ≤ p ⊔ q`, entonces `(L, p, q, r, p ⊔ q)` es un rombo de altura 2. -/
theorem diamante_de_tres {L p q r : α} (hp : Punto L p) (hq : Punto L q) (hr : Punto L r)
    (hqp : ¬ q ≤ p) (hrp : ¬ r ≤ p) (hrq : ¬ r ≤ q) (hrpq : r ≤ p ⊔ q) :
    Diamante L p q r (p ⊔ q) ∧ v (p ⊔ q) = v L + 2 := by
  have vpq := v_sup_punto_fuera hq hp.1 hqp
  have vpr := v_sup_punto_fuera hr hp.1 hrp
  have vqr := v_sup_punto_fuera hr hq.1 hrq
  have ep := hp.2
  have eq := hq.2
  have er := hr.2
  have hpr : p ⊔ r = p ⊔ q := eq_of_le_v (sup_le le_sup_left hrpq) (by linarith)
  have hqr : q ⊔ r = p ⊔ q := eq_of_le_v (sup_le le_sup_right hrpq) (by linarith)
  have m1 := v_mod p q
  have m2 := v_mod p r
  have m3 := v_mod q r
  refine ⟨⟨?_, ?_, ?_, rfl, hpr, hqr, fun h => ?_⟩, by linarith⟩
  · exact (eq_of_le_v (le_inf hp.1 hq.1) (by linarith)).symm
  · exact (eq_of_le_v (le_inf hp.1 hr.1) (by linarith)).symm
  · exact (eq_of_le_v (le_inf hq.1 hr.1) (by linarith)).symm
  · rw [← h] at vpq
    linarith

theorem indep_par {L p q : α} (hp : Punto L p) (hq : Punto L q) (hqp : ¬ q ≤ p) :
    Indep L {p, q} := by
  have hne : p ≠ q := fun h => hqp (h ▸ le_rfl)
  refine ⟨by simp [hp, hq], ?_⟩
  rw [J_insert L (by simpa using hne), J_singleton hq.1, Finset.card_pair hne]
  have := v_sup_punto_fuera hq hp.1 hqp
  have := hp.2
  push_cast
  linarith

end Abstracto

open Dimz Dimz.Sato Finsupp

variable {K : Type*} [Field K]

/-! ## `Lin K` -/

/-- Coordenadas `n` y `n + 1` de un vector de `W + ⟨w⟩` con `W ≤ S n`. -/
theorem coord_sup_span {W : Submodule K (ℤ →₀ K)} {n : ℤ} (hW : W ≤ S K n) {f w : ℤ →₀ K}
    (hf : f ∈ W ⊔ K ∙ w) : ∃ c : K, f n = c * w n ∧ f (n + 1) = c * w (n + 1) := by
  obtain ⟨s, hs, z, hz, rfl⟩ := Submodule.mem_sup.1 hf
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
  refine ⟨c, ?_, ?_⟩
  · simp [apply_eq_zero_of_mem_S (hW hs) le_rfl]
  · simp [apply_eq_zero_of_mem_S (hW hs) (by omega : n ≤ n + 1)]

theorem nm_of_coord {W : Submodule K (ℤ →₀ K)} {n : ℤ} (hW : W ≤ S K n) {f : ℤ →₀ K}
    (h : f n ≠ 0 ∨ f (n + 1) ≠ 0) : f ∉ W := fun hf => by
  rcases h with h | h
  · exact h (apply_eq_zero_of_mem_S (hW hf) le_rfl)
  · exact h (apply_eq_zero_of_mem_S (hW hf) (by omega))

theorem en (n : ℤ) : (e n : ℤ →₀ K) n = 1 := by simp [e]
theorem en1 (n : ℤ) : (e n : ℤ →₀ K) (n + 1) = 0 := by simp [e]
theorem e1n (n : ℤ) : (e (n + 1) : ℤ →₀ K) n = 0 := by simp [e]
theorem e1n1 (n : ℤ) : (e (n + 1) : ℤ →₀ K) (n + 1) = 1 := by simp [e]

/-- **Sobre todo objeto `L` de `Lin K` (de cualquier nivel) hay un rombo de altura 2** y dos de
sus puntos son independientes. -/
theorem rombo_sobre (L : Lin K) : ∃ p q r : Lin K, Punto L p ∧ Punto L q ∧ Punto L r ∧
    Diamante L p q r (p ⊔ q) ∧ v (p ⊔ q) = v L + 2 ∧ Indep L {p, q} := by
  obtain ⟨a, n, hv⟩ := L.2
  have hv' : Ventana L.1 a (n + 2) := hv.ext le_rfl (by omega)
  have hLS : L.1 ≤ S K n := hv.2.2
  have hx : e n ∈ Wd K a (n + 2) := single_mem_supported K _ ⟨hv.1, by omega⟩
  have hy : e (n + 1) ∈ Wd K a (n + 2) := single_mem_supported K _ ⟨by have := hv.1; omega, by omega⟩
  have hz : e n + e (n + 1) ∈ Wd K a (n + 2) := Submodule.add_mem _ hx hy
  have nx : e n ∉ L.1 := nm_of_coord hLS (Or.inl (by simp))
  have ny : e (n + 1) ∉ L.1 := nm_of_coord hLS (Or.inr (by simp))
  have nz : e n + e (n + 1) ∉ L.1 := nm_of_coord hLS (Or.inl (by simp))
  set p := L.mas hv' hx nx
  set q := L.mas hv' hy ny
  set r := L.mas hv' hz nz
  have hp : Punto L p := ⟨L.le_mas hv' hx nx, L.mas_dim hv' hx nx⟩
  have hq : Punto L q := ⟨L.le_mas hv' hy ny, L.mas_dim hv' hy ny⟩
  have hr : Punto L r := ⟨L.le_mas hv' hz nz, L.mas_dim hv' hz nz⟩
  have hqp : ¬ q ≤ p := fun h => by
    obtain ⟨c, h0, h1⟩ := coord_sup_span hLS (h (L.mem_mas hv' hy ny))
    simp at h0 h1
  have hrp : ¬ r ≤ p := fun h => by
    obtain ⟨c, h0, h1⟩ := coord_sup_span hLS (h (L.mem_mas hv' hz nz))
    simp at h0 h1
  have hrq : ¬ r ≤ q := fun h => by
    obtain ⟨c, h0, h1⟩ := coord_sup_span hLS (h (L.mem_mas hv' hz nz))
    simp at h0 h1
  have hrpq : r ≤ p ⊔ q := L.mas_le (p ⊔ q) hv' hz nz (L.le_mas hv' hx nx |>.trans le_sup_left)
    (Submodule.add_mem _ (Submodule.mem_sup_left (L.mem_mas hv' hx nx))
      (Submodule.mem_sup_right (L.mem_mas hv' hy ny)))
  obtain ⟨hd, hvT⟩ := diamante_de_tres hp hq hr hqp hrp hrq hrpq
  exact ⟨p, q, r, hp, hq, hr, hd, hvT, indep_par hp hq hqp⟩

/-- **Ningún `Arriba L` de `Lin K` es distributivo**: el subretículo de los objetos sobre `L`
contiene un rombo. -/
theorem lin_arriba_no_distrib (L : Lin K) :
    ∃ d x y z t : Lin K, L ≤ d ∧ Diamante d x y z t := by
  obtain ⟨p, q, r, -, -, -, hd, -⟩ := rombo_sobre L
  exact ⟨L, p, q, r, _, le_rfl, hd⟩

/-- **Caracterización en `Lin K`**: un subretículo cuyos objetos están sobre `L` (de cualquier
nivel) no tiene rombos si y solo si es localmente coordenado. -/
theorem caracterizacion_lin (𝓛 : Sublattice (Lin K)) {L : Lin K} (hL : ∀ x ∈ 𝓛, L ≤ x) :
    ¬ TieneRombo 𝓛 ↔ ∀ s : Finset (Lin K), (∀ x ∈ s, x ∈ 𝓛) →
      ∃ P : Finset (Lin K), ∃ hP : Indep L P, ∀ x ∈ s, x ∈ coord L P hP :=
  caracterizacion (relAtom_red (Lin K)) 𝓛 hL

/-- **Maximalidad en `Lin K`**: el coordenado de un conjunto independiente es maximal entre los
subretículos sin rombos del intervalo `[L, J L P]`. -/
theorem maximal_lin {G : Sublattice (Lin K)} (hG : ¬ TieneRombo G) {L : Lin K}
    {P : Finset (Lin K)} (hP : Indep L P) (hsub : (coord L P hP : Set (Lin K)) ⊆ G) {x : Lin K}
    (hx : x ∈ G) (hLx : L ≤ x) (hxP : x ≤ J L P) : x ∈ coord L P hP :=
  maximal_coord ((distribEn_iff_sin_rombo G).2 hG) hP hsub hx hLx hxP

/-! ## `Afin K` y `DosH K`: reducción a `Lin K` -/

/-- La inclusión de `Afin K` en `Lin K`. -/
def afinALin (A : Afin K) : Lin K := ⟨A.1, A.2.1⟩

/-- La inclusión de `DosH K` en `Lin K`. -/
def dosHALin (A : DosH K) : Lin K := ⟨A.1, A.2.1⟩

/-- Todo objeto de `Lin K` sobre un objeto de `Afin K` es objeto de `Afin K`. -/
theorem esAfin_of_le {L : Afin K} {X : Lin K} (h : afinALin L ≤ X) : EsAfin X.1 := by
  obtain ⟨f, hf, h0⟩ := L.2.2
  exact ⟨X.2, f, h hf, h0⟩

/-- Todo objeto de `Lin K` sobre un objeto de `DosH K` es objeto de `DosH K`. -/
theorem esDosH_of_le {L : DosH K} {X : Lin K} (h : dosHALin L ≤ X) : EsDosH X.1 := by
  obtain ⟨f, hf, h0, h1⟩ := L.2.2
  exact ⟨X.2, f, h hf, h0, h1⟩

/-- **`Arriba L` en `Afin K` es `Arriba L` en `Lin K`** (isomorfismo de orden). -/
def arribaAfin (L : Afin K) : Set.Ici L ≃o Set.Ici (afinALin L) where
  toFun X := ⟨⟨X.1.1, X.1.2.1⟩, X.2⟩
  invFun Y := ⟨⟨Y.1.1, esAfin_of_le Y.2⟩, Y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- **`Arriba L` en `DosH K` es `Arriba L` en `Lin K`** (isomorfismo de orden). -/
def arribaDosH (L : DosH K) : Set.Ici L ≃o Set.Ici (dosHALin L) where
  toFun X := ⟨⟨X.1.1, X.1.2.1⟩, X.2⟩
  invFun Y := ⟨⟨Y.1.1, esDosH_of_le Y.2⟩, Y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- En `Afin K`, el `m` de dos objetos con cota común es la intersección. -/
theorem glb_afin {L X Y : Afin K} (hX : L ≤ X) (hY : L ≤ Y) :
    ∃ h : EsAfin (X.1 ⊓ Y.1), IsGLB {X, Y} (⟨X.1 ⊓ Y.1, h⟩ : Afin K) := by
  have h : EsAfin (X.1 ⊓ Y.1) :=
    esAfin_of_le (L := L) (X := ⟨X.1 ⊓ Y.1, Sato.conm_inf K X.2.1 Y.2.1⟩)
      (show L.1 ≤ X.1 ⊓ Y.1 from le_inf hX hY)
  refine ⟨h, ⟨?_, ?_⟩⟩
  · intro Z hZ
    rcases hZ with hZ | hZ
    · rw [hZ]
      exact show X.1 ⊓ Y.1 ≤ X.1 from inf_le_left
    · rw [Set.mem_singleton_iff.1 hZ]
      exact show X.1 ⊓ Y.1 ≤ Y.1 from inf_le_right
  · intro Z hZ
    exact show Z.1 ≤ X.1 ⊓ Y.1 from
      le_inf (hZ (Set.mem_insert _ _)) (hZ (Set.mem_insert_of_mem _ rfl))

/-- En `DosH K`, el `m` de dos objetos con cota común es la intersección. -/
theorem glb_dosH {L X Y : DosH K} (hX : L ≤ X) (hY : L ≤ Y) :
    ∃ h : EsDosH (X.1 ⊓ Y.1), IsGLB {X, Y} (⟨X.1 ⊓ Y.1, h⟩ : DosH K) := by
  have h : EsDosH (X.1 ⊓ Y.1) :=
    esDosH_of_le (L := L) (X := ⟨X.1 ⊓ Y.1, Sato.conm_inf K X.2.1 Y.2.1⟩)
      (show L.1 ≤ X.1 ⊓ Y.1 from le_inf hX hY)
  refine ⟨h, ⟨?_, ?_⟩⟩
  · intro Z hZ
    rcases hZ with hZ | hZ
    · rw [hZ]
      exact show X.1 ⊓ Y.1 ≤ X.1 from inf_le_left
    · rw [Set.mem_singleton_iff.1 hZ]
      exact show X.1 ⊓ Y.1 ≤ Y.1 from inf_le_right
  · intro Z hZ
    exact show Z.1 ≤ X.1 ⊓ Y.1 from
      le_inf (hZ (Set.mem_insert _ _)) (hZ (Set.mem_insert_of_mem _ rfl))

/-- **En `Afin K`, sobre toda cota `L` (cualquier nivel) hay un rombo**: ningún `Arriba L` es
distributivo. -/
theorem afin_rombo_sobre (L : Afin K) : ∃ p q r : Afin K, L ≤ p ∧ L ≤ q ∧ L ≤ r ∧
    Diamante (afinALin L) (afinALin p) (afinALin q) (afinALin r) (afinALin p ⊔ afinALin q) := by
  obtain ⟨p, q, r, hp, hq, hr, hd, -⟩ := rombo_sobre (afinALin L)
  exact ⟨⟨p.1, esAfin_of_le hp.1⟩, ⟨q.1, esAfin_of_le hq.1⟩, ⟨r.1, esAfin_of_le hr.1⟩,
    hp.1, hq.1, hr.1, hd⟩

/-- **En `DosH K`, sobre toda cota `L` (cualquier nivel) hay un rombo**: ningún `Arriba L` es
distributivo. -/
theorem dosH_rombo_sobre (L : DosH K) : ∃ p q r : DosH K, L ≤ p ∧ L ≤ q ∧ L ≤ r ∧
    Diamante (dosHALin L) (dosHALin p) (dosHALin q) (dosHALin r) (dosHALin p ⊔ dosHALin q) := by
  obtain ⟨p, q, r, hp, hq, hr, hd, -⟩ := rombo_sobre (dosHALin L)
  exact ⟨⟨p.1, esDosH_of_le hp.1⟩, ⟨q.1, esDosH_of_le hq.1⟩, ⟨r.1, esDosH_of_le hr.1⟩,
    hp.1, hq.1, hr.1, hd⟩

/-- **Caracterización en `DosH K`**: los subretículos de `Arriba L` (leídos en `Lin K` por
`arribaDosH`) sin rombos son los localmente coordenados. -/
theorem caracterizacion_dosH (L : DosH K) (𝓛 : Sublattice (Lin K))
    (hL : ∀ x ∈ 𝓛, dosHALin L ≤ x) :
    ¬ TieneRombo 𝓛 ↔ ∀ s : Finset (Lin K), (∀ x ∈ s, x ∈ 𝓛) →
      ∃ P : Finset (Lin K), ∃ hP : Indep (dosHALin L) P, ∀ x ∈ s, x ∈ coord _ P hP :=
  caracterizacion_lin 𝓛 hL

/-- **Caracterización en `Afin K`.** -/
theorem caracterizacion_afin (L : Afin K) (𝓛 : Sublattice (Lin K))
    (hL : ∀ x ∈ 𝓛, afinALin L ≤ x) :
    ¬ TieneRombo 𝓛 ↔ ∀ s : Finset (Lin K), (∀ x ∈ s, x ∈ 𝓛) →
      ∃ P : Finset (Lin K), ∃ hP : Indep (afinALin L) P, ∀ x ∈ s, x ∈ coord _ P hP :=
  caracterizacion_lin 𝓛 hL

/-! ## Ejemplo en niveles negativos -/

theorem vent5 : Ventana (S K (-5)) (-5) 2 := ⟨by norm_num, le_rfl, S_mono (by norm_num)⟩

theorem mem01 : e 0 + e 1 ∈ Wd K (-5) 2 :=
  Submodule.add_mem _ (single_mem_supported K _ ⟨by norm_num, by norm_num⟩)
    (single_mem_supported K _ ⟨by norm_num, by norm_num⟩)

theorem nm01 : (e 0 + e 1 : ℤ →₀ K) ∉ S K (-5) := fun h => by
  have := apply_eq_zero_of_mem_S h (by norm_num : (-5 : ℤ) ≤ 0)
  simp [e] at this

/-- `L₀ = S₋₅ + ⟨e₀ + e₁⟩`, de nivel `−4`. -/
noncomputable def L0 : Lin K := Lin.mas (K := K) ⟨S K (-5), -5, 2, vent5⟩ vent5 mem01 nm01

theorem L0_nivel : v (L0 (K := K)) = -4 := by
  show dimRel (L0 (K := K)).1 = -4
  rw [show (L0 (K := K)).1 = S K (-5) ⊔ K ∙ (e 0 + e 1) from Lin.mas_val _ _ _ _,
    (paso vent5 mem01 nm01).2, dimRel_S]
  norm_num

theorem L0_dosH : EsDosH (L0 (K := K)).1 :=
  ⟨(L0 (K := K)).2, e 0 + e 1, Lin.mem_mas (K := K) ⟨S K (-5), -5, 2, vent5⟩ vent5 mem01 nm01, by simp [e], by simp [e]⟩

theorem L0_afin : EsAfin (L0 (K := K)).1 :=
  ⟨(L0 (K := K)).2, e 0 + e 1, Lin.mem_mas (K := K) ⟨S K (-5), -5, 2, vent5⟩ vent5 mem01 nm01, by simp [e]⟩

/-- **Ejemplo en niveles negativos.** `L₀ = S₋₅ + ⟨e₀ + e₁⟩` es objeto de `DosH K` y de
`Afin K`, de nivel `−4`. Sobre él hay tres puntos de nivel `−3` que forman un rombo con techo de
nivel `−2` (así `Arriba L₀` no es distributivo), y dos de ellos son independientes: su
subretículo coordenado `{L₀, p, q, p ⊔ q}` no tiene rombos. -/
theorem ejemplo_negativo : EsDosH (L0 (K := K)).1 ∧ EsAfin (L0 (K := K)).1 ∧
    v (L0 (K := K)) = -4 ∧ ∃ p q r : Lin K, v p = -3 ∧ v q = -3 ∧ v r = -3 ∧
      Diamante L0 p q r (p ⊔ q) ∧ v (p ⊔ q) = -2 ∧
      ∃ hP : Indep L0 {p, q}, ¬ TieneRombo (coord L0 {p, q} hP) := by
  obtain ⟨p, q, r, hp, hq, hr, hd, hT, hI⟩ := rombo_sobre (L0 (K := K))
  have h4 := L0_nivel (K := K)
  refine ⟨L0_dosH, L0_afin, h4, p, q, r, by rw [hp.2, h4]; norm_num, by rw [hq.2, h4]; norm_num,
    by rw [hr.2, h4]; norm_num, hd, by rw [hT, h4]; norm_num, hI, sin_rombo_coord _ _ hI⟩

end Resto.SinRombos
