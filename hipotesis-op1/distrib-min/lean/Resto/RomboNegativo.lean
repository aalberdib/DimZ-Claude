import Resto.Rombo
import Resto.Pivotal

/-!
# Todo vale también en niveles negativos

* `Lin K` tiene objetos de todo nivel entero (`S n` tiene nivel `n`, `nivel_S`) y un **rombo
  `M3` con piso en cualquier nivel `n`**, en particular negativo (`rombo_en`). Por eso la
  distributividad y las Props. 107–108 fallan en todo nivel (`distributividad_falla_en`), por
  ejemplo con piso de nivel `−5` (`distributividad_falla_negativo`).
* El ejemplo de pivotes en `ℤ³` trasladado a niveles negativos: `A` de nivel `−2`, `R` de
  nivel `−1` (`ejemplo_Z3_negativo`).
-/

set_option linter.unusedSectionVars false

namespace Resto

open Dimz Dimz.Sato Valuado
open Finsupp Module Dimz.Conglomerado Dimz.EstructuraConglomerado

variable {K : Type*} [Field K]

theorem nivel_S (n : ℤ) : dimRel (S K n) = n := dimRel_S n

/-- Piso de nivel `n`: la cola `S n`. -/
def pisoEn (n : ℤ) : Lin K := ⟨S K n, n, n + 2, by omega, le_rfl, S_mono (by omega)⟩

/-- Techo de nivel `n + 2`: la cola `S (n+2)`. -/
def techoEn (n : ℤ) : Lin K := ⟨S K (n + 2), n, n + 2, by omega, S_mono (by omega), le_rfl⟩

theorem ventEn (n : ℤ) : Ventana (pisoEn (K := K) n).1 n (n + 2) :=
  ⟨by omega, le_rfl, S_mono (by omega)⟩

theorem memA (n : ℤ) : e (K := K) n ∈ Wd K n (n + 2) :=
  Finsupp.single_mem_supported K _ ⟨le_rfl, by omega⟩
theorem memB (n : ℤ) : e (K := K) (n + 1) ∈ Wd K n (n + 2) :=
  Finsupp.single_mem_supported K _ ⟨by omega, by omega⟩
theorem memC (n : ℤ) : e (K := K) n + e (n + 1) ∈ Wd K n (n + 2) :=
  Submodule.add_mem _ (memA n) (memB n)

theorem coordEn (n : ℤ) {f w : ℤ →₀ K} (hf : f ∈ S K n ⊔ K ∙ w) :
    ∃ c : K, f n = c * w n ∧ f (n + 1) = c * w (n + 1) := by
  obtain ⟨s, hs, z, hz, rfl⟩ := Submodule.mem_sup.1 hf
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
  refine ⟨c, ?_, ?_⟩
  · simp [apply_eq_zero_of_mem_S hs le_rfl]
  · simp [apply_eq_zero_of_mem_S hs (by omega : n ≤ n + 1)]

theorem not_mem_Sn (n : ℤ) {f : ℤ →₀ K} (h : f n ≠ 0) : f ∉ S K n := fun hf =>
  h (apply_eq_zero_of_mem_S hf le_rfl)

theorem ne1 (n : ℤ) : n + 1 ≠ n := by omega

theorem nmA (n : ℤ) : e (K := K) n ∉ (pisoEn (K := K) n).1 := not_mem_Sn n (by simp)
theorem nmB (n : ℤ) : e (K := K) (n + 1) ∉ (pisoEn (K := K) n).1 := fun hf => by
  have := apply_eq_zero_of_mem_S hf (by omega : n ≤ n + 1); simp at this
theorem nmC (n : ℤ) : e (K := K) n + e (n + 1) ∉ (pisoEn (K := K) n).1 :=
  not_mem_Sn n (by simp)

noncomputable def xEn (n : ℤ) : Lin K := (pisoEn n).mas (ventEn n) (memA n) (nmA n)
noncomputable def yEn (n : ℤ) : Lin K := (pisoEn n).mas (ventEn n) (memB n) (nmB n)
noncomputable def zEn (n : ℤ) : Lin K := (pisoEn n).mas (ventEn n) (memC n) (nmC n)

/-- **Rombo `M3` de `Lin K` con piso en cualquier nivel `n` (negativo incluido).** -/
theorem rombo_en (n : ℤ) :
    Rombo (pisoEn (K := K) n) (xEn n) (yEn n) (zEn n) (techoEn n) ∧ δ (pisoEn (K := K) n) = n := by
  have hA : δ (pisoEn (K := K) n) = n := dimRel_S n
  have hB : δ (techoEn (K := K) n) = n + 2 := dimRel_S (n + 2)
  have hX : δ (xEn (K := K) n) = n + 1 := (Lin.mas_dim _ _ _ _).trans (congrArg (· + 1) hA)
  have hY : δ (yEn (K := K) n) = n + 1 := (Lin.mas_dim _ _ _ _).trans (congrArg (· + 1) hA)
  have hZ : δ (zEn (K := K) n) = n + 1 := (Lin.mas_dim _ _ _ _).trans (congrArg (· + 1) hA)
  have hPT : pisoEn (K := K) n ≤ techoEn n := show S K n ≤ S K (n + 2) from S_mono (by omega)
  have inT : ∀ {x : ℤ →₀ K}, x ∈ Wd K n (n + 2) → x ∈ (techoEn (K := K) n).1 :=
    fun hx => Wd_le_S n (n + 2) hx
  have mX : e (K := K) n ∈ (xEn (K := K) n).1 := Lin.mem_mas _ _ _ _
  have mY : e (K := K) (n + 1) ∈ (yEn (K := K) n).1 := Lin.mem_mas _ _ _ _
  have mZ : e (K := K) n + e (n + 1) ∈ (zEn (K := K) n).1 := Lin.mem_mas _ _ _ _
  have h1 := ne1 n
  refine ⟨⟨Lin.le_mas _ _ _ _, Lin.le_mas _ _ _ _, Lin.le_mas _ _ _ _,
    Lin.mas_le _ _ _ _ _ hPT (inT (memA n)), Lin.mas_le _ _ _ _ _ hPT (inT (memB n)),
    Lin.mas_le _ _ _ _ _ hPT (inT (memC n)), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hA⟩
  · show Dimz.RedModular.δr _ = Dimz.RedModular.δr _ + 1
    have a1 : Dimz.RedModular.δr (pisoEn (K := K) n) = n := hA
    first | (have a2 : Dimz.RedModular.δr (xEn (K := K) n) = n + 1 := hX; omega) | (have a2 : Dimz.RedModular.δr (yEn (K := K) n) = n + 1 := hY; omega) | (have a2 : Dimz.RedModular.δr (zEn (K := K) n) = n + 1 := hZ; omega)
  · show Dimz.RedModular.δr _ = Dimz.RedModular.δr _ + 1
    have a1 : Dimz.RedModular.δr (pisoEn (K := K) n) = n := hA
    first | (have a2 : Dimz.RedModular.δr (xEn (K := K) n) = n + 1 := hX; omega) | (have a2 : Dimz.RedModular.δr (yEn (K := K) n) = n + 1 := hY; omega) | (have a2 : Dimz.RedModular.δr (zEn (K := K) n) = n + 1 := hZ; omega)
  · show Dimz.RedModular.δr _ = Dimz.RedModular.δr _ + 1
    have a1 : Dimz.RedModular.δr (pisoEn (K := K) n) = n := hA
    first | (have a2 : Dimz.RedModular.δr (xEn (K := K) n) = n + 1 := hX; omega) | (have a2 : Dimz.RedModular.δr (yEn (K := K) n) = n + 1 := hY; omega) | (have a2 : Dimz.RedModular.δr (zEn (K := K) n) = n + 1 := hZ; omega)
  · show Dimz.RedModular.δr _ = Dimz.RedModular.δr _ + 2
    have a1 : Dimz.RedModular.δr (pisoEn (K := K) n) = n := hA
    have a2 : Dimz.RedModular.δr (techoEn (K := K) n) = n + 2 := hB
    omega
  · intro h
    rw [← h] at mY
    obtain ⟨c, h0, h1'⟩ := coordEn n mY
    simp [h1] at h0 h1'
  · intro h
    rw [← h] at mZ
    obtain ⟨c, h0, h1'⟩ := coordEn n mZ
    simp [h1] at h0 h1'
  · intro h
    rw [← h] at mZ
    obtain ⟨c, h0, h1'⟩ := coordEn n mZ
    simp at h0 h1'

open Classical in
/-- **En `Lin K`, en todo nivel `n`**: `D = 1`, la distributividad falla, la Prop. 107 falla en
las dos direcciones y la Prop. 108 falla. -/
theorem distributividad_falla_en (K : Type*) [Field K] (n : ℤ) :
    let X := xEn (K := K) n; let Y := yEn (K := K) n; let Z := zEn (K := K) n
    δ (pisoEn (K := K) n) = n ∧ D X Y Z = 1 ∧ X ⊓ (Y ⊔ Z) ≠ (X ⊓ Y) ⊔ (X ⊓ Z) ∧
    (∃ (s : Finset (Lin K)) (hs : s.Nonempty), X ∉ s ∧ DistSup id X s hs ∧
      ¬ IEVale id (insert X s) (Finset.insert_nonempty _ _)) ∧
    (∃ (s : Finset (Lin K)) (hs : s.Nonempty), X ∉ s ∧ ¬ DistSup id X s hs ∧
      IEVale id (insert X s) (Finset.insert_nonempty _ _)) ∧
    (∃ (s : Finset (Lin K)) (hs : s.Nonempty), X ∉ s ∧ DistSup id X s hs ∧
      ¬ DistInf id X s hs) := by
  intro X Y Z
  obtain ⟨h, hA⟩ := rombo_en (K := K) n
  exact ⟨hA, D_rombo h, rombo_no_distrib h, prop107_ida_falla h, prop107_vuelta_falla h,
    prop108_falla h⟩

/-- Caso concreto: piso de nivel `−5`, átomos de nivel `−4`, techo de nivel `−3`. -/
theorem distributividad_falla_negativo (K : Type*) [Field K] :
    δ (pisoEn (K := K) (-5)) = -5 ∧
      D (xEn (K := K) (-5)) (yEn (-5)) (zEn (-5)) = 1 :=
  ⟨(rombo_en (-5)).2, D_rombo (rombo_en (-5)).1⟩

/-- **Pivotes en niveles negativos** (`ℤ³`, valuación suma): `A = (0,-1,-1)` de nivel `−2`,
`R = (-1,0,0)` de nivel `−1`; pivote derecho `{(-1,0,-1), (-1,-1,0)}` y pivote izquierdo
`{(0,0,-1), (0,-1,0)}` (el ejemplo `ejemplo_Z3` trasladado por `(-1,-1,-1)`). -/
theorem ejemplo_Z3_negativo :
    Valuado.v ((0, -1, -1) : ℤ × ℤ × ℤ) = -2 ∧ Valuado.v ((-1, 0, 0) : ℤ × ℤ × ℤ) = -1 ∧
    ParPivotal ((0, -1, -1) : ℤ × ℤ × ℤ) (-1, 0, 0) ∧
    ((-1, 0, -1) : ℤ × ℤ × ℤ) ∈ PivDer ((0, -1, -1) : ℤ × ℤ × ℤ) (-1, 0, 0) ∧
    ((-1, -1, 0) : ℤ × ℤ × ℤ) ∈ PivDer ((0, -1, -1) : ℤ × ℤ × ℤ) (-1, 0, 0) ∧
    ((0, 0, -1) : ℤ × ℤ × ℤ) ∈ PivIzq ((0, -1, -1) : ℤ × ℤ × ℤ) (-1, 0, 0) ∧
    ((0, -1, 0) : ℤ × ℤ × ℤ) ∈ PivIzq ((0, -1, -1) : ℤ × ℤ × ℤ) (-1, 0, 0) := by
  simp only [ParPivotal, PivDer, PivIzq, Set.mem_ofPred_eq]
  decide

end Resto
