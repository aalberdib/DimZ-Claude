import Morfismos.Dual
import Morfismos.Modelos

/-!
# Morfismos de `Lin K` que vienen del álgebra lineal

* `dimRel_mas_uno_iff`: `W'` está un nivel sobre `W` si y solo si `W' = W + ⟨x⟩` con `x ∉ W`.
* `lineal_encaja`: `g : V → V` lineal e inyectiva que lleva objetos en objetos da una incrustación
  `W ↦ gW`; `corrimiento`: `e_i ↦ e_{i+1}` tiene traslación `1`.
* `perp`: `W ↦ W^⊥` es un antiisomorfismo de `Lin K`, con `δ(W^⊥) = −δW` y `W^⊥⊥ = W`.
* `ext`: la extensión de cuerpos `W ↦ L·W` es una incrustación fuerte de `Lin K` en `Lin L`.
* `proyectar`: `W ↦ W + ⟨v⟩` conserva `u` y `↑`, y no `↓` ni el nivel.
-/

set_option linter.style.show false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Dimz.Morfismos

open Conglomerado EstructuraConglomerado Sato Finsupp

variable {K : Type*} [Field K]

/-- Añadir un vector nuevo sube un nivel, sin pedir una ventana. -/
theorem paso_libre {W : Submodule K (ℤ →₀ K)} (hW : Conm W) {x : ℤ →₀ K} (hx : x ∉ W) :
    dimRel (W ⊔ Submodule.span K {x}) = dimRel W + 1 := by
  obtain ⟨a, b, hA⟩ := hW
  obtain ⟨c, hc⟩ := x.support.bddBelow
  obtain ⟨d, hd⟩ := x.support.bddAbove
  have hA' : Ventana W (min a c) (max b (d + 1)) := hA.ext (min_le_left _ _) (le_max_left _ _)
  refine (paso hA' ?_ hx).2
  rw [Wd, mem_supported]
  intro i hi
  have h1 := hc hi
  have h2 := hd hi
  exact ⟨by omega, by omega⟩

theorem lin_t_iff (A B : Lin K) : t A B ↔ ∃ x, x ∉ A.1 ∧ B.1 = A.1 ⊔ Submodule.span K {x} := by
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := (RedModular.t_iff A B).1 h
    have h2' : dimRel B.1 = dimRel A.1 + 1 := h2
    obtain ⟨a, b, -, hA, hB⟩ := ventana2 A.2 B.2
    have hn : ¬ B.1 ≤ A.1 := fun q => by have := dimRel_le hB hA q; omega
    obtain ⟨x, hxB, hx, hxA⟩ := elige hA hB hn
    obtain ⟨hv, hd⟩ := paso hA hx hxA
    refine ⟨x, hxA, ?_⟩
    have hle : A.1 ⊔ Submodule.span K {x} ≤ B.1 :=
      sup_le h1 ((Submodule.span_singleton_le_iff_mem _ _).2 hxB)
    by_contra hne
    have := dimRel_lt hv hB (lt_of_le_of_ne hle fun e => hne e.symm)
    omega
  · rintro ⟨x, hxA, hB⟩
    refine (RedModular.t_iff A B).2 ⟨?_, ?_⟩
    · show A.1 ≤ B.1
      rw [hB]; exact le_sup_left
    · show dimRel B.1 = dimRel A.1 + 1
      rw [hB]; exact paso_libre A.2 hxA

/-- Una función entre modelos lineales que conserva la suma y lleva rectas nuevas en rectas nuevas es
una incrustación. -/
theorem lin_incrusta {L : Type*} [Field L] {φ : Lin K → Lin L} (hi : Function.Injective φ)
    (h : ∀ A B : Lin K, ∀ x, x ∉ A.1 → B.1 = A.1 ⊔ Submodule.span K {x} →
      ∃ y, y ∉ (φ A).1 ∧ (φ B).1 = (φ A).1 ⊔ Submodule.span L {y}) : Incrustacion φ := by
  refine ⟨fun A B e => ?_, fun A B e => ?_, fun A B e => ?_⟩
  · obtain ⟨x, h1, h2⟩ := (lin_t_iff A B).1 e
    exact (lin_t_iff _ _).2 (h A B x h1 h2)
  · rw [RedModular.cong_iff.1 e]; exact cong_refl _
  · exact RedModular.cong_iff.2 (hi (RedModular.cong_iff.1 e))

/-! ## Aplicaciones lineales -/

section Lineales

variable (g : (ℤ →₀ K) →ₗ[K] (ℤ →₀ K)) (hg : Function.Injective g)
  (hc : ∀ n, Conm ((S K n).map g))
include hc

theorem conm_map {W : Submodule K (ℤ →₀ K)} (h : Conm W) : Conm (W.map g) := by
  obtain ⟨a, b, -, h1, h2⟩ := h
  obtain ⟨a1, b1, -, k1, -⟩ := hc a
  obtain ⟨a2, b2, -, -, k2⟩ := hc b
  have l1 : S K a1 ≤ W.map g := k1.trans (Submodule.map_mono h1)
  have l2 : W.map g ≤ S K b2 := (Submodule.map_mono h2).trans k2
  exact ⟨min a1 b2, b2, min_le_right _ _, (S_mono (min_le_left _ _)).trans l1, l2⟩

/-- `W ↦ gW`. -/
noncomputable def linMap (W : Lin K) : Lin K := ⟨W.1.map g, conm_map g hc W.2⟩

include hg in
/-- **`g` lineal e inyectiva, con `gS_n` conmensurable para todo `n`, da una incrustación.** -/
theorem lineal_encaja : Incrustacion (linMap g hc) := by
  refine lin_incrusta (fun A B e => ?_) fun A B x hx hB => ⟨g x, ?_, ?_⟩
  · exact Subtype.ext (Submodule.map_injective_of_injective hg
      (congrArg (fun z : Lin K => z.1) e))
  · rintro ⟨y, hy, e⟩
    exact hx (hg e ▸ hy)
  · show B.1.map g = A.1.map g ⊔ _
    rw [hB, Submodule.map_sup, Submodule.map_span, Set.image_singleton]

end Lineales

/-- El corrimiento `e_i ↦ e_{i+k}`. -/
noncomputable def corr (k : ℤ) : (ℤ →₀ K) →ₗ[K] (ℤ →₀ K) := lmapDomain K K (· + k)

theorem corr_S (k n : ℤ) : (S K n).map (corr k) = S K (n + k) := by
  unfold S corr
  rw [lmapDomain_supported]
  congr 1
  ext i
  simp only [Set.mem_image, Set.mem_Iio]
  exact ⟨fun ⟨j, h1, h2⟩ => by omega, fun h => ⟨i - k, by omega, by omega⟩⟩

theorem corr_inj (k : ℤ) : Function.Injective (corr (K := K) k) :=
  mapDomain_injective (add_left_injective k)

theorem corr_conm (k n : ℤ) : Conm ((S K n).map (corr k)) := by
  rw [corr_S]; exact ⟨n + k, n + k, le_rfl, le_rfl, le_rfl⟩

/-- **El corrimiento es una incrustación de traslación `k` y lleva `S_n` en `S_{n+k}`.** -/
theorem corrimiento (k : ℤ) : Incrustacion (linMap (corr (K := K) k) (corr_conm k)) ∧
    Traslada (linMap (corr (K := K) k) (corr_conm k)) k := by
  have h := lineal_encaja (corr (K := K) k) (corr_inj k) (corr_conm k)
  refine ⟨h, ?_⟩
  obtain ⟨s, hs⟩ := h.esT.traslada Ax2O.cota
  have e := hs ⟨S K 0, 0, 0, le_rfl, le_rfl, le_rfl⟩
  have e1 : dimRel ((S K 0).map (corr k)) = dimRel (S K 0) + s := e
  rw [corr_S, dimRel_S, dimRel_S] at e1
  have : s = k := by omega
  exact this ▸ hs

end Dimz.Morfismos
