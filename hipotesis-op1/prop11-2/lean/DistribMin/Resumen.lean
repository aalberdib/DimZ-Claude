import DistribMin.LibreP

/-!
# Distributividad mínima: resumen

1. **Condición mínima** (sin axioma nuevo): `D = 0` en el subretículo que genera la familia
   (`Resto.DistMinima`). Por el **recíproco de Dedekind** (`DistribMin.Dedekind`) equivale a que
   ese subretículo **no contenga rombos**; cuando `D(a,b,c) ≠ 0`, el rombo se construye a partir
   de `a, b, c` y tiene altura exactamente `2·D(a,b,c)`.
2. Vale en cualquier sistema de la opción 1, para toda familia con cota inferior común, en
   cualquier nivel (`en_opcion1`).
3. **LibreP** (con paralelas): `D ≡ 0` sobre toda cota, en todo nivel; sin cota común, cada
   ley vale donde existen los `m` (`DistribMin.LibreP`).
4. **Cuatro puntos**: el subretículo generado contiene un rombo graduado de altura 2
   (`cuatro_puntos_rombo`), aunque las cuatro ternas de la familia tengan `D = 0`.
-/

set_option linter.unusedSectionVars false

namespace Resto

open Valuado

section General

variable {α : Type*} [Lattice α] [Valuado α]

/-- **Cuatro puntos**: con las hipótesis de `cuatro_puntos`, la recta `a ⊔ b` corta a la
recta `c ⊔ d` en un punto `p` distinto de `a` y de `b`; `A, a, b, p, a ⊔ b` es un rombo
graduado dentro del subretículo generado por `a, b, c, d`. -/
theorem cuatro_puntos_rombo {A a b c d T : α} (ha : A ≤ a) (hb : A ≤ b) (hc : A ≤ c)
    (hd : A ≤ d) (va : v a = v A + 1) (vb : v b = v A + 1) (vc : v c = v A + 1)
    (vd : v d = v A + 1) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (hcd : c ≠ d) (n1 : ¬ c ≤ a ⊔ b) (n2 : ¬ d ≤ a ⊔ b) (n3 : ¬ d ≤ a ⊔ c) (n4 : ¬ d ≤ b ⊔ c)
    (haT : a ≤ T) (hbT : b ≤ T) (hcT : c ≤ T) (hdT : d ≤ T) (vT : v T = v A + 3) :
    Rombo A a b ((a ⊔ b) ⊓ (c ⊔ d)) (a ⊔ b) ∧ (a ⊔ b) ⊓ (c ⊔ d) ∈ generado {a, b, c, d} ∧
      a ⊔ b ∈ generado {a, b, c, d} ∧ A ∈ generado {a, b, c, d} := by
  obtain ⟨-, -, -, -, v4, -⟩ := cuatro_puntos ha hb hc hd va vb vc vd hab hac had hbc hbd hcd
    n1 n2 n3 n4 haT hbT hcT hdT vT
  have vab := v_sup_atomos ha hb va vb hab
  have vcd := v_sup_atomos hc hd vc vd hcd
  have vac := v_sup_atomos ha hc va vc hac
  have vbc := v_sup_atomos hb hc vb vc hbc
  set p := (a ⊔ b) ⊓ (c ⊔ d) with hp
  have hm := v_mod (a ⊔ b) (c ⊔ d)
  have e4 : a ⊔ b ⊔ (c ⊔ d) = a ⊔ b ⊔ c ⊔ d := (sup_assoc _ _ _).symm
  rw [e4, v4] at hm
  have vp : v p = v A + 1 := by linarith
  have hAp : A ≤ p := le_inf (ha.trans le_sup_left) (hc.trans le_sup_left)
  have hpab : p ≤ a ⊔ b := inf_le_left
  have hpa : a ≠ p := by
    intro e
    have hle : a ⊔ c ≤ c ⊔ d := sup_le (e ▸ inf_le_right) le_sup_left
    have := eq_of_le_v hle (by rw [vac, vcd])
    exact n3 (this ▸ le_sup_right)
  have hpb : b ≠ p := by
    intro e
    have hle : b ⊔ c ≤ c ⊔ d := sup_le (e ▸ inf_le_right) le_sup_left
    have := eq_of_le_v hle (by rw [vbc, vcd])
    exact n4 (this ▸ le_sup_right)
  have mem : ∀ x ∈ ({a, b, c, d} : Set α), x ∈ generado {a, b, c, d} := fun x hx =>
    subset_generado _ hx
  have ga := mem a (by simp)
  have gb := mem b (by simp)
  have gc := mem c (by simp)
  have gd := mem d (by simp)
  refine ⟨⟨ha, hb, hAp, le_sup_left, le_sup_right, hpab, va, vb, vp, by rw [vab], hab, hpa, hpb⟩,
    (generado _).infClosed ((generado _).supClosed ga gb) ((generado _).supClosed gc gd),
    (generado _).supClosed ga gb, ?_⟩
  rw [← inf_atomos ha hb va vb hab]
  exact (generado _).infClosed ga gb

end General

/-! ## En todo sistema de la opción 1 -/

section Sistema

open Dimz Dimz.Conglomerado Dimz.EstructuraConglomerado Hilbert.Puente

variable {𝒞 : Type*} [EstructuraConglomerado 𝒞] [Ax2O 𝒞] [Ax3O 𝒞]
  [EstructuraConglomerado.ModularO 𝒞]

/-- **Condición mínima en la opción 1**: para toda familia `s` con cota inferior común `L`
(cualquier nivel), `D = 0` en el subretículo que genera ⟺ ese subretículo no tiene rombos;
y si `D(a,b,c) ≠ 0` hay un rombo de altura `2·D` generado por `a, b, c`. -/
theorem en_opcion1 (L : ClaseO 𝒞) (s : Set (Arriba L)) :
    (DistribEn (generado s) ↔ ¬ TieneRombo (generado s)) ∧
    ∀ a b c : Arriba L, D a b c ≠ 0 →
      Diamante (dd a b c) (pr a b c) (pr b c a) (pr c a b) (ee a b c) ∧
      v (ee a b c) = v (dd a b c) + 2 * D a b c :=
  ⟨distribEn_iff_sin_rombo _, fun a b c h => ⟨rombo_de_defecto a b c h, v_ee a b c⟩⟩

end Sistema

/-! ## `Lin K`: el rombo en cualquier nivel es un rombo en el sentido general -/

section Lineal

open Dimz Dimz.Sato

/-- En `Lin K`, con piso en cualquier nivel `n` (negativo incluido), hay un rombo; por tanto
`Lin K` no cumple la condición mínima globalmente. -/
theorem lineal_tiene_rombo (K : Type*) [Field K] (n : ℤ) :
    ∃ d x y z e : Lin K, Diamante d x y z e ∧ v d = n := by
  obtain ⟨h, hn⟩ := rombo_en (K := K) n
  exact ⟨_, _, _, _, _, Diamante.of_rombo h, hn⟩

end Lineal

end Resto
