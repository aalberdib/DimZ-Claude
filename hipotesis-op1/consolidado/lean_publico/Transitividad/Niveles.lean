import Transitividad.Contraejemplo
import Dimz.Ax45
import Dimz.Ax5LibreP

/-!
# Transitividad del paralelismo: mismo nivel y niveles distintos; LibreP y `Lin K`

Dos formulaciones:

1. **Mismo nivel** (`ParaleloO`): `C ∥ D ∧ D ∥ E ⟹ C ∥ E`.
2. **Niveles distintos** (`ParaleloD`): `A ∥ B` si la dirección común llena al menor,
   `d(A,B) = mín(δA, δB)` (en el espacio afín: la dirección de uno está contenida en la del otro).
   Transitividad «en cadena» (`TransCadena`): si `δA ≤ δB ≤ δC`, `A ∥ B` y `B ∥ C`, entonces
   `A ∥ C`. En el mismo nivel coincide con la 1 (`paraleloD_iff`).

Resultados:
* `cadena_falla`: en `DosH K`, en todo nivel `k`, hay `A, B, C` de niveles `k, k+1, k+2` con
  `A ∥ B`, `B ∥ C` y `A ∦ C`. Así que tampoco la formulación 2 se deduce.
* `Lin K`: valen las dos formulaciones (`lin_transitivo`, `lin_cadena`); en todo retículo
  graduado modular `A ∥ B` (con `δA ≤ δB`) es `A ≤ B` (`paraleloD_iff_le`).
* LibreP: vale la formulación 1 (`LibreP.paralelo_transitivo`, ya probado en ax45).
-/

set_option linter.style.show false
set_option linter.deprecated false
set_option linter.style.numericProjections false
set_option linter.style.longLine false

namespace Dimz

open Conglomerado EstructuraConglomerado

namespace EstructuraConglomerado

variable {𝒞 : Type*} [EstructuraConglomerado 𝒞]

/-- **Paralelismo entre niveles cualesquiera**: la dirección común llena al menor. -/
def ParaleloD (A B : 𝒞) : Prop := dComun A B = min (δ A) (δ B)

/-- **Transitividad en cadena** (niveles crecientes). -/
def TransCadena (𝒞 : Type*) [EstructuraConglomerado 𝒞] : Prop :=
  ∀ A B C : 𝒞, δ A ≤ δ B → δ B ≤ δ C → ParaleloD A B → ParaleloD B C → ParaleloD A C

/-- **Transitividad en el mismo nivel.** -/
def TransMismoNivel (𝒞 : Type*) [EstructuraConglomerado 𝒞] : Prop :=
  ∀ C D E : 𝒞, ParaleloO C D → ParaleloO D E → ParaleloO C E

/-- En el mismo nivel, con Ax5, las dos nociones coinciden. -/
theorem paraleloD_iff [AxDireccion 𝒞] {A B : 𝒞} (h : δ A = δ B) :
    ParaleloD A B ↔ ParaleloO A B := by
  constructor
  · intro hd
    refine paraleloO_iff_ax5.2 ⟨h, ?_⟩
    rw [ParaleloD, h, min_self] at hd
    rw [hd, h]
  · intro hp
    obtain ⟨-, hd⟩ := paraleloO_iff_ax5.1 hp
    rw [ParaleloD, hd, ← h, min_self]

/-- La transitividad en cadena implica la del mismo nivel. -/
theorem mismoNivel_de_cadena [AxDireccion 𝒞] (h : TransCadena 𝒞) : TransMismoNivel 𝒞 := by
  intro C D E h1 h2
  have e1 := h1.1
  have e2 := h2.1
  exact (paraleloD_iff (e1.trans e2)).1
    (h C D E e1.le e2.le ((paraleloD_iff e1).2 h1) ((paraleloD_iff e2).2 h2))

/-- Si debajo de `B` hay una paralela `C'` a `A` y `δA ≤ δB`, entonces `A ∥ B` (niveles
distintos). -/
theorem paraleloD_de {A B C' : 𝒞} (hC' : C' ≤ᵤ B) (hP : ParaleloO A C') (hle : δ A ≤ δ B) :
    ParaleloD A B := by
  have hmem : δ A ∈ dirSet A B := ⟨A, C', prop15a A, hC', hP, rfl⟩
  unfold ParaleloD
  rw [min_eq_left hle]
  exact le_antisymm ((dComun_le ⟨_, hmem⟩).trans (min_le_left _ _))
    (le_csSup (bddAbove_dirSet A B) hmem)

/-- Si en todo par hay `m`, `∥` (mismo nivel) es `≅`, luego transitivo. -/
theorem trans_si_m_siempre (hm : ∀ A B : 𝒞, mExiste A B) : TransMismoNivel 𝒞 :=
  fun _ _ _ h1 h2 => ⟨h1.1.trans h2.1, Or.inl (prop10_cong_equivalencia.trans
    (paraleloO_con_m h1 (hm _ _)) (paraleloO_con_m h2 (hm _ _)))⟩

end EstructuraConglomerado

/-! ## En un orden graduado afín: `A ∦ C` si tienen algo debajo y `A ⊄ C` -/

namespace RedGraduada

variable {P : Type*} [SemilatticeSup P] [RedAfin P]

/-- Si `A` y `C` tienen una cota inferior común y `A ≰ C`, la dirección común está por debajo
de `δA`. -/
theorem dComun_lt {A C : P} (hE : ∃ E, E ≤ A ∧ E ≤ C) (hn : ¬ A ≤ C) : dComun A C < δ A := by
  obtain ⟨E, hEA, hEC⟩ := hE
  obtain ⟨I, hIA, hIC, hI⟩ := RedAfin.inf_cond A C E hEA hEC
  rw [AxDireccion.con_m A C (mExiste_iff.2 ⟨E, hEA, hEC⟩), mVal_eq hIA hIC hI]
  rcases (delta_le hIA).lt_or_eq with h | h
  · exact h
  · exact absurd ((eq_of_le_delta hIA h) ▸ hIC) hn

end RedGraduada

/-! ## `DosH K`: falla también la transitividad en cadena -/

namespace Sato

open Finsupp Module

variable {K : Type*} [Field K]

/-- Agregar a una base `Z` (ventana `(a, b)`) el vector `e_b` mantiene todo. -/
theorem base_mas {Z : Submodule K (ℤ →₀ K)} {a b : ℤ} (ha : a ≤ 0) (hb : 3 ≤ b)
    (hv : Ventana Z a b) (hN : Nula Z) :
    Ventana (Z ⊔ K ∙ e b) a (b + 1) ∧ Nula (Z ⊔ K ∙ e b) ∧
      dimRel (Z ⊔ K ∙ e b) = dimRel Z + 1 := by
  have hx : (e b : ℤ →₀ K) ∈ Wd K a (b + 1) := e_mem_Wd (by omega) (by omega)
  have hxZ : (e b : ℤ →₀ K) ∉ Z := fun h => single_not_mem_S _ (hv.2.2 h)
  obtain ⟨hv', hd'⟩ := paso (hv.ext le_rfl (by omega)) hx hxZ
  refine ⟨hv', ?_, hd'⟩
  intro g hg
  obtain ⟨z, hz, c, rfl⟩ := mem_sup_span hg
  obtain ⟨h0, h1, h2⟩ := hN z hz
  have n0 : (e b : ℤ →₀ K) 0 = 0 := e_ne (by omega)
  have n1 : (e b : ℤ →₀ K) 1 = 0 := e_ne (by omega)
  have n2 : (e b : ℤ →₀ K) 2 = 0 := e_ne (by omega)
  refine ⟨?_, ?_, ?_⟩ <;>
    rw [Finsupp.add_apply, Finsupp.smul_apply] <;> simp only [h0, h1, h2, n0, n1, n2, smul_zero,
      add_zero]

/-- **Falla la transitividad en cadena, en todo nivel**: hay `A, B, C` de niveles `k`, `k + 1`,
`k + 2` con `A ∥ B`, `B ∥ C` (niveles distintos) y `A ∦ C`. -/
theorem cadena_falla (k : ℤ) : ∃ A B C : DosH K, δ A = k ∧ δ B = k + 1 ∧ δ C = k + 2 ∧
    ParaleloD A B ∧ ParaleloD B C ∧ ¬ ParaleloD A C := by
  obtain ⟨Z, a, b, ha, hb, hv, hN, hd⟩ := base (K := K) (k - 2)
  obtain ⟨hv', hN', hd'⟩ := base_mas ha hb hv hN
  obtain ⟨hv'', hN'', hd''⟩ := base_mas ha (by omega) hv' hN'
  obtain ⟨A, ℓ₂, ℓ₃, R, -, hA, h2, h3, -, -, R1, R3, -, -, -, p12, -, -, -, eA, e2, e3⟩ :=
    trio ha hb hv hN
  obtain ⟨-, B, D, -, -, -, hB, hD, -, -, -, -, -, -, -, -, pBD, -, -, -, eB, eD⟩ :=
    trio ha (by omega) hv' hN'
  obtain ⟨-, -, C, -, -, -, -, hC, -, -, -, -, -, -, -, -, -, -, -, -, -, eC⟩ :=
    trio ha (by omega) hv'' hN''
  set Z' := Z ⊔ K ∙ (e b : ℤ →₀ K)
  have hZ' : Z ≤ Z' := le_sup_left
  have hZ'' : Z' ≤ Z' ⊔ K ∙ (e (b + 1) : ℤ →₀ K) := le_sup_left
  have h2B : ℓ₂ ≤ B := DosH.le_def.2 (by rw [e2, eB]; exact L2_mono hZ')
  have hDC : D ≤ C := DosH.le_def.2 (by rw [eD, eC]; exact L3_mono hZ'')
  have h3C : ℓ₃ ≤ C := DosH.le_def.2 (by rw [e3, eC]; exact L3_mono (hZ'.trans hZ''))
  rw [hd] at hA h2 h3
  rw [hd', hd] at hB hD
  rw [hd'', hd', hd] at hC
  refine ⟨A, B, C, by rw [hA]; ring, by rw [hB]; ring, by rw [hC]; ring, ?_, ?_, ?_⟩
  · exact paraleloD_de (RedGraduada.u_iff.2 h2B) p12 (by rw [hA, hB]; omega)
  · exact paraleloD_de (RedGraduada.u_iff.2 hDC) pBD (by rw [hB, hC]; omega)
  · intro hp
    have hlt := RedGraduada.dComun_lt (A := A) (C := C) ⟨R, R1, R3.trans h3C⟩ (fun hAC => by
      have hm : (e 1 : ℤ →₀ K) ∈ C.1 := DosH.le_def.1 hAC (by rw [eA]; exact e1_mem_L1 Z)
      rw [eC] at hm
      have := coord_L3 hN'' _ hm
      simp [e] at this)
    rw [hp, min_eq_left (by rw [hA, hC]; omega)] at hlt
    exact lt_irrefl _ hlt

end Sato

/-! ## `Lin K`: valen las dos formulaciones -/

namespace RedModular

variable {P : Type*} [Lattice P] [RedModular P]

/-- En un retículo graduado modular, con `δA ≤ δB`: `A ∥ B ⟺ A ≤ B`. -/
theorem paraleloD_iff_le {A B : P} (hle : δ A ≤ δ B) : ParaleloD A B ↔ A ≤ B := by
  have hd : dComun A B = δr (A ⊓ B) := by
    rw [AxDireccion.con_m A B (mExiste_siempre A B), mVal_eq]
  unfold ParaleloD
  rw [hd, min_eq_left hle]
  constructor
  · intro h
    exact inf_eq_left.1 (eq_of_le_delta inf_le_left h)
  · intro h
    rw [inf_eq_left.2 h]
    rfl

theorem cadena : TransCadena P := by
  intro A B C h1 h2 p1 p2
  have hAB := (paraleloD_iff_le h1).1 p1
  have hBC := (paraleloD_iff_le h2).1 p2
  exact (paraleloD_iff_le (h1.trans h2)).2 (hAB.trans hBC)

theorem mismo_nivel : TransMismoNivel P := trans_si_m_siempre mExiste_siempre

end RedModular

namespace Sato

variable {K : Type*} [Field K]

/-- **`Lin K`**: el paralelismo del mismo nivel es transitivo (todo par tiene `m`). -/
theorem lin_transitivo : TransMismoNivel (Lin K) := RedModular.mismo_nivel

/-- **`Lin K`**: vale la transitividad en cadena. -/
theorem lin_cadena : TransCadena (Lin K) := RedModular.cadena

end Sato

/-- **LibreP**: el paralelismo del mismo nivel es transitivo (resultado de ax45). -/
theorem libreP_transitivo : TransMismoNivel LibreP :=
  fun _ _ _ => LibreP.paralelo_transitivo

namespace LibreP

open scoped Classical in
/-- Dirección común en `LibreP`: `d(A,B) = deg(A ⊓ B) + ε`, con `ε = 0` si `A ⊓ B` es objeto
y `ε = 1` si no. -/
theorem dComun_formula (A B : LibreP) :
    dComun A B = degP (A.v ⊓ B.v) + if okP (A.v ⊓ B.v) then 0 else 1 := by
  by_cases h : okP (A.v ⊓ B.v)
  · rw [if_pos h, AxDireccion.con_m A B ((mExiste_iff A B).2 h), mVal_eq h, add_zero]
  · rw [if_neg h]
    exact (greatest_sin_m fun hm => h ((mExiste_iff A B).1 hm)).csSup_eq

/-- Condición coordenada a coordenada: `A ≤ B` fuera de las especiales, y en las especiales
`A ≤ B` o bien se reparten (`2` frente a `3`). -/
def Q (A B : LibreP) : Prop :=
  (∀ j, 2 ≤ j → A.v j ≤ B.v j) ∧
    ((A.v 0 ≤ B.v 0 ∧ A.v 1 ≤ B.v 1) ∨ (A.v 0 + B.v 0 = 1 ∧ A.v 1 + B.v 1 = 1))

/-- `I + e₀·A₀ + e₁·A₁ = A` cuando `I = A ⊓ B` vale `0` en las especiales y `A ≤ B` en las
demás. -/
theorem recompone {A B : LibreP} (h0 : (A.v ⊓ B.v) 0 = 0) (h1 : (A.v ⊓ B.v) 1 = 0)
    (hj : ∀ j, 2 ≤ j → A.v j ≤ B.v j) :
    A.v ⊓ B.v + Finsupp.single 0 (A.v 0) + Finsupp.single 1 (A.v 1) = A.v := by
  ext j
  rw [ev]
  rcases Nat.lt_or_ge j 2 with hj2 | hj2
  · interval_cases j <;> simp [h0, h1]
  · have j0 : j ≠ 0 := by omega
    have j1 : j ≠ 1 := by omega
    simp only [j0, j1, if_false, add_zero, infAp]
    exact min_eq_left (hj j hj2)

/-- **Caracterización** del paralelismo de niveles distintos en `LibreP`. -/
theorem paraleloD_iff_Q {A B : LibreP} (hle : δ A ≤ δ B) : ParaleloD A B ↔ Q A B := by
  classical
  have hA := A.ok
  have hB := B.ok
  unfold ParaleloD
  rw [dComun_formula, min_eq_left hle, delta_eq]
  constructor
  · intro hd
    by_cases h : okP (A.v ⊓ B.v)
    · rw [if_pos h, add_zero] at hd
      have e := eq_of_le_of_degP inf_le_left hd
      have hAB : A.v ≤ B.v := inf_eq_left.1 e
      exact ⟨fun j _ => Finsupp.le_def.1 hAB j,
        Or.inl ⟨Finsupp.le_def.1 hAB 0, Finsupp.le_def.1 hAB 1⟩⟩
    · rw [if_neg h] at hd
      obtain ⟨s1, s2, s3, s4⟩ := especiales_sin_m h
      unfold okP at hA hB
      have z0 : (A.v ⊓ B.v) 0 = 0 := by rw [infAp]; omega
      have z1 : (A.v ⊓ B.v) 1 = 0 := by rw [infAp]; omega
      have hw : A.v ⊓ B.v + Finsupp.single 0 (A.v 0) + Finsupp.single 1 (A.v 1) ≤ A.v := by
        rw [Finsupp.le_def]; intro j
        rw [ev, infAp]
        split_ifs <;> subst_vars <;> omega
      have e := eq_of_le_of_degP hw (by simp only [map_add, degP_single]; omega)
      refine ⟨fun j hj => ?_, Or.inr ⟨s3, s4⟩⟩
      have a := congrArg (· j) e
      simp only [ev] at a
      have j0 : j ≠ 0 := by omega
      have j1 : j ≠ 1 := by omega
      simp only [j0, j1, if_false, add_zero, infAp] at a
      omega
  · rintro ⟨hj, hs | hs⟩
    · have hAB : A.v ≤ B.v := by
        rw [Finsupp.le_def]; intro j
        rcases Nat.lt_or_ge j 2 with hj2 | hj2
        · interval_cases j
          · exact hs.1
          · exact hs.2
        · exact hj j hj2
      rw [inf_eq_left.2 hAB, if_pos A.ok, add_zero]
    · unfold okP at hA hB
      have z0 : (A.v ⊓ B.v) 0 = 0 := by rw [infAp]; omega
      have z1 : (A.v ⊓ B.v) 1 = 0 := by rw [infAp]; omega
      have hn : ¬ okP (A.v ⊓ B.v) := by unfold okP; omega
      have e := recompone z0 z1 hj
      rw [if_neg hn]
      have := congrArg degP e
      simp only [map_add, degP_single] at this
      omega

/-- **LibreP**: vale la transitividad en cadena. -/
theorem cadena : TransCadena LibreP := by
  intro A B C h1 h2 p1 p2
  obtain ⟨j1, s1⟩ := (paraleloD_iff_Q h1).1 p1
  obtain ⟨j2, s2⟩ := (paraleloD_iff_Q h2).1 p2
  refine (paraleloD_iff_Q (h1.trans h2)).2 ⟨fun j hj => (j1 j hj).trans (j2 j hj), ?_⟩
  have hA := A.ok
  have hB := B.ok
  have hC := C.ok
  unfold okP at hA hB hC
  omega

end LibreP

end Dimz
