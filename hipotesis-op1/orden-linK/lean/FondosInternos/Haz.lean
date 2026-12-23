import FondosInternos.Estrella

/-!
# En `Lin K`: los fondos no degenerados son reales, y hay un fondo ideal degenerado

`Lin K` es `LinΩ` con `Ω` = todo el espacio. Para todo cuerpo `K` y todo nivel `n ∈ ℤ`:

* `linK_no_degenerado_real`: todo fondo no degenerado de `Lin K` es real (su subespacio oculto es
  un objeto).
* `haz`: los hiperplanos `H_j = S_j + Wd(j+1, n+2)` de la cola `S_{n+2}`, con `j ≤ n + 1`,
  forman una familia de puntos; su fondo (`fondoHaz`) es **ideal** (`haz_ideal`), no tiene
  ningún subespacio conmensurable debajo de todos sus objetos (`haz_sin_oculto`) y es
  **degenerado**: todos sus puntos están en la recta `S_{n+2}` (`haz_degenerado`).

Así, la frase «`Lin K` no tiene fondos ideales» vale para los fondos no degenerados, y la
pregunta de si todo fondo ideal proviene de un subespacio oculto tiene respuesta negativa sin la
hipótesis de no degeneración.
-/

set_option linter.style.show false
set_option linter.deprecated false
set_option linter.style.longLine false
set_option linter.unusedSectionVars false

namespace Dimz

namespace Sato

open Finsupp Module Conglomerado EstructuraConglomerado

variable {K : Type*} [Field K]

instance factUniv : Fact (Set.univ : Set (ℤ →₀ K)).Nonempty := ⟨⟨0, trivial⟩⟩

variable (K) in
/-- `Lin K` como miembro de la familia `LinΩ`. -/
abbrev LinU := LinOmega K (Set.univ : Set (ℤ →₀ K))

theorem esU {W : Submodule K (ℤ →₀ K)} (h : Conm W) : EsOmega Set.univ W :=
  ⟨h, 0, W.zero_mem, trivial⟩

/-- **En `Lin K` todo fondo no degenerado es real.** -/
theorem linK_no_degenerado_real (F : Fondo (LinU K)) (hF : F.NoDegenerado) : F.Real := by
  obtain ⟨p, q, r, hp, hq, hr, hpq, hnc⟩ := hF
  by_contra h
  exact (ideal_iff_oculto F hp hq hr hpq hnc).1 h (esU (cinf p.2.1 q.2.1))

/-! ## El haz de hiperplanos de una recta -/

variable (K) in
/-- El hiperplano `H_j` de la cola `S_{n+2}`: los vectores con coordenada `j` nula. -/
noncomputable def Hj (n j : ℤ) : Submodule K (ℤ →₀ K) := S K j ⊔ Wd K (j + 1) (n + 2)

theorem vHj {n j : ℤ} (hj : j ≤ n + 1) : Ventana (Hj K n j) j (n + 2) :=
  (obj_window (by omega) (Wd_mono_left (by omega) : Wd K (j + 1) (n + 2) ≤ Wd K j (n + 2))).1

theorem dimRel_Hj {n j : ℤ} (hj : j ≤ n + 1) : dimRel (Hj K n j) = n + 1 := by
  have h := obj_window (K := K) (show j ≤ n + 2 by omega)
    (Wd_mono_left (by omega) : Wd K (j + 1) (n + 2) ≤ Wd K j (n + 2))
  unfold Hj
  rw [dimRel_eq h.1, h.2, finrank_Wd (by omega)]
  ring

theorem Hj_le {n j : ℤ} (hj : j ≤ n + 1) : Hj K n j ≤ S K (n + 2) := (vHj hj).2.2

/-- La coordenada `j` se anula en `H_j`. -/
theorem single_not_mem_Hj (n j : ℤ) : Finsupp.single j (1 : K) ∉ Hj K n j := by
  intro h
  have hle : Hj K n j ≤ supported K K (Set.Iio j ∪ Set.Ico (j + 1) (n + 2)) := by
    rw [Hj, S, Wd, supported_union]
  have h2 := hle h
  rw [mem_supported] at h2
  have hjs : j ∈ ((Finsupp.single j (1 : K)).support : Set ℤ) := by simp
  have := h2 hjs
  simp only [Set.mem_union, Set.mem_Iio, Set.mem_Ico] at this
  omega

/-- El punto `H_j` como objeto de `Lin K`. -/
noncomputable def ptoH (n j : ℤ) (hj : j ≤ n + 1) : LinU K := ⟨Hj K n j, esU ⟨j, n + 2, vHj hj⟩⟩

/-- La recta `S_{n+2}` como objeto de `Lin K`. -/
noncomputable def rectaU (n : ℤ) : LinU K := ⟨S K (n + 2), esU ⟨n + 2, n + 2, le_rfl, le_rfl, le_rfl⟩⟩

variable (K) in
/-- **El haz**: los hiperplanos `H_j` (`j ≤ n + 1`) de la recta `S_{n+2}`. -/
noncomputable def haz (n : ℤ) : FamiliaPuntos (LinU K) where
  pts := {X | ∃ j, j ≤ n + 1 ∧ X.1 = Hj K n j}
  nivel := n
  nivel_pts := by
    rintro X ⟨j, hj, hX⟩
    show dimRel X.1 = n + 1
    rw [hX, dimRel_Hj hj]
  alin := by
    rintro X Y ⟨j, hj, hX⟩ ⟨k, hk, hY⟩
    have dX : δ X = n + 1 := by show dimRel X.1 = n + 1; rw [hX, dimRel_Hj hj]
    have dY : δ Y = n + 1 := by show dimRel Y.1 = n + 1; rw [hY, dimRel_Hj hk]
    refine (alin_iff dX dY).2 ?_
    have m := dmod X.2.1 Y.2.1
    have hle : X.1 ⊔ Y.1 ≤ S K (n + 2) := sup_le (hX ▸ Hj_le hj) (hY ▸ Hj_le hk)
    have := dle (csup X.2.1 Y.2.1) ⟨n + 2, n + 2, le_rfl, le_rfl, le_rfl⟩ hle
    rw [dimRel_S] at this
    have e1 : dimRel X.1 = n + 1 := dX
    have e2 : dimRel Y.1 = n + 1 := dY
    omega

variable (K) in
/-- El fondo del haz. -/
noncomputable def fondoHaz (n : ℤ) : Fondo (LinU K) := (haz K n).fondo

/-- **Ningún subespacio conmensurable está debajo de todo el fondo del haz.** -/
theorem haz_sin_oculto (n : ℤ) :
    ¬ ∃ T : Submodule K (ℤ →₀ K), Conm T ∧ ∀ X ∈ (fondoHaz K n).sobre, T ≤ X.1 := by
  rintro ⟨T, ⟨a, b, hT⟩, hTX⟩
  set j := min a (n + 2) - 1 with hjdef
  have hj : j ≤ n + 1 := by omega
  have hX : ptoH n j hj ∈ (fondoHaz K n).sobre := ⟨ptoH n j hj, ⟨j, hj, rfl⟩, prop15a _⟩
  have hmem : Finsupp.single j (1 : K) ∈ T :=
    hT.2.1 (single_mem_supported K _ (show j ∈ Set.Iio a by simp only [Set.mem_Iio]; omega))
  exact single_not_mem_Hj (K := K) n j (hTX _ hX hmem)

/-- **El fondo del haz es ideal.** -/
theorem haz_ideal (n : ℤ) : (fondoHaz K n).Ideal := by
  rintro ⟨o, ho⟩
  exact haz_sin_oculto n ⟨o.1, o.2.1, fun X hX => u_lin.1 (ho X hX)⟩

/-- **El fondo del haz es degenerado**: todos sus puntos están en la recta `S_{n+2}`. -/
theorem haz_degenerado (n : ℤ) :
    (fondoHaz K n).Recta (rectaU n) ∧ (∀ p, (fondoHaz K n).Punto p → p ≤ᵤ rectaU n) ∧
      ¬ (fondoHaz K n).NoDegenerado := by
  have hR : (fondoHaz K n).Recta (rectaU n) := by
    refine ⟨⟨ptoH n (n + 1) le_rfl, ⟨n + 1, le_rfl, rfl⟩, u_lin.2 (Hj_le le_rfl)⟩, ?_⟩
    show dimRel (S K (n + 2)) = n + 2
    rw [dimRel_S]
  have hP : ∀ p, (fondoHaz K n).Punto p → p ≤ᵤ rectaU n := by
    intro p hp
    obtain ⟨X, ⟨j, hj, hX⟩, hXp⟩ := (FamiliaPuntos.puntos_del_fondo (haz K n)).1 hp
    have e := cong_lin.1 hXp
    exact u_lin.2 (show p.1 ≤ S K (n + 2) by rw [← e, hX]; exact Hj_le hj)
  exact ⟨hR, hP, Fondo.degenerado_de_recta _ hR hP⟩

/-- Resumen: en todo nivel `n`, `Lin K` tiene un fondo ideal, degenerado y sin subespacio oculto. -/
theorem linK_fondo_ideal_degenerado (n : ℤ) :
    ∃ F : Fondo (LinU K), F.nivel = n ∧ F.Ideal ∧ ¬ F.NoDegenerado ∧
      ¬ ∃ T : Submodule K (ℤ →₀ K), Conm T ∧ ∀ X ∈ F.sobre, T ≤ X.1 :=
  ⟨fondoHaz K n, rfl, haz_ideal n, (haz_degenerado n).2.2, haz_sin_oculto n⟩

end Sato

end Dimz
