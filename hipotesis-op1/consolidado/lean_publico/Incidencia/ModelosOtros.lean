import Incidencia.Ideal
import FondosInternos.Witt

/-!
# El ínfimo ideal en LibreP y en `W₂₂ × Lin ℚ`

* `representa_libreP`: en LibreP toda familia finita tiene representante.
* `witt_no_unico`: en `W₂₂ × Lin ℚ`, que cumple el sistema completo, un par `{A, B}` tiene dos
  representantes con `μ` distinto, en todo nivel. Sin envolvente modular el valor no está definido
  por los objetos.
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false
set_option linter.deprecated false

namespace Dimz
namespace Incidencia

open Conglomerado EstructuraConglomerado

/-! ## LibreP -/

section

open LibreP

/-- En LibreP toda familia finita tiene representante, con su `μ` el grado del mínimo coordenada a
coordenada. -/
theorem representa_libreP {ι : Type*} [Fintype ι] [Nonempty ι] (A : ι → LibreP) :
    ∃ X Y : LibreP, Representa A X Y ∧
      infimoIdeal X Y = degP (Finset.univ.inf' Finset.univ_nonempty fun i => (A i).v) := by
  set M : ℕ →₀ ℤ := Finset.univ.inf' Finset.univ_nonempty fun i => (A i).v with hM
  have hle : ∀ i, M ≤ (A i).v := fun i => Finset.inf'_le (fun i => (A i).v) (Finset.mem_univ i)
  have hat : ∀ j, ∃ i, (A i).v j = M j := by
    intro j
    by_contra hc
    push Not at hc
    have hlt : ∀ i, M + Finsupp.single j 1 ≤ (A i).v := fun i =>
      le_add_single (hle i) (lt_of_le_of_ne (Finsupp.le_def.1 (hle i) j) (hc i).symm)
    have := Finsupp.le_def.1 (Finset.le_inf' Finset.univ_nonempty (fun i => (A i).v)
      fun i _ => hlt i) j
    rw [← hM] at this
    simp at this
  have h0 : 0 ≤ M 0 ∧ M 0 ≤ 1 := by
    obtain ⟨i, hi⟩ := hat 0
    have := (A i).ok; unfold okP at this; omega
  have h1 : 0 ≤ M 1 ∧ M 1 ≤ 1 := by
    obtain ⟨i, hi⟩ := hat 1
    have := (A i).ok; unfold okP at this; omega
  let X : LibreP := ⟨M + Finsupp.single 0 (1 - M 0), by
    unfold okP; simp; omega⟩
  let Y : LibreP := ⟨M + Finsupp.single 1 (1 - M 1), by
    unfold okP; simp; omega⟩
  have X0 : X.v 0 = 1 := by simp [X]
  have Y1 : Y.v 1 = 1 := by simp [Y]
  have Xj : ∀ j, j ≠ 0 → X.v j = M j := fun j hj => by simp [X, hj]
  have Yj : ∀ j, j ≠ 1 → Y.v j = M j := fun j hj => by simp [Y, hj]
  have cotaZ : ∀ (Z : LibreP) (j : ℕ), j ≤ 1 → Z.v j ≤ 1 := fun Z j hj => by
    have := Z.ok; unfold okP at this
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hj with rfl | rfl <;> omega
  have hinf : X.v ⊓ Y.v = M := by
    ext j
    rw [infAp]
    by_cases hj : j = 0
    · subst hj; rw [X0, Yj 0 (by omega)]; omega
    · by_cases hj' : j = 1
      · subst hj'; rw [Y1, Xj 1 (by omega)]; omega
      · rw [Xj j hj, Yj j hj', min_self]
  refine ⟨X, Y, ⟨fun Z hZ => ?_, fun Z hZ => ?_, fun i Z hX hY => ?_⟩, ?_⟩
  · rw [LibreP.u_iff, Finsupp.le_def]
    intro j
    by_cases hj : j = 0
    · subst hj; rw [X0]; exact cotaZ Z 0 (by omega)
    · obtain ⟨i, hi⟩ := hat j
      have := Finsupp.le_def.1 ((LibreP.u_iff _ _).1 (hZ i)) j
      rw [arriba_eq, supAp, Xj j hj, hi, max_self] at this
      rw [Xj j hj]; exact this
  · rw [LibreP.u_iff, Finsupp.le_def]
    intro j
    by_cases hj : j = 1
    · subst hj; rw [Y1]; exact cotaZ Z 1 (by omega)
    · obtain ⟨i, hi⟩ := hat j
      have := Finsupp.le_def.1 ((LibreP.u_iff _ _).1 (hZ i)) j
      rw [arriba_eq, supAp, Yj j hj, hi, max_self] at this
      rw [Yj j hj]; exact this
  · have h := le_inf ((LibreP.u_iff _ _).1 hX) ((LibreP.u_iff _ _).1 hY)
    rw [arriba_eq, arriba_eq] at h
    rw [LibreP.u_iff, Finsupp.le_def]
    intro j
    have h := Finsupp.le_def.1 h j
    have hm := DFunLike.congr_fun hinf j
    have hl := Finsupp.le_def.1 (hle i) j
    rw [infAp] at hm
    rw [infAp, supAp, supAp] at h
    omega
  · rw [mu_env envolventeLibreP]
    show degP (X.v ⊓ Y.v) = _
    rw [hinf]

end

/-! ## `W₂₂ × Lin ℚ` -/

section Witt

open SinEnvolvente SinEnvolvente.Witt GeoBloques RedGraduada

/-- Dos planos distintos por la recta `l` se cortan justo en `l`. -/
theorem corte_planos {l a b z : G.Fl} (hl : rk l.1 = 2) (ha : rk (l ⊔ a).1 = 3)
    (hb : rk (l ⊔ b).1 = 3) (hne : l ⊔ a ≠ l ⊔ b) (h1 : z ≤ l ⊔ a) (h2 : z ≤ l ⊔ b) : z ≤ l := by
  obtain ⟨ua, ta⟩ := rk_tres_inv ha
  obtain ⟨ub, tb⟩ := rk_tres_inv hb
  have Ba := B_de_flat G (l ⊔ a).2 ua ta
  have Bb := B_de_flat G (l ⊔ b).2 ub tb
  have hnt : ¬ SinEnvolvente.Tres ((l ⊔ a).1 ∩ (l ⊔ b).1) := fun h =>
    hne (Subtype.ext (B_eq G Ba Bb h))
  have hs : l.1 ⊆ (l ⊔ a).1 ∩ (l ⊔ b).1 :=
    Set.subset_inter (le_sup_left (a := l) (b := a)) (le_sup_left (a := l) (b := b))
  have := eq_de_dos hs hnt (rk_dos_inv hl).2
  rw [le_iff, this]
  exact Set.subset_inter h1 h2

/-- **Sin envolvente modular el ínfimo ideal no está definido por los objetos.** En
`W₂₂ × Lin ℚ`, para todo `n`, hay un par `{A, B}` con `μ(A,B) = n` y otro representante `(X, Y)`
del mismo par con `μ(X,Y) = n − 1`. -/
theorem witt_no_unico (n : ℤ) : ∃ A B X Y : M, Representa ![A, B] A B ∧ Representa ![A, B] X Y ∧
    infimoIdeal A B = n ∧ infimoIdeal X Y = n - 1 := by
  obtain ⟨e, he⟩ := existe_nivel (Q := Sato.Lin ℚ) (n - 1)
  have rp : rk (lin 0 1).1 = 2 := rk_lin (by decide)
  have rq : rk (lin 2 5).1 = 2 := rk_lin (by decide)
  have rs : rk (lin 3 21).1 = 2 := rk_lin (by decide)
  have rt : rk (lin 4 9).1 = 2 := rk_lin (by decide)
  have ps : rk (lin 0 1 ⊔ lin 3 21).1 = 3 := by rw [sup_comm]; exact sp
  have qs : rk (lin 2 5 ⊔ lin 3 21).1 = 3 := by rw [sup_comm]; exact sq
  have pt' : rk (lin 0 1 ⊔ lin 4 9).1 = 3 := by rw [sup_comm]; exact tp
  have qt : rk (lin 2 5 ⊔ lin 4 9).1 = 3 := by rw [sup_comm]; exact tq
  -- planos distintos
  have n1 : ∀ s : G.Fl, rk (s ⊔ lin 0 1).1 = 3 → ¬ s ≤ lin 0 1 ⊔ lin 2 5 →
      s ⊔ lin 0 1 ≠ s ⊔ lin 2 5 := by
    intro s hs hn he
    have hle : lin 0 1 ⊔ lin 2 5 ≤ s ⊔ lin 0 1 :=
      sup_le le_sup_right (he ▸ le_sup_right)
    have := eq_de_rk' hle (by rw [pq, hs])
    exact hn (this ▸ le_sup_left)
  have n2 : ∀ p : G.Fl, rk (p ⊔ lin 3 21).1 = 3 → p ⊔ lin 3 21 ≠ p ⊔ lin 4 9 := by
    intro p hp he
    have hle : lin 3 21 ⊔ lin 4 9 ≤ p ⊔ lin 3 21 := sup_le le_sup_right (he ▸ le_sup_right)
    have := rk_mono (le_iff.1 hle)
    rw [st, hp] at this
    omega
  have sup' : ∀ a b : G.Fl, ((a, e) : M) ⇧ (b, e) = (a ⊔ b, e) := fun a b => by
    rw [arriba_eq']; exact Prod.ext rfl (sup_idem _)
  have niv : ∀ a b : G.Fl, infimoIdeal ((a, e) : M) (b, e) =
      rk a.1 + rk b.1 - rk (a ⊔ b).1 + (n - 1) := fun a b => by
    have h := MValO_formula_mu ((a, e) : M) (b, e)
    rw [← (arriba_specO _ _).1, sup'] at h
    have d : ∀ c : G.Fl, δ ((c, e) : M) = rk c.1 + (n - 1) := fun c => by
      show rk c.1 + RedModular.δr e = _
      rw [he]
    rw [d, d, d] at h
    omega
  refine ⟨(lin 0 1, e), (lin 2 5, e), (lin 3 21, e), (lin 4 9, e), representa_par _ _,
    ⟨fun Z hZ => ?_, fun Z hZ => ?_, fun i Z h1 h2 => ?_⟩, ?_, ?_⟩
  · have h0 := u_iff.1 (hZ 0)
    have h1 := u_iff.1 (hZ 1)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sup'] at h0 h1
    refine u_iff.2 ⟨corte_planos rs sp sq (n1 _ sp fuera_pq_s) ?_ ?_, h0.2⟩
    · rw [sup_comm]; exact h0.1
    · rw [sup_comm]; exact h1.1
  · have h0 := u_iff.1 (hZ 0)
    have h1 := u_iff.1 (hZ 1)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sup'] at h0 h1
    refine u_iff.2 ⟨corte_planos rt tp tq (n1 _ tp fuera_pq_t) ?_ ?_, h0.2⟩
    · rw [sup_comm]; exact h0.1
    · rw [sup_comm]; exact h1.1
  · fin_cases i
    · have h1 : Z ≤ ((lin 0 1, e) : M) ⇧ (lin 3 21, e) := u_iff.1 h1
      have h2 : Z ≤ ((lin 0 1, e) : M) ⇧ (lin 4 9, e) := u_iff.1 h2
      rw [sup'] at h1 h2
      exact u_iff.2 (show Z ≤ ((lin 0 1, e) : M) from
        ⟨corte_planos rp ps pt' (n2 _ ps) h1.1 h2.1, h1.2⟩)
    · have h1 : Z ≤ ((lin 2 5, e) : M) ⇧ (lin 3 21, e) := u_iff.1 h1
      have h2 : Z ≤ ((lin 2 5, e) : M) ⇧ (lin 4 9, e) := u_iff.1 h2
      rw [sup'] at h1 h2
      exact u_iff.2 (show Z ≤ ((lin 2 5, e) : M) from
        ⟨corte_planos rq qs qt (n2 _ qs) h1.1 h2.1, h1.2⟩)
  · rw [niv, rp, rq, pq]; ring
  · rw [niv, rs, rt, st]; ring

end Witt

end Incidencia
end Dimz
