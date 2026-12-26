import Ax3Debil.Equivalencia
import Abiertos.Minimo

/-!
# Secciones 9–14 del consolidado con el Ax3 vigente («predecesores y sucesores»)

* `ax3a_conjuntos`, `ax3b_conjuntos`: el Ax3 vigente en lenguaje de conjuntos.
* `suc_infinito`: con Ax2 y Ax3.b, los sucesores de `A` que no están debajo de `B` forman
  infinitas clases de congruencia.
* `pred_infinito`: en el sistema mínimo, los predecesores de `B` que no están encima de `A`
  forman infinitas clases de congruencia.
* `espectroM_niveles`, `espectro_m_niveles`: valores de `M(A,B)` y de `m(A,B)` con `B` en un
  nivel `z` cualquiera.

Todo vale en cualquier nivel entero, también negativo.
-/

namespace Dimz.EstructuraConglomerado

open Conglomerado

variable {𝒞 : Type*} [EstructuraConglomerado 𝒞]

/-- Predecesores de `B` en el sentido de `u`: `u_*(B)_{δB−1}`. -/
def predU (B : 𝒞) : Set 𝒞 := {C | δ C = δ B - 1 ∧ C ≤ᵤ B}

/-- Sucesores de `A` en el sentido de `u`: `u^*(A)_{δA+1}`. -/
def sucU (A : 𝒞) : Set 𝒞 := {D | δ D = δ A + 1 ∧ A ≤ᵤ D}

/-- `u^*(A)`: lo que está encima de `A`. -/
def arribaU (A : 𝒞) : Set 𝒞 := {X | A ≤ᵤ X}

/-- `u_*(B)`: lo que está debajo de `B`. -/
def abajoU (B : 𝒞) : Set 𝒞 := {X | X ≤ᵤ B}

/-- **Ax3.a en conjuntos**: `u_*(B)_{δB−1} ⊄ u^*(A)`. -/
theorem ax3a_conjuntos : Ax3aPred 𝒞 ↔ ∀ A B : 𝒞, ¬ predU B ⊆ arribaU A := by
  constructor
  · intro h A B hs
    obtain ⟨C, h1, h2, h3⟩ := h A B
    exact h3 (hs ⟨h1, h2⟩)
  · intro h A B
    by_contra hc
    push Not at hc
    exact h A B fun C hC => hc C hC.1 hC.2

/-- **Ax3.b en conjuntos**: `u^*(A)_{δA+1} ⊄ u_*(B)`. -/
theorem ax3b_conjuntos : Ax3bSuc 𝒞 ↔ ∀ A B : 𝒞, ¬ sucU A ⊆ abajoU B := by
  constructor
  · intro h A B hs
    obtain ⟨D, h1, h2, h3⟩ := h A B
    exact h3 (hs ⟨h1, h2⟩)
  · intro h A B
    by_contra hc
    push Not at hc
    exact h A B fun D hD => hc D hD.1 hD.2

/-- Con Ax2 y Ax3.b: hay infinitos sucesores de `A`, dos a dos no congruentes, que no están
debajo de `B`. No usa Ax1, Ax3.a, Ax4 ni Ax5. -/
theorem suc_infinito [Ax2O 𝒞] (h : Ax3bSuc 𝒞) (A B : 𝒞) :
    ∃ f : ℕ → 𝒞, (∀ n, f n ∈ sucU A ∧ ¬ f n ≤ᵤ B) ∧ ∀ i j, f i ≅ₜ f j → i = j := by
  choose sp hsp using fun X Y : 𝒞 => sup_of_ax2O X Y
  choose nx hnx using h A
  obtain ⟨U, hU0, hUs⟩ : ∃ U : ℕ → 𝒞, U 0 = sp A B ∧ ∀ n, U (n + 1) = sp (U n) (nx (U n)) :=
    ⟨fun n => Nat.rec (sp A B) (fun _ V => sp V (nx V)) n, rfl, fun _ => rfl⟩
  have mono1 : ∀ n, U n ≤ᵤ U (n + 1) := fun n => by rw [hUs]; exact (hsp _ _).1
  have mono : ∀ i k, U i ≤ᵤ U (i + k) := by
    intro i k
    induction k with
    | zero => exact prop15a _
    | succ k ih => exact prop15c ih (mono1 _)
  have hB : ∀ n, B ≤ᵤ U n := fun n => by
    have h0 := mono 0 n
    rw [zero_add, hU0] at h0
    exact prop15c (hsp A B).2.1 h0
  have key : ∀ i j, i < j → ¬ nx (U i) ≅ₜ nx (U j) := by
    intro i j hij hc
    have h1 : nx (U i) ≤ᵤ U (i + 1) := by rw [hUs]; exact (hsp _ _).2.1
    have h2 : U (i + 1) ≤ᵤ U j := by
      have := mono (i + 1) (j - (i + 1))
      rwa [Nat.add_sub_cancel' (by omega)] at this
    exact (hnx (U j)).2.2 (prop14a (prop15c h1 h2) hc)
  refine ⟨fun n => nx (U n), fun n => ⟨⟨(hnx (U n)).1, (hnx (U n)).2.1⟩,
    fun hb => (hnx (U n)).2.2 (prop15c hb (hB n))⟩, ?_⟩
  intro i j hc
  rcases lt_trichotomy i j with hij | hij | hij
  · exact absurd hc (key i j hij)
  · exact hij
  · exact absurd (prop10_cong_equivalencia.symm hc) (key j i hij)

/-- En todo modelo del sistema mínimo: hay infinitos predecesores de `B`, dos a dos no
congruentes, que no están encima de `A`. -/
theorem pred_infinito (h : SistemaMinimo 𝒞) (A B : 𝒞) :
    ∃ f : ℕ → 𝒞, (∀ n, f n ∈ predU B ∧ ¬ A ≤ᵤ f n) ∧ ∀ i j, f i ≅ₜ f j → i = j := by
  by_cases hAB : A ≤ᵤ B
  · obtain ⟨_, h2, h3, _, h4, h5⟩ := minimo_iff_uno.1 h
    have : Ax2O 𝒞 := ax2O_de_libre h2
    have : ModularO 𝒞 := h4
    have step : ∀ L : 𝒞, ∃ C : 𝒞, L ≤ᵤ B →
        δ C = δ B - 1 ∧ C ≤ᵤ B ∧ ¬ L ≤ᵤ C ∧ mExiste L C := by
      intro L
      by_cases hL : L ≤ᵤ B
      · obtain ⟨C, hC⟩ := pred_secante h5 h3 (δ B - δ L).toNat L B hL
          (by have := obs3_1 hL; omega)
        exact ⟨C, fun _ => hC⟩
      · exact ⟨L, fun e => absurd e hL⟩
    choose nx hnx using step
    have stepI : ∀ L : 𝒞, ∃ I : 𝒞, L ≤ᵤ B → EsInfU I L (nx L) := by
      intro L
      by_cases hL : L ≤ᵤ B
      · obtain ⟨I, hI⟩ := inf_of_ax2O (hnx L hL).2.2.2
        exact ⟨I, fun _ => hI⟩
      · exact ⟨L, fun e => absurd e hL⟩
    choose nf hnf using stepI
    obtain ⟨L, hL0, hLs⟩ : ∃ L : ℕ → 𝒞, L 0 = A ∧ ∀ n, L (n + 1) = nf (L n) :=
      ⟨fun n => Nat.rec A (fun _ V => nf V) n, rfl, fun _ => rfl⟩
    have hLB : ∀ n, L n ≤ᵤ B ∧ L n ≤ᵤ A := by
      intro n
      induction n with
      | zero => rw [hL0]; exact ⟨hAB, prop15a _⟩
      | succ n ih =>
        rw [hLs]
        have hI := hnf _ ih.1
        exact ⟨prop15c hI.1 ih.1, prop15c hI.1 ih.2⟩
    have mono : ∀ i k, L (i + k) ≤ᵤ L i := by
      intro i k
      induction k with
      | zero => exact prop15a _
      | succ k ih =>
        rw [← add_assoc, hLs]
        exact prop15c (hnf _ (hLB _).1).1 ih
    have key : ∀ i j, i < j → ¬ nx (L i) ≅ₜ nx (L j) := by
      intro i j hij hc
      have h1 : L (i + 1) ≤ᵤ nx (L i) := by rw [hLs]; exact (hnf _ (hLB i).1).2.1
      have h2 : L j ≤ᵤ L (i + 1) := by
        have := mono (i + 1) (j - (i + 1))
        rwa [Nat.add_sub_cancel' (by omega)] at this
      have h3' : L j ≤ᵤ nx (L j) := prop14b (prop15c h2 h1) hc
      exact (hnx _ (hLB j).1).2.2.1 h3'
    refine ⟨fun n => nx (L n), fun n => ?_, ?_⟩
    · obtain ⟨e1, e2, e3, -⟩ := hnx _ (hLB n).1
      exact ⟨⟨e1, e2⟩, fun hA => e3 (prop15c (hLB n).2 hA)⟩
    · intro i j hc
      rcases lt_trichotomy i j with hij | hij | hij
      · exact absurd hc (key i j hij)
      · exact hij
      · exact absurd (prop10_cong_equivalencia.symm hc) (key j i hij)
  · obtain ⟨f, hf, hinj⟩ := tInf_infinito_minimo h B
    exact ⟨f, fun n => ⟨⟨(hf n).1, prop13a (hf n).2⟩,
      fun hA => hAB (prop15c hA (prop13a (hf n).2))⟩, hinj⟩

end Dimz.EstructuraConglomerado
