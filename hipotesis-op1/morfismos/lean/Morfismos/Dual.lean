import Morfismos.CFuncion

/-!
# Dualidad: los morfismos que invierten el nivel

`Op 𝒞` es `𝒞` con `δ' = −δ` y `A t' B ⟺ B t A`. Es siempre una estructura de conglomerado.

* Con Ax1, Ax2 y Ax3.b, `≅` es la misma y `u` se invierte (`cong_op`, `u_op`).
* `dual_modelo_iff`: `Op 𝒞` es modelo del sistema si y solo si todo par de `𝒞` tiene `m`.
* Un antimorfismo `𝒞 → 𝒜` es un morfismo `𝒞 → Op 𝒜`; `q ↦ 1/q` es uno en `ℚ₊`.
-/

set_option linter.style.show false
set_option linter.style.numericProjections false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace Dimz.Morfismos

open Conglomerado EstructuraConglomerado

/-- El dual. -/
def Op (𝒞 : Type*) : Type _ := 𝒞

namespace Op

variable {𝒞 : Type*} [EstructuraConglomerado 𝒞]

/-- Un objeto visto en el dual. -/
def op (A : 𝒞) : Op 𝒞 := A

instance : EstructuraConglomerado (Op 𝒞) where
  δ A := -(δ (𝒞 := 𝒞) A)
  no_vacio := (no_vacio : Nonempty 𝒞)
  t A B := t (𝒞 := 𝒞) B A
  D0 A B h := by
    have := D0 (𝒞 := 𝒞) B A h
    omega
  D1 A := by
    obtain ⟨⟨B, hB, e⟩, C, hC, e'⟩ := D1 (𝒞 := 𝒞) A
    exact ⟨⟨C, by omega, e'⟩, B, by omega, e⟩
  D2 A := by
    obtain ⟨⟨B, hB, e⟩, C, hC, e'⟩ := D2 (𝒞 := 𝒞) A
    exact ⟨⟨C, by omega, e'⟩, B, by omega, e⟩

theorem delta_op (A : 𝒞) : δ (op A) = -δ A := rfl
theorem t_op (A B : 𝒞) : t (op A) (op B) ↔ t B A := Iff.rfl

/-- Si todo sucesor de `A` es sucesor de `B` (mismo nivel), `A ≅ B`. Usa Ax1, Ax2 y Ax3.b. -/
theorem cong_de_sucesores [Ax1 𝒞] [Ax2O 𝒞] (h3 : Ax3bSuc 𝒞) {A B : 𝒞} (hd : δ A = δ B)
    (h : ∀ C, t A C → t B C) : A ≅ₜ B := by
  by_contra hn
  obtain ⟨S, hS⟩ := sup_of_ax2O A B
  have h1 : δ A ≠ δ S := fun e => hn
    ((prop13c.1 ⟨e, hS.1⟩).trans (prop13c.1 ⟨by omega, hS.2.1⟩).symm)
  obtain ⟨D, hD, hAD, hDS⟩ := h3 A S
  have hBD := prop13a (h D ((prop13_nota hD).1 hAD))
  have hSD := hS.2.2 D hAD hBD
  have k1 := hSD.1
  have k2 := hS.1.1
  exact hDS (prop13b (prop13c.1 ⟨by omega, hSD⟩).symm)

theorem semicong_op [Ax1 𝒞] [Ax2O 𝒞] (h3 : Ax3bSuc 𝒞) {A B : 𝒞} (h : op A ≺ₜ op B) : A ≅ₜ B := by
  rw [semicong_iff_sin_nivel] at h
  exact cong_de_sucesores h3 (by have := h.1; rw [delta_op, delta_op] at this; omega) h.2

/-- **La congruencia del dual es la misma.** -/
theorem cong_op [Ax1 𝒞] [Ax2O 𝒞] (h3 : Ax3bSuc 𝒞) (A B : 𝒞) : op A ≅ₜ op B ↔ A ≅ₜ B := by
  constructor
  · intro h; exact semicong_op h3 ((obs2_1 _ _).1 h).1
  · intro h
    refine (cong_iff_sin_nivel _ _).2 ⟨by rw [delta_op, delta_op, h.1], fun C => ?_⟩
    have k : ∀ X Y : 𝒞, X ≅ₜ Y → ∀ C : 𝒞, t X C → t Y C := fun X Y e C hC => by
      have := D0 _ _ hC
      exact prop9a (by rw [this, e.1]) hC e.symm
    exact ⟨k A B h C, k B A h.symm C⟩

end Op

open Op

/-- Principio de inducción para `u`. -/
theorem u_ind {𝒞 : Type*} [EstructuraConglomerado 𝒞] {R : 𝒞 → 𝒞 → Prop}
    (hc : ∀ A B, A ≅ₜ B → R A B) (ht : ∀ A B, t A B → R A B)
    (htr : ∀ A B C, R A B → R B C → R A C) {A B : 𝒞} (e : A ≤ᵤ B) : R A B := by
  obtain ⟨hle, D, hD, hA, hB, hs⟩ := e
  have key : ∀ n : ℕ, δ A + n ≤ δ B → R A (D (δ A + n)) := by
    intro n
    induction n with
    | zero => intro _; simpa using hc _ _ hA.symm
    | succ n ih =>
      intro hn
      push_cast at hn ⊢
      rw [show δ A + ((n : ℤ) + 1) = δ A + n + 1 by ring]
      exact htr _ _ _ (ih (by omega)) (ht _ _ (hs (δ A + n) (by omega) (by omega)))
  have h2 := key (δ B - δ A).toNat (by omega)
  rw [show δ A + ((δ B - δ A).toNat : ℤ) = δ B by omega] at h2
  exact htr _ _ _ h2 (hc _ _ hB)

namespace Op

variable {𝒞 : Type*} [EstructuraConglomerado 𝒞]

/-- **`u` se invierte.** -/
theorem u_op [Ax1 𝒞] [Ax2O 𝒞] (h3 : Ax3bSuc 𝒞) (A B : 𝒞) : op A ≤ᵤ op B ↔ B ≤ᵤ A := by
  constructor
  · intro h
    exact u_ind (𝒞 := Op 𝒞) (R := fun X Y => U (𝒞 := 𝒞) Y X)
      (fun X Y e => prop13b ((cong_op h3 X Y).1 e).symm) (fun X Y e => prop13a (𝒞 := 𝒞) e)
      (fun X Y Z e e' => prop15c (𝒞 := 𝒞) e' e) h
  · intro h
    exact u_ind (𝒞 := 𝒞) (R := fun X Y => op Y ≤ᵤ op X)
      (fun X Y e => prop13b ((cong_op h3 Y X).2 e.symm))
      (fun X Y e => prop13a (𝒞 := Op 𝒞) (A := op Y) (B := op X) e)
      (fun X Y Z e e' => prop15c e' e) h

theorem sup_op [Ax1 𝒞] [Ax2O 𝒞] (h3 : Ax3bSuc 𝒞) (E A B : 𝒞) :
    EsSupU (op E) (op A) (op B) ↔ EsInfU E A B := by
  unfold EsSupU EsInfU
  rw [u_op h3, u_op h3]
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun h X h1 h2 => ?_, fun h X h1 h2 => ?_⟩
  · exact (u_op h3 _ _).1 (h (op X) ((u_op h3 _ _).2 h1) ((u_op h3 _ _).2 h2))
  · exact (u_op h3 E X).2 (h X ((u_op h3 A X).1 h1) ((u_op h3 B X).1 h2))

theorem inf_op [Ax1 𝒞] [Ax2O 𝒞] (h3 : Ax3bSuc 𝒞) (E A B : 𝒞) :
    EsInfU (op E) (op A) (op B) ↔ EsSupU E A B := by
  unfold EsSupU EsInfU
  rw [u_op h3, u_op h3]
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun h X h1 h2 => ?_, fun h X h1 h2 => ?_⟩
  · exact (u_op h3 _ _).1 (h (op X) ((u_op h3 _ _).2 h1) ((u_op h3 _ _).2 h2))
  · exact (u_op h3 X E).2 (h X ((u_op h3 X A).1 h1) ((u_op h3 X B).1 h2))

/-- En el dual todo par tiene `m`: es la cota superior común de `𝒞`. -/
theorem mExiste_op [Ax1 𝒞] [Ax2O 𝒞] (h3 : Ax3bSuc 𝒞) (A B : 𝒞) : mExiste (op A) (op B) := by
  obtain ⟨E, hE⟩ := sup_of_ax2O A B
  have := (inf_op h3 E A B).2 hE
  exact prop22c this.1 this.2.1

/-- **El dual de un modelo es modelo si y solo si todo par tiene `m`.** Ax1, Ax3, Ax4 y Ax5 pasan
siempre; el único que puede fallar es Ax2. -/
theorem dual_modelo [Ax1 𝒞] [Ax2O 𝒞] [ModularO 𝒞] (h3a : Ax3aPred 𝒞) (h3b : Ax3bSuc 𝒞) :
    Ax1 (Op 𝒞) ∧ Ax3aPred (Op 𝒞) ∧ Ax3bSuc (Op 𝒞) ∧ Ax5i (Op 𝒞) ∧
      (Ax2O (Op 𝒞) ↔ ∀ A B : 𝒞, mExiste A B) ∧
      ((∀ A B : 𝒞, mExiste A B) → Ax2O (Op 𝒞) ∧ ModularO (Op 𝒞)) := by
  have hm := mExiste_op (𝒞 := 𝒞) h3b
  have hd : (∀ A B : 𝒞, mExiste A B) → Ax2O (Op 𝒞) := fun h => by
    refine ax2O_of (fun A B => ?_) (fun A B _ => ?_)
    · obtain ⟨I, hI⟩ := inf_of_ax2O (h A B)
      exact ⟨op I, (sup_op h3b I A B).2 hI⟩
    · obtain ⟨E, hE⟩ := sup_of_ax2O (𝒞 := 𝒞) A B
      exact ⟨op E, (inf_op h3b E A B).2 hE⟩
  refine ⟨⟨fun A B C _ _ h1 h2 => ?_⟩, fun A B => ?_, fun A B => ?_, fun A B hn => absurd (hm A B) hn,
    ⟨fun h A B => ?_, hd⟩, fun h => ⟨hd h, ?_⟩⟩
  · exact (semicong_op h3b (A := A) (B := B) h2).symm.t_izq (𝒞 := 𝒞) h1
  · obtain ⟨C, h1, h2, h3⟩ := h3b (B : 𝒞) A
    exact ⟨op C, by rw [delta_op, show δ B = -δ (𝒞 := 𝒞) B from rfl]; omega,
      (u_op h3b C B).2 h2, fun e => h3 ((u_op h3b A C).1 e)⟩
  · obtain ⟨C, h1, h2, h3⟩ := h3a (B : 𝒞) A
    exact ⟨op C, by rw [delta_op, show δ A = -δ (𝒞 := 𝒞) A from rfl]; omega,
      (u_op h3b A C).2 h2, fun e => h3 ((u_op h3b C B).1 e)⟩
  · obtain ⟨X, hX⟩ := h.cota (op A) (op B)
    obtain ⟨k1, k2⟩ := mem_orbSup2.1 hX
    exact prop22c ((u_op h3b A X).1 k1) ((u_op h3b B X).1 k2)
  · have := hd h
    refine modularO_of (fun A B E I hE hI => ?_) sup_of_ax2O (fun A B hex => inf_of_ax2O hex)
    have := modularO_of_sup_inf (𝒞 := 𝒞) ((inf_op h3b I A B).1 hI) ((sup_op h3b E A B).1 hE)
    show -δ (𝒞 := 𝒞) E + -δ (𝒞 := 𝒞) I = -δ (𝒞 := 𝒞) A + -δ (𝒞 := 𝒞) B
    omega

end Op

/-- En `Uve × ℤ^(ℕ)` los sucesores determinan el objeto. -/
theorem uve_u_de_sucesores (Y X : MUve) (h : ∀ C : MUve, t X C → t Y C) : Y ≤ᵤ X := by
  have hs : ∀ i : ℕ, t X ((X.1, X.2 + LibreN.e i) : MUve) := fun i =>
    (OrdenGrad.t_iff _ _).2 ⟨Prod.le_def.2 ⟨le_rfl, LibreN.le_add_e _ _⟩, by
      rw [Producto.r_eq, Producto.r_eq, LibreN.deg_add_e]; ring⟩
  have l0 := Prod.le_def.1 ((OrdenGrad.t_iff (P := MUve) Y _).1 (h _ (hs 0))).1
  have l1 := Prod.le_def.1 ((OrdenGrad.t_iff (P := MUve) Y _).1 (h _ (hs 1))).1
  refine (OrdenGrad.u_iff (P := MUve) Y X).2 (Prod.le_def.2 ⟨l0.1, Finsupp.le_def.2 fun j => ?_⟩)
  have a := Finsupp.le_def.1 l0.2 j
  have b := Finsupp.le_def.1 l1.2 j
  simp only [LibreN.e, Finsupp.add_apply, LibreN.single_ap] at a b
  by_cases hj : j = 0
  · subst hj; simpa using b
  · simp only [hj, if_false] at a; simpa using a

/-- `LibreP` (como `Uve × ℤ^(ℕ)`) no tiene dual en el sistema: falla Ax2. -/
theorem uve_sin_dual : ¬ Ax2O (Op MUve) := fun h => by
  obtain ⟨X, hX⟩ := h.cota (op (Uve.el 0, 0)) (op (Uve.el 1, 0))
  obtain ⟨k1, k2⟩ := mem_orbSup2.1 hX
  have key : ∀ A B : Op MUve, A ≤ᵤ B → U (𝒞 := MUve) B A := fun A B e =>
    u_ind (𝒞 := Op MUve) (R := fun X Y => U (𝒞 := MUve) Y X)
      (fun X Y e => ?_) (fun X Y e => prop13a (𝒞 := MUve) e)
      (fun X Y Z e e' => prop15c (𝒞 := MUve) e' e) e
  · exact uve_encaja.2.1 (prop22c (key _ _ k1) (key _ _ k2))
  · exact uve_u_de_sucesores Y X fun C h => ((cong_iff_sin_nivel X Y).1 e).2 C |>.1 h

/-! ## Traslaciones, inversión y potencias en `ℚ₊` -/

theorem ax3_Qpos : Ax3aPred Qpos ∧ Ax3bSuc Qpos := by
  have : Ax3Orden Qpos := (ax3_iff_orden (𝒞 := Qpos)).1 inferInstance
  have h := (ax3Orden_iff Qpos).1 this
  constructor
  · exact pred_de_uno fun A B h1 h2 => h.1 A B h1 h2 _ (by omega)
  · exact suc_de_uno fun A B h1 h2 => h.2 A B h1 h2 _ (by omega)

/-- Multiplicar por el número de exponentes `w`: isomorfismo que traslada el nivel en `δ(w)`. -/
noncomputable def trasl (w : ℕ →₀ ℤ) (A : Qpos) : Qpos := ⟨A.v + w, ()⟩

theorem trasl_iso (w : ℕ →₀ ℤ) : Encaje (trasl w) (Libre.deg w) ∧ CSobre (trasl w) := by
  refine ⟨⟨fun A B => ?_, fun A => map_add Libre.deg _ _⟩, fun X => ⟨⟨X.v - w, ()⟩, ?_⟩⟩
  · rw [Libre.u_iff, Libre.u_iff]; exact (add_le_add_iff_right w).symm
  · exact Libre.cong_iff.2 (sub_add_cancel X.v w)

/-- `q ↦ 1/q`. -/
noncomputable def inv (A : Qpos) : Op Qpos := op ⟨-A.v, ()⟩

/-- **`q ↦ 1/q` es un isomorfismo de `ℚ₊` en su dual**: invierte `t`, cambia `δ` por `−δ`. -/
theorem inv_iso : EsT inv ∧ EsPdim inv ∧ Function.Bijective inv := by
  refine ⟨fun A B e => ?_, fun A => ?_, ⟨fun A B e => ?_, fun X => ⟨⟨-(X : Qpos).v, ()⟩, ?_⟩⟩⟩
  · obtain ⟨i, hi⟩ := (Libre.t_iff A B).1 e
    refine (Libre.t_iff (⟨-B.v, ()⟩ : Qpos) ⟨-A.v, ()⟩).2 ⟨i, ?_⟩
    show -A.v = -B.v + _
    rw [hi]; simp
  · show -Libre.deg (-A.v) = Libre.deg A.v
    rw [map_neg, neg_neg]
  · have : -A.v = -B.v := congrArg (fun z : Op Qpos => (show Qpos from z).v) e
    exact Libre.ext (neg_injective this) rfl
  · exact Libre.ext (neg_neg _) rfl

/-- `q ↦ q^k`. -/
noncomputable def pot (k : ℤ) (A : Qpos) : Qpos := ⟨k • A.v, ()⟩

/-- **Las potencias `q ↦ q^k`, `k ≥ 1`**, conservan y reflejan `u`, `≅`, llevan supremos en supremos e
ínfimos en ínfimos, y multiplican el nivel por `k`; para `k ≥ 2` no son relaciones-T. -/
theorem pot_reticular {k : ℤ} (hk : 0 < k) :
    (∀ A B, A ≤ᵤ B ↔ pot k A ≤ᵤ pot k B) ∧ (∀ A, δ (pot k A) = k * δ A) ∧
    (∀ A B, pot k ⟨A.v ⊔ B.v, ()⟩ = ⟨(pot k A).v ⊔ (pot k B).v, ()⟩) ∧
    (∀ A B, pot k ⟨A.v ⊓ B.v, ()⟩ = ⟨(pot k A).v ⊓ (pot k B).v, ()⟩) ∧ (2 ≤ k → ¬ EsT (pot k)) := by
  refine ⟨fun A B => ?_, fun A => ?_, fun A B => ?_, fun A B => ?_, fun h2 h => ?_⟩
  · rw [Libre.u_iff, Libre.u_iff, Finsupp.le_def, Finsupp.le_def]
    refine forall_congr' fun i => ?_
    show _ ↔ (k • A.v) i ≤ (k • B.v) i
    simp only [Finsupp.smul_apply, smul_eq_mul]
    exact (mul_le_mul_iff_right₀ hk).symm
  · show Libre.deg (k • A.v) = k * Libre.deg A.v
    rw [map_zsmul, smul_eq_mul]
  · refine Libre.ext (Finsupp.ext fun i => ?_) rfl
    show (k • (A.v ⊔ B.v)) i = ((k • A.v) ⊔ (k • B.v)) i
    simp only [Finsupp.smul_apply, Finsupp.sup_apply, smul_eq_mul]
    exact mul_max_of_nonneg _ _ hk.le
  · refine Libre.ext (Finsupp.ext fun i => ?_) rfl
    show (k • (A.v ⊓ B.v)) i = ((k • A.v) ⊓ (k • B.v)) i
    simp only [Finsupp.smul_apply, Finsupp.inf_apply, smul_eq_mul]
    exact mul_min_of_nonneg _ _ hk.le
  · have e : t (⟨0, ()⟩ : Qpos) ⟨Finsupp.single 0 1, ()⟩ := ⟨0, by simp⟩
    have := D0 _ _ (h _ _ e)
    have a : δ (pot k (⟨Finsupp.single 0 1, ()⟩ : Qpos)) = k := by
      show Libre.deg (k • Finsupp.single 0 1) = k
      rw [map_zsmul, Libre.deg_single]; simp
    have b : δ (pot k (⟨0, ()⟩ : Qpos)) = 0 := by
      show Libre.deg (k • 0) = 0
      simp
    omega

end Dimz.Morfismos
