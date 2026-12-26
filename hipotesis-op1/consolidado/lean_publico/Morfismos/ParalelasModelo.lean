import Morfismos.Paralelas
import Morfismos.Lineal
import Transitividad.Modelo

/-!
# Una incrustación que no conserva `∥`: `LibreP → DosH K`

`2s ↦ ℓ₁ + C(s)`, `3s ↦ ℓ₂ + C(s)`, `6s ↦ ⟨e₀, e₁, e₂⟩ + C(s)`, con `ℓ₁ : x₂ = x₀`, `ℓ₂ : x₂ = 0`
y `C(s)` un subespacio de coordenadas con índices distintos de `0, 1, 2`. Es una incrustación
fuerte (refleja `m`), `2s ∥ 3s` para todo `s`, en todo nivel de `ℤ`, y las imágenes nunca son
paralelas: `ℓ₃ + C(s)`, con `ℓ₃ : x₂ = x₁`, está en `φ(2s) ↑ φ(3s)`, corta a `φ(2s)` y no a `φ(3s)`.
-/

set_option linter.style.show false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Dimz.Morfismos

open Conglomerado EstructuraConglomerado Sato Finsupp

variable {K : Type*} [Field K]

/-- Índices de `C(v)`, más `0, 1, 2`. -/
def Zv (v : ℕ →₀ ℤ) : Set ℤ :=
  {n | n = 0 ∨ n = 1 ∨ n = 2 ∨ (n < 0 ∧ n ∈ Tv v) ∨ (2 < n ∧ n - 3 ∈ Tv v)}

/-- El hueco que deja `m` al apartar `0, 1, 2`. -/
def rho (m : ℤ) : ℤ := if m < 0 then m else m + 3

theorem rho_ne (m : ℤ) : rho m ≠ 0 ∧ rho m ≠ 1 ∧ rho m ≠ 2 := by unfold rho; split_ifs <;> omega

theorem rho_Zv (m : ℤ) (v : ℕ →₀ ℤ) : rho m ∈ Zv v ↔ m ∈ Tv v := by
  unfold rho Zv
  by_cases h : m < 0
  · simp only [h, if_true, Set.mem_setOf_eq]
    exact ⟨by rintro (k | k | k | k | k); all_goals first | omega | exact k.2, fun k => by tauto⟩
  · simp only [h, if_false, Set.mem_setOf_eq, add_sub_cancel_right]
    refine ⟨by rintro (k | k | k | k | k); all_goals first | omega | exact k.2, fun k => ?_⟩
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, k⟩)))

theorem eq_rho {n : ℤ} (h0 : n ≠ 0) (h1 : n ≠ 1) (h2 : n ≠ 2) : ∃ m, rho m = n := by
  by_cases h : n < 0
  · exact ⟨n, by unfold rho; simp [h]⟩
  · exact ⟨n - 3, by unfold rho; rw [if_neg (by omega)]; omega⟩

/-- Vectores con índices en `Zv v` y con `P = 0`. -/
noncomputable def ob (P : (ℤ →₀ K) →ₗ[K] K) (v : ℕ →₀ ℤ) : Submodule K (ℤ →₀ K) :=
  supported K K (Zv v) ⊓ LinearMap.ker P

theorem mem_ob {P : (ℤ →₀ K) →ₗ[K] K} {v : ℕ →₀ ℤ} {x : ℤ →₀ K} :
    x ∈ ob P v ↔ (∀ n, x n ≠ 0 → n ∈ Zv v) ∧ P x = 0 := by
  rw [ob, Submodule.mem_inf, mem_supported, LinearMap.mem_ker]
  exact and_congr_left fun _ => ⟨fun h n hn => h (Finsupp.mem_support_iff.2 hn),
    fun h n hn => h n (Finsupp.mem_support_iff.1 hn)⟩

/-- `x₂ − x₀`, `x₂`, `x₂ − x₁`. -/
noncomputable def P1 : (ℤ →₀ K) →ₗ[K] K := Finsupp.lapply 2 - Finsupp.lapply 0
noncomputable def P2 : (ℤ →₀ K) →ₗ[K] K := Finsupp.lapply 2
noncomputable def P3 : (ℤ →₀ K) →ₗ[K] K := Finsupp.lapply 2 - Finsupp.lapply 1

theorem P1_ap (x : ℤ →₀ K) : P1 x = x 2 - x 0 := rfl
theorem P2_ap (x : ℤ →₀ K) : P2 x = x 2 := rfl
theorem P3_ap (x : ℤ →₀ K) : P3 x = x 2 - x 1 := rfl

theorem ob_dosH {P : (ℤ →₀ K) →ₗ[K] K} (hP : ∀ x, x 0 = 0 → x 1 = 0 → x 2 = 0 → P x = 0)
    (v : ℕ →₀ ℤ) (c : K) (hc : P (single 0 1 + single 1 1 + single 2 c) = 0) : EsDosH (ob P v) := by
  obtain ⟨a, b, h, h1, h2⟩ := Tv_ventana v
  refine ⟨⟨min a 0, max (b + 3) 3, by omega, fun x hx => ?_, fun x hx => ?_⟩, _,
    mem_ob.2 ⟨fun n hn => ?_, hc⟩, ?_, ?_⟩
  · have hx' : ∀ n, x n ≠ 0 → n < min a 0 := fun n hn =>
      (mem_supported K x).1 hx (Finsupp.mem_support_iff.2 hn)
    have hz : ∀ n, 0 ≤ n → x n = 0 := fun n hn => by
      by_contra k; have := hx' n k; omega
    refine mem_ob.2 ⟨fun n hn => ?_, hP x (hz 0 le_rfl) (hz 1 (by omega)) (hz 2 (by omega))⟩
    have := hx' n hn
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, h1 n (by omega)⟩)))
  · refine (mem_supported K x).2 fun n hn => ?_
    show n < max (b + 3) 3
    rcases (mem_ob.1 hx).1 n (Finsupp.mem_support_iff.1 hn) with k | k | k | k | k
    · omega
    · omega
    · omega
    · omega
    · have := h2 _ k.2; omega
  · by_contra k
    refine hn ?_
    have k0 : (0 : ℤ) ≠ n := fun e => k (Or.inl e.symm)
    have k1 : (1 : ℤ) ≠ n := fun e => k (Or.inr (Or.inl e.symm))
    have k2 : (2 : ℤ) ≠ n := fun e => k (Or.inr (Or.inr (Or.inl e.symm)))
    simp [k0, k1, k2]
  · simp
  · simp

/-- `ℓ₁ + C(v)`, `ℓ₂ + C(v)`, `ℓ₃ + C(v)`, `⟨e₀,e₁,e₂⟩ + C(v)`. -/
noncomputable def L1 (v : ℕ →₀ ℤ) : DosH K :=
  ⟨ob P1 v, ob_dosH (fun x h0 _ h2 => by simp [P1_ap, h0, h2]) v 1 (by simp [P1_ap])⟩
noncomputable def L2 (v : ℕ →₀ ℤ) : DosH K :=
  ⟨ob P2 v, ob_dosH (fun x _ _ h2 => by simp [P2_ap, h2]) v 0 (by simp [P2_ap])⟩
noncomputable def L3 (v : ℕ →₀ ℤ) : DosH K :=
  ⟨ob P3 v, ob_dosH (fun x _ h1 h2 => by simp [P3_ap, h1, h2]) v 1 (by simp [P3_ap])⟩
noncomputable def Lt (v : ℕ →₀ ℤ) : DosH K :=
  ⟨ob 0 v, ob_dosH (fun x _ _ _ => rfl) v 0 rfl⟩

/-- La aplicación `LibreP → DosH K`. -/
noncomputable def psi (A : MUve) : DosH K :=
  if A.1 = Uve.el 0 then L1 A.2 else if A.1 = Uve.el 1 then L2 A.2 else Lt A.2

theorem psi0 (v : ℕ →₀ ℤ) : psi (K := K) (Uve.el 0, v) = L1 v := by simp [psi]
theorem psi1 (v : ℕ →₀ ℤ) : psi (K := K) (Uve.el 1, v) = L2 v := by
  have : Uve.el 1 ≠ Uve.el 0 := by decide
  simp [psi, this]
theorem psi2 (v : ℕ →₀ ℤ) : psi (K := K) (Uve.el 2, v) = Lt v := by
  have : Uve.el 2 ≠ Uve.el 0 := by decide
  have : Uve.el 2 ≠ Uve.el 1 := by decide
  simp [psi, *]

theorem uve_casos : ∀ q : Uve, q = Uve.el 0 ∨ q = Uve.el 1 ∨ q = Uve.el 2 := by decide

/-- La forma de cada imagen: `ob P v`, con `P` que mira solo las coordenadas `0, 1, 2`. -/
theorem psi_forma (q : Uve) : ∃ P : (ℤ →₀ K) →ₗ[K] K, (∀ v, (psi (K := K) (q, v)).1 = ob P v) ∧
    ∀ x : ℤ →₀ K, x 0 = 0 → x 1 = 0 → x 2 = 0 → P x = 0 := by
  rcases uve_casos q with rfl | rfl | rfl
  · exact ⟨P1, fun v => by rw [psi0]; rfl, fun x h0 _ h2 => by simp [P1_ap, h0, h2]⟩
  · exact ⟨P2, fun v => by rw [psi1]; rfl, fun x _ _ h2 => by simp [P2_ap, h2]⟩
  · exact ⟨0, fun v => by rw [psi2]; rfl, fun x _ _ _ => rfl⟩

theorem Tv_mono {v w : ℕ →₀ ℤ} (h : v ≤ w) : Tv v ⊆ Tv w := fun n hn =>
  lt_of_lt_of_le hn (Finsupp.le_def.1 h _)

theorem Zv_mono {v w : ℕ →₀ ℤ} (h : v ≤ w) : Zv v ⊆ Zv w := by
  rintro n (k | k | k | k | k)
  · exact Or.inl k
  · exact Or.inr (Or.inl k)
  · exact Or.inr (Or.inr (Or.inl k))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨k.1, Tv_mono h k.2⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨k.1, Tv_mono h k.2⟩)))

/-- Los pasos `t` de `LibreP`: subir un exponente, o ir de `2s`, `3s` a `6s`. -/
theorem uve_t {A B : MUve} (h : t A B) : (A.1 = B.1 ∧ ∃ i, B.2 = A.2 + single i 1) ∨
    (A.2 = B.2 ∧ B.1 = Uve.el 2 ∧ (A.1 = Uve.el 0 ∨ A.1 = Uve.el 1)) := by
  obtain ⟨h1, h2⟩ := (OrdenGrad.t_iff (P := MUve) A B).1 h
  rw [Producto.r_eq, Producto.r_eq] at h2
  obtain ⟨l1, l2⟩ := Prod.le_def.1 h1
  by_cases e : A.1 = B.1
  · refine Or.inl ⟨e, ?_⟩
    rw [e] at h2
    obtain ⟨i, hi⟩ := LibreN.exists_lt_of_le_of_ne l2 fun q => by rw [q] at h2; omega
    exact ⟨i, (LibreN.eq_of_le_of_deg (LibreN.le_add_single l2 hi) (by
      rw [LibreN.deg_add_e]; omega)).symm⟩
  · have k := QGrad.mono _ _ (lt_of_le_of_ne l1 e)
    have k' := LibreN.deg_mono l2
    refine Or.inr ⟨LibreN.eq_of_le_of_deg l2 (by omega), ?_⟩
    have tab : ∀ a b : Uve, a ≤ b → a ≠ b → b = Uve.el 2 ∧ (a = Uve.el 0 ∨ a = Uve.el 1) := by decide
    exact tab _ _ l1 e

theorem dosH_t {A B : DosH K} {x : ℤ →₀ K} (h : A.1 ≤ B.1) (hx : x ∈ B.1) (hxA : x ∉ A.1)
    (hB : ∀ y ∈ B.1, ∃ c : K, y - c • x ∈ A.1) : t A B := by
  have e : B.1 = A.1 ⊔ Submodule.span K {x} := by
    refine le_antisymm (fun y hy => ?_) (sup_le h ((Submodule.span_singleton_le_iff_mem _ _).2 hx))
    obtain ⟨c, hc⟩ := hB y hy
    have := Submodule.add_mem_sup hc
      (Submodule.smul_mem _ c (Submodule.mem_span_singleton_self x))
    rwa [sub_add_cancel] at this
  refine (RedGraduada.t_iff A B).2 ⟨h, ?_⟩
  show dimRel B.1 = dimRel A.1 + 1
  rw [e]; exact paso_libre A.2.1 hxA

theorem psi_T : EsT (psi (K := K)) := by
  rintro ⟨p, v⟩ ⟨q, w⟩ e
  rcases uve_t e with ⟨h1, i, h2⟩ | ⟨h1, h2, h3⟩
  · dsimp only at h1 h2
    subst h1 h2
    obtain ⟨P, hP, h0⟩ := psi_forma (K := K) p
    have hv := Tv_mas v i
    set m := β.symm (i, v i) with hm
    have r := rho_ne m
    have hmv : m ∉ Tv v := by simp [Tv, hm]
    have hle : v ≤ v + single i 1 := LibreN.le_add_e v i
    have a : ∀ n, n ≠ rho m → (n ∈ Zv (v + single i 1) → n ∈ Zv v) := fun n hn k => by
      by_cases c0 : n = 0
      · exact Or.inl c0
      by_cases c1 : n = 1
      · exact Or.inr (Or.inl c1)
      by_cases c2 : n = 2
      · exact Or.inr (Or.inr (Or.inl c2))
      obtain ⟨m', rfl⟩ := eq_rho c0 c1 c2
      rw [rho_Zv, hv] at k
      rw [rho_Zv]
      exact k.resolve_right fun q => hn (by rw [q])
    refine dosH_t (x := single (rho m) 1) ?_ ?_ ?_ fun y hy => ⟨y (rho m), ?_⟩
    · rw [hP, hP]
      exact inf_le_inf_right _ (supported_mono (Zv_mono hle))
    · rw [hP]
      refine mem_ob.2 ⟨fun n hn => ?_, h0 _ ?_ ?_ ?_⟩
      · have : n = rho m := by by_contra k; exact hn (single_eq_of_ne k)
        rw [this, rho_Zv, hv]; exact Or.inr rfl
      · exact single_eq_of_ne r.1.symm
      · exact single_eq_of_ne r.2.1.symm
      · exact single_eq_of_ne r.2.2.symm
    · rw [hP]
      intro k
      exact hmv ((rho_Zv _ _).1 ((mem_ob.1 k).1 (rho m) (by simp)))
    · rw [hP] at hy ⊢
      obtain ⟨y1, y2⟩ := mem_ob.1 hy
      refine mem_ob.2 ⟨fun n hn => ?_, ?_⟩
      · by_cases k : n = rho m
        · subst k; simp at hn
        · refine a n k (y1 n fun q => hn ?_)
          rw [Finsupp.sub_apply, Finsupp.smul_apply, single_eq_of_ne k, q]; simp
      · rw [map_sub, y2, map_smul, h0 (single (rho m) 1) (single_eq_of_ne r.1.symm)
          (single_eq_of_ne r.2.1.symm) (single_eq_of_ne r.2.2.symm)]; simp
  · dsimp only at h1 h2 h3
    subst h1 h2
    have z2 : (2 : ℤ) ∈ Zv v := Or.inr (Or.inr (Or.inl rfl))
    have key : ∀ P : (ℤ →₀ K) →ₗ[K] K, P (single 2 1) = 1 → ∀ hP,
        t (⟨ob P v, hP⟩ : DosH K) (Lt v) := fun P h1 hP => by
      refine dosH_t (x := single 2 1) (inf_le_inf_left _ (by simp)) ?_ ?_ fun y hy => ⟨P y, ?_⟩
      · refine mem_ob.2 ⟨fun n hn => ?_, rfl⟩
        have : n = 2 := by by_contra k; exact hn (single_eq_of_ne k)
        rw [this]; exact z2
      · intro k; have := (mem_ob.1 k).2; rw [h1] at this; exact one_ne_zero this
      · refine mem_ob.2 ⟨fun n hn => ?_, by rw [map_sub, map_smul, h1]; simp⟩
        by_cases k : n = 2
        · rw [k]; exact z2
        · refine (mem_ob.1 hy).1 n fun q => hn ?_
          rw [Finsupp.sub_apply, Finsupp.smul_apply, single_eq_of_ne k, q]; simp
    rcases h3 with rfl | rfl
    · rw [psi0, psi2]; exact key P1 (by simp [P1_ap]) _
    · rw [psi1, psi2]; exact key P2 (by simp [P2_ap]) _

/-- El vector `e₀ + e₁ + c·e₂`. -/
noncomputable def vec (c : K) : ℤ →₀ K := single 0 1 + single 1 1 + single 2 c

theorem vec_ap (c : K) : vec c 0 = 1 ∧ vec c 1 = 1 ∧ vec c 2 = c := by simp [vec]

theorem vec_ob {P : (ℤ →₀ K) →ₗ[K] K} {c : K} (h : P (vec c) = 0) (v : ℕ →₀ ℤ) : vec c ∈ ob P v := by
  refine mem_ob.2 ⟨fun n hn => ?_, h⟩
  by_contra k
  refine hn ?_
  have k0 : (0 : ℤ) ≠ n := fun e => k (Or.inl e.symm)
  have k1 : (1 : ℤ) ≠ n := fun e => k (Or.inr (Or.inl e.symm))
  have k2 : (2 : ℤ) ≠ n := fun e => k (Or.inr (Or.inr (Or.inl e.symm)))
  simp [vec, k0, k1, k2]

theorem mem_L (v : ℕ →₀ ℤ) (c : K) : (vec c ∈ (psi (K := K) (Uve.el 0, v)).1 ↔ c = 1) ∧
    (vec c ∈ (psi (K := K) (Uve.el 1, v)).1 ↔ c = 0) ∧ vec c ∈ (psi (K := K) (Uve.el 2, v)).1 := by
  rw [psi0, psi1, psi2]
  obtain ⟨a0, a1, a2⟩ := vec_ap c
  refine ⟨⟨fun h => ?_, fun h => vec_ob ?_ v⟩, ⟨fun h => ?_, fun h => vec_ob ?_ v⟩, vec_ob rfl v⟩
  · have := (mem_ob.1 h).2; rw [P1_ap, a0, a2] at this; exact sub_eq_zero.1 this
  · rw [P1_ap, a0, a2, h, sub_self]
  · have := (mem_ob.1 h).2; rwa [P2_ap, a2] at this
  · rw [P2_ap, a2, h]

theorem psi_iny : Function.Injective (psi (K := K)) := by
  rintro ⟨p, v⟩ ⟨q, w⟩ e
  have hp : p = q := by
    have key : ∀ c : K, vec c ∈ (psi (K := K) (p, v)).1 ↔ vec c ∈ (psi (K := K) (q, w)).1 :=
      fun c => by rw [e]
    have k0 := key 0
    have k1 := key 1
    have h01 : (0 : K) ≠ 1 := zero_ne_one
    rcases uve_casos p with rfl | rfl | rfl <;> rcases uve_casos q with rfl | rfl | rfl <;>
      first
      | rfl
      | (exfalso; simp [mem_L, h01] at k0 k1)
  subst hp
  obtain ⟨P, hP, h0⟩ := psi_forma (K := K) p
  have key : ∀ v m, single (rho m) (1 : K) ∈ (psi (K := K) (p, v)).1 ↔ m ∈ Tv v := fun v m => by
    have r := rho_ne m
    rw [hP, ← rho_Zv]
    refine ⟨fun h => (mem_ob.1 h).1 _ (by simp), fun h => mem_ob.2 ⟨fun n hn => ?_, h0 _
      (single_eq_of_ne r.1.symm) (single_eq_of_ne r.2.1.symm) (single_eq_of_ne r.2.2.symm)⟩⟩
    have : n = rho m := by by_contra k; exact hn (single_eq_of_ne k)
    rwa [this]
  have : Tv v = Tv w := by ext m; rw [← key v m, ← key w m, e]
  rw [Tv_inj this]

/-- **`ψ` es una incrustación fuerte** (refleja `m`), con `δ(ψA) = δA + 2`. -/
theorem psi_fuerte : Incrustacion (psi (K := K)) ∧
    (∀ A B, mExiste (psi (K := K) A) (psi B) → mExiste A B) ∧ Traslada (psi (K := K)) 2 := by
  have hi : Incrustacion (psi (K := K)) := ⟨psi_T, fun A B e => by
    rw [(OrdenGrad.cong_iff A B).1 e]; exact cong_refl _, fun A B e => by
    rw [psi_iny (RedGraduada.cong_iff.1 e)]; exact cong_refl _⟩
  refine ⟨hi, ?_, ?_⟩
  · rintro ⟨p, v⟩ ⟨q, w⟩ h
    obtain ⟨E, h1, h2⟩ := RedGraduada.mExiste_iff.1 h
    obtain ⟨f, hf, f0, f1⟩ := E.2.2
    have g1 : f ∈ (psi (K := K) (p, v)).1 := h1 hf
    have g2 : f ∈ (psi (K := K) (q, w)).1 := h2 hf
    refine (Producto.mExiste_iffP _ _).2 ?_
    have no : ∀ v w, f ∈ (L1 (K := K) v).1 → ¬ f ∈ (L2 (K := K) w).1 := fun v w a b => by
      have a' := (mem_ob.1 a).2
      have b' := (mem_ob.1 b).2
      rw [P1_ap] at a'; rw [P2_ap] at b'
      rw [b', zero_sub, neg_eq_zero] at a'
      exact f0 a'
    rcases uve_casos p with rfl | rfl | rfl <;> rcases uve_casos q with rfl | rfl | rfl <;>
      first
      | (dsimp only; decide)
      | (exfalso; rw [psi0] at g1; rw [psi1] at g2; exact no _ _ g1 g2)
      | (exfalso; rw [psi1] at g1; rw [psi0] at g2; exact no _ _ g2 g1)
  · obtain ⟨s, hs⟩ := hi.esT.traslada Ax2O.cota
    have k := hs (Uve.el 2, 0)
    have e : (psi (K := K) (Uve.el 2, 0)).1 = S K 3 := by
      rw [psi2]
      show ob 0 0 = _
      rw [ob, LinearMap.ker_zero, inf_top_eq, S]
      congr 1
      ext n
      simp only [Zv, Tv_cero, Set.mem_setOf_eq, Set.mem_Iio]
      omega
    have k1 : dimRel (psi (K := K) (Uve.el 2, 0)).1 = δ ((Uve.el 2, 0) : MUve) + s := k
    rw [e, dimRel_S, Producto.delta_eqP] at k1
    have k2 : QGrad.rq (Uve.el 2) = 1 := by decide
    simp only [k2, map_zero] at k1
    have : s = 2 := by omega
    exact this ▸ hs

theorem uveA : ¬ ∃ c : Uve, c ≤ Uve.el 0 ∧ c ≤ Uve.el 1 := by decide
theorem uveB : (∃ c : Uve, c ≤ Uve.el 2 ∧ c ≤ Uve.el 0) ∧ ∃ c : Uve, c ≤ Uve.el 2 ∧ c ≤ Uve.el 1 := by
  decide
theorem uveD' : Uve.el 0 ≤ Uve.el 2 ∧ Uve.el 1 ≤ Uve.el 2 := by decide
theorem uveE : QGrad.rq (Uve.el 2) = QGrad.rq (Uve.el 0) + 1 ∧
    QGrad.rq (Uve.el 2) = QGrad.rq (Uve.el 1) + 1 := by decide

section General
variable {𝒞 : Type*} [EstructuraConglomerado 𝒞] [Ax1 𝒞] [Ax2O 𝒞] [ModularO 𝒞] [AxDireccion 𝒞]

/-- Dos objetos con un sucesor común y sin `m` son no secantes. -/
theorem noSecantes_de_t {A B E : 𝒞} (h1 : t A E) (h2 : t B E) (hn : ¬ mExiste A B) : ParaleloO A B := by
  have c1 := D0 _ _ h1
  have c2 := D0 _ _ h2
  refine ⟨by omega, Or.inr ⟨hn, ?_⟩⟩
  rw [← (arriba_specO A B).1]
  have a := (prop34aO (prop13a h1) (prop13a h2)).1
  have b := (prop29bO A B).1
  have d : δ (A ⇧ B) ≠ δ A := fun e =>
    hn (prop22c (prop14b (prop29bO A B).2 (prop13c.1 ⟨e.symm, b⟩).symm) (prop15a _))
  have := b.1
  omega

/-- Si además todo `X u E` está bajo `A`, bajo `B`, o corta a los dos, entonces `A ∥ B`. -/
theorem paralelas_de_t {A B E : 𝒞} (h1 : t A E) (h2 : t B E) (hn : ¬ mExiste A B)
    (h : ∀ X, X ≤ᵤ E → X ≤ᵤ A ∨ X ≤ᵤ B ∨ (mExiste X A ∧ mExiste X B)) : ParaleloDir A B := by
  have hne : ¬ A ≅ₜ B := fun e => hn (prop22c (prop15a _) (prop13b e))
  refine (paraleloDir_iff_testigo (noSecantes_de_t h1 h2 hn) hne).2 ⟨?_, ?_⟩
  · rintro X ⟨x1, x2, x3, x4⟩
    rcases h X (prop15c x1 (prop34aO (prop13a h1) (prop13a h2))) with k | k | k
    · exact x2 k
    · exact x4 (prop22c (prop15a _) k)
    · exact x4 k.2
  · rintro X ⟨x1, x2, x3, x4⟩
    rcases h X (prop15c x1 (prop34aO (prop13a h2) (prop13a h1))) with k | k | k
    · exact x4 (prop22c (prop15a _) k)
    · exact x2 k
    · exact x4 k.1

end General

/-- `2s` y `3s` son paralelas en `LibreP`, para todo `s`. -/
theorem uve_paralelas (v : ℕ →₀ ℤ) : ParaleloO ((Uve.el 0, v) : MUve) (Uve.el 1, v) ∧
    ParaleloDir ((Uve.el 0, v) : MUve) (Uve.el 1, v) := by
  have hn : ¬ mExiste ((Uve.el 0, v) : MUve) (Uve.el 1, v) := fun h =>
    uveA ((Producto.mExiste_iffP _ _).1 h)
  have t0 : t ((Uve.el 0, v) : MUve) (Uve.el 2, v) := (OrdenGrad.t_iff _ _).2
    ⟨Prod.le_def.2 ⟨uveD'.1, le_rfl⟩, by
      rw [Producto.r_eq, Producto.r_eq]; dsimp only; rw [uveE.1]; ring⟩
  have t1 : t ((Uve.el 1, v) : MUve) (Uve.el 2, v) := (OrdenGrad.t_iff _ _).2
    ⟨Prod.le_def.2 ⟨uveD'.2, le_rfl⟩, by
      rw [Producto.r_eq, Producto.r_eq]; dsimp only; rw [uveE.2]; ring⟩
  refine ⟨noSecantes_de_t t0 t1 hn, paralelas_de_t t0 t1 hn ?_⟩
  rintro ⟨q, w⟩ hX
  have l2 : w ≤ v := (Prod.le_def.1 ((OrdenGrad.u_iff (P := MUve) _ _).1 hX)).2
  rcases uve_casos q with rfl | rfl | rfl
  · exact Or.inl ((OrdenGrad.u_iff (P := MUve) _ _).2 (Prod.le_def.2 ⟨le_rfl, l2⟩))
  · exact Or.inr (Or.inl ((OrdenGrad.u_iff (P := MUve) _ _).2 (Prod.le_def.2 ⟨le_rfl, l2⟩)))
  · exact Or.inr (Or.inr ⟨(Producto.mExiste_iffP _ _).2 uveB.1, (Producto.mExiste_iffP _ _).2 uveB.2⟩)

theorem dosH_u_arriba {A B X : DosH K} (h : X.1 ≤ A.1 ⊔ B.1) : X ≤ᵤ A ⇧ B := by
  have h1 : A ≤ A ⇧ B := RedGraduada.u_iff.1 (prop29bO A B).1
  have h2 : B ≤ A ⇧ B := RedGraduada.u_iff.1 (prop29bO A B).2
  have h3 : A.1 ⊔ B.1 ≤ (A ⇧ B).1 := sup_le h1 h2
  exact RedGraduada.u_iff.2 (show X.1 ≤ (A ⇧ B).1 from h.trans h3)

theorem ob3_le (v : ℕ →₀ ℤ) : ob (P3 (K := K)) v ≤ ob P1 v ⊔ ob P2 v := by
  intro x hx
  obtain ⟨x1, x2⟩ := mem_ob.1 hx
  obtain ⟨y, hyd⟩ : ∃ y : ℤ →₀ K, y = x 2 • (single 0 1 + single 2 1) := ⟨_, rfl⟩
  have hy : ∀ n, y n ≠ 0 → n ∈ Zv v := fun n hn => by
    by_contra k
    refine hn ?_
    have k0 : (0 : ℤ) ≠ n := fun e => k (Or.inl e.symm)
    have k2 : (2 : ℤ) ≠ n := fun e => k (Or.inr (Or.inr (Or.inl e.symm)))
    rw [hyd]; simp [k0, k2]
  have y1 : y ∈ ob P1 v := mem_ob.2 ⟨hy, by rw [P1_ap, hyd]; simp⟩
  have y2 : x - y ∈ ob P2 v := by
    refine mem_ob.2 ⟨fun n hn => ?_, by rw [P2_ap, hyd]; simp⟩
    by_contra k
    refine hn ?_
    rw [Finsupp.sub_apply, not_not.1 fun q => k (x1 n q), not_not.1 fun q => k (hy n q), sub_zero]
  have := Submodule.add_mem_sup y1 y2
  rwa [add_sub_cancel] at this

/-- `ℓ₃ + C(v)` es testigo contra `ψ(2s) ∥ ψ(3s)`. -/
theorem psi_testigo (v : ℕ →₀ ℤ) :
    Testigo (psi (K := K) (Uve.el 0, v)) (psi (Uve.el 1, v)) (L3 v) := by
  rw [psi0, psi1]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact dosH_u_arriba (ob3_le v)
  · intro h
    have h0 : L3 (K := K) v ≤ L1 v := RedGraduada.u_iff.1 h
    have h' : (L3 (K := K) v).1 ≤ (L1 v).1 := h0
    have m3 : (single 1 1 + single 2 1 : ℤ →₀ K) ∈ (L3 (K := K) v).1 := by
      refine mem_ob.2 ⟨fun n hn => ?_, by simp [P3_ap]⟩
      by_contra k
      refine hn ?_
      have k1 : (1 : ℤ) ≠ n := fun e => k (Or.inr (Or.inl e.symm))
      have k2 : (2 : ℤ) ≠ n := fun e => k (Or.inr (Or.inr (Or.inl e.symm)))
      simp [k1, k2]
    have := (mem_ob.1 (h' m3)).2
    simp [P1_ap] at this
  · have m1 : vec (1 : K) ∈ (L1 (K := K) v).1 := vec_ob (by simp [P1_ap, vec]) v
    have m3 : vec (1 : K) ∈ (L3 (K := K) v).1 := vec_ob (by simp [P3_ap, vec]) v
    have a := vec_ap (1 : K)
    exact RedGraduada.mExiste_iff.2 ⟨⟨(L3 v).1 ⊓ (L1 v).1, Sato.DosH.conm_inf (L3 v) (L1 v), vec 1,
      Submodule.mem_inf.2 ⟨m3, m1⟩, by rw [a.1]; exact one_ne_zero, by rw [a.2.1]; exact one_ne_zero⟩,
      show _ ≤ (L3 (K := K) v).1 from inf_le_left, show _ ≤ (L1 (K := K) v).1 from inf_le_right⟩
  · intro h
    obtain ⟨E, h1, h2⟩ := RedGraduada.mExiste_iff.1 h
    obtain ⟨f, hf, f0, f1⟩ := E.2.2
    have a := (mem_ob.1 (h1 hf)).2
    have b := (mem_ob.1 (h2 hf)).2
    rw [P3_ap] at a; rw [P2_ap] at b
    rw [b, zero_sub, neg_eq_zero] at a
    exact f1 a

/-- **Una incrustación fuerte no conserva `∥`**: `2s ∥ 3s` en `LibreP` y sus imágenes en `DosH K` no
son paralelas, para todo `s` (todo nivel de `ℤ`), aunque siguen sin cortarse. -/
theorem paralelas_no_pasan (v : ℕ →₀ ℤ) :
    ParaleloDir ((Uve.el 0, v) : MUve) (Uve.el 1, v) ∧
    ParaleloO (psi (K := K) (Uve.el 0, v)) (psi (Uve.el 1, v)) ∧
    ¬ ParaleloDir (psi (K := K) (Uve.el 0, v)) (psi (Uve.el 1, v)) := by
  obtain ⟨h1, h2, h3⟩ := psi_fuerte (K := K)
  obtain ⟨u1, u2⟩ := uve_paralelas v
  have p := (h1.fuerte h3 h2 _ _).2.1 u1
  refine ⟨u2, p, fun h => ?_⟩
  refine ((paraleloDir_iff_testigo p fun e => ?_).1 h).1 _ (psi_testigo v)
  exact (psi_testigo (K := K) v).2.2.2 (prop22c (prop15c (abajo_specO
    (psi_testigo (K := K) v).2.2.1).2.1 (prop15a _)) (prop15c (abajo_specO
    (psi_testigo (K := K) v).2.2.1).2.2 (prop13b e)))

end Dimz.Morfismos
