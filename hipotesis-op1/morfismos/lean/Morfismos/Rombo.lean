import Morfismos.ParalelasModelo

/-!
# `M₃ × ℤ^(ℕ)` dentro de `Lin K`: el orden no siempre pasa

`M₃` es el rombo de tres átomos. `M₃ × ℤ^(ℕ)` se incrusta en `Lin K` para todo cuerpo `K`: los átomos
van a las rectas `⟨e₀⟩`, `⟨e₁⟩`, `⟨e₀ + e₁⟩`, sumadas a un subespacio de coordenadas de índices
distintos de `0` y `1`. En el dominio, en todo nivel de `ℤ`, hay rectas con exactamente tres puntos,
así que ninguna separación cumple la densidad (`tres_puntos_no_AxO1`).
-/

set_option linter.style.show false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace Dimz.Morfismos

open Conglomerado EstructuraConglomerado OrdenGrad Producto Sato Finsupp

/-- El rombo: `0 < 1, 2, 3 < 4`. -/
def Rombo : Type := Fin 5
namespace Rombo
def p : List (ℕ × ℕ) := [(0,1),(0,2),(0,3),(0,4),(1,4),(2,4),(3,4)]
def rk (a : Rombo) : ℤ := rkT [0,1,1,1,2] (n := 5) a
instance : Fintype Rombo := inferInstanceAs (Fintype (Fin 5))
instance : DecidableEq Rombo := inferInstanceAs (DecidableEq (Fin 5))
instance : PartialOrder Rombo := ordenTabla 5 p (by decide) (by decide)
instance : DecidableRel (α := Rombo) (· ≤ ·) :=
  fun a b => inferInstanceAs (Decidable (leT p a b = true))
theorem mono' : ∀ a b : Rombo, a ≤ b → ¬ b ≤ a → rk a < rk b := by decide
theorem inter' : ∀ a b : Rombo, a ≤ b → ¬ b ≤ a →
    ∃ c, a ≤ c ∧ rk c = rk a + 1 ∧ c ≤ b := by decide
instance : QGrad Rombo where
  rq := rk
  ne := ⟨(0 : Fin 5)⟩
  mono a b h := mono' a b (lt_dec h).1 (lt_dec h).2
  inter a b h := inter' a b (lt_dec h).1 (lt_dec h).2
theorem supQ : SupQ Rombo := by unfold SupQ; decide
theorem infQ : InfQ Rombo := by unfold InfQ; decide
theorem modQ : ModQ Rombo := by unfold ModQ; decide
theorem parQ : ParQ Rombo := by unfold ParQ; decide
/-- Elemento por su lugar en la tabla. -/
def el (i : Fin 5) : Rombo := i
end Rombo

abbrev MRombo := Rombo × (ℕ →₀ ℤ)
instance : Ax2O MRombo := Producto.ax2O Rombo.supQ Rombo.infQ
instance : ModularO MRombo := Producto.modularO Rombo.modQ
theorem rombo_ax5 : Ax5i MRombo := Producto.ax5i Rombo.parQ

variable {K : Type*} [Field K]

/-- Las condiciones sobre `x₀`, `x₁` de cada elemento de `M₃`. -/
def Nq (q : Rombo) (x : ℤ →₀ K) : Prop :=
  (q = Rombo.el 0 → x 0 = 0 ∧ x 1 = 0) ∧ (q = Rombo.el 1 → x 1 = 0) ∧ (q = Rombo.el 2 → x 0 = 0) ∧
    (q = Rombo.el 3 → x 0 = x 1)

theorem Nq_cero (q : Rombo) (x : ℤ →₀ K) (h0 : x 0 = 0) (h1 : x 1 = 0) : Nq q x :=
  ⟨fun _ => ⟨h0, h1⟩, fun _ => h1, fun _ => h0, fun _ => h0.trans h1.symm⟩

/-- El subespacio que corresponde a `(q, v)`. -/
def rS (q : Rombo) (v : ℕ →₀ ℤ) : Submodule K (ℤ →₀ K) where
  carrier := {x | (∀ n, x n ≠ 0 → n ∈ Zv v) ∧ Nq q x}
  zero_mem' := ⟨fun n h => absurd rfl h, Nq_cero q 0 rfl rfl⟩
  add_mem' {x y} hx hy := by
    refine ⟨fun n h => ?_, fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_⟩
    · by_contra k
      exact h (by rw [Finsupp.add_apply, not_not.1 fun q => k (hx.1 n q),
        not_not.1 fun q => k (hy.1 n q), add_zero])
    · have a := hx.2.1 e; have b := hy.2.1 e
      simp [a.1, a.2, b.1, b.2]
    · have a := hx.2.2.1 e; have b := hy.2.2.1 e
      simp [a, b]
    · have a := hx.2.2.2.1 e; have b := hy.2.2.2.1 e
      simp [a, b]
    · have a := hx.2.2.2.2 e; have b := hy.2.2.2.2 e
      simp [a, b]
  smul_mem' c x hx := by
    refine ⟨fun n h => ?_, fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_⟩
    · exact hx.1 n fun q => h (by rw [Finsupp.smul_apply, q, smul_zero])
    · have a := hx.2.1 e; simp [a.1, a.2]
    · have a := hx.2.2.1 e; simp [a]
    · have a := hx.2.2.2.1 e; simp [a]
    · have a := hx.2.2.2.2 e; simp [a]

theorem mem_rS {q : Rombo} {v : ℕ →₀ ℤ} {x : ℤ →₀ K} :
    x ∈ rS q v ↔ (∀ n, x n ≠ 0 → n ∈ Zv v) ∧ Nq q x := Iff.rfl

/-- La aplicación `M₃ × ℤ^(ℕ) → Lin K`. -/
def rho3 (A : MRombo) : Lin K := ⟨rS A.1 A.2, by
  obtain ⟨a, b, h, h1, h2⟩ := Tv_ventana A.2
  refine ⟨min a 0, max (b + 3) 3, by omega, fun x hx => ?_, fun x hx => ?_⟩
  · have hx' : ∀ n, x n ≠ 0 → n < min a 0 := fun n hn =>
      (mem_supported K x).1 hx (Finsupp.mem_support_iff.2 hn)
    have hz : ∀ n, 0 ≤ n → x n = 0 := fun n hn => by
      by_contra k; have := hx' n k; omega
    refine ⟨fun n hn => ?_, Nq_cero _ x (hz 0 le_rfl) (hz 1 (by omega))⟩
    have := hx' n hn
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, h1 n (by omega)⟩)))
  · refine (mem_supported K x).2 fun n hn => ?_
    show n < max (b + 3) 3
    rcases hx.1 n (Finsupp.mem_support_iff.1 hn) with k | k | k | k | k
    · omega
    · omega
    · omega
    · omega
    · have := h2 _ k.2; omega⟩

theorem rombo_casos : ∀ q : Rombo, q = Rombo.el 0 ∨ q = Rombo.el 1 ∨ q = Rombo.el 2 ∨
    q = Rombo.el 3 ∨ q = Rombo.el 4 := by decide

theorem rombo_pasos : ∀ a b : Rombo, a ≤ b → QGrad.rq b = QGrad.rq a + 1 →
    (a = Rombo.el 0 ∧ (b = Rombo.el 1 ∨ b = Rombo.el 2 ∨ b = Rombo.el 3)) ∨
    (b = Rombo.el 4 ∧ (a = Rombo.el 1 ∨ a = Rombo.el 2 ∨ a = Rombo.el 3)) := by decide

theorem rombo_ne : Rombo.el 0 ≠ Rombo.el 1 ∧ Rombo.el 0 ≠ Rombo.el 2 ∧ Rombo.el 0 ≠ Rombo.el 3 ∧
    Rombo.el 0 ≠ Rombo.el 4 ∧ Rombo.el 1 ≠ Rombo.el 2 ∧ Rombo.el 1 ≠ Rombo.el 3 ∧
    Rombo.el 1 ≠ Rombo.el 4 ∧ Rombo.el 2 ≠ Rombo.el 3 ∧ Rombo.el 2 ≠ Rombo.el 4 ∧
    Rombo.el 3 ≠ Rombo.el 4 := by decide

/-- Lo que pide cada elemento, sin hipótesis. -/
theorem Nq_iff (x : ℤ →₀ K) : (Nq (Rombo.el 0) x ↔ x 0 = 0 ∧ x 1 = 0) ∧
    (Nq (Rombo.el 1) x ↔ x 1 = 0) ∧ (Nq (Rombo.el 2) x ↔ x 0 = 0) ∧
    (Nq (Rombo.el 3) x ↔ x 0 = x 1) ∧ Nq (Rombo.el 4) x := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10⟩ := rombo_ne
  simp only [Nq, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n1.symm, n2.symm, n3.symm, n4.symm, n5.symm,
    n6.symm, n7.symm, n8.symm, n9.symm, n10.symm, forall_const, false_imp_iff, true_and, and_true,
    and_self]

/-- Los pasos `t` de `M₃ × ℤ^(ℕ)`. -/
theorem rombo_t {A B : MRombo} (h : t A B) : (A.1 = B.1 ∧ ∃ i, B.2 = A.2 + single i 1) ∨
    (A.2 = B.2 ∧ A.1 ≤ B.1 ∧ QGrad.rq B.1 = QGrad.rq A.1 + 1) := by
  obtain ⟨h1, h2⟩ := (OrdenGrad.t_iff (P := MRombo) A B).1 h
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
    exact Or.inr ⟨LibreN.eq_of_le_of_deg l2 (by omega), l1, by omega⟩

theorem lin_t_de {A B : Lin K} {x : ℤ →₀ K} (h : A.1 ≤ B.1) (hx : x ∈ B.1) (hxA : x ∉ A.1)
    (hB : ∀ y ∈ B.1, ∃ c : K, y - c • x ∈ A.1) : t A B := by
  refine (lin_t_iff A B).2 ⟨x, hxA, le_antisymm (fun y hy => ?_)
    (sup_le h ((Submodule.span_singleton_le_iff_mem _ _).2 hx))⟩
  obtain ⟨c, hc⟩ := hB y hy
  have := Submodule.add_mem_sup hc (Submodule.smul_mem _ c (Submodule.mem_span_singleton_self x))
  rwa [sub_add_cancel] at this

/-- Un paso dentro de `M₃`: agregar un vector `x` con índices `0`, `1`. -/
theorem paso_rombo {p q : Rombo} (v : ℕ →₀ ℤ) (x : ℤ →₀ K) (hx : ∀ n, x n ≠ 0 → n = 0 ∨ n = 1)
    (hpq : ∀ y : ℤ →₀ K, Nq p y → Nq q y) (hq : Nq q x) (hp : ¬ Nq p x)
    (hc : ∀ y : ℤ →₀ K, Nq q y → ∃ c : K, Nq p (y - c • x)) :
    t (rho3 (K := K) (p, v)) (rho3 (q, v)) := by
  have hz : ∀ n, x n ≠ 0 → n ∈ Zv v := fun n hn => (hx n hn).elim Or.inl fun k => Or.inr (Or.inl k)
  refine lin_t_de (x := x) (fun y hy => ⟨hy.1, hpq y hy.2⟩) ⟨hz, hq⟩ (fun h => hp h.2) fun y hy => ?_
  obtain ⟨c, h⟩ := hc y hy.2
  refine ⟨c, fun n hn => ?_, h⟩
  by_contra k
  exact hn (by rw [Finsupp.sub_apply, Finsupp.smul_apply, not_not.1 fun q => k (hy.1 n q),
    not_not.1 fun q => k (hz n q), smul_zero, sub_zero])

theorem rho3_T : EsT (rho3 (K := K)) := by
  rintro ⟨p, v⟩ ⟨q, w⟩ e
  rcases rombo_t e with ⟨h1, i, h2⟩ | ⟨h1, h2, h3⟩
  · dsimp only at h1 h2
    subst h1 h2
    have hv := Tv_mas v i
    set m := β.symm (i, v i) with hm
    have r := rho_ne m
    have hmv : m ∉ Tv v := by simp [Tv, hm]
    have hle : v ≤ v + single i 1 := LibreN.le_add_e v i
    have e0 : (single (rho m) (1 : K)) 0 = 0 := single_eq_of_ne r.1.symm
    have e1 : (single (rho m) (1 : K)) 1 = 0 := single_eq_of_ne r.2.1.symm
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
    refine lin_t_de (x := single (rho m) 1) (fun y hy => ⟨fun n hn => Zv_mono hle (hy.1 n hn), hy.2⟩)
      ⟨fun n hn => ?_, Nq_cero _ _ e0 e1⟩ (fun k => ?_) fun y hy => ⟨y (rho m), fun n hn => ?_, ?_⟩
    · have : n = rho m := by by_contra k; exact hn (single_eq_of_ne k)
      rw [this, rho_Zv, hv]; exact Or.inr rfl
    · exact hmv ((rho_Zv _ _).1 (k.1 (rho m) (by simp)))
    · by_cases k : n = rho m
      · subst k; simp at hn
      · refine a n k (hy.1 n fun q => hn ?_)
        rw [Finsupp.sub_apply, Finsupp.smul_apply, single_eq_of_ne k, q]; simp
    · have c0 : (y - y (rho m) • single (rho m) (1 : K)) 0 = y 0 := by
        rw [Finsupp.sub_apply, Finsupp.smul_apply, e0, smul_zero, sub_zero]
      have c1 : (y - y (rho m) • single (rho m) (1 : K)) 1 = y 1 := by
        rw [Finsupp.sub_apply, Finsupp.smul_apply, e1, smul_zero, sub_zero]
      have := hy.2
      unfold Nq at this ⊢
      rw [c0, c1]; exact this
  · dsimp only at h1 h2 h3
    subst h1
    have s0 : ∀ n : ℤ, (single 0 (1 : K)) n ≠ 0 → n = 0 ∨ n = 1 := fun n hn =>
      Or.inl (by by_contra k; exact hn (single_eq_of_ne k))
    have s1 : ∀ n : ℤ, (single 1 (1 : K)) n ≠ 0 → n = 0 ∨ n = 1 := fun n hn =>
      Or.inr (by by_contra k; exact hn (single_eq_of_ne k))
    have s2 : ∀ n : ℤ, (single 0 (1 : K) + single 1 (1 : K) : ℤ →₀ K) n ≠ 0 → n = 0 ∨ n = 1 := fun n hn => by
      by_contra k
      have k0 : n ≠ 0 := fun q => k (Or.inl q)
      have k1 : n ≠ 1 := fun q => k (Or.inr q)
      exact hn (by rw [Finsupp.add_apply, single_eq_of_ne k0, single_eq_of_ne k1, add_zero])
    rcases rombo_pasos p q h2 h3 with ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩
    · refine paso_rombo v (single 0 1) s0 (fun y h => ?_) ?_ ?_ fun y h => ⟨y 0, ?_⟩
      · rw [(Nq_iff y).1] at h; rw [(Nq_iff y).2.1]; exact h.2
      · rw [(Nq_iff _).2.1]; simp
      · rw [(Nq_iff _).1]; simp
      · rw [(Nq_iff _).2.1] at h; rw [(Nq_iff _).1]; simp [h]
    · refine paso_rombo v (single 1 1) s1 (fun y h => ?_) ?_ ?_ fun y h => ⟨y 1, ?_⟩
      · rw [(Nq_iff y).1] at h; rw [(Nq_iff y).2.2.1]; exact h.1
      · rw [(Nq_iff _).2.2.1]; simp
      · rw [(Nq_iff _).1]; simp
      · rw [(Nq_iff _).2.2.1] at h; rw [(Nq_iff _).1]; simp [h]
    · refine paso_rombo v (single 0 1 + single 1 1) s2 (fun y h => ?_) ?_ ?_ fun y h => ⟨y 0, ?_⟩
      · rw [(Nq_iff y).1] at h; rw [(Nq_iff y).2.2.2.1, h.1, h.2]
      · rw [(Nq_iff _).2.2.2.1]; simp
      · rw [(Nq_iff _).1]; simp
      · rw [(Nq_iff _).2.2.2.1] at h; rw [(Nq_iff _).1]; simp [h]
    · refine paso_rombo v (single 1 1) s1 (fun y h => (Nq_iff y).2.2.2.2) (Nq_iff _).2.2.2.2 ?_
        fun y h => ⟨y 1, ?_⟩
      · rw [(Nq_iff _).2.1]; simp
      · rw [(Nq_iff _).2.1]; simp
    · refine paso_rombo v (single 0 1) s0 (fun y h => (Nq_iff y).2.2.2.2) (Nq_iff _).2.2.2.2 ?_
        fun y h => ⟨y 0, ?_⟩
      · rw [(Nq_iff _).2.2.1]; simp
      · rw [(Nq_iff _).2.2.1]; simp
    · refine paso_rombo v (single 0 1) s0 (fun y h => (Nq_iff y).2.2.2.2) (Nq_iff _).2.2.2.2 ?_
        fun y h => ⟨y 0 - y 1, ?_⟩
      · rw [(Nq_iff _).2.2.2.1]; simp
      · rw [(Nq_iff _).2.2.2.1]; simp

/-- Un vector con índices `0` y `1`. -/
noncomputable def v01 (a b : K) : ℤ →₀ K := single 0 a + single 1 b

theorem v01_mem (q : Rombo) (v : ℕ →₀ ℤ) (a b : K) :
    v01 a b ∈ (rho3 (K := K) (q, v)).1 ↔ Nq q (v01 a b) := by
  refine ⟨fun h => h.2, fun h => ⟨fun n hn => ?_, h⟩⟩
  by_contra k
  have k0 : n ≠ 0 := fun q => k (Or.inl q)
  have k1 : n ≠ 1 := fun q => k (Or.inr (Or.inl q))
  exact hn (by rw [v01, Finsupp.add_apply, single_eq_of_ne k0, single_eq_of_ne k1, add_zero])

theorem rho3_iny : Function.Injective (rho3 (K := K)) := by
  rintro ⟨p, v⟩ ⟨q, w⟩ e
  have hp : p = q := by
    have key : ∀ a b : K, Nq p (v01 a b) ↔ Nq q (v01 a b) := fun a b => by
      rw [← v01_mem p v, ← v01_mem q w, e]
    have h1 := key 1 0
    have h2 := key 0 1
    have h3 := key 1 1
    have ap : ∀ a b : K, v01 a b 0 = a ∧ v01 a b 1 = b := fun a b => by simp [v01]
    have t0 : ∀ a b : K, Nq (Rombo.el 0) (v01 a b) ↔ a = 0 ∧ b = 0 := fun a b => by
      rw [(Nq_iff _).1, (ap a b).1, (ap a b).2]
    have t1 : ∀ a b : K, Nq (Rombo.el 1) (v01 a b) ↔ b = 0 := fun a b => by
      rw [(Nq_iff _).2.1, (ap a b).2]
    have t2 : ∀ a b : K, Nq (Rombo.el 2) (v01 a b) ↔ a = 0 := fun a b => by
      rw [(Nq_iff _).2.2.1, (ap a b).1]
    have t3 : ∀ a b : K, Nq (Rombo.el 3) (v01 a b) ↔ a = b := fun a b => by
      rw [(Nq_iff _).2.2.2.1, (ap a b).1, (ap a b).2]
    have t4 : ∀ a b : K, Nq (Rombo.el 4) (v01 a b) ↔ True := fun a b =>
      iff_true_intro (Nq_iff _).2.2.2.2
    have h01 : (0 : K) ≠ 1 := zero_ne_one
    have h10 : (1 : K) ≠ 0 := one_ne_zero
    rcases rombo_casos p with rfl | rfl | rfl | rfl | rfl <;>
      rcases rombo_casos q with rfl | rfl | rfl | rfl | rfl <;>
      first
      | rfl
      | (exfalso; simp only [t0, t1, t2, t3, t4, h01, h10, and_self, and_true, and_false, true_and,
          false_and, iff_true, iff_false, true_iff, false_iff, not_true, not_false_iff] at h1 h2 h3)
  subst hp
  have key : ∀ v m, single (rho m) (1 : K) ∈ (rho3 (K := K) (p, v)).1 ↔ m ∈ Tv v := fun v m => by
    have r := rho_ne m
    rw [← rho_Zv]
    refine ⟨fun h => h.1 _ (by simp), fun h => ⟨fun n hn => ?_, Nq_cero _ _
      (single_eq_of_ne r.1.symm) (single_eq_of_ne r.2.1.symm)⟩⟩
    have : n = rho m := by by_contra k; exact hn (single_eq_of_ne k)
    rwa [this]
  have : Tv v = Tv w := by ext m; rw [← key v m, ← key w m, e]
  rw [Tv_inj this]

/-- **`M₃ × ℤ^(ℕ)` se incrusta en `Lin K`**, para todo cuerpo `K`. -/
theorem rho3_encaja : Incrustacion (rho3 (K := K)) :=
  ⟨rho3_T, fun A B e => by rw [(OrdenGrad.cong_iff A B).1 e]; exact cong_refl _, fun A B e => by
    rw [rho3_iny (RedModular.cong_iff.1 e)]; exact cong_refl _⟩

theorem rombo_med : ∀ q : Rombo, (Rombo.el 0 ≤ q ∧ q ≤ Rombo.el 4 ∧ QGrad.rq q = QGrad.rq (Rombo.el 0) + 1) ↔
    q = Rombo.el 1 ∨ q = Rombo.el 2 ∨ q = Rombo.el 3 := by decide
theorem rombo_alto : QGrad.rq (Rombo.el 4) = QGrad.rq (Rombo.el 0) + 2 := by decide

/-- La recta `[(0, v), (4, v)]` tiene **exactamente tres puntos**, en todo nivel: `v` es cualquiera. -/
theorem rombo_tres_puntos (v : ℕ →₀ ℤ) (X : MRombo) :
    (t ((Rombo.el 0, v) : MRombo) X ∧ t X (Rombo.el 4, v)) ↔
      X = (Rombo.el 1, v) ∨ X = (Rombo.el 2, v) ∨ X = (Rombo.el 3, v) := by
  obtain ⟨q, w⟩ := X
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨a1, a2⟩ := (OrdenGrad.t_iff (P := MRombo) _ _).1 h1
    obtain ⟨b1, b2⟩ := (OrdenGrad.t_iff (P := MRombo) _ _).1 h2
    have e : w = v := le_antisymm (Prod.le_def.1 b1).2 (Prod.le_def.1 a1).2
    subst e
    rw [Producto.r_eq, Producto.r_eq] at a2
    have := (rombo_med q).1 ⟨(Prod.le_def.1 a1).1, (Prod.le_def.1 b1).1, by dsimp only at a2; omega⟩
    rcases this with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  · intro h
    have k : w = v ∧ (q = Rombo.el 1 ∨ q = Rombo.el 2 ∨ q = Rombo.el 3) := by
      rcases h with h | h | h <;> (obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; simp)
    obtain ⟨rfl, hq⟩ := k
    obtain ⟨c1, c2, c3⟩ := (rombo_med q).2 hq
    have c4 := rombo_alto
    exact ⟨(OrdenGrad.t_iff (P := MRombo) _ _).2 ⟨Prod.le_def.2 ⟨c1, le_rfl⟩, by
        rw [Producto.r_eq, Producto.r_eq]; dsimp only; rw [c3]; ring⟩,
      (OrdenGrad.t_iff (P := MRombo) _ _).2 ⟨Prod.le_def.2 ⟨c2, le_rfl⟩, by
        rw [Producto.r_eq, Producto.r_eq]; dsimp only; rw [c3, c4]; ring⟩⟩

end Dimz.Morfismos
