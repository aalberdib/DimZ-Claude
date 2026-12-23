import Dimz.RedModular
import Dimz.Conmensurables

/-!
# El retículo lineal de subespacios conmensurables: un modelo sin paralelas

`Lin K` = subespacios `W ≤ V = ℤ →₀ K` conmensurables (encajonados entre dos colas `S a ≤ W ≤ S b`),
con la inclusión como orden y la dimensión relativa `dimRel` como grado.

* `Lin K` es un retículo (suma e intersección de subespacios) y un `RedModular`
  (instancia `instRedModular`), luego cumple el sistema completo de la opción 1 con `m` siempre
  (`sistema_lineal`).
* Contiene un **rombo `M3`** (`rombo`): `S 0 ≤ X, Y, Z ≤ S 2` con niveles 0, 1, 1, 1, 2 y `X, Y, Z`
  dos a dos incomparables (`X = S0 + ⟨e₀⟩`, `Y = S0 + ⟨e₁⟩`, `Z = S0 + ⟨e₀ + e₁⟩`).

Las pruebas siguen las ideas del modelo afín de dimz-inicio (`dimz/lean/ModeloAfin.lean`:
`intermedio'`, `abajo'`, `cubre'`, `fuera'`), ahora sobre subespacios en vez de clases afines.
-/

set_option linter.style.show false

namespace Dimz

namespace Sato

open Finsupp Module Conglomerado EstructuraConglomerado

variable (K : Type*) [Field K]

theorem conm_sup {W W' : Submodule K (ℤ →₀ K)} (h : Conm W) (h' : Conm W') : Conm (W ⊔ W') := by
  obtain ⟨a, b, -, hv, hv'⟩ := ventana2 h h'
  exact ⟨a, b, hv.sup hv'⟩

theorem conm_inf {W W' : Submodule K (ℤ →₀ K)} (h : Conm W) (h' : Conm W') : Conm (W ⊓ W') := by
  obtain ⟨a, b, -, hv, hv'⟩ := ventana2 h h'
  exact ⟨a, b, hv.inf hv'⟩

/-- **El retículo lineal**: subespacios conmensurables de `ℤ →₀ K`. -/
noncomputable def Lin : Type _ := {W : Submodule K (ℤ →₀ K) // Conm W}

noncomputable instance : Lattice (Lin K) :=
  Subtype.lattice (fun _ _ h h' => conm_sup K h h') (fun _ _ h h' => conm_inf K h h')

variable {K}

theorem Lin.le_iff {A B : Lin K} : A ≤ B ↔ A.1 ≤ B.1 := Iff.rfl

theorem Lin.lt_iff {A B : Lin K} : A < B ↔ A.1 < B.1 := Iff.rfl

/-- `A + ⟨x⟩` como elemento de `Lin K`, para `x` en una ventana de `A` y fuera de `A`. -/
noncomputable def Lin.mas (A : Lin K) {a b : ℤ} (h : Ventana A.1 a b) {x : ℤ →₀ K}
    (hx : x ∈ Wd K a b) (hxA : x ∉ A.1) : Lin K :=
  ⟨A.1 ⊔ K ∙ x, a, b, (paso h hx hxA).1⟩

theorem Lin.mas_val (A : Lin K) {a b : ℤ} (h : Ventana A.1 a b) {x : ℤ →₀ K}
    (hx : x ∈ Wd K a b) (hxA : x ∉ A.1) : (A.mas h hx hxA).1 = A.1 ⊔ K ∙ x := rfl

theorem Lin.mas_dim (A : Lin K) {a b : ℤ} (h : Ventana A.1 a b) {x : ℤ →₀ K}
    (hx : x ∈ Wd K a b) (hxA : x ∉ A.1) : dimRel (A.mas h hx hxA).1 = dimRel A.1 + 1 :=
  (paso h hx hxA).2

theorem Lin.le_mas (A : Lin K) {a b : ℤ} (h : Ventana A.1 a b) {x : ℤ →₀ K}
    (hx : x ∈ Wd K a b) (hxA : x ∉ A.1) : A ≤ A.mas h hx hxA :=
  show A.1 ≤ A.1 ⊔ K ∙ x from le_sup_left

theorem Lin.mem_mas (A : Lin K) {a b : ℤ} (h : Ventana A.1 a b) {x : ℤ →₀ K}
    (hx : x ∈ Wd K a b) (hxA : x ∉ A.1) : x ∈ (A.mas h hx hxA).1 :=
  Submodule.mem_sup_right (Submodule.mem_span_singleton_self x)

theorem Lin.mas_le (A B : Lin K) {a b : ℤ} (h : Ventana A.1 a b) {x : ℤ →₀ K}
    (hx : x ∈ Wd K a b) (hxA : x ∉ A.1) (hAB : A ≤ B) (hxB : x ∈ B.1) : A.mas h hx hxA ≤ B :=
  show A.1 ⊔ K ∙ x ≤ B.1 from sup_le hAB ((Submodule.span_singleton_le_iff_mem _ _).2 hxB)

theorem Lin.eq_of_le_of_dim {A B : Lin K} (h : A ≤ B) (hd : dimRel A.1 = dimRel B.1) : A = B := by
  rcases h.lt_or_eq with hlt | he
  · obtain ⟨a, b, -, hv, hv'⟩ := ventana2 A.2 B.2
    exact absurd hd (dimRel_lt hv hv' hlt).ne
  · exact he

/-- **`Lin K` es un retículo graduado modular.** -/
noncomputable instance instRedModular : RedModular (Lin K) where
  δr A := dimRel A.1
  no_vacio := ⟨⟨S K 0, 0, 0, le_rfl, le_rfl, le_rfl⟩⟩
  mono A B hlt := by
    obtain ⟨a, b, -, hv, hv'⟩ := ventana2 A.2 B.2
    exact dimRel_lt hv hv' hlt
  intermedio A B hAB hlt := by
    obtain ⟨a, b, -, hv, hv'⟩ := ventana2 A.2 B.2
    have hn : ¬ B.1 ≤ A.1 := fun hBA => by
      have : A = B := Subtype.ext (le_antisymm hAB hBA)
      rw [this] at hlt
      exact lt_irrefl _ hlt
    obtain ⟨x, hxB, hx, hxA⟩ := elige hv hv' hn
    exact ⟨A.mas hv hx hxA, A.le_mas hv hx hxA, A.mas_le B hv hx hxA hAB hxB,
      A.mas_dim hv hx hxA⟩
  abajo A := by
    obtain ⟨a, b, hv⟩ := A.2
    have hY : A.1 ⊓ Wd K a b ≤ Wd K (a - 1) b := inf_le_right.trans (Wd_mono_left (by omega))
    obtain ⟨hw, he⟩ := obj_window (K := K) (a := a - 1) (b := b) (by have := hv.1; omega) hY
    refine ⟨⟨S K (a - 1) ⊔ (A.1 ⊓ Wd K a b), a - 1, b, hw⟩, ?_, ?_⟩
    · exact show S K (a - 1) ⊔ (A.1 ⊓ Wd K a b) ≤ A.1 from
        sup_le ((S_mono (by omega)).trans hv.2.1) inf_le_left
    · show dimRel (S K (a - 1) ⊔ (A.1 ⊓ Wd K a b)) = dimRel A.1 - 1
      rw [dimRel_eq hw, he, dimRel_eq hv]
      ring
  cubre B' B C' hB'B hδ hC' := by
    obtain ⟨a, b, -, hv1, hv2, hv3⟩ := ventana3 B'.2 B.2 C'.2
    have hn : ¬ B.1 ≤ B'.1 := fun hBB' => by
      have : B' = B := Subtype.ext (le_antisymm hB'B hBB')
      rw [this] at hδ
      change dimRel B.1 = dimRel B.1 + 1 at hδ
      omega
    obtain ⟨x, hxB, hx, hxB'⟩ := elige hv1 hv2 hn
    have hxC' : x ∉ C'.1 := fun h => hxB' (hC' h)
    refine ⟨C'.mas hv3 hx hxC', C'.le_mas hv3 hx hxC',
      C'.mas_le B hv3 hx hxC' (hC'.trans hB'B) hxB, C'.mas_dim hv3 hx hxC', fun h => ?_⟩
    exact hxB' (h (C'.mem_mas hv3 hx hxC'))
  fuera E D hDE := by
    obtain ⟨a, b, -, hvD, hvE⟩ := ventana2 D.2 E.2
    have hvD' : Ventana D.1 a (b + 1) := hvD.ext le_rfl (by omega)
    have hx : Finsupp.single b (1 : K) ∈ Wd K a (b + 1) :=
      single_mem_supported K _ ⟨hvD.1, by omega⟩
    have hxD : Finsupp.single b (1 : K) ∉ D.1 := fun h => single_not_mem_S b (hvD.2.2 h)
    refine ⟨D.mas hvD' hx hxD, D.le_mas hvD' hx hxD, D.mas_dim hvD' hx hxD, fun X hXE hXD => ?_⟩
    intro y hy
    have hyE : y ∈ S K b := hvE.2.2 (hXE hy)
    obtain ⟨d, hd, z, hz, rfl⟩ := Submodule.mem_sup.1 (hXD hy)
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
    have h1 := apply_eq_zero_of_mem_S hyE le_rfl
    have h2 := apply_eq_zero_of_mem_S (hvD.2.2 hd) le_rfl
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Finsupp.single_eq_same, smul_eq_mul, mul_one] at h1
    rw [h2, zero_add] at h1
    rw [h1, zero_smul, add_zero]
    exact hd
  modular A B := by
    obtain ⟨a, b, -, hv, hv'⟩ := ventana2 A.2 B.2
    exact dimRel_modular hv hv'

theorem Lin.delta_eq (A : Lin K) : δ A = dimRel A.1 := rfl

/-- **`Lin K` cumple el sistema completo de la opción 1, y toda pareja tiene `m`.** -/
theorem sistema_lineal :
    (Ax1 (Lin K) ∧ Ax2O (Lin K) ∧ Ax3O (Lin K) ∧ ModularO (Lin K) ∧ AxDireccion (Lin K)) ∧
      ∀ A B : Lin K, mExiste A B :=
  RedModular.sistema_sin_paralelas

/-! ## El rombo `M3` -/

/-- `e i`: el vector básico. -/
noncomputable abbrev e (i : ℤ) : ℤ →₀ K := Finsupp.single i 1

theorem ventS0 : Ventana (S K 0) 0 2 := ⟨by norm_num, le_rfl, S_mono (by norm_num)⟩

/-- El piso del rombo: `S 0`. -/
def piso : Lin K := ⟨S K 0, 0, 2, ventS0⟩

theorem ventPiso : Ventana (piso (K := K)).1 0 2 := ventS0

/-- El techo del rombo: `S 2`. -/
def techo : Lin K := ⟨S K 2, 0, 2, by norm_num, S_mono (by norm_num), le_rfl⟩

theorem e0_mem : e (K := K) 0 ∈ Wd K 0 2 := single_mem_supported K _ ⟨le_rfl, by norm_num⟩

theorem e1_mem : e (K := K) 1 ∈ Wd K 0 2 := single_mem_supported K _ ⟨by norm_num, by norm_num⟩

theorem e01_mem : e (K := K) 0 + e 1 ∈ Wd K 0 2 := Submodule.add_mem _ e0_mem e1_mem

/-- Coordenadas `0` y `1` de un vector de `S 0 + ⟨w⟩`: son un múltiplo de las de `w`. -/
theorem coord {f w : ℤ →₀ K} (hf : f ∈ S K 0 ⊔ K ∙ w) :
    ∃ c : K, f 0 = c * w 0 ∧ f 1 = c * w 1 := by
  obtain ⟨s, hs, z, hz, rfl⟩ := Submodule.mem_sup.1 hf
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
  refine ⟨c, ?_, ?_⟩
  · simp [apply_eq_zero_of_mem_S hs le_rfl]
  · simp [apply_eq_zero_of_mem_S hs (by norm_num : (0 : ℤ) ≤ 1)]

theorem not_mem_S0 {f : ℤ →₀ K} (h : f 0 ≠ 0 ∨ f 1 ≠ 0) : f ∉ S K 0 := fun hf => by
  rcases h with h | h
  · exact h (apply_eq_zero_of_mem_S hf le_rfl)
  · exact h (apply_eq_zero_of_mem_S hf (by norm_num))

theorem e0_nm : e (K := K) 0 ∉ (piso (K := K)).1 := not_mem_S0 (Or.inl (by simp))
theorem e1_nm : e (K := K) 1 ∉ (piso (K := K)).1 := not_mem_S0 (Or.inr (by simp))
theorem e01_nm : e (K := K) 0 + e 1 ∉ (piso (K := K)).1 := not_mem_S0 (Or.inl (by simp))

/-- Los tres átomos del rombo. -/
noncomputable def rX : Lin K := (piso (K := K)).mas ventPiso e0_mem e0_nm
noncomputable def rY : Lin K := (piso (K := K)).mas ventPiso e1_mem e1_nm
noncomputable def rZ : Lin K := (piso (K := K)).mas ventPiso e01_mem e01_nm

theorem piso_le_techo : (piso (K := K)) ≤ techo := show S K 0 ≤ S K 2 from S_mono (by norm_num)

theorem in_techo {x : ℤ →₀ K} (hx : x ∈ Wd K 0 2) : x ∈ (techo (K := K)).1 := Wd_le_S 0 2 hx

/-- **El rombo `M3` dentro de `Lin K`.** Niveles 0, 1, 1, 1, 2; los átomos, dos a dos
incomparables. -/
theorem rombo :
    let A := piso (K := K); let B := techo (K := K)
    let X := rX (K := K); let Y := rY (K := K); let Z := rZ (K := K)
    A ≤ X ∧ A ≤ Y ∧ A ≤ Z ∧ X ≤ B ∧ Y ≤ B ∧ Z ≤ B ∧
    δ A = 0 ∧ δ X = 1 ∧ δ Y = 1 ∧ δ Z = 1 ∧ δ B = 2 ∧
    ¬ X ≤ Y ∧ ¬ Y ≤ X ∧ ¬ X ≤ Z ∧ ¬ Z ≤ X ∧ ¬ Y ≤ Z ∧ ¬ Z ≤ Y := by
  intro A B X Y Z
  have hA : δ A = 0 := dimRel_S 0
  have hX : δ X = 1 := by
    exact (Lin.mas_dim _ _ _ _).trans (congrArg (· + 1) hA)
  have hY : δ Y = 1 := by
    exact (Lin.mas_dim _ _ _ _).trans (congrArg (· + 1) hA)
  have hZ : δ Z = 1 := by
    exact (Lin.mas_dim _ _ _ _).trans (congrArg (· + 1) hA)
  have hB : δ B = 2 := dimRel_S 2
  -- pertenencias
  have mX : e (K := K) 0 ∈ X.1 := Lin.mem_mas _ _ _ _
  have mY : e (K := K) 1 ∈ Y.1 := Lin.mem_mas _ _ _ _
  have mZ : e (K := K) 0 + e 1 ∈ Z.1 := Lin.mem_mas _ _ _ _
  have cX : ∀ f, f ∈ X.1 → ∃ c : K, f 0 = c * e (K := K) 0 0 ∧ f 1 = c * e (K := K) 0 1 :=
    fun f hf => coord hf
  have cY : ∀ f, f ∈ Y.1 → ∃ c : K, f 0 = c * e (K := K) 1 0 ∧ f 1 = c * e (K := K) 1 1 :=
    fun f hf => coord hf
  have cZ : ∀ f, f ∈ Z.1 → ∃ c : K, f 0 = c * (e (K := K) 0 + e 1 : ℤ →₀ K) 0 ∧
      f 1 = c * (e (K := K) 0 + e 1 : ℤ →₀ K) 1 := fun f hf => coord hf
  refine ⟨Lin.le_mas _ _ _ _, Lin.le_mas _ _ _ _, Lin.le_mas _ _ _ _,
    Lin.mas_le _ _ _ _ _ piso_le_techo (in_techo e0_mem),
    Lin.mas_le _ _ _ _ _ piso_le_techo (in_techo e1_mem),
    Lin.mas_le _ _ _ _ _ piso_le_techo (in_techo e01_mem),
    hA, hX, hY, hZ, hB, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    obtain ⟨c, h0, -⟩ := cY _ (h mX)
    simp at h0
  · intro h
    obtain ⟨c, -, h1⟩ := cX _ (h mY)
    simp at h1
  · intro h
    obtain ⟨c, h0, h1⟩ := cZ _ (h mX)
    simp at h0 h1
    rw [← h0] at h1
    exact one_ne_zero h1.symm
  · intro h
    obtain ⟨c, -, h1⟩ := cX _ (h mZ)
    simp at h1
  · intro h
    obtain ⟨c, h0, h1⟩ := cZ _ (h mY)
    simp at h0 h1
    rw [← h1] at h0
    exact one_ne_zero h0.symm
  · intro h
    obtain ⟨c, h0, -⟩ := cY _ (h mZ)
    simp at h0

end Sato

end Dimz
