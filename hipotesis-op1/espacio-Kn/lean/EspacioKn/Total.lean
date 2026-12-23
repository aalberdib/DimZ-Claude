import EspacioKn.Objetos

/-!
# La ventana es `Kⁿ` con su hiperplano impropio

* `espacio_Kn`: coordenadas. Puntos afines `≃ Kⁿ`, objetos fuera de `I` = subespacios afines no
  vacíos, objetos de `[o, I]` = subespacios vectoriales (direcciones), con los niveles.
* `espacio_Kn_en_ventana`: lo mismo desde las hipótesis de ventana (altura ≥ 4).
* `isoTotal`: la ventana completa `[o, Ω]` es el retículo de subespacios de `K × V`.
* `veblen_young`: una ventana de altura `N ≥ 4` es el retículo de subespacios de `K^N` para algún
  anillo de división `K` **si y solo si** es generada y tiene tres puntos por recta.
* `anillo_recta`: el anillo de toda recta por `O` es el mismo.

Todo sobre un fondo de cualquier nivel. No se agrega ningún axioma.
-/

set_option linter.unusedSectionVars false

universe u

namespace HilbertIIIV

open Resto Resto.Valuado Orden Module

variable {α : Type u} [Lattice α] [Valuado α]

namespace EspAf

variable {o Ω I O E : α}

/-! ## Direcciones: los objetos de `[o, I]` -/

variable (S : EspAf o Ω I) (C : Carta.Coord o Ω I O E)

/-- El subespacio vectorial de las direcciones de `d ≤ I`. -/
noncomputable def direc (d : α) : Submodule (Kc S C) (Vc S C) := (S.subesp C (O ⊔ d)).direction

variable {S C}

theorem mem_direc {d : α} {P : Vc S C} : P ∈ S.direc C d ↔ P.1 ≤ O ⊔ d := by
  have h0 : (0 : Vc S C) ∈ S.subesp C (O ⊔ d) := (le_sup_left : O ≤ O ⊔ d)
  have := AffineSubspace.vsub_right_mem_direction_iff_mem h0 P
  rw [vsub_eq_sub, sub_zero] at this
  exact this

theorem inf_I (S : EspAf o Ω I) (hO : Afin o Ω I O) {d : α} (hd : o ≤ d) (hdI : d ≤ I) :
    (O ⊔ d) ⊓ I = d := by
  have h1 := S.v_inf hO.2.1 hO.2.2
  have h2 := hO.1.2
  have e : o = O ⊓ I := eq_of_le_v (le_inf hO.1.1 S.oI) (by omega)
  rw [sup_comm, Valuado.modular O hdI, ← e, sup_eq_left.2 hd]

theorem sup_O (S : EspAf o Ω I) (hO : Afin o Ω I O) {y : α} (hy : y ≤ Ω) (hOy : O ≤ y) :
    O ⊔ y ⊓ I = y := by
  have h1 : O ⊔ I = Ω := by
    refine eq_of_le_v (sup_le hO.2.1 S.hI) ?_
    have h1 := v_mono (sup_le hO.2.1 S.hI)
    have h2 : v I < v (O ⊔ I) :=
      v_lt_of_lt_of_le le_sup_right (fun e => hO.2.2 (e ▸ le_sup_left))
    have := S.vI
    omega
  rw [inf_comm, ← Valuado.modular I hOy, h1, inf_eq_right.2 hy]

theorem direc_le {d d' : α} (hd : o ≤ d) (hdI : d ≤ I) (hd' : o ≤ d') (hdI' : d' ≤ I) :
    S.direc C d ≤ S.direc C d' ↔ d ≤ d' := by
  have hO := C.hO
  constructor
  · intro h
    have h1 : O ⊔ d ≤ O ⊔ d' :=
      S.genera (hO.1.1.trans le_sup_left) (sup_le hO.2.1 (hdI.trans S.hI))
        (fun h => hO.2.2 (le_sup_left.trans h)) fun P hP hPd =>
          mem_direc.1 (h (mem_direc.2 (show (⟨P, hP⟩ : Vc S C).1 ≤ O ⊔ d from hPd)))
    rw [← S.inf_I hO hd hdI, ← S.inf_I hO hd' hdI']
    exact inf_le_inf_right _ h1
  · intro h P hP
    exact mem_direc.2 ((mem_direc.1 hP).trans (sup_le_sup_left h _))

theorem direc_sobre (W : Submodule (Kc S C) (Vc S C)) :
    ∃ d, o ≤ d ∧ d ≤ I ∧ S.direc C d = W := by
  have hW : (W.toAffineSubspace : Set (Vc S C)).Nonempty := ⟨0, W.zero_mem⟩
  obtain ⟨y, hoy, hy, hyI, e⟩ := subesp_sobre (S := S) (C := C) hW
  have hOy : O ≤ y := by
    have : (0 : Vc S C) ∈ S.subesp C y := by rw [e]; exact W.zero_mem
    exact this
  refine ⟨y ⊓ I, le_inf hoy S.oI, inf_le_right, ?_⟩
  ext P
  rw [mem_direc, S.sup_O C.hO hy hOy]
  exact (Iff.of_eq (congrArg (P ∈ ·) e) : P ∈ S.subesp C y ↔ P ∈ W.toAffineSubspace)

/-- **La dirección de `subesp y` es la de su parte impropia `y ⊓ I`.** -/
theorem direccion_subesp {y : α} (hoy : o ≤ y) (hy : y ≤ Ω) (hyI : ¬ y ≤ I) :
    (S.subesp C y).direction = S.direc C (y ⊓ I) := by
  obtain ⟨A, hA, hAy⟩ := S.hay_afin hoy hy hyI
  let A' : Vc S C := ⟨A, hA⟩
  have hA' : A' ∈ S.subesp C y := hAy
  ext P
  have h1 := AffineSubspace.vsub_right_mem_direction_iff_mem hA' (P + A')
  rw [vsub_eq_sub, add_sub_cancel_right] at h1
  rw [h1, mem_direc, mem_subesp]
  by_cases hP : P = 0
  · subst hP
    rw [zero_add]
    exact ⟨fun _ => le_sup_left, fun _ => hAy⟩
  have hne : A' ≠ P + A' := by
    intro e
    exact hP (by simpa using e.symm)
  obtain ⟨n1, d1⟩ := dir_resta hne
  rw [add_sub_cancel_right] at n1 d1
  have hne' : A ≠ (P + A').1 := fun e => hne (Subtype.ext e)
  constructor
  · intro h
    have h2 : (O ⊔ P.1) ⊓ I ≤ y ⊓ I := d1 ▸ inf_le_inf_right _ (sup_le hAy h)
    exact (S.en_dir C.hO P.2 n1 rfl).trans (sup_le_sup_left h2 _)
  · intro h
    have h2 : (O ⊔ P.1) ⊓ I ≤ y ⊓ I := by
      calc (O ⊔ P.1) ⊓ I ≤ (O ⊔ y ⊓ I) ⊓ I := inf_le_inf_right _ (sup_le le_sup_left h)
        _ = y ⊓ I := S.inf_I C.hO (le_inf hoy S.oI) inf_le_right
    exact (S.en_dir hA (P + A').2 hne' d1.symm).trans (sup_le hAy (h2.trans inf_le_left))

variable (o I) in
/-- Los objetos del hiperplano impropio: `[o, I]`. -/
abbrev ObjI : Type _ := {d : α // o ≤ d ∧ d ≤ I}

variable (S C) in
/-- **Los objetos de `[o, I]` son los subespacios vectoriales de `V`.** -/
noncomputable def isoDirec : ObjI o I ≃o Submodule (Kc S C) (Vc S C) :=
  RelIso.ofSurjective
    (OrderEmbedding.ofMapLEIff (fun d => S.direc C d.1)
      (fun d d' => direc_le d.2.1 d.2.2 d'.2.1 d'.2.2))
    (fun W => by
      obtain ⟨d, h1, h2, h3⟩ := direc_sobre W
      exact ⟨⟨d, h1, h2⟩, h3⟩)

theorem dim_direc {n : ℕ} {d : α} (hd : o ≤ d) (hdI : d ≤ I) (hn : v d = v o + n) :
    finrank (Kc S C) (S.direc C d) = n := by
  have hO := C.hO
  have h1 : v (O ⊔ d) = v d + 1 := by
    rw [sup_comm]; exact (sube_uno hd hO.1 fun h => hO.2.2 (h.trans hdI)).1
  exact (dim_subesp n (hO.1.1.trans le_sup_left) (sup_le hO.2.1 (hdI.trans S.hI))
    (fun h => hO.2.2 (le_sup_left.trans h)) (by omega)).2

/-! ## Coordenadas -/

variable (S C)

/-- **El espacio es `Kⁿ`.** Ventana `[o, Ω]` de altura `n + 1` sobre un fondo `o` de cualquier
nivel, con hiperplano impropio `I`; `K` es el anillo de la recta `O ⊔ E`. Hay una biyección lineal
`Φ` de los puntos afines en `Kⁿ`, un isomorfismo de orden `Θ` de los objetos fuera de `I` en los
subespacios afines no vacíos de `Kⁿ` y otro `Δ` de `[o, I]` en los subespacios vectoriales, con:
1. `Φ P ∈ Θ y ↔ P ≤ y`;
2. `dim Θ y = v y − v o − 1` y `dim Δ d = v d − v o`;
3. `d ≤ y ↔ Δ d ≤ dirección de Θ y`;
4. la recta por `X ≠ P` es la recta afín `{Φ X + a • (Φ P − Φ X)}`. -/
theorem espacio_Kn {n : ℕ} (hn : v Ω = v o + 1 + n) :
    ∃ (Φ : Vc S C ≃ₗ[Kc S C] (Fin n → Kc S C))
      (Θ : Obj o Ω I ≃o
        {W : AffineSubspace (Kc S C) (Fin n → Kc S C) // (W : Set (Fin n → Kc S C)).Nonempty})
      (Δ : ObjI o I ≃o Submodule (Kc S C) (Fin n → Kc S C)),
      (∀ y P, Φ P ∈ (Θ y).1 ↔ P.1 ≤ y.1) ∧
      (∀ y, (finrank (Kc S C) (Θ y).1.direction : ℤ) = v y.1 - v o - 1) ∧
      (∀ d, (finrank (Kc S C) (Δ d) : ℤ) = v d.1 - v o) ∧
      (∀ d y, d.1 ≤ y.1 ↔ Δ d ≤ (Θ y).1.direction) ∧
      (∀ X P Z : Vc S C, X ≠ P →
        (Z.1 ≤ X.1 ⊔ P.1 ↔ ∃ a : Kc S C, Φ Z = Φ X + a • (Φ P - Φ X))) := by
  obtain ⟨hf, hd⟩ := dim_total (S := S) (C := C) hn
  let Φ : Vc S C ≃ₗ[Kc S C] (Fin n → Kc S C) :=
    LinearEquiv.ofFinrankEq _ _ (by rw [hd, finrank_fin_fun])
  let f : Vc S C →ᵃ[Kc S C] (Fin n → Kc S C) := (Φ : Vc S C →ₗ[Kc S C] _).toAffineMap
  have hfi : Function.Injective f := Φ.injective
  have hm (W : AffineSubspace (Kc S C) (Vc S C)) (P : Vc S C) : Φ P ∈ W.map f ↔ P ∈ W :=
    AffineSubspace.mem_map_iff_mem_of_injective hfi
  have hle (W W' : AffineSubspace (Kc S C) (Vc S C)) : W.map f ≤ W'.map f ↔ W ≤ W' :=
    ⟨fun h P hP => (hm W' P).1 (h ((hm W P).2 hP)), fun h => AffineSubspace.map_mono f h⟩
  let θ : {W : AffineSubspace (Kc S C) (Vc S C) // (W : Set (Vc S C)).Nonempty} ≃o
      {W : AffineSubspace (Kc S C) (Fin n → Kc S C) // (W : Set (Fin n → Kc S C)).Nonempty} :=
    RelIso.ofSurjective
      (OrderEmbedding.ofMapLEIff
        (fun W => ⟨W.1.map f, by obtain ⟨P, hP⟩ := W.2; exact ⟨Φ P, (hm W.1 P).2 hP⟩⟩)
        (fun W W' => hle W.1 W'.1))
      (fun W => by
        obtain ⟨p, hp⟩ := W.2
        refine ⟨⟨W.1.comap f, ⟨Φ.symm p, ?_⟩⟩, Subtype.ext ?_⟩
        · show Φ (Φ.symm p) ∈ W.1
          rw [LinearEquiv.apply_symm_apply]; exact hp
        · ext q
          obtain ⟨P, rfl⟩ := Φ.surjective q
          exact hm (W.1.comap f) P)
  let Θ := (S.isoAfin C).trans θ
  let Δ := (S.isoDirec C).trans (Submodule.orderIsoMapComap Φ)
  have hdir (y : Obj o Ω I) : (Θ y).1.direction =
      Submodule.map (Φ : Vc S C →ₗ[Kc S C] _) (S.subesp C y.1).direction :=
    AffineSubspace.map_direction f _
  refine ⟨Φ, Θ, Δ, fun y P => hm _ P, fun y => ?_, fun d => ?_, fun d y => ?_,
    fun X P Z hXP => ?_⟩
  · obtain ⟨P, hP, hPy⟩ := S.hay_afin y.2.1 y.2.2.1 y.2.2.2
    have h1 := v_mono hPy
    have h2 := hP.1.2
    have h3 := (dim_subesp (S := S) (C := C) (v y.1 - v o - 1).toNat y.2.1 y.2.2.1 y.2.2.2
      (by omega)).2
    rw [hdir y, LinearEquiv.finrank_map_eq, h3]; omega
  · have h1 := v_mono d.2.1
    have h3 := dim_direc (S := S) (C := C) (n := (v d.1 - v o).toNat) d.2.1 d.2.2 (by omega)
    have h4 : Δ d = Submodule.map (Φ : Vc S C →ₗ[Kc S C] _) (S.direc C d.1) := rfl
    rw [h4, LinearEquiv.finrank_map_eq, h3]; omega
  · have h4 : Δ d = Submodule.map (Φ : Vc S C →ₗ[Kc S C] _) (S.direc C d.1) := rfl
    rw [h4, hdir y, Submodule.map_le_map_iff_of_injective Φ.injective,
      direccion_subesp y.2.1 y.2.2.1 y.2.2.2,
      direc_le d.2.1 d.2.2 (le_inf y.2.1 S.oI) inf_le_right]
    exact ⟨fun h => le_inf h d.2.2, fun h => h.trans inf_le_left⟩
  · rw [rectasE hXP]
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨a, by rw [map_add, map_smul, map_sub]⟩
    · rintro ⟨a, ha⟩
      exact ⟨a, Φ.injective (by rw [ha, map_add, map_smul, map_sub])⟩

/-! ## La ventana completa: subespacios de `K × V` -/

/-- `(t, P) ↦ P − t • A`. -/
noncomputable def homog (A : Vc S C) : Kc S C × Vc S C →ₗ[Kc S C] Vc S C :=
  LinearMap.snd _ _ _ - (LinearMap.fst _ _ _).smulRight A

theorem homog_apply (A : Vc S C) (t : Kc S C) (P : Vc S C) :
    S.homog C A (t, P) = P - t • A := rfl

open Classical in
/-- El subespacio de `K × V` de un objeto de la ventana: contiene `(1, P)` para los puntos afines
`P ≤ y` y `(0, P)` para las direcciones `P` de `y`. -/
noncomputable def proy (y : α) : Submodule (Kc S C) (Kc S C × Vc S C) :=
  if hh : ∃ A : Vc S C, A.1 ≤ y then
    (S.direc C (y ⊓ I)).comap (S.homog C (Classical.choose hh))
  else (S.direc C y).map (LinearMap.inr _ _ _)

variable {S C}

theorem mem_proy_uno {y : α} (hoy : o ≤ y) (hy : y ≤ Ω) {P : Vc S C} :
    ((1 : Kc S C), P) ∈ S.proy C y ↔ P.1 ≤ y := by
  unfold proy
  by_cases hh : ∃ A : Vc S C, A.1 ≤ y
  · rw [dite_eq_left hh]
    have hA := Classical.choose_spec hh
    set A := Classical.choose hh
    have hyI : ¬ y ≤ I := fun h => A.2.2.2 (hA.trans h)
    rw [Submodule.mem_comap, homog_apply, one_smul, ← direccion_subesp hoy hy hyI]
    exact AffineSubspace.vsub_right_mem_direction_iff_mem (show A ∈ S.subesp C y from hA) P
  · rw [dite_eq_right hh]
    constructor
    · rintro ⟨Q, -, hQ⟩
      exact absurd (congrArg Prod.fst hQ) (by simp)
    · intro h; exact absurd ⟨P, h⟩ hh

theorem mem_proy_cero {y : α} (hoy : o ≤ y) (hy : y ≤ Ω) {P : Vc S C} :
    ((0 : Kc S C), P) ∈ S.proy C y ↔ P ∈ S.direc C (y ⊓ I) := by
  unfold proy
  by_cases hh : ∃ A : Vc S C, A.1 ≤ y
  · rw [dite_eq_left hh, Submodule.mem_comap, homog_apply, zero_smul, sub_zero]
  · have hyI : y ≤ I := by
      by_contra hyI
      obtain ⟨A, hA, hAy⟩ := S.hay_afin hoy hy hyI
      exact hh ⟨⟨A, hA⟩, hAy⟩
    rw [dite_eq_right hh, inf_eq_left.2 hyI]
    constructor
    · rintro ⟨Q, hQ, e⟩
      have : Q = P := congrArg Prod.snd e
      exact this ▸ hQ
    · intro h; exact ⟨P, h, rfl⟩

/-- Un subespacio de `K × V` queda determinado por sus vectores `(1, P)` y `(0, P)`. -/
theorem le_por_partes {W W' : Submodule (Kc S C) (Kc S C × Vc S C)}
    (h1 : ∀ P : Vc S C, ((1 : Kc S C), P) ∈ W → ((1 : Kc S C), P) ∈ W')
    (h0 : ∀ P : Vc S C, ((0 : Kc S C), P) ∈ W → ((0 : Kc S C), P) ∈ W') : W ≤ W' := by
  rintro ⟨t, P⟩ h
  by_cases ht : t = 0
  · subst ht; exact h0 P h
  have e : t • ((1 : Kc S C), t⁻¹ • P) = (t, P) := by
    rw [Prod.smul_mk, smul_eq_mul, mul_one, smul_smul, mul_inv_cancel₀ ht, one_smul]
  rw [← e] at h ⊢
  exact W'.smul_mem t (h1 _ ((W.smul_mem_iff ht).1 h))

theorem proy_le {y z : α} (hoy : o ≤ y) (hy : y ≤ Ω) (hoz : o ≤ z) (hz : z ≤ Ω) :
    S.proy C y ≤ S.proy C z ↔ y ≤ z := by
  constructor
  · intro h
    by_cases hyI : y ≤ I
    · have h1 : S.direc C (y ⊓ I) ≤ S.direc C (z ⊓ I) := fun P hP =>
        (mem_proy_cero hoz hz).1 (h ((mem_proy_cero hoy hy).2 hP))
      rw [direc_le (le_inf hoy S.oI) inf_le_right (le_inf hoz S.oI) inf_le_right,
        inf_eq_left.2 hyI] at h1
      exact h1.trans inf_le_left
    · exact S.genera hoy hy hyI fun P hP hPy =>
        (mem_proy_uno (S := S) (C := C) (P := ⟨P, hP⟩) hoz hz).1
          (h ((mem_proy_uno hoy hy).2 hPy))
  · intro h
    refine le_por_partes (fun P hP => ?_) (fun P hP => ?_)
    · exact (mem_proy_uno hoz hz).2 (((mem_proy_uno hoy hy).1 hP).trans h)
    · exact (mem_proy_cero hoz hz).2 ((direc_le (le_inf hoy S.oI) inf_le_right
        (le_inf hoz S.oI) inf_le_right).2 (inf_le_inf_right _ h) ((mem_proy_cero hoy hy).1 hP))

theorem proy_sobre (W : Submodule (Kc S C) (Kc S C × Vc S C)) :
    ∃ y, o ≤ y ∧ y ≤ Ω ∧ S.proy C y = W := by
  let W₀ : Submodule (Kc S C) (Vc S C) := W.comap (LinearMap.inr _ _ _)
  have hW₀ (P : Vc S C) : P ∈ W₀ ↔ ((0 : Kc S C), P) ∈ W := Iff.rfl
  by_cases hh : ∃ A : Vc S C, ((1 : Kc S C), A) ∈ W
  · obtain ⟨A, hA⟩ := hh
    obtain ⟨y, hoy, hy, hyI, e⟩ := subesp_sobre (S := S) (C := C)
      (W := AffineSubspace.mk' A W₀) ⟨A, AffineSubspace.self_mem_mk' _ _⟩
    have h1 (P : Vc S C) : P.1 ≤ y ↔ ((1 : Kc S C), P) ∈ W := by
      have h2 : P.1 ≤ y ↔ P ∈ AffineSubspace.mk' A W₀ := by rw [← e]; exact Iff.rfl
      rw [h2, AffineSubspace.mem_mk', vsub_eq_sub, hW₀]
      have h3 : ((0 : Kc S C), P - A) = ((1 : Kc S C), P) - ((1 : Kc S C), A) := by
        rw [Prod.mk_sub_mk, sub_self]
      rw [h3]
      exact ⟨fun h => by simpa using W.add_mem h hA, fun h => W.sub_mem h hA⟩
    have h0 (P : Vc S C) : P ∈ S.direc C (y ⊓ I) ↔ ((0 : Kc S C), P) ∈ W := by
      rw [← direccion_subesp hoy hy hyI, e, AffineSubspace.direction_mk', hW₀]
    refine ⟨y, hoy, hy, le_antisymm (le_por_partes (fun P hP => ?_) (fun P hP => ?_))
      (le_por_partes (fun P hP => ?_) (fun P hP => ?_))⟩
    · exact (h1 P).1 ((mem_proy_uno hoy hy).1 hP)
    · exact (h0 P).1 ((mem_proy_cero hoy hy).1 hP)
    · exact (mem_proy_uno hoy hy).2 ((h1 P).2 hP)
    · exact (mem_proy_cero hoy hy).2 ((h0 P).2 hP)
  · obtain ⟨d, hd, hdI, e⟩ := direc_sobre W₀
    have hdΩ := hdI.trans S.hI
    have h0 (P : Vc S C) : P ∈ S.direc C (d ⊓ I) ↔ ((0 : Kc S C), P) ∈ W := by
      rw [inf_eq_left.2 hdI, e, hW₀]
    refine ⟨d, hd, hdΩ, le_antisymm (le_por_partes (fun P hP => ?_) (fun P hP => ?_))
      (le_por_partes (fun P hP => ?_) (fun P hP => ?_))⟩
    · exact absurd (((mem_proy_uno hd hdΩ).1 hP).trans hdI) P.2.2.2
    · exact (h0 P).1 ((mem_proy_cero hd hdΩ).1 hP)
    · exact absurd ⟨P, hP⟩ hh
    · exact (mem_proy_cero hd hdΩ).2 ((h0 P).2 hP)

variable (S C) in
/-- **La ventana completa `[o, Ω]` es el retículo de subespacios de `K × V`.** -/
noncomputable def isoTotal : Set.Icc o Ω ≃o Submodule (Kc S C) (Kc S C × Vc S C) :=
  RelIso.ofSurjective
    (OrderEmbedding.ofMapLEIff (fun y => S.proy C y.1)
      (fun y z => proy_le y.2.1 y.2.2 z.2.1 z.2.2))
    (fun W => by
      obtain ⟨y, h1, h2, h3⟩ := proy_sobre W
      exact ⟨⟨y, h1, h2⟩, h3⟩)

/-! ## El anillo es el mismo en todas las rectas por `O` -/

/-- **El anillo no depende de la recta por `O`**: `a ↦ a • E'` es un isomorfismo del anillo de
`O ⊔ E` en el de `O ⊔ E'`. -/
theorem anillo_recta (S : EspAf o Ω I) (C : Carta.Coord o Ω I O E) {E' : α}
    (C' : Carta.Coord o Ω I O E') :
    ∃ φ : Kc S C ≃+* Kc S C', ∀ a, (φ a).1 = mulE o Ω I O E a.1 E' := by
  have hO := C.hO
  let e' : Vc S C := ⟨E', C'.hE⟩
  have he' : e' ≠ 0 := fun h => C'.hOE (congrArg Subtype.val h).symm
  obtain ⟨π, hπ, hπΩ, c, e, x⟩ := S.plano3 hO C.hE C'.hE
  have H := S.carta hπ hπΩ hO c
  have D := bajaC (π := π) C c e
  have D' := bajaC (π := π) C' c x
  let f : Kc S C → Kc S C' := fun a =>
    ⟨(a • e').1, (a • e').2, (linea_OE (S := S) (C := C) he').2 ⟨a, rfl⟩⟩
  have fv (a : Kc S C) : (f a).1 = mulE o Ω I O E a.1 E' := rfl
  have hinj : Function.Injective f := by
    intro a b h
    have : a • e' = b • e' := Subtype.ext (show (f a).1 = (f b).1 from congrArg Subtype.val h)
    exact smul_left_injective _ he' this
  have hsur : Function.Surjective f := by
    intro b
    obtain ⟨a, ha⟩ := (linea_OE (S := S) (C := C) (Y := ⟨b.1, b.2.1⟩) he').1 b.2.2
    exact ⟨a, Subtype.ext (show (a • e').1 = b.1 by rw [ha])⟩
  -- multiplicar por `a` con unidad `E`, o por `a • E'` con unidad `E'`, es lo mismo en `π`
  have key (a : Kc S C) {X : α} (hX : Afin o Ω I X) (xπ : X ≤ π) :
      mulE o Ω I O E' (f a).1 X = mulE o Ω I O E a.1 X := by
    rw [S.mulE_eq C' (f a).2 hX hπ hπΩ c x xπ, S.mulE_eq C a.2 hX hπ hπΩ c e xπ]
    refine H.uniq D.hO D'.hE D'.hOE (H.mul_endo D' (bajaL (f a).2 c x))
      (H.mul_endo D (bajaL a.2 c e)) ?_ (baja hX xπ)
    rw [H.mul_uno D' (bajaL (f a).2 c x), fv, S.mulE_eq C a.2 C'.hE hπ hπΩ c e x]
  refine ⟨{ Equiv.ofBijective f ⟨hinj, hsur⟩ with map_mul' := ?_, map_add' := ?_ }, fv⟩
  · intro a b
    show f (a * b) = f a * f b
    apply Subtype.ext
    rw [S.Kc_mulE C', key a (f b).2.1 ((f b).2.2.trans (sup_le c x))]
    exact congrArg Subtype.val (mul_smul a b e')
  · intro a b
    show f (a + b) = f a + f b
    apply Subtype.ext
    rw [S.Kc_addE C']
    exact congrArg Subtype.val (add_smul a b e')

end EspAf

/-! ## Desde las hipótesis de ventana -/

/-- Toda ventana generada de altura ≥ 1 tiene un hiperplano y dos puntos afines (altura ≥ 2). -/
theorem hay_marco {o Ω : α} (hg : Generada o Ω) (hoΩ : o ≤ Ω) (h2 : v o + 2 ≤ v Ω)
    (S : ∀ I, o ≤ I → I ≤ Ω → v I + 1 = v Ω → EspAf o Ω I) :
    ∃ I O E, EspAf o Ω I ∧ Carta.Coord o Ω I O E := by
  obtain ⟨I, hoI, hI, hvI⟩ := EspAf.crece_gen hg (z := v Ω - 1) (by omega)
    (v Ω - 1 - v o).toNat o le_rfl hoΩ (by omega)
  have S := S I hoI hI (by omega)
  have hΩI : ¬ Ω ≤ I := fun h => by have := v_mono h; omega
  obtain ⟨O, hO, -⟩ := S.hay_afin hoΩ le_rfl hΩI
  have hΩO : ¬ Ω ≤ O := fun h => by have := v_mono h; have := hO.1.2; omega
  obtain ⟨E, hE, hEO⟩ : ∃ E, Afin o Ω I E ∧ ¬ E ≤ O := by
    by_contra hno
    push Not at hno
    exact hΩO (S.genera hoΩ le_rfl hΩI fun P hP _ => hno P hP)
  exact ⟨I, O, E, S, hO, hE, fun e => hEO e.ge⟩

/-- **El espacio es `Kⁿ`, desde la ventana.** Ventana generada `[o, Ω]` con tres puntos por recta,
de altura `n + 1 ≥ 4`, en cualquier nivel; `I` un hiperplano y `O ≠ E` puntos fuera de `I`. Valen
las conclusiones de `EspAf.espacio_Kn`, sin suponer Desargues. -/
theorem espacio_Kn_en_ventana {o Ω I O E : α} (hg : Generada o Ω) (h3 : TresPuntos o Ω)
    (hoI : o ≤ I) (hI : I ≤ Ω) (hvI : v I + 1 = v Ω) (C : Carta.Coord o Ω I O E) {n : ℕ}
    (hn3 : 3 ≤ n) (hn : v Ω = v o + 1 + n) :
    ∃ S : EspAf o Ω I,
      ∃ (Φ : Vc S C ≃ₗ[Kc S C] (Fin n → Kc S C))
        (Θ : EspAf.Obj o Ω I ≃o
          {W : AffineSubspace (Kc S C) (Fin n → Kc S C) // (W : Set (Fin n → Kc S C)).Nonempty})
        (Δ : EspAf.ObjI o I ≃o Submodule (Kc S C) (Fin n → Kc S C)),
        (∀ y P, Φ P ∈ (Θ y).1 ↔ P.1 ≤ y.1) ∧
        (∀ y, (finrank (Kc S C) (Θ y).1.direction : ℤ) = v y.1 - v o - 1) ∧
        (∀ d, (finrank (Kc S C) (Δ d) : ℤ) = v d.1 - v o) ∧
        (∀ d y, d.1 ≤ y.1 ↔ Δ d ≤ (Θ y).1.direction) ∧
        (∀ X P Z : Vc S C, X ≠ P →
          (Z.1 ≤ X.1 ⊔ P.1 ↔ ∃ a : Kc S C, Φ Z = Φ X + a • (Φ P - Φ X))) :=
  ⟨.de_altura hg h3 (by omega) hoI hI hvI, EspAf.espacio_Kn _ C hn⟩

/-! ## Recíproco: las hipótesis son necesarias -/

section Reciproco

variable {D W : Type u} [DivisionRing D] [AddCommGroup W] [Module D W] [FiniteDimensional D W]
variable {o Ω : α}

theorem finrank_mas_uno {U : Submodule D W} {x : W} (hx : x ∉ U) :
    finrank D (U ⊔ Submodule.span D {x} : Submodule D W) = finrank D U + 1 := by
  have hx0 : x ≠ 0 := fun h => hx (h ▸ U.zero_mem)
  have hinf : U ⊓ Submodule.span D {x} = ⊥ :=
    disjoint_iff.1 ((Submodule.disjoint_span_singleton' hx0).2 hx)
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq U (Submodule.span D {x})
  rw [hinf, finrank_bot, finrank_span_singleton hx0] at h1
  omega

/-- Entre dos subespacios, el nivel sube al menos lo que sube la dimensión. -/
theorem nivel_cota (e : Set.Icc o Ω ≃o Submodule D W) :
    ∀ (n : ℕ) (U U' : Submodule D W), U ≤ U' → finrank D U' = finrank D U + n →
      v (e.symm U).1 + n ≤ v (e.symm U').1 := by
  intro n
  induction n with
  | zero =>
    intro U U' h _
    have h1 : (e.symm U).1 ≤ (e.symm U').1 := e.symm.monotone h
    simpa using v_mono h1
  | succ n ih =>
    intro U U' h hn
    have hne : ¬ U' ≤ U := fun h' => by rw [le_antisymm h h'] at hn; omega
    obtain ⟨x, hx', hx⟩ := not_le_iff_exists_mem_notMem.1 hne
    have hf := finrank_mas_uno hx
    have hle : U ⊔ Submodule.span D {x} ≤ U' :=
      sup_le h ((Submodule.span_singleton_le_iff_mem _ _).2 hx')
    have h1 := ih _ U' hle (by omega)
    have hlt : U < U ⊔ Submodule.span D {x} :=
      lt_of_le_of_ne le_sup_left fun h' => by rw [← h'] at hf; omega
    have h2 : v (e.symm U).1 < v (e.symm (U ⊔ Submodule.span D {x})).1 :=
      v_lt (Subtype.coe_lt_coe.2 (e.symm.strictMono hlt))
    push_cast; omega

/-- **Nivel y dimensión coinciden** en una ventana isomorfa a un retículo de subespacios de
dimensión igual a su altura. -/
theorem nivel_dim (e : Set.Icc o Ω ≃o Submodule D W) (hoΩ : o ≤ Ω)
    (hN : v Ω = v o + finrank D W) (U : Submodule D W) :
    v (e.symm U).1 = v o + finrank D U := by
  have hb : e.symm ⊥ = ⟨o, le_rfl, hoΩ⟩ :=
    le_antisymm (e.symm_apply_le.2 bot_le) (e.symm ⊥).2.1
  have ht : e.symm ⊤ = ⟨Ω, hoΩ, le_rfl⟩ :=
    le_antisymm (e.symm ⊤).2.2 (e.le_symm_apply.2 le_top)
  have h1 := nivel_cota e (finrank D U) ⊥ U bot_le (by rw [finrank_bot]; omega)
  have h3 := Submodule.finrank_le U
  have h2 := nivel_cota e (finrank D W - finrank D U) U ⊤ le_top (by rw [finrank_top]; omega)
  rw [hb] at h1
  rw [ht] at h2
  simp only at h1 h2
  omega

/-- **Recíproco**: una ventana isomorfa al retículo de subespacios de un espacio vectorial de
dimensión igual a su altura es generada y tiene tres puntos por recta. -/
theorem ventana_de_subespacios (e : Set.Icc o Ω ≃o Submodule D W) (hoΩ : o ≤ Ω)
    (hN : v Ω = v o + finrank D W) : Generada o Ω ∧ TresPuntos o Ω := by
  have hp {x : W} (hx : x ≠ 0) : Pto o (e.symm (Submodule.span D {x})).1 :=
    ⟨(e.symm _).2.1, by rw [nivel_dim e hoΩ hN, finrank_span_singleton hx]; rfl⟩
  constructor
  · intro y hoy hy hne
    have h1 : ¬ (⊤ : Submodule D W) ≤ e ⟨y, hoy, hy⟩ := by
      intro h
      have h2 : (⟨Ω, hoΩ, le_rfl⟩ : Set.Icc o Ω) ≤ ⟨y, hoy, hy⟩ :=
        e.le_iff_le.1 (le_top.trans h)
      exact hne (le_antisymm hy h2)
    obtain ⟨x, -, hx⟩ := not_le_iff_exists_mem_notMem.1 h1
    have hx0 : x ≠ 0 := fun h => hx (h ▸ Submodule.zero_mem _)
    refine ⟨_, hp hx0, (e.symm _).2.2, fun h => hx ?_⟩
    have h2 : e.symm (Submodule.span D {x}) ≤ ⟨y, hoy, hy⟩ := h
    exact (e.symm_apply_le.1 h2) (Submodule.mem_span_singleton_self x)
  · intro a b ha hb haΩ hbΩ hab
    have gen {q : α} (hq : Pto o q) (hqΩ : q ≤ Ω) :
        ∃ x : W, x ≠ 0 ∧ e ⟨q, hq.1, hqΩ⟩ = Submodule.span D {x} := by
      have h1 := nivel_dim e hoΩ hN (e ⟨q, hq.1, hqΩ⟩)
      rw [e.symm_apply_apply] at h1
      have h2 := hq.2
      simp only at h1
      have h3 : finrank D (e ⟨q, hq.1, hqΩ⟩) = 1 := by omega
      have h4 : e ⟨q, hq.1, hqΩ⟩ ≠ ⊥ := fun h => by rw [h, finrank_bot] at h3; omega
      obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1 h4
      exact ⟨x, hx0, (Submodule.eq_of_le_of_finrank_eq
        ((Submodule.span_singleton_le_iff_mem _ _).2 hx)
        (by rw [finrank_span_singleton hx0, h3])).symm⟩
    obtain ⟨x, hx, ex⟩ := gen ha haΩ
    obtain ⟨y, hy, ey⟩ := gen hb hbΩ
    have mx : x ∈ Submodule.span D {x} := Submodule.mem_span_singleton_self x
    have my : y ∈ Submodule.span D {y} := Submodule.mem_span_singleton_self y
    have nyx : y ∉ Submodule.span D {x} := by
      intro h
      have h1 : e ⟨b, hb.1, hbΩ⟩ ≤ e ⟨a, ha.1, haΩ⟩ := by
        rw [ex, ey]; exact (Submodule.span_singleton_le_iff_mem _ _).2 h
      exact hab (pto_eq hb ha (e.le_iff_le.1 h1)).symm
    have nxy : x ∉ Submodule.span D {y} := by
      intro h
      have h1 : e ⟨a, ha.1, haΩ⟩ ≤ e ⟨b, hb.1, hbΩ⟩ := by
        rw [ex, ey]; exact (Submodule.span_singleton_le_iff_mem _ _).2 h
      exact hab (pto_eq ha hb (e.le_iff_le.1 h1))
    have hs0 : x + y ≠ 0 := by
      intro h
      exact nxy (eq_neg_of_add_eq_zero_left h ▸ Submodule.neg_mem _ my)
    have hoab : o ≤ a ⊔ b := ha.1.trans le_sup_left
    refine ⟨_, hp hs0, ?_, ?_, ?_⟩
    · have h1 : e.symm (Submodule.span D {x + y}) ≤ ⟨a ⊔ b, hoab, sup_le haΩ hbΩ⟩ := by
        rw [e.symm_apply_le, Submodule.span_singleton_le_iff_mem]
        have h2 : e ⟨a, ha.1, haΩ⟩ ≤ e ⟨a ⊔ b, hoab, sup_le haΩ hbΩ⟩ :=
          e.monotone (show a ≤ a ⊔ b from le_sup_left)
        have h3 : e ⟨b, hb.1, hbΩ⟩ ≤ e ⟨a ⊔ b, hoab, sup_le haΩ hbΩ⟩ :=
          e.monotone (show b ≤ a ⊔ b from le_sup_right)
        exact Submodule.add_mem _ (h2 (ex ▸ mx)) (h3 (ey ▸ my))
      exact h1
    · intro h
      have h1 : e.symm (Submodule.span D {x + y}) ≤ ⟨a, ha.1, haΩ⟩ := h.le
      have h2 := (e.symm_apply_le.1 h1) (Submodule.mem_span_singleton_self _)
      rw [ex] at h2
      exact nyx (by simpa using Submodule.sub_mem _ h2 mx)
    · intro h
      have h1 : e.symm (Submodule.span D {x + y}) ≤ ⟨b, hb.1, hbΩ⟩ := h.le
      have h2 := (e.symm_apply_le.1 h1) (Submodule.mem_span_singleton_self _)
      rw [ey] at h2
      exact nxy (by simpa using Submodule.sub_mem _ h2 my)

end Reciproco

/-- **Veblen–Young completo, en todo nivel.** Una ventana `[o, Ω]` de altura `N ≥ 4`, sobre un
fondo de cualquier nivel, es el retículo de subespacios de `K^N` para algún anillo de división `K`
**si y solo si** es generada y toda recta tiene tres puntos. -/
theorem veblen_young {o Ω : α} (hoΩ : o ≤ Ω) {N : ℕ} (hN4 : 4 ≤ N) (hN : v Ω = v o + N) :
    Generada o Ω ∧ TresPuntos o Ω ↔
      ∃ (K : Type u) (_ : DivisionRing K), Nonempty (Set.Icc o Ω ≃o Submodule K (Fin N → K)) := by
  constructor
  · rintro ⟨hg, h3⟩
    obtain ⟨I, O, E, S, C⟩ := hay_marco hg hoΩ (by omega)
      (fun I h1 h2 h4 => .de_altura hg h3 (by omega) h1 h2 h4)
    obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
    obtain ⟨hf, hd⟩ := EspAf.dim_total (S := S) (C := C) (n := n) (by push_cast at hN; omega)
    refine ⟨Kc S C, inferInstance, ⟨(S.isoTotal C).trans (Submodule.orderIsoMapComap
      (LinearEquiv.ofFinrankEq _ _ ?_))⟩⟩
    rw [Module.finrank_prod, finrank_self, hd, finrank_fin_fun, add_comm]
  · rintro ⟨K, _, ⟨e⟩⟩
    exact ventana_de_subespacios e hoΩ (by rw [finrank_fin_fun]; exact hN)

end HilbertIIIV
