import Dimz.Indep.Duplicado
import OrdenFinal.Rectas
import OrdenFinal.Modelos

/-!
# Ax1 sigue siendo independiente con el orden

El orden del sistema (AxO1, AxO2) se lee en el cociente `𝒞/≅` (`AxO1S`, `AxO2S`, sobre la
`EstructuraO` que da `Hilbert.Puente`, que no usa Ax1). El cociente solo depende de `δ`, `u` y `≅`,
y el único axioma que mira dentro de una clase de congruencia es Ax1.

* `AxO1_restr`, `AxO2_restr`: AxO1 y AxO2 pasan a un subretículo cerrado hacia arriba (por ejemplo
  los objetos sobre una cota) a través de una inmersión que conserva orden, nivel, `⊔` y `⊓`.
* `AxO1S_iso`, `AxO2S_iso`: si el cociente de un modelo es isomorfo (con el nivel) a un retículo
  con valuación que cumple AxO1 y AxO2, el modelo cumple AxO1S y AxO2S.
* `isoDup`: el duplicado de un objeto (`Dimz.Dup`) tiene **el mismo cociente** que el modelo de
  partida.
* `dupLin_orden`: el duplicado de **cualquier** objeto de `Lin K`, con `K` cuerpo ordenado, tiene
  una separación compatible, no vacía en todo nivel.
* `ax1_independiente_con_orden`: para todo `n ∈ ℤ` (también negativo) hay un duplicado en `Lin ℝ`
  de un objeto de nivel `n` que falla Ax1, cumple Ax2–Ax5 y tiene separación compatible.
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace Ax1Orden

open Orden Resto Resto.Valuado OrdenFinal Hilbert Hilbert.Puente Dimz Dimz.Sato
  Dimz.Conglomerado Dimz.EstructuraConglomerado

attribute [local instance] EstructuraConglomerado.congSetoid

/-! ## 1. Restricción a un subretículo cerrado hacia arriba -/

section Restr

variable {α β : Type*} [Lattice α] [Valuado α] [Lattice β] [Valuado β] (ι : β → α)
  (hle : ∀ x y, ι x ≤ ι y ↔ x ≤ y) (hv : ∀ x, v (ι x) = v x)

include hle hv

theorem pto_r {o X : β} : Pto (ι o) (ι X) ↔ Pto o X := by
  unfold Pto; rw [hle, hv, hv]

theorem rec_r {o X : β} : Rec (ι o) (ι X) ↔ Rec o X := by
  unfold Rec; rw [hle, hv, hv]

theorem pla_r {o X : β} : Pla (ι o) (ι X) ↔ Pla o X := by
  unfold Pla; rw [hle, hv, hv]

theorem ptos_r {o ℓ X : β} : ι X ∈ Ptos (ι o) (ι ℓ) ↔ X ∈ Ptos o ℓ := by
  unfold Ptos; simp only [Set.mem_ofPred_eq]; rw [pto_r ι hle hv, hle]

omit hv in
theorem inj_r {X Y : β} (e : ι X = ι Y) : X = Y :=
  le_antisymm ((hle X Y).1 (le_of_eq e)) ((hle Y X).1 (le_of_eq e.symm))

/-- **AxO1 pasa a un subretículo cerrado hacia arriba.** -/
theorem AxO1_restr (hup : ∀ x y, ι x ≤ y → ∃ z, ι z = y) {S : α → α → α → α → Prop}
    (h : AxO1 S) : AxO1 (fun a b c d => S (ι a) (ι b) (ι c) (ι d)) := by
  intro o ℓ hℓ
  have hs := h (ι o) (ι ℓ) ((rec_r ι hle hv).2 hℓ)
  have hc := Sep.comap hs ι (fun X hX => (ptos_r ι hle hv).2 hX)
    (fun X _ Y _ e => inj_r ι hle e)
    (fun Y hY => by
      obtain ⟨Z, rfl⟩ := hup o Y hY.1.1
      exact ⟨Z, (ptos_r ι hle hv).1 hY, rfl⟩)
  convert hc using 1
  funext a b c d
  apply propext
  unfold SepEn
  constructor
  · rintro ⟨h0, ha, hb, hc', hd⟩
    exact ⟨ha, hb, hc', hd, h0, (ptos_r ι hle hv).2 ha, (ptos_r ι hle hv).2 hb,
      (ptos_r ι hle hv).2 hc', (ptos_r ι hle hv).2 hd⟩
  · rintro ⟨ha, hb, hc', hd, h0, -⟩
    exact ⟨h0, ha, hb, hc', hd⟩

/-- **AxO2 pasa a un subretículo cerrado hacia arriba** (con `⊔` y `⊓` conservados). -/
theorem AxO2_restr (hsup : ∀ x y, ι (x ⊔ y) = ι x ⊔ ι y) (hinf : ∀ x y, ι (x ⊓ y) = ι x ⊓ ι y)
    {S : α → α → α → α → Prop} (h : AxO2 S) :
    AxO2 (fun a b c d => S (ι a) (ι b) (ι c) (ι d)) := by
  intro o P ℓ m Z hP hℓ hm hℓP hmP hZ hZP hZℓ hZm a b c d hs
  obtain ⟨h0, ha, hb, hc, hd⟩ := hs
  have := h (ι o) (ι P) (ι ℓ) (ι m) (ι Z) ((pla_r ι hle hv).2 hP) ((rec_r ι hle hv).2 hℓ)
    ((rec_r ι hle hv).2 hm) ((hle _ _).2 hℓP) ((hle _ _).2 hmP) ((pto_r ι hle hv).2 hZ)
    ((hle _ _).2 hZP) (fun e => hZℓ ((hle _ _).1 e)) (fun e => hZm ((hle _ _).1 e))
    (ι a) (ι b) (ι c) (ι d)
    ⟨h0, (ptos_r ι hle hv).2 ha, (ptos_r ι hle hv).2 hb, (ptos_r ι hle hv).2 hc,
      (ptos_r ι hle hv).2 hd⟩
  simp only [← hsup, ← hinf] at this
  obtain ⟨h1, h2, h3, h4, h5⟩ := this
  exact ⟨h1, (ptos_r ι hle hv).1 h2, (ptos_r ι hle hv).1 h3, (ptos_r ι hle hv).1 h4,
    (ptos_r ι hle hv).1 h5⟩

end Restr

/-! ## 2. Del cociente a un retículo con valuación -/

section Iso

variable {P : Type*} [EstructuraO P] [Hilbert.ModularO P] {α : Type*} [Lattice α] [Valuado α]
  (Φ : P ≃o α) (hδ : ∀ x, v (Φ x) = EstructuraO.δ x)

/-- La inmersión de los objetos sobre `L` en `α`. -/
def ιL (L : P) : Arriba L → α := fun x => Φ x.1

include hδ

theorem ιL_le (L : P) (x y : Arriba L) : ιL Φ L x ≤ ιL Φ L y ↔ x ≤ y :=
  Φ.le_iff_le.trans Arriba.le_iff.symm

theorem ιL_v (L : P) (x : Arriba L) : v (ιL Φ L x) = v x := hδ x.1

omit hδ in
theorem ιL_sup (L : P) (x y : Arriba L) : ιL Φ L (x ⊔ y) = ιL Φ L x ⊔ ιL Φ L y := by
  unfold ιL; rw [Arriba.coe_sup]; exact map_sup Φ x.1 y.1

omit hδ in
theorem ιL_inf (L : P) (x y : Arriba L) : ιL Φ L (x ⊓ y) = ιL Φ L x ⊓ ιL Φ L y := by
  unfold ιL
  have h1 : IsGLB {x.1, y.1} (x ⊓ y).1 := Arriba.isGLB_inf x y
  have h2 : IsGLB (Φ '' {x.1, y.1}) (Φ (x ⊓ y).1) := Φ.isGLB_image'.2 h1
  rw [Set.image_pair] at h2
  exact h2.unique isGLB_pair

omit hδ in
theorem ιL_up (L : P) (x : Arriba L) (y : α) (h : ιL Φ L x ≤ y) : ∃ z, ιL Φ L z = y := by
  refine ⟨⟨Φ.symm y, x.2.trans (Φ.le_symm_apply.2 h)⟩, ?_⟩
  unfold ιL; exact Φ.apply_symm_apply y

/-- **AxO1 en `α` da AxO1S en el modelo.** -/
theorem AxO1S_iso {S : α → α → α → α → Prop} (h : AxO1 S) :
    AxO1S (P := P) (fun a b c d => S (Φ a) (Φ b) (Φ c) (Φ d)) := fun L =>
  AxO1_restr (ιL Φ L) (ιL_le Φ hδ L) (ιL_v Φ hδ L) (fun x y => ιL_up Φ L x y) h

/-- **AxO2 en `α` da AxO2S en el modelo.** -/
theorem AxO2S_iso {S : α → α → α → α → Prop} (h : AxO2 S) :
    AxO2S (P := P) (fun a b c d => S (Φ a) (Φ b) (Φ c) (Φ d)) := fun L =>
  AxO2_restr (ιL Φ L) (ιL_le Φ hδ L) (ιL_v Φ hδ L) (ιL_sup Φ L) (ιL_inf Φ L) h

end Iso

/-! ## 3. El duplicado tiene el mismo cociente -/

section Dup

variable {𝒟 : Type*} [EstructuraConglomerado 𝒟] {a0 b0 : 𝒟} [Fact (t a0 b0)]
  (hcong : ∀ x y : 𝒟, x ≅ₜ y ↔ x = y)

/-- **El cociente del duplicado es el cociente de `𝒟`.** -/
def isoDup : ClaseO (Dup 𝒟 a0 b0) ≃o ClaseO 𝒟 where
  toFun := Quotient.lift (fun x => (⟦Dup.π x⟧ : ClaseO 𝒟))
    (fun x y h => Quotient.sound ((hcong _ _).2 ((Dup.cong_iff hcong x y).1 h)))
  invFun := Quotient.lift (fun y => (⟦Dup.sm y⟧ : ClaseO (Dup 𝒟 a0 b0)))
    (fun y y' h => by rw [(hcong y y').1 h])
  left_inv q := by
    induction q using Quotient.inductionOn with
    | h x => exact Quotient.sound ((Dup.cong_iff hcong _ _).2 rfl)
  right_inv q := by
    induction q using Quotient.inductionOn with
    | h y => rfl
  map_rel_iff' {a b} := by
    induction a using Quotient.inductionOn with
    | h x =>
    induction b using Quotient.inductionOn with
    | h y =>
      change Dup.π x ≤ᵤ Dup.π y ↔ x ≤ᵤ y
      exact (Dup.u_iff hcong x y).symm

theorem isoDup_mk (x : Dup 𝒟 a0 b0) : isoDup hcong ⟦x⟧ = ⟦Dup.π x⟧ := rfl

theorem isoDup_δ (q : ClaseO (Dup 𝒟 a0 b0)) : δC (isoDup hcong q) = δC q := by
  induction q using Quotient.inductionOn with
  | h x => exact Dup.hδ x

end Dup

/-! ## 4. Si `𝒟` es un `RedModular`, el cociente del duplicado es `𝒟` mismo -/

section Red

variable {Q : Type*} [Lattice Q] [RedModular Q] {a0 b0 : Q} [Fact (t a0 b0)]

/-- En un `RedModular` `≅` es la igualdad y `u` es `≤`: el cociente del duplicado es `Q`. -/
def isoDupRed : ClaseO (Dup Q a0 b0) ≃o Q where
  toFun := Quotient.lift (fun x => Dup.π x)
    (fun x y h => (Dup.cong_iff (fun _ _ => RedModular.cong_iff) x y).1 h)
  invFun := fun y => ⟦Dup.sm y⟧
  left_inv q := by
    induction q using Quotient.inductionOn with
    | h x => exact Quotient.sound ((Dup.cong_iff (fun _ _ => RedModular.cong_iff) _ _).2 rfl)
  right_inv _ := rfl
  map_rel_iff' {a b} := by
    induction a using Quotient.inductionOn with
    | h x =>
    induction b using Quotient.inductionOn with
    | h y =>
      change Dup.π x ≤ Dup.π y ↔ x ≤ᵤ y
      rw [Dup.u_iff (fun _ _ => RedModular.cong_iff) x y, RedModular.u_iff]

theorem isoDupRed_v (q : ClaseO (Dup Q a0 b0)) : v (isoDupRed q) = δC q := by
  induction q using Quotient.inductionOn with
  | h x =>
    change RedModular.δr (Dup.π x) = δ x
    rw [← RedModular.delta_eq, Dup.hδ]

/-- Todo objeto de un `RedModular` tiene dos `t`-sucesores distintos. -/
theorem dos_sucesores (A : Q) : ∃ B C : Q, t A B ∧ t A C ∧ B ≠ C := by
  obtain ⟨⟨B, -, hAB⟩, -⟩ := EstructuraConglomerado.D1 A
  have hAB' := (RedModular.t_iff A B).1 hAB
  obtain ⟨D, hAD, hD, hX⟩ := RedModular.fuera B A hAB'.1
  refine ⟨B, D, hAB, (RedModular.t_iff A D).2 ⟨hAD, hD⟩, fun e => ?_⟩
  have := RedModular.delta_le (hX B le_rfl (le_of_eq e))
  have h2 := hAB'.2
  omega

end Red

/-! ## 5. Caso general: todo modelo ordenado con `≅` igual a `=` da un duplicado ordenado -/

section General

variable {P Q : Type*} [EstructuraO P] [Hilbert.ModularO P] [EstructuraO Q] [Hilbert.ModularO Q]
  (ψ : P ≃o Q) (hδ : ∀ x, EstructuraO.δ (ψ x) = EstructuraO.δ x)

/-- La inmersión de `Arriba L` en `Arriba (ψ L)`. -/
def κ (L : P) : Arriba L → Arriba (ψ L) := fun x => ⟨ψ x.1, ψ.monotone x.2⟩

theorem κ_le (L : P) (x y : Arriba L) : κ ψ L x ≤ κ ψ L y ↔ x ≤ y :=
  ψ.le_iff_le.trans Arriba.le_iff.symm

include hδ in
theorem κ_v (L : P) (x : Arriba L) : v (κ ψ L x) = v x := hδ x.1

theorem κ_sup (L : P) (x y : Arriba L) : κ ψ L (x ⊔ y) = κ ψ L x ⊔ κ ψ L y := by
  apply Subtype.ext
  change ψ (x ⊔ y).1 = (κ ψ L x).1 ⊔ (κ ψ L y).1
  rw [Arriba.coe_sup]; exact map_sup ψ x.1 y.1

theorem κ_inf (L : P) (x y : Arriba L) : κ ψ L (x ⊓ y) = κ ψ L x ⊓ κ ψ L y := by
  apply Subtype.ext
  have h1 : IsGLB {x.1, y.1} (x ⊓ y).1 := Arriba.isGLB_inf x y
  have h2 : IsGLB (ψ '' {x.1, y.1}) (ψ (x ⊓ y).1) := ψ.isGLB_image'.2 h1
  rw [Set.image_pair] at h2
  exact h2.unique (Arriba.isGLB_inf (κ ψ L x) (κ ψ L y))

theorem κ_up (L : P) (y : Arriba (ψ L)) : ∃ z, κ ψ L z = y :=
  ⟨⟨ψ.symm y.1, ψ.le_symm_apply.2 y.2⟩, Subtype.ext (ψ.apply_symm_apply y.1)⟩

include hδ in
/-- **AxO1S pasa por un isomorfismo de cocientes que respeta el nivel.** -/
theorem AxO1S_trans {S : Q → Q → Q → Q → Prop} (h : AxO1S S) :
    AxO1S (P := P) (fun a b c d => S (ψ a) (ψ b) (ψ c) (ψ d)) := fun L =>
  AxO1_restr (κ ψ L) (κ_le ψ L) (κ_v ψ hδ L) (fun _ y _ => κ_up ψ L y) (h (ψ L))

include hδ in
/-- **AxO2S pasa por un isomorfismo de cocientes que respeta el nivel.** -/
theorem AxO2S_trans {S : Q → Q → Q → Q → Prop} (h : AxO2S S) :
    AxO2S (P := P) (fun a b c d => S (ψ a) (ψ b) (ψ c) (ψ d)) := fun L =>
  AxO2_restr (κ ψ L) (κ_le ψ L) (κ_v ψ hδ L) (κ_sup ψ L) (κ_inf ψ L) (h (ψ L))

end General

section DupGeneral

variable {𝒟 : Type*} [EstructuraConglomerado 𝒟] [Ax2O 𝒟] [Ax3O 𝒟]
  [EstructuraConglomerado.ModularO 𝒟] {a0 b0 : 𝒟} [Fact (t a0 b0)]
  (hcong : ∀ x y : 𝒟, x ≅ₜ y ↔ x = y) [Ax2O (Dup 𝒟 a0 b0)] [Ax3O (Dup 𝒟 a0 b0)]
  [EstructuraConglomerado.ModularO (Dup 𝒟 a0 b0)]

/-- **Duplicar un objeto no cambia el orden.** Si el cociente de `𝒟` tiene una separación
compatible `S`, la misma separación, leída por `isoDup`, es compatible en el duplicado. -/
theorem dup_orden {S : ClaseO 𝒟 → ClaseO 𝒟 → ClaseO 𝒟 → ClaseO 𝒟 → Prop}
    (h1 : AxO1S S) (h2 : AxO2S S) :
    AxO1S (P := ClaseO (Dup 𝒟 a0 b0))
        (fun a b c d => S (isoDup hcong a) (isoDup hcong b) (isoDup hcong c) (isoDup hcong d)) ∧
      AxO2S (P := ClaseO (Dup 𝒟 a0 b0))
        (fun a b c d => S (isoDup hcong a) (isoDup hcong b) (isoDup hcong c) (isoDup hcong d)) := by
  constructor
  · exact AxO1S_trans (P := ClaseO (Dup 𝒟 a0 b0)) (Q := ClaseO 𝒟) (isoDup hcong)
      (isoDup_δ hcong) h1
  · exact AxO2S_trans (P := ClaseO (Dup 𝒟 a0 b0)) (Q := ClaseO 𝒟) (isoDup hcong)
      (isoDup_δ hcong) h2

end DupGeneral

/-! ## 6. El duplicado de un objeto de `Lin K` -/

section Lin

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  (a0 b0 : Lin K) [Fact (t a0 b0)]

instance instAx3OrdenLin : Ax3Orden (Lin K) := ax3O_iff_ax3Orden.1 inferInstance

instance instAx2O : Ax2O (Dup (Lin K) a0 b0) :=
  (Dup.resto (a0 := a0) (b0 := b0) (fun _ _ => RedModular.cong_iff)).1

instance instAx3O : Ax3O (Dup (Lin K) a0 b0) :=
  ax3O_iff_ax3Orden.2 (Dup.resto (a0 := a0) (b0 := b0) (fun _ _ => RedModular.cong_iff)).2.1

instance instModularO : EstructuraConglomerado.ModularO (Dup (Lin K) a0 b0) :=
  (Dup.resto (a0 := a0) (b0 := b0) (fun _ _ => RedModular.cong_iff)).2.2.1

instance instAxDireccion : AxDireccion (Dup (Lin K) a0 b0) :=
  (Dup.resto (a0 := a0) (b0 := b0) (fun _ _ => RedModular.cong_iff)).2.2.2

/-- El isomorfismo del cociente del duplicado con `Lin K`. -/
noncomputable def Φ : ClaseO (Dup (Lin K) a0 b0) ≃o Lin K := isoDupRed

theorem Φ_v (q : ClaseO (Dup (Lin K) a0 b0)) : v (Φ a0 b0 q) = EstructuraO.δ q := by
  exact isoDupRed_v q

/-- La separación del duplicado: la de la razón doble, leída en el cociente. -/
noncomputable def sepDup : ClaseO (Dup (Lin K) a0 b0) → ClaseO (Dup (Lin K) a0 b0) →
    ClaseO (Dup (Lin K) a0 b0) → ClaseO (Dup (Lin K) a0 b0) → Prop :=
  fun a b c d => OK.linSep (Φ a0 b0 a) (Φ a0 b0 b) (Φ a0 b0 c) (Φ a0 b0 d)

/-- **El duplicado de cualquier objeto de `Lin K` tiene separación compatible.** -/
theorem dupLin_orden : AxO1S (sepDup a0 b0) ∧ AxO2S (sepDup a0 b0) :=
  ⟨AxO1S_iso (Φ a0 b0) (Φ_v a0 b0) (linOrd_AxO1_AxO2 K).1,
    AxO2S_iso (Φ a0 b0) (Φ_v a0 b0) (linOrd_AxO1_AxO2 K).2⟩

instance : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective

/-- **El orden del duplicado no es vacío en ningún nivel**: para todo `n ∈ ℤ` hay cuatro puntos
de nivel `n`, sobre un fondo de nivel `n - 1`, separados. -/
theorem dupLin_no_vacio (n : ℤ) : ∃ a b c d : ClaseO (Dup (Lin K) a0 b0),
    EstructuraO.δ a = n ∧ EstructuraO.δ b = n ∧ EstructuraO.δ c = n ∧ EstructuraO.δ d = n ∧
      sepDup a0 b0 a b c d := by
  classical
  have hℓ := OrdenFinal.rec_techoN (K := K) (n - 1)
  have hinf := rec_infinita hℓ
  obtain ⟨x, hx⟩ := hinf.nonempty
  obtain ⟨y, hy, hyx⟩ := hinf.exists_notMem_finset {x}
  obtain ⟨z, hz, hzxy⟩ := hinf.exists_notMem_finset {x, y}
  simp only [Finset.mem_singleton] at hyx
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hzxy
  have hs := (linOrd_AxO1_AxO2 K).1 _ _ hℓ
  obtain ⟨w, hw⟩ := hs.ext hx hy hz (Ne.symm hyx) (Ne.symm hzxy.1) (Ne.symm hzxy.2)
  have hw' := hs.mem hw
  have lev : ∀ p ∈ Ptos (pisoN (K := K) (n - 1)) (techoN (n - 1)),
      EstructuraO.δ ((Φ a0 b0).symm p) = n := by
    intro p hp
    rw [← Φ_v, OrderIso.apply_symm_apply, hp.1.2, v_pisoN]; ring
  refine ⟨(Φ a0 b0).symm x, (Φ a0 b0).symm y, (Φ a0 b0).symm z, (Φ a0 b0).symm w,
    lev _ hx, lev _ hy, lev _ hz, lev _ hw'.2.2.2, ?_⟩
  unfold sepDup
  simp only [OrderIso.apply_symm_apply]
  exact hw.1

end Lin

/-! ## 7. Ax1 sigue siendo independiente con el orden -/

/-- **Ax1 no se deduce del resto del sistema con una separación compatible**, en todo nivel:
para todo `n ∈ ℤ` (también negativo) hay un objeto `a0` de `Lin ℝ` de nivel `n` cuyo duplicado
falla Ax1, cumple D0–D2, Ax2, Ax3, Ax4 y Ax5, y tiene una separación compatible (AxO1 y AxO2 en
el cociente) que no es vacía en ningún nivel. -/
theorem ax1_independiente_con_orden (n : ℤ) :
    ∃ (a0 b0 : Lin ℝ) (_ : Fact (t a0 b0)), δ a0 = n ∧
      ¬ Ax1 (Dup (Lin ℝ) a0 b0) ∧ Ax2O (Dup (Lin ℝ) a0 b0) ∧ Ax3O (Dup (Lin ℝ) a0 b0) ∧
      EstructuraConglomerado.ModularO (Dup (Lin ℝ) a0 b0) ∧ AxDireccion (Dup (Lin ℝ) a0 b0) ∧
      AxO1S (sepDup a0 b0) ∧ AxO2S (sepDup a0 b0) ∧
      ∀ k : ℤ, ∃ a b c d : ClaseO (Dup (Lin ℝ) a0 b0),
        EstructuraO.δ a = k ∧ EstructuraO.δ b = k ∧ EstructuraO.δ c = k ∧
          EstructuraO.δ d = k ∧ sepDup a0 b0 a b c d := by
  obtain ⟨b0, c0, hb, hc, hne⟩ := dos_sucesores (pisoN (K := ℝ) n)
  have : Fact (t (pisoN (K := ℝ) n) b0) := ⟨hb⟩
  refine ⟨pisoN n, b0, inferInstance, ?_, Dup.no_ax1 c0 hc hne.symm, inferInstance,
    inferInstance, inferInstance, inferInstance, (dupLin_orden _ _).1, (dupLin_orden _ _).2,
    fun k => dupLin_no_vacio _ _ k⟩
  rw [RedModular.delta_eq]
  exact v_pisoN n

end Ax1Orden
