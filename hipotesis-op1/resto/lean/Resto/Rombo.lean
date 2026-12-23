import Resto.Valuacion
import Dimz.Exponentes

/-!
# El rombo `M3`: la distributividad no se deduce de Ax4, y las Props. 107 y 108 fallan

En un retículo con valuación, un **rombo** es `A ≤ X, Y, Z ≤ B` con niveles `n, n+1, n+1, n+1,
n+2` y `X, Y, Z` distintos. En él:

* `D X Y Z = 1` (`D_rombo`): la ley distributiva de tres objetos falla y
  `v(X ⊔ Y ⊔ Z) = IE₃ − 1` (`rombo_ie3`).
* **Prop. 107, ida, falla** (`prop107_ida_falla`): familia `(Y, Z, A)` con pivote `X`; vale
  `X ⊔ ⋀(Y,Z,A) = ⋀(X ⊔ ·)`, pero `v(⋁) ≠ IE`.
* **Prop. 107, vuelta, falla** (`prop107_vuelta_falla`): familia `(Y, Z, B)` con pivote `X`;
  vale `v(⋁) = IE`, pero `X ⊔ ⋀(Y,Z,B) ≠ ⋀(X ⊔ ·)`.
* **Prop. 108 falla** (`prop108_falla`): familia `(Y, Z, A)` con pivote `X`; vale la forma con
  supremos y no la forma con ínfimos.

`Lin K` (subespacios conmensurables, modelo del sistema completo de la opción 1 sin paralelas)
tiene un rombo (`Dimz.Sato.rombo`), así que todo lo anterior ocurre en un modelo de la opción 1.
-/

set_option linter.unusedSectionVars false

namespace Resto

open Valuado

/-- Todo retículo graduado modular (`RedModular`, modelos sin paralelas) es un retículo con
valuación. -/
noncomputable instance instValuadoRed (P : Type*) [Lattice P] [Dimz.RedModular P] : Valuado P where
  v := Dimz.RedModular.δr
  v_lt h := Dimz.RedModular.mono _ _ h
  v_mod := Dimz.RedModular.modular

variable {α : Type*} [Lattice α] [Valuado α]

/-- Un rombo `M3` graduado. -/
structure Rombo (A X Y Z B : α) : Prop where
  AX : A ≤ X
  AY : A ≤ Y
  AZ : A ≤ Z
  XB : X ≤ B
  YB : Y ≤ B
  ZB : Z ≤ B
  vX : v X = v A + 1
  vY : v Y = v A + 1
  vZ : v Z = v A + 1
  vB : v B = v A + 2
  XY : X ≠ Y
  XZ : X ≠ Z
  YZ : Y ≠ Z

/-- Dos átomos distintos de un intervalo de altura 2 se cortan en el piso y se unen en el
techo. -/
theorem atomos {A X Y B : α} (hAX : A ≤ X) (hAY : A ≤ Y) (hXB : X ≤ B) (hYB : Y ≤ B)
    (vX : v X = v A + 1) (vY : v Y = v A + 1) (vB : v B = v A + 2) (hXY : X ≠ Y) :
    X ⊓ Y = A ∧ X ⊔ Y = B := by
  have hlt : X ⊓ Y < X := by
    refine lt_of_le_of_ne inf_le_left fun h => hXY (eq_of_le_v ?_ (by rw [vX, vY]))
    rw [← h]; exact inf_le_right
  have h1 := v_lt hlt
  have h2 := v_mono (le_inf hAX hAY)
  have h3 := v_mono (sup_le hXB hYB)
  have h4 := v_mod X Y
  exact ⟨(eq_of_le_v (le_inf hAX hAY) (by omega)).symm, eq_of_le_v (sup_le hXB hYB) (by omega)⟩

variable {A X Y Z B : α}

theorem Rombo.inf_XY (h : Rombo A X Y Z B) : X ⊓ Y = A :=
  (atomos h.AX h.AY h.XB h.YB h.vX h.vY h.vB h.XY).1
theorem Rombo.sup_XY (h : Rombo A X Y Z B) : X ⊔ Y = B :=
  (atomos h.AX h.AY h.XB h.YB h.vX h.vY h.vB h.XY).2
theorem Rombo.inf_XZ (h : Rombo A X Y Z B) : X ⊓ Z = A :=
  (atomos h.AX h.AZ h.XB h.ZB h.vX h.vZ h.vB h.XZ).1
theorem Rombo.sup_XZ (h : Rombo A X Y Z B) : X ⊔ Z = B :=
  (atomos h.AX h.AZ h.XB h.ZB h.vX h.vZ h.vB h.XZ).2
theorem Rombo.inf_YZ (h : Rombo A X Y Z B) : Y ⊓ Z = A :=
  (atomos h.AY h.AZ h.YB h.ZB h.vY h.vZ h.vB h.YZ).1
theorem Rombo.sup_YZ (h : Rombo A X Y Z B) : Y ⊔ Z = B :=
  (atomos h.AY h.AZ h.YB h.ZB h.vY h.vZ h.vB h.YZ).2

theorem Rombo.ne_AX (h : Rombo A X Y Z B) : A ≠ X := fun e => by have := h.vX; rw [e] at this; omega
theorem Rombo.ne_AY (h : Rombo A X Y Z B) : A ≠ Y := fun e => by have := h.vY; rw [e] at this; omega
theorem Rombo.ne_AZ (h : Rombo A X Y Z B) : A ≠ Z := fun e => by have := h.vZ; rw [e] at this; omega
theorem Rombo.ne_BX (h : Rombo A X Y Z B) : B ≠ X := fun e => by
  have := h.vX; have := h.vB; rw [e] at *; omega
theorem Rombo.ne_BY (h : Rombo A X Y Z B) : B ≠ Y := fun e => by
  have := h.vY; have := h.vB; rw [e] at *; omega
theorem Rombo.ne_BZ (h : Rombo A X Y Z B) : B ≠ Z := fun e => by
  have := h.vZ; have := h.vB; rw [e] at *; omega
theorem Rombo.ne_AB (h : Rombo A X Y Z B) : A ≠ B := fun e => by
  have := h.vB; rw [e] at this; omega

/-- **En el rombo el defecto de distributividad es 1.** -/
theorem D_rombo (h : Rombo A X Y Z B) : D X Y Z = 1 := by
  have e1 : X ⊔ Y ⊔ Z = B := by rw [h.sup_XY]; exact sup_eq_left.2 h.ZB
  have e2 : X ⊓ Y ⊓ Z = A := by rw [h.inf_XY]; exact inf_eq_left.2 h.AZ
  unfold D
  rw [e1, e2, h.sup_XY, h.sup_XZ, h.sup_YZ, h.vX, h.vY, h.vZ, h.vB]
  ring

/-- **Prop. 104 falla en el rombo**: `v(X ⊔ Y ⊔ Z) = IE₃ − 1 ≠ IE₃`. -/
theorem rombo_ie3 (h : Rombo A X Y Z B) : v (X ⊔ Y ⊔ Z) = IE3 X Y Z - 1 := by
  rw [rombo3, D_rombo h]

theorem rombo_no_distrib (h : Rombo A X Y Z B) : X ⊓ (Y ⊔ Z) ≠ (X ⊓ Y) ⊔ (X ⊓ Z) := by
  rw [Ne, dist_inf_iff, D_rombo h]; omega

/-! ## Inclusión-exclusión de tres índices -/

theorem IE_tres {ι : Type*} [DecidableEq ι] (f : ι → α) {a b c : ι} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) : IE f {a, b, c} = IE3 (f a) (f b) (f c) := by
  have ha : a ∉ ({b, c} : Finset ι) := by simp [hab, hac]
  have hb : b ∉ ({c} : Finset ι) := by simp [hbc]
  rw [IE_insert f ha, IE_insert f hb, IE_insert _ hb, IE_singleton, IE_singleton, IE_singleton,
    IE_singleton, inf_inf_self]
  unfold IE3
  ring

/-! ## Ínfimos y supremos de familias pequeñas -/

section Pequenas
variable {ι : Type*} [DecidableEq ι]

theorem inf'_tres (f : ι → α) (a b c : ι) (hs : ({a, b, c} : Finset ι).Nonempty) :
    ({a, b, c} : Finset ι).inf' hs f = f a ⊓ (f b ⊓ f c) := by
  apply le_antisymm
  · exact le_inf (Finset.inf'_le _ (by simp))
      (le_inf (Finset.inf'_le _ (by simp)) (Finset.inf'_le _ (by simp)))
  · refine Finset.le_inf' _ _ fun i hi => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · exact inf_le_left
    · exact inf_le_right.trans inf_le_left
    · exact inf_le_right.trans inf_le_right

theorem sup'_tres (f : ι → α) (a b c : ι) (hs : ({a, b, c} : Finset ι).Nonempty) :
    ({a, b, c} : Finset ι).sup' hs f = f a ⊔ (f b ⊔ f c) := by
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun i hi => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · exact le_sup_left
    · exact le_sup_left.trans le_sup_right
    · exact le_sup_right.trans le_sup_right
  · exact sup_le (Finset.le_sup' _ (by simp))
      (sup_le (Finset.le_sup' _ (by simp)) (Finset.le_sup' _ (by simp)))

theorem sup'_cuatro (f : ι → α) (a b c d : ι) (hs : ({a, b, c, d} : Finset ι).Nonempty) :
    ({a, b, c, d} : Finset ι).sup' hs f = f a ⊔ (f b ⊔ (f c ⊔ f d)) := by
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun i hi => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl
    · exact le_sup_left
    · exact le_sup_left.trans le_sup_right
    · exact le_sup_left.trans (le_sup_right.trans le_sup_right)
    · exact le_sup_right.trans (le_sup_right.trans le_sup_right)
  · exact sup_le (Finset.le_sup' _ (by simp)) (sup_le (Finset.le_sup' _ (by simp))
      (sup_le (Finset.le_sup' _ (by simp)) (Finset.le_sup' _ (by simp))))

end Pequenas

/-! ## Distributividad general (Prop. 107) y simetría (Prop. 108) -/

/-- Forma con supremos de la distributividad general con pivote `p` sobre la familia `s`:
`f p ⊔ ⋀_{i ∈ s} f i = ⋀_{i ∈ s} (f p ⊔ f i)`. -/
def DistSup {ι : Type*} (f : ι → α) (p : ι) (s : Finset ι) (hs : s.Nonempty) : Prop :=
  f p ⊔ s.inf' hs f = s.inf' hs (fun i => f p ⊔ f i)

/-- Forma con ínfimos (Prop. 108): `f p ⊓ ⋁_{i ∈ s} f i = ⋁_{i ∈ s} (f p ⊓ f i)`. -/
def DistInf {ι : Type*} (f : ι → α) (p : ι) (s : Finset ι) (hs : s.Nonempty) : Prop :=
  f p ⊓ s.sup' hs f = s.sup' hs (fun i => f p ⊓ f i)

/-- La igualdad de inclusión-exclusión de la familia `t` (lado derecho de la Prop. 107). -/
def IEVale {ι : Type*} (f : ι → α) (t : Finset ι) (ht : t.Nonempty) : Prop :=
  v (t.sup' ht f) = IE f t

open Classical in
theorem distSup_YZA (h : Rombo A X Y Z B) (hs : ({Y, Z, A} : Finset α).Nonempty) :
    DistSup id X {Y, Z, A} hs := by
  unfold DistSup
  rw [inf'_tres, inf'_tres]
  simp only [id]
  rw [inf_eq_right.2 h.AZ, inf_eq_right.2 h.AY, sup_eq_left.2 h.AX, h.sup_XY, h.sup_XZ,
    inf_eq_right.2 h.XB, inf_eq_right.2 h.XB]

open Classical in
/-- **Prop. 107 (ida) falla.** Familia `(Y, Z, A)`, pivote `X`: vale la distributividad con
pivote `X` y no vale la inclusión-exclusión de los cuatro (`v(⋁) = n + 2`, `IE = n + 3`). -/
theorem prop107_ida_falla (h : Rombo A X Y Z B) :
    ∃ (s : Finset α) (hs : s.Nonempty), X ∉ s ∧ DistSup id X s hs ∧
      ¬ IEVale id (insert X s) (Finset.insert_nonempty _ _) := by
  refine ⟨{Y, Z, A}, by simp, ?_, distSup_YZA h _, ?_⟩
  · simp [h.XY, h.XZ, h.ne_AX.symm]
  · unfold IEVale
    have hset : insert X ({Y, Z, A} : Finset α) = insert A {X, Y, Z} := by
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    have hA : A ∉ ({X, Y, Z} : Finset α) := by simp [h.ne_AX, h.ne_AY, h.ne_AZ]
    have e1 : (insert X ({Y, Z, A} : Finset α)).sup' (Finset.insert_nonempty _ _) id = B := by
      rw [sup'_cuatro]
      simp only [id]
      rw [sup_eq_left.2 h.AZ, h.sup_YZ, sup_eq_right.2 h.XB]
    have e2 : IE id (insert X ({Y, Z, A} : Finset α)) = IE3 X Y Z := by
      rw [hset, IE_insert_bot id hA (by simp) (by simp [h.AX, h.AY, h.AZ]),
        IE_tres id h.XY h.XZ h.YZ]
      rfl
    rw [e1, e2]
    have := rombo_ie3 h
    rw [show X ⊔ Y ⊔ Z = B by rw [h.sup_XY]; exact sup_eq_left.2 h.ZB] at this
    omega

open Classical in
/-- **Prop. 107 (vuelta) falla.** Familia `(Y, Z, B)`, pivote `X`: vale la inclusión-exclusión
de los cuatro (el techo `B` la hace trivial) y no vale la distributividad con pivote `X`
(`X ⊔ ⋀ = X`, `⋀(X ⊔ ·) = B`). -/
theorem prop107_vuelta_falla (h : Rombo A X Y Z B) :
    ∃ (s : Finset α) (hs : s.Nonempty), X ∉ s ∧ ¬ DistSup id X s hs ∧
      IEVale id (insert X s) (Finset.insert_nonempty _ _) := by
  refine ⟨{Y, Z, B}, by simp, ?_, ?_, ?_⟩
  · simp [h.XY, h.XZ, h.ne_BX.symm]
  · unfold DistSup
    rw [inf'_tres, inf'_tres]
    simp only [id]
    rw [inf_eq_left.2 h.ZB, h.inf_YZ, sup_eq_left.2 h.AX, h.sup_XY, h.sup_XZ,
      sup_eq_right.2 h.XB, inf_idem, inf_idem]
    exact h.ne_BX.symm
  · unfold IEVale
    have hset : insert X ({Y, Z, B} : Finset α) = insert B {X, Y, Z} := by
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    have hB : B ∉ ({X, Y, Z} : Finset α) := by simp [h.ne_BX, h.ne_BY, h.ne_BZ]
    have e1 : (insert X ({Y, Z, B} : Finset α)).sup' (Finset.insert_nonempty _ _) id = B := by
      rw [sup'_cuatro]
      simp only [id]
      rw [sup_eq_right.2 h.ZB, sup_eq_right.2 h.YB, sup_eq_right.2 h.XB]
    rw [e1, hset, IE_insert_top id hB (by simp [h.XB, h.YB, h.ZB])]
    rfl

open Classical in
/-- **Prop. 108 falla.** Familia `(Y, Z, A)`, pivote `X`: vale la forma con supremos y no la
forma con ínfimos (`X ⊓ ⋁ = X`, `⋁(X ⊓ ·) = A`). -/
theorem prop108_falla (h : Rombo A X Y Z B) :
    ∃ (s : Finset α) (hs : s.Nonempty), X ∉ s ∧ DistSup id X s hs ∧ ¬ DistInf id X s hs := by
  refine ⟨{Y, Z, A}, by simp, ?_, distSup_YZA h _, ?_⟩
  · simp [h.XY, h.XZ, h.ne_AX.symm]
  · unfold DistInf
    rw [sup'_tres, sup'_tres]
    simp only [id]
    rw [sup_eq_left.2 h.AZ, h.sup_YZ, inf_eq_left.2 h.XB, h.inf_XY, h.inf_XZ,
      inf_eq_right.2 h.AX, sup_idem, sup_idem]
    exact h.ne_AX.symm

/-! ## En un modelo de la opción 1: `Lin K` -/

/-- El rombo de `Lin K` es un `Rombo` para la valuación `δ`. -/
theorem rombo_lineal (K : Type*) [Field K] :
    Rombo (Dimz.Sato.piso (K := K)) Dimz.Sato.rX Dimz.Sato.rY Dimz.Sato.rZ Dimz.Sato.techo := by
  obtain ⟨hAX, hAY, hAZ, hXB, hYB, hZB, dA, dX, dY, dZ, dB, nXY, -, nXZ, -, nYZ, -⟩ :=
    Dimz.Sato.rombo (K := K)
  refine ⟨hAX, hAY, hAZ, hXB, hYB, hZB, ?_, ?_, ?_, ?_, fun e => nXY (e ▸ le_rfl),
    fun e => nXZ (e ▸ le_rfl), fun e => nYZ (e ▸ le_rfl)⟩
  all_goals
    have e0 : Dimz.RedModular.δr (Dimz.Sato.piso (K := K)) = 0 := dA
  · have e1 : Dimz.RedModular.δr (Dimz.Sato.rX (K := K)) = 1 := dX
    show Dimz.RedModular.δr _ = Dimz.RedModular.δr _ + 1
    omega
  · have e1 : Dimz.RedModular.δr (Dimz.Sato.rY (K := K)) = 1 := dY
    show Dimz.RedModular.δr _ = Dimz.RedModular.δr _ + 1
    omega
  · have e1 : Dimz.RedModular.δr (Dimz.Sato.rZ (K := K)) = 1 := dZ
    show Dimz.RedModular.δr _ = Dimz.RedModular.δr _ + 1
    omega
  · have e1 : Dimz.RedModular.δr (Dimz.Sato.techo (K := K)) = 2 := dB
    show Dimz.RedModular.δr _ = Dimz.RedModular.δr _ + 2
    omega

open Classical in
/-- **Resumen en `Lin K`** (modelo del sistema completo de la opción 1, toda pareja con `m`):
la distributividad de tres objetos falla, la Prop. 107 falla en las dos direcciones y la
Prop. 108 falla. -/
theorem distributividad_no_se_deduce (K : Type*) [Field K] :
    let X := Dimz.Sato.rX (K := K)
    let Y := Dimz.Sato.rY (K := K); let Z := Dimz.Sato.rZ (K := K)
    D X Y Z = 1 ∧ X ⊓ (Y ⊔ Z) ≠ (X ⊓ Y) ⊔ (X ⊓ Z) ∧
    (∃ (s : Finset (Dimz.Sato.Lin K)) (hs : s.Nonempty), X ∉ s ∧ DistSup id X s hs ∧
      ¬ IEVale id (insert X s) (Finset.insert_nonempty _ _)) ∧
    (∃ (s : Finset (Dimz.Sato.Lin K)) (hs : s.Nonempty), X ∉ s ∧ ¬ DistSup id X s hs ∧
      IEVale id (insert X s) (Finset.insert_nonempty _ _)) ∧
    (∃ (s : Finset (Dimz.Sato.Lin K)) (hs : s.Nonempty), X ∉ s ∧ DistSup id X s hs ∧
      ¬ DistInf id X s hs) := by
  intro X Y Z
  have h := rombo_lineal K
  exact ⟨D_rombo h, rombo_no_distrib h, prop107_ida_falla h, prop107_vuelta_falla h,
    prop108_falla h⟩

end Resto
