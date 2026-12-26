import OrdenFondos.Compatible
import Ax3Debil.Equivalencia

/-!
# No todo modelo con separación compatible admite una coherente entre niveles

La geometría límite tiene el giro de la configuración inicial. Por eso su modelo `G.Fl × Lin ℚ`
cumple el sistema de seis enunciados, tiene una separación con (O1) y (O2), y ninguna relación con
(O1) es coherente entre niveles. La falla ocurre en todo nivel `n ∈ ℤ`.
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace OrdenFondos.SinCoh

open Orden OrdenFinal Resto Resto.Valuado Dimz Dimz.Conglomerado Dimz.EstructuraConglomerado
  Hilbert.Puente Dimz.SinEnvolvente Dimz.SinEnvolvente.GeoBloques

set_option warn.classDefReducibility false in
attribute [local instance] EstructuraConglomerado.congSetoid

attribute [-instance] Quotient.instLE_mathlib Quotient.instPreorder

theorem pi_ne {i j : Fin 13} (h : i ≠ j) : pi i ≠ pi j := fun e => h (pi_inj e)

theorem hay_tres : ∃ x y z : Pts, x ≠ y ∧ x ≠ z ∧ y ≠ z :=
  ⟨pi 0, pi 1, pi 2, pi_ne (by decide), pi_ne (by decide), pi_ne (by decide)⟩

/-- La geometría de bloques del contraejemplo. -/
noncomputable def G : GeoBloques Pts := lim.geo hay_tres

/-- Coplanaridad de cuatro puntos iniciales, leída en la tabla. -/
theorem en_bl {a b c d : Fin 13} (h : dtZ (ent a b) (ent a c) (ent a d) = 0) :
    pi d ∈ lim.bl (pi a) (pi b) (pi c) := by
  refine Or.inr ?_
  rw [lim_pi, lim_pi, lim_pi, dt_aQ, h, Int.cast_zero]

theorem no_bl {a b c d : Fin 13} (hd : d ≠ a) (h : dtZ (ent a b) (ent a c) (ent a d) ≠ 0) :
    pi d ∉ lim.bl (pi a) (pi b) (pi c) := by
  rintro (e | e)
  · exact pi_ne hd e
  · rw [lim_pi, lim_pi, lim_pi, dt_aQ, Int.cast_eq_zero] at e; exact h e

/-- Un bloque por tres puntos iniciales, como objeto de la geometría. -/
noncomputable def blo (a b c : Fin 13) (h1 : a ≠ b) (h2 : a ≠ c) (h3 : b ≠ c) : G.Fl :=
  ⟨lim.bl (pi a) (pi b) (pi c),
    G.flat_B (Local.bl_mem hay_tres (pi_ne h1) (pi_ne h2) (pi_ne h3))⟩

/-- Dos ternas del mismo plano generan el mismo plano. -/
theorem mismo {x y u v : Fin 13} (h1 : x ≠ y) (h2 : x ≠ u) (h3 : y ≠ u) (h4 : x ≠ v) (h5 : y ≠ v)
    (h : dtZ (ent x y) (ent x u) (ent x v) = 0) :
    G.pt (pi y) ⊔ G.pt (pi x) ⊔ G.pt (pi u) = G.pt (pi x) ⊔ G.pt (pi y) ⊔ G.pt (pi v) := by
  have hb : lim.bl (pi x) (pi y) (pi u) ∈ G.B :=
    Local.bl_mem hay_tres (pi_ne h1) (pi_ne h2) (pi_ne h3)
  refine Subtype.ext ?_
  rw [G.plano_eq (pi_ne h1.symm) (pi_ne h3) (pi_ne h2) hb (Local.bl_u _ _ _) (Local.bl_x _ _ _)
      (Local.bl_v _ _ _),
    G.plano_eq (pi_ne h1) (pi_ne h4) (pi_ne h5) hb (Local.bl_x _ _ _) (Local.bl_u _ _ _) (en_bl h)]

/-- Los índices de las tres ternas. -/
def ip (i : Fin 3) : Fin 13 := ⟨4 + i.1, by omega⟩
/-- Ídem. -/
def is (i : Fin 3) : Fin 13 := ⟨7 + i.1, by omega⟩
/-- Ídem. -/
def it (i : Fin 3) : Fin 13 := ⟨10 + i.1, by omega⟩

/-- **El giro de la configuración inicial.** -/
noncomputable def giro : Giro G where
  x := pi 0
  y := pi 1
  z := pi 2
  w := pi 3
  p i := pi (ip i)
  s i := pi (is i)
  t i := pi (it i)
  bx := blo 0 3 4 (by decide) (by decide) (by decide)
  bY := blo 1 3 7 (by decide) (by decide) (by decide)
  bz := blo 2 3 10 (by decide) (by decide) (by decide)
  hbx := Local.bl_mem hay_tres (pi_ne (by decide)) (pi_ne (by decide)) (pi_ne (by decide))
  hby := Local.bl_mem hay_tres (pi_ne (by decide)) (pi_ne (by decide)) (pi_ne (by decide))
  hbz := Local.bl_mem hay_tres (pi_ne (by decide)) (pi_ne (by decide)) (pi_ne (by decide))
  xy := pi_ne (by decide)
  yz := pi_ne (by decide)
  zx := pi_ne (by decide)
  inj i j h := by
    have := congrArg Fin.val (pi_inj h)
    simp only [ip] at this; exact Fin.ext (by omega)
  pw i := pi_ne (by revert i; decide)
  xp i := pi_ne (by revert i; decide)
  ys i := pi_ne (by revert i; decide)
  zt i := pi_ne (by revert i; decide)
  xw := pi_ne (by decide)
  yw := pi_ne (by decide)
  zw := pi_ne (by decide)
  mx := ⟨Local.bl_x _ _ _, Local.bl_u _ _ _, fun i => en_bl (by revert i; decide +kernel)⟩
  my := ⟨Local.bl_x _ _ _, Local.bl_u _ _ _, fun i => en_bl (by revert i; decide +kernel)⟩
  mz := ⟨Local.bl_x _ _ _, Local.bl_u _ _ _, fun i => en_bl (by revert i; decide +kernel)⟩
  fx := ⟨no_bl (by decide) (by decide +kernel), no_bl (by decide) (by decide +kernel)⟩
  fy := ⟨no_bl (by decide) (by decide +kernel), no_bl (by decide) (by decide +kernel)⟩
  fz := ⟨no_bl (by decide) (by decide +kernel), no_bl (by decide) (by decide +kernel)⟩
  cxy i := mismo (by decide) (by revert i; decide) (by revert i; decide) (by revert i; decide)
    (by revert i; decide) (by revert i; decide +kernel)
  cyz i := mismo (by decide) (by revert i; decide) (by revert i; decide) (by revert i; decide)
    (by revert i; decide) (by revert i; decide +kernel)
  czx i := mismo (by decide) (by revert i; decide) (by revert i; decide) (by revert i; decide)
    (by revert i; decide) (by revert i; decide +kernel)

/-- El modelo del contraejemplo: `G.Fl × Lin ℚ`. -/
abbrev Contra := Mod G

/-- Cumple el sistema de seis enunciados, con Ax3 por predecesores y sucesores. -/
theorem contra_sistema : SistemaPred Contra := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := producto_sistema (G := G.Fl) (Q := Sato.Lin ℚ)
  exact minimo_iff_pred.1 (completo_iff_minimo.1 ⟨h1, h2, h3, h4, h5⟩)

/-- **En ese modelo hay una separación compatible y ninguna coherente entre niveles.** -/
theorem contra_sin_coherente :
    (∃ S : ClaseO Contra → ClaseO Contra → ClaseO Contra → ClaseO Contra → Prop,
      AxO1S S ∧ AxO2S S) ∧
    ∀ S : ClaseO Contra → ClaseO Contra → ClaseO Contra → ClaseO Contra → Prop,
      AxO1S S → ¬ CoherenteS S :=
  ⟨hay_compatible (L := lim) (hh := hay_tres), fun _ h => giro_no_coherente giro h⟩

/-- **La falla ocurre en todo nivel**: para cada relación con (O1) y cada `n ∈ ℤ` hay un fondo de
nivel `n` desde el cual no es coherente al subir al nivel `n + 1`. -/
theorem contra_todo_nivel {S : ClaseO Contra → ClaseO Contra → ClaseO Contra → ClaseO Contra → Prop}
    (h1 : AxO1S S) (n : ℤ) :
    ∃ (C : ClaseO Contra) (o : Arriba C), Hilbert.EstructuraO.δ o.1 = n ∧
      ¬ CohFondo (enArr (L := C) S) o := by
  by_contra hc
  push Not at hc
  exact giro_no_nivel giro h1 n hc

/-- **La respuesta al problema: no.** Hay un modelo del sistema con una separación que cumple (O1) y
(O2) y sin ninguna que además sea coherente entre niveles. -/
theorem no_todo_modelo : ∃ (𝒞 : Type) (_ : EstructuraConglomerado 𝒞) (_ : Ax2O 𝒞) (_ : Ax3O 𝒞)
    (_ : ModularO 𝒞), SistemaPred 𝒞 ∧
    (∃ S : ClaseO 𝒞 → ClaseO 𝒞 → ClaseO 𝒞 → ClaseO 𝒞 → Prop, AxO1S S ∧ AxO2S S) ∧
    ∀ S : ClaseO 𝒞 → ClaseO 𝒞 → ClaseO 𝒞 → ClaseO 𝒞 → Prop, AxO1S S → ¬ CoherenteS S :=
  ⟨Contra, inferInstance, inferInstance, inferInstance, inferInstance, contra_sistema,
    contra_sin_coherente⟩

end OrdenFondos.SinCoh
