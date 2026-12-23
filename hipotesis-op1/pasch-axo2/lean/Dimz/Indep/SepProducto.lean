import Dimz.Indep.Modelos

/-!
# Separaciones con los modelos producto

* `MPunto` cumple todo el sistema de la opción 1.
* `MCorbata` falla Ax2.b (la pareja `(a,0), (b,0)`) y cumple Ax1, Ax2.0, Ax3, Ax4, Ax5.
* `MHex` falla Ax4 (la pareja `(a₁,0), (b₁,0)`: `M = 3`, `m = 0`, `δA + δB = 2`) y cumple Ax1, Ax2,
  Ax3, Ax5.
* `MGancho` falla Ax5.i (la pareja `(0,0), (y,0)`) y cumple Ax1, Ax2, Ax3, Ax4.
-/

set_option linter.style.show false
set_option linter.style.numericProjections false

namespace Dimz

open Conglomerado EstructuraConglomerado OrdenGrad Producto LibreN

abbrev MPunto := Punto × (ℕ →₀ ℤ)
abbrev MCorbata := Corbata × (ℕ →₀ ℤ)
abbrev MHex := Hexagono × (ℕ →₀ ℤ)
abbrev MGancho := Gancho × (ℕ →₀ ℤ)

/-! ## Modelo completo -/

instance : Ax2O MPunto := Producto.ax2O Punto.supQ Punto.infQ
instance : ModularO MPunto := Producto.modularO Punto.modQ

theorem punto_completo :
    Ax1 MPunto ∧ Ax2O MPunto ∧ Ax3O MPunto ∧ ModularO MPunto ∧ AxDireccion MPunto :=
  ⟨inferInstance, inferInstance, ax3O_iff_ax3Orden.2 inferInstance, inferInstance,
    axDireccion_de_todos_m fun A B => (mExiste_iffP A B).2 (Punto.fondo A.1 B.1)⟩

/-! ## Corbata: falla Ax2.b -/

namespace Corbata
theorem cota : ∀ x y : Corbata, ∃ e, x ≤ e ∧ y ≤ e := by decide
end Corbata

theorem corbata_falla_ax2b : ¬ Ax2bPar ((Corbata.a, 0) : MCorbata) (Corbata.b, 0) :=
  no_ax2b Corbata.sin_sup 0 0

theorem corbata_no_ax2O : ¬ Ax2O MCorbata :=
  fun h => corbata_falla_ax2b (ax2O_iff_ax2b.1 h _ _)

theorem corbata_cota (A B : MCorbata) : (orbSup2 A B).Nonempty := by
  obtain ⟨e, h1, h2⟩ := Corbata.cota A.1 B.1
  exact (cota_iff A B).2 ⟨(e, A.2 ⊔ B.2), Prod.le_def.2 ⟨h1, le_sup_left⟩,
    Prod.le_def.2 ⟨h2, le_sup_right⟩⟩

theorem corbata_resto : Ax1 MCorbata ∧ (∀ A B : MCorbata, (orbSup2 A B).Nonempty) ∧
    Ax3Orden MCorbata ∧ ModularO MCorbata ∧ AxDireccion MCorbata :=
  ⟨inferInstance, corbata_cota, inferInstance, Producto.modularO Corbata.modQ,
    axDireccion_de_todos_m fun A B => (mExiste_iffP A B).2 (Corbata.fondo A.1 B.1)⟩

/-! ## Hexágono: falla Ax4 -/

instance : Ax2O MHex := Producto.ax2O Hexagono.supQ Hexagono.infQ

namespace Hexagono
theorem rk_uno : rk uno = 3 := by decide
theorem rk_cero : rk cero = 0 := by decide
theorem rk_a1 : rk a1 = 1 := by decide
theorem rk_b1 : rk b1 = 1 := by decide
end Hexagono

theorem hex_M : MValO ((Hexagono.a1, 0) : MHex) (Hexagono.b1, 0) = 3 := by
  rw [MValO_eq_of (A := ((Hexagono.a1, 0) : MHex)) (B := ((Hexagono.b1, 0) : MHex))
    (E := ((Hexagono.uno, 0) : MHex)) (Prod.le_def.2 ⟨Hexagono.a1_uno, le_rfl⟩)
    (Prod.le_def.2 ⟨Hexagono.b1_uno, le_rfl⟩)]
  · show Hexagono.rk Hexagono.uno + deg 0 = 3
    rw [Hexagono.rk_uno, map_zero]; rfl
  · intro X h1 h2
    have a := Hexagono.sup_a1b1 X.1 (Prod.le_def.1 h1).1 (Prod.le_def.1 h2).1
    have b := deg_mono (Prod.le_def.1 h1).2
    show Hexagono.rk Hexagono.uno + deg 0 ≤ Hexagono.rk X.1 + deg X.2
    simp only [map_zero] at b ⊢; omega

theorem hex_m : mVal ((Hexagono.a1, 0) : MHex) (Hexagono.b1, 0) = 0 := by
  rw [mVal_eq_of (A := ((Hexagono.a1, 0) : MHex)) (B := ((Hexagono.b1, 0) : MHex))
    (I := ((Hexagono.cero, 0) : MHex)) (Prod.le_def.2 ⟨Hexagono.cero_a1, le_rfl⟩)
    (Prod.le_def.2 ⟨Hexagono.cero_b1, le_rfl⟩)]
  · show Hexagono.rk Hexagono.cero + deg 0 = 0
    rw [Hexagono.rk_cero, map_zero]; rfl
  · intro X h1 h2
    have a := Hexagono.inf_a1b1 X.1 (Prod.le_def.1 h1).1 (Prod.le_def.1 h2).1
    have b := deg_mono (Prod.le_def.1 h1).2
    show Hexagono.rk X.1 + deg X.2 ≤ Hexagono.rk Hexagono.cero + deg 0
    simp only [map_zero] at b ⊢; omega

theorem hex_falla_ax4 : ¬ ModularO MHex := by
  intro h
  have hex : mExiste ((Hexagono.a1, 0) : MHex) (Hexagono.b1, 0) :=
    (mExiste_iffP _ _).2 ⟨Hexagono.cero, Hexagono.cero_a1, Hexagono.cero_b1⟩
  have e := h.modular _ _ hex
  rw [hex_M, hex_m] at e
  have d1 : δ ((Hexagono.a1, 0) : MHex) = 1 := by
    show Hexagono.rk Hexagono.a1 + deg 0 = 1; rw [Hexagono.rk_a1, map_zero]; rfl
  have d2 : δ ((Hexagono.b1, 0) : MHex) = 1 := by
    show Hexagono.rk Hexagono.b1 + deg 0 = 1; rw [Hexagono.rk_b1, map_zero]; rfl
  rw [d1, d2] at e
  omega

theorem hex_resto : Ax1 MHex ∧ Ax2O MHex ∧ Ax3O MHex ∧ AxDireccion MHex :=
  ⟨inferInstance, inferInstance, ax3O_iff_ax3Orden.2 inferInstance,
    axDireccion_de_todos_m fun A B => (mExiste_iffP A B).2 (Hexagono.fondo A.1 B.1)⟩

/-! ## Gancho: falla Ax5.i -/

instance : Ax2O MGancho := Producto.ax2O Gancho.supQ Gancho.infQ
instance : ModularO MGancho := Producto.modularO Gancho.modQ

theorem gancho_sin_m : ¬ mExiste ((Gancho.cero, 0) : MGancho) (Gancho.y, 0) :=
  fun h => Gancho.sin_cota ((mExiste_iffP _ _).1 h)

theorem gancho_dirSet_vacio : dirSet ((Gancho.cero, 0) : MGancho) (Gancho.y, 0) = ∅ := by
  ext z
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨C, D, hCA, hDB, ⟨hδ, hP⟩, -⟩
  rw [u_iff] at hCA hDB
  have hC := Gancho.bajo_cero C.1 (Prod.le_def.1 hCA).1
  have hD := Gancho.bajo_y D.1 (Prod.le_def.1 hDB).1
  rcases hP with hc | ⟨-, hM⟩
  · rw [cong_iff] at hc
    exact Gancho.cero_ne_y (hC.symm.trans ((congrArg Prod.fst hc).trans hD))
  · have hne : (orbSup2 C D).Nonempty := (cota_iff C D).2 ⟨(Gancho.T, C.2 ⊔ D.2),
      Prod.le_def.2 ⟨hC ▸ Gancho.cero_T, le_sup_left⟩,
      Prod.le_def.2 ⟨hD ▸ Gancho.y_T, le_sup_right⟩⟩
    obtain ⟨X, hX, hXe⟩ := (MValO_isLeast hne).1
    obtain ⟨hCX, hDX⟩ := mem_orbSup2.1 hX
    rw [u_iff] at hCX hDX
    have hXT := Gancho.sobre X.1 (hC ▸ (Prod.le_def.1 hCX).1) (hD ▸ (Prod.le_def.1 hDX).1)
    have hdeg := deg_mono (Prod.le_def.1 hCX).2
    have e1 : δ X = Gancho.rk X.1 + deg X.2 := rfl
    have e2 : δ C = Gancho.rk C.1 + deg C.2 := rfl
    rw [hXT, Gancho.rk_T] at e1
    rw [hC, Gancho.rk_cero] at e2
    omega

theorem gancho_falla_ax5i : ¬ Ax5i MGancho := by
  intro h
  obtain ⟨z, hz⟩ := h _ _ gancho_sin_m
  rw [gancho_dirSet_vacio] at hz
  exact hz

theorem gancho_no_axDireccion : ¬ AxDireccion MGancho :=
  fun h => gancho_falla_ax5i (axDireccion_iff.1 h).1

theorem gancho_resto : Ax1 MGancho ∧ Ax2O MGancho ∧ Ax3O MGancho ∧ ModularO MGancho ∧
    Ax5ii MGancho ∧ Ax5iii MGancho :=
  ⟨inferInstance, inferInstance, ax3O_iff_ax3Orden.2 inferInstance, inferInstance,
    ax5ii_de, ax5iii_de⟩

end Dimz
