import Dimz.Indep.Tabla
import Ax3Debil.Cajas

/-!
# Independencia de los axiomas con el Ax3 débil

Los mismos seis modelos de la tabla del compendio sirven para las tres formas débiles: cada uno
falla exactamente un axioma. `Debil a b` agrupa las tres formas de cada parte.
-/

set_option linter.style.show false

namespace Dimz

open Conglomerado EstructuraConglomerado Separador1

section

variable (𝒞 : Type*) [EstructuraConglomerado 𝒞]

/-- Las tres formas débiles de a). -/
def DebilA : Prop := Ax3aUno 𝒞 ∧ Ax3aLibre 𝒞 ∧ Ax3aPred 𝒞
/-- Las tres formas débiles de b). -/
def DebilB : Prop := Ax3bUno 𝒞 ∧ Ax3bLibre 𝒞 ∧ Ax3bSuc 𝒞

variable {𝒞}

theorem debilA_de (h : Ax3a 𝒞) : DebilA 𝒞 := by
  have h1 : Ax3aUno 𝒞 := fun A B hlt hAB => h A B hlt hAB _ (by omega)
  exact ⟨h1, uno_iff_libre.1 h1, pred_de_uno h1⟩

theorem debilB_de (h : Ax3b 𝒞) : DebilB 𝒞 := by
  have h1 : Ax3bUno 𝒞 := fun A B hlt hAB => h A B hlt hAB _ (by omega)
  exact ⟨h1, unob_iff_libre.1 h1, suc_de_uno h1⟩

/-- Fallan las tres formas de a). -/
def FallaA (𝒞 : Type*) [EstructuraConglomerado 𝒞] : Prop :=
  ¬ Ax3aUno 𝒞 ∧ ¬ Ax3aLibre 𝒞 ∧ ¬ Ax3aPred 𝒞
/-- Fallan las tres formas de b). -/
def FallaB (𝒞 : Type*) [EstructuraConglomerado 𝒞] : Prop :=
  ¬ Ax3bUno 𝒞 ∧ ¬ Ax3bLibre 𝒞 ∧ ¬ Ax3bSuc 𝒞

theorem fallaA_de [Ax2O 𝒞] (h : ¬ Ax3aUno 𝒞) : FallaA 𝒞 :=
  ⟨h, fun h' => h (uno_iff_libre.2 h'), fun h' => h (uno_de_pred h')⟩

theorem fallaB_de [Ax2O 𝒞] (h : ¬ Ax3bUno 𝒞) : FallaB 𝒞 :=
  ⟨h, fun h' => h (unob_iff_libre.2 h'), fun h' => h (unob_de_suc h')⟩

theorem ab_de_ax3O [Ax2O 𝒞] (h : Ax3O 𝒞) : DebilA 𝒞 ∧ DebilB 𝒞 := by
  obtain ⟨h1, h2⟩ := (ax3Orden_iff 𝒞).1 (ax3O_iff_ax3Orden.1 h)
  exact ⟨debilA_de h1, debilB_de h2⟩

end

theorem debil_ax1 : ¬ Ax1 MDup ∧ Ax2O MDup ∧ DebilA MDup ∧ DebilB MDup ∧ ModularO MDup ∧
    Ax5i MDup := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := tabla_ax1
  obtain ⟨a, b⟩ := ab_de_ax3O h3
  exact ⟨h1, h2, a, b, h4, axDireccion_iff_ax5i.1 h5⟩

theorem debil_ax2 : ¬ (∀ A B : MCorbata, Ax2bPar A B) ∧ Ax1 MCorbata ∧ DebilA MCorbata ∧
    DebilB MCorbata ∧ ModularO MCorbata ∧ Ax5i MCorbata := by
  obtain ⟨h1, h2, -, h3, h4, h5⟩ := tabla_ax2b
  obtain ⟨a, b⟩ := (ax3Orden_iff _).1 h3
  exact ⟨h1, h2, debilA_de a, debilB_de b, h4, fun A B _ => h5.existe A B⟩

theorem debil_ax3a (k : ℕ) : FallaA (CajaMas k) ∧ Ax1 (CajaMas k) ∧ Ax2O (CajaMas k) ∧
    DebilB (CajaMas k) ∧ ModularO (CajaMas k) ∧ Ax5i (CajaMas k) :=
  ⟨fallaA_de (cajaMas_falla k), inferInstance, inferInstance, debilB_de (cajaMas_b k),
    inferInstance, axDireccion_iff_ax5i.1 inferInstance⟩

theorem debil_ax3b (k : ℕ) : FallaB (CajaMenos k) ∧ Ax1 (CajaMenos k) ∧ Ax2O (CajaMenos k) ∧
    DebilA (CajaMenos k) ∧ ModularO (CajaMenos k) ∧ Ax5i (CajaMenos k) :=
  ⟨fallaB_de (cajaMenos_falla k), inferInstance, inferInstance, debilA_de (cajaMenos_a k),
    inferInstance, axDireccion_iff_ax5i.1 inferInstance⟩

theorem debil_ax4 : ¬ ModularO MHex ∧ Ax1 MHex ∧ Ax2O MHex ∧ DebilA MHex ∧ DebilB MHex ∧
    Ax5i MHex := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := tabla_ax4
  obtain ⟨a, b⟩ := ab_de_ax3O h4
  exact ⟨h1, h2, h3, a, b, fun A B _ => h5.existe A B⟩

theorem debil_ax5 : ¬ Ax5i MGancho ∧ Ax1 MGancho ∧ Ax2O MGancho ∧ DebilA MGancho ∧
    DebilB MGancho ∧ ModularO MGancho := by
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := tabla_ax5i
  obtain ⟨a, b⟩ := ab_de_ax3O h4
  exact ⟨h1, h2, h3, a, b, h5⟩

end Dimz
