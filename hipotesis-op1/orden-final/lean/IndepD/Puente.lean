import Consolidado.Sistema
import IndepD.Pre

/-!
# Puente entre las preestructuras y las estructuras de conglomerado

* `pre 𝒞`: la preestructura `(δ, t)` de una estructura de conglomerado.
* `pre_minimo_iff`: el sistema mínimo de `IndepD.Pre` es **el mismo** que
  `EstructuraConglomerado.SistemaMinimo` del documento consolidado (las definiciones coinciden
  término a término).
* `toEstructura`, `reemplazo`: una preestructura con D0, D★ y el sistema mínimo es una estructura de
  conglomerado (D1 y D2 salen solos) y cumple el sistema mínimo oficial.
* `sepD0_de`: en todo modelo del sistema mínimo, agregar a `t` los pares de niveles no consecutivos
  falla D0 y deja todo lo demás igual (mismos `δ`, `u`, `≅`). Casos: Canedo, LibreP (con
  paralelas) y `Lin ℝ`, todos con objetos en todo nivel entero, también negativo.
-/

set_option linter.style.show false
set_option linter.style.numericProjections false

namespace Dimz.IndepD

open Dimz Conglomerado EstructuraConglomerado

/-- La preestructura `(δ, t)` de una estructura de conglomerado. -/
def pre (𝒞 : Type*) [EstructuraConglomerado 𝒞] : Pre 𝒞 := ⟨δ, t⟩

section Puente

variable {𝒞 : Type*} [EstructuraConglomerado 𝒞]

theorem pre_D0 : (pre 𝒞).D0 := EstructuraConglomerado.D0
theorem pre_D1 : (pre 𝒞).D1 := EstructuraConglomerado.D1
theorem pre_D2 : (pre 𝒞).D2 := EstructuraConglomerado.D2

/-- **Las definiciones coinciden**: el sistema mínimo sobre preestructuras, leído en una estructura
de conglomerado, es exactamente el sistema mínimo del consolidado. -/
theorem pre_minimo_iff : (pre 𝒞).SistemaMinimo ↔ EstructuraConglomerado.SistemaMinimo 𝒞 := by
  constructor
  · rintro ⟨h1, h2, h3a, h3b, h4, h5⟩
    exact ⟨⟨h1⟩, h2, h3a, h3b, ⟨h4⟩, h5⟩
  · rintro ⟨h1, h2, h3a, h3b, h4, h5⟩
    exact ⟨h1.ax1, h2, h3a, h3b, h4.modular, h5⟩

/-- Todos los niveles enteros están ocupados (Proposición 4). -/
theorem pre_todo_nivel (z : ℤ) : ∃ X : 𝒞, (pre 𝒞).δ X = z := prop4_delta_sobreyectiva z

end Puente

set_option warn.classDefReducibility false in
/-- Una preestructura no vacía con D0, D1 y D2 es una estructura de conglomerado. -/
def toEstructura {𝒞 : Type*} (S : Pre 𝒞) [Nonempty 𝒞] (h0 : S.D0) (h1 : S.D1) (h2 : S.D2) :
    EstructuraConglomerado 𝒞 where
  δ := S.δ
  no_vacio := inferInstance
  t := S.t
  D0 := h0
  D1 := h1
  D2 := h2

/-- **Reemplazo de D1 y D2 por D★.** Una preestructura no vacía con D0, D★ («hay dos niveles
distintos») y el sistema mínimo cumple D1 y D2, y con ellas es una estructura de conglomerado que
cumple el sistema mínimo oficial. -/
theorem reemplazo {𝒞 : Type*} (S : Pre 𝒞) [Nonempty 𝒞] (h0 : S.D0) (hst : S.Dstar)
    (h : S.SistemaMinimo) :
    ∃ (h1 : S.D1) (h2 : S.D2),
      @EstructuraConglomerado.SistemaMinimo 𝒞 (toEstructura S h0 h1 h2) := by
  obtain ⟨h1, h2⟩ := (Pre.d12_iff h).2 hst
  refine ⟨h1, h2, ?_⟩
  let _ := toEstructura S h0 h1 h2
  exact pre_minimo_iff.1 h

/-! ## Separador de D0 en los modelos del consolidado -/

/-- La preestructura de `𝒞` con `t` agrandada fuera de niveles consecutivos. -/
def sinD0 (𝒞 : Type*) [EstructuraConglomerado 𝒞] : Pre 𝒞 := (pre 𝒞).conT (pre 𝒞).tMas

/-- **Separador de D0**: en todo modelo del sistema mínimo, `sinD0` falla D0, cumple D1, D2 y el
sistema mínimo, tiene los mismos `δ`, `u` y `≅`, y ocupa todos los niveles enteros. -/
theorem sepD0_de {𝒞 : Type*} [EstructuraConglomerado 𝒞]
    (h : EstructuraConglomerado.SistemaMinimo 𝒞) :
    ¬ (sinD0 𝒞).D0 ∧ (sinD0 𝒞).SistemaMinimo ∧ (sinD0 𝒞).D1 ∧ (sinD0 𝒞).D2 ∧
      (sinD0 𝒞).ord = (pre 𝒞).ord ∧ ∀ z : ℤ, ∃ X : 𝒞, (sinD0 𝒞).δ X = z := by
  have : Nonempty 𝒞 := Conglomerado.no_vacio
  obtain ⟨a, b, c, d, e⟩ := Pre.sepD0 (pre_minimo_iff.2 h) pre_D1 pre_D2
  exact ⟨a, b, c, d, e, pre_todo_nivel⟩

/-- Canedo (`ℚ₊`, exponentes `ℕ →₀ ℤ`) sin D0. -/
theorem sepD0_canedo :
    ¬ (sinD0 (Libre ℕ Unit)).D0 ∧ (sinD0 (Libre ℕ Unit)).SistemaMinimo ∧
      (sinD0 (Libre ℕ Unit)).D1 ∧ (sinD0 (Libre ℕ Unit)).D2 ∧
      ∀ z : ℤ, ∃ X, (sinD0 (Libre ℕ Unit)).δ X = z := by
  obtain ⟨a, b, c, d, -, f⟩ := sepD0_de minimo_canedo
  exact ⟨a, b, c, d, f⟩

/-- LibreP (con paralelas) sin D0. -/
theorem sepD0_libreP :
    ¬ (sinD0 LibreP).D0 ∧ (sinD0 LibreP).SistemaMinimo ∧ (sinD0 LibreP).D1 ∧
      (sinD0 LibreP).D2 ∧ ∀ z : ℤ, ∃ X, (sinD0 LibreP).δ X = z := by
  obtain ⟨a, b, c, d, -, f⟩ := sepD0_de minimo_libreP.1
  exact ⟨a, b, c, d, f⟩

/-- `Lin ℝ` (subespacios conmensurables de dimensión relativa) sin D0. -/
theorem sepD0_linR :
    ¬ (sinD0 (Sato.Lin ℝ)).D0 ∧ (sinD0 (Sato.Lin ℝ)).SistemaMinimo ∧
      (sinD0 (Sato.Lin ℝ)).D1 ∧ (sinD0 (Sato.Lin ℝ)).D2 ∧
      ∀ z : ℤ, ∃ X, (sinD0 (Sato.Lin ℝ)).δ X = z := by
  obtain ⟨a, b, c, d, -, f⟩ := sepD0_de (minimo_lineal ℝ).1
  exact ⟨a, b, c, d, f⟩

end Dimz.IndepD
