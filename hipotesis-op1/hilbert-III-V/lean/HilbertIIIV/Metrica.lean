import Hilbert.Estructura

/-!
# Una métrica intrínseca de niveles (sin axiomas nuevos)

Marco: la estructura abstracta de la opción 1 en el cociente por `≅` (`Hilbert.EstructuraO`:
Ax2 da el supremo `a ⊔ b` con `δ (a ⊔ b) = M(a,b)`; `inf_ex` da el ínfimo cuando hay cota
inferior común; `ModularO` es el Ax4). Ningún resultado supone una cota de signo en los niveles:
todo vale con niveles negativos.

Definición: `ρ a b = 2·M(a,b) − δa − δb`, para objetos de **cualquier** nivel (iguales o
distintos). Siempre existe, porque `M` existe para todo par (Ax2), también sin `m`.

* `rho_nonneg`, `rho_symm`, `rho_self`, `rho_eq_zero_iff`: es una distancia en `C/≅`.
* `rho_triangulo` (con Ax4): desigualdad triangular. Es una **métrica** en todo modelo del
  sistema mínimo.
* `rho_eq_sup_sub_inf`: si hay `m`, `ρ = δ(a ⊔ b) − δ(a ⊓ b) = M − m`.
* `rho_cadena`, `rho_aditiva`, `rho_transporte`: en las cadenas `ρ` es la diferencia de niveles,
  es aditiva y se transporta hacia arriba y hacia abajo (análogos verticales de III.1 y III.3).
* `rho_puntos`: dos puntos distintos sobre un mismo fondo están a distancia 2. Dentro de una
  ventana la métrica es discreta: no puede dar la congruencia de segmentos de Hilbert.
* `sin_cota_inferior`: una cadena estrictamente descendente no tiene cota inferior (los niveles
  bajan sin fin). Una completitud «entre niveles» sería inconsistente con D1.
-/

namespace HilbertIIIV

open Hilbert Hilbert.EstructuraO

variable {P : Type*} [EstructuraO P]

/-- Distancia de niveles: `ρ(a,b) = 2·M(a,b) − δa − δb`. -/
def rho (a b : P) : ℤ := 2 * δ (a ⊔ b) - δ a - δ b

theorem rho_symm (a b : P) : rho a b = rho b a := by
  unfold rho; rw [sup_comm]; ring

theorem rho_self (a : P) : rho a a = 0 := by
  unfold rho; rw [sup_idem]; ring

theorem rho_nonneg (a b : P) : 0 ≤ rho a b := by
  unfold rho
  have h1 := δ_mono (le_sup_left : a ≤ a ⊔ b)
  have h2 := δ_mono (le_sup_right : b ≤ a ⊔ b)
  omega

theorem rho_eq_zero_iff (a b : P) : rho a b = 0 ↔ a = b := by
  constructor
  · intro h
    unfold rho at h
    have h1 := δ_mono (le_sup_left : a ≤ a ⊔ b)
    have h2 := δ_mono (le_sup_right : b ≤ a ⊔ b)
    have ea : a = a ⊔ b := eq_of_le_of_δ le_sup_left (by omega)
    have eb : b = a ⊔ b := eq_of_le_of_δ le_sup_right (by omega)
    rw [ea, ← eb]
  · rintro rfl; exact rho_self a

/-- Con `m` (ínfimo `d`) y Ax4: `ρ = M − m`. -/
theorem rho_eq_sup_sub_inf [ModularO P] {a b d : P} (hd : IsGLB {a, b} d) :
    rho a b = δ (a ⊔ b) - δ d := by
  have := ModularO.modular a b d hd
  unfold rho; omega

/-- **Desigualdad triangular** (con Ax4): `ρ` es una métrica en todo modelo del sistema mínimo. -/
theorem rho_triangulo [ModularO P] (a b c : P) : rho a c ≤ rho a b + rho b c := by
  obtain ⟨d, hd⟩ := inf_ex (a ⊔ b) (b ⊔ c) b le_sup_right le_sup_left
  have hmod := ModularO.modular (a ⊔ b) (b ⊔ c) d hd
  have hbd : b ≤ d := le_glb hd le_sup_right le_sup_left
  have hac : a ⊔ c ≤ (a ⊔ b) ⊔ (b ⊔ c) :=
    sup_le (le_sup_left.trans le_sup_left) (le_sup_right.trans le_sup_right)
  have h1 := δ_mono hac
  have h2 := δ_mono hbd
  unfold rho; omega


/-- En una cadena, `ρ` es la diferencia de niveles. -/
theorem rho_cadena {a b : P} (h : a ≤ b) : rho a b = δ b - δ a := by
  unfold rho; rw [sup_eq_right.mpr h]; ring

/-- **Aditividad vertical** (análogo de III.3 entre niveles): si `a ≤ b ≤ c`, entonces
`ρ(a,c) = ρ(a,b) + ρ(b,c)`. -/
theorem rho_aditiva {a b c : P} (hab : a ≤ b) (hbc : b ≤ c) :
    rho a c = rho a b + rho b c := by
  rw [rho_cadena hab, rho_cadena hbc, rho_cadena (hab.trans hbc)]; ring

/-- **Transporte vertical** (análogo de III.1 entre niveles): para todo `a` y todo `n ≥ 0` hay un
objeto encima de `a` y otro debajo, ambos a distancia `n`. -/
theorem rho_transporte (a : P) (n : ℕ) :
    (∃ b, a ≤ b ∧ rho a b = n) ∧ (∃ c, c ≤ a ∧ rho c a = n) := by
  obtain ⟨b, hab, hb⟩ := arriba a (δ a + n) (by omega)
  obtain ⟨c, hca, hc⟩ := abajo a (δ a - n) (by omega)
  exact ⟨⟨b, hab, by rw [rho_cadena hab]; omega⟩, ⟨c, hca, by rw [rho_cadena hca]; omega⟩⟩

/-- Dos puntos distintos sobre un mismo fondo `o` (de cualquier nivel) están a distancia 2. -/
theorem rho_puntos [ModularO P] {o p q : P} (hop : o ≤ p) (hoq : o ≤ q)
    (hp : δ p = δ o + 1) (hq : δ q = δ o + 1) (hne : p ≠ q) : rho p q = 2 := by
  obtain ⟨d, hd⟩ := inf_ex p q o hop hoq
  have hod : o ≤ d := le_glb hd hop hoq
  have hdp : d ≤ p := glb_le_left hd
  have hdq : d ≤ q := glb_le_right hd
  have h1 := δ_mono hod
  have h2 := δ_mono hdp
  have hδd : δ d = δ o := by
    by_contra hc
    have hdp' : d = p := eq_of_le_of_δ hdp (by omega)
    have hpq : p = q := eq_of_le_of_δ (hdp' ▸ hdq) (by omega)
    exact hne hpq
  rw [rho_eq_sup_sub_inf hd]
  have := ModularO.modular p q d hd
  omega

/-- Una cadena estrictamente descendente no tiene cota inferior: los niveles no tienen fondo. -/
theorem sin_cota_inferior (a : ℕ → P) (h : ∀ n, a (n + 1) < a n) :
    ¬ ∃ b, ∀ n, b ≤ a n := by
  rintro ⟨b, hb⟩
  have key : ∀ n : ℕ, δ (a n) + n ≤ δ (a 0) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      have := δ_lt (h k)
      push_cast; omega
  have hn := key (Int.toNat (δ (a 0) - δ b) + 1)
  have hb' := δ_mono (hb (Int.toNat (δ (a 0) - δ b) + 1))
  push_cast at hn
  omega

/-! ## Línea 4: geodésicas, paridad y caminos -/

/-- **Camino por arriba**: `ρ(a,b) = ρ(a, a ⊔ b) + ρ(a ⊔ b, b)`. -/
theorem rho_por_arriba (a b : P) : rho a b = rho a (a ⊔ b) + rho (a ⊔ b) b := by
  rw [rho_cadena le_sup_left, rho_symm (a ⊔ b) b, rho_cadena le_sup_right]
  unfold rho; ring

/-- **Camino por abajo** (con `m`, ínfimo `d`, y Ax4): `ρ(a,b) = ρ(a,d) + ρ(d,b)`. -/
theorem rho_por_abajo [ModularO P] {a b d : P} (hd : IsGLB {a, b} d) :
    rho a b = rho a d + rho d b := by
  rw [rho_symm a d, rho_cadena (glb_le_left hd), rho_cadena (glb_le_right hd)]
  have := ModularO.modular a b d hd
  unfold rho; omega

/-- Los niveles cambian a lo sumo lo que mide `ρ`. -/
theorem rho_cota_niveles (a b : P) : |δ a - δ b| ≤ rho a b := by
  have h1 := δ_mono (le_sup_left : a ≤ a ⊔ b)
  have h2 := δ_mono (le_sup_right : b ≤ a ⊔ b)
  unfold rho
  rw [abs_le]; constructor <;> omega

/-- **Paridad**: `ρ(a,b)` y `δa − δb` tienen la misma paridad. -/
theorem rho_paridad (a b : P) : ∃ k : ℤ, rho a b = δ a - δ b + 2 * k :=
  ⟨δ (a ⊔ b) - δ a, by unfold rho; ring⟩

/-- Un paso de `t` (subir o bajar un nivel por la incidencia). -/
def Paso (x y : P) : Prop := (x ≤ y ∧ δ y = δ x + 1) ∨ (y ≤ x ∧ δ x = δ y + 1)

theorem rho_paso {x y : P} (h : Paso x y) : rho x y = 1 := by
  rcases h with ⟨hxy, hδ⟩ | ⟨hyx, hδ⟩
  · rw [rho_cadena hxy]; omega
  · rw [rho_symm, rho_cadena hyx]; omega

/-- Camino de `n` pasos de `t` de `a` a `b`. -/
inductive Camino : P → P → ℕ → Prop
  | nil (a : P) : Camino a a 0
  | cons {a x b : P} {n : ℕ} : Paso a x → Camino x b n → Camino a b (n + 1)

/-- **ρ es a lo sumo la longitud de todo camino de pasos de `t`** (con Ax4). Junto con las
cadenas de la definición de `u` (que suben de `a` a `a ⊔ b` y bajan a `b`, en
`ρ(a,b)` pasos), `ρ` es exactamente la distancia en el grafo de la incidencia `t`. -/
theorem rho_le_camino [ModularO P] {a b : P} {n : ℕ} (h : Camino a b n) : rho a b ≤ n := by
  induction h with
  | nil a => simp [rho_self]
  | @cons a x b n hp _ ih =>
    have h1 := rho_paso hp
    have h2 := rho_triangulo a x b
    push_cast
    linarith

end HilbertIIIV
