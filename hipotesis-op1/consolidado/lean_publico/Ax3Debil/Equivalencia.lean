import Consolidado.Sistema

/-!
# Formas débiles del Ax3 en la opción 1

Todo sobre una `EstructuraConglomerado` (D0–D2), con `u` escrita `≤ᵤ`, en la forma de orden.

Formas de la parte a) (la b es dual):

* `Ax3a` (completa): para todo nivel `z < δB`.
* `Ax3aUno`: solo para `z = δB − 1`.
* `Ax3aLibre`: hay *algún* `C` debajo de `B` y no congruente con `B`; no menciona niveles.
* `Ax3aPred`: ningún objeto está debajo de todos los predecesores inmediatos de `B`.
* `Ax3aLejos n`: solo cuando `δB − δA ≥ n`.

Resultados: `uno_iff_libre`, `uno_iff_pred`, `uno_iff_lejos` (equivalen entre sí),
`ax3b_de_uno` (b, con Ax2 solamente) y `ax3a_de_uno` (a, con Ax2, Ax4 y Ax5).

La inducción de `ax3b_de_uno` sube de a un nivel; la de `ax3a_de_uno` baja de a un nivel y usa la
dirección común para los pares sin cota inferior común.
-/

set_option linter.style.show false
set_option linter.style.numericProjections false

namespace Dimz.EstructuraConglomerado

open Conglomerado

section Definiciones

variable (𝒞 : Type*) [EstructuraConglomerado 𝒞]

/-- Ax3.a solo entre niveles consecutivos: `z = δB − 1`. -/
def Ax3aUno : Prop := ∀ A B : 𝒞, δ A < δ B → A ≤ᵤ B →
  ∃ C, δ C = δ B - 1 ∧ C ≤ᵤ B ∧ ∀ X, A ≤ᵤ X → C ≤ᵤ X → B ≤ᵤ X

/-- Ax3.b solo entre niveles consecutivos: `w = δA + 1`. -/
def Ax3bUno : Prop := ∀ A B : 𝒞, δ A < δ B → A ≤ᵤ B →
  ∃ D, δ D = δ A + 1 ∧ A ≤ᵤ D ∧ ∀ X, X ≤ᵤ B → X ≤ᵤ D → X ≤ᵤ A

/-- Ax3.a sin niveles: `B` es supremo de `A` y de algún `C ≇ B`. -/
def Ax3aLibre : Prop := ∀ A B : 𝒞, A ≤ᵤ B → ¬ A ≅ₜ B →
  ∃ C, C ≤ᵤ B ∧ ¬ C ≅ₜ B ∧ ∀ X, A ≤ᵤ X → C ≤ᵤ X → B ≤ᵤ X

/-- Ax3.b sin niveles: `A` es ínfimo de `B` y de algún `D ≇ A`. -/
def Ax3bLibre : Prop := ∀ A B : 𝒞, A ≤ᵤ B → ¬ A ≅ₜ B →
  ∃ D, A ≤ᵤ D ∧ ¬ D ≅ₜ A ∧ ∀ X, X ≤ᵤ B → X ≤ᵤ D → X ≤ᵤ A

/-- Por predecesores: ningún objeto `A` está debajo de todos los predecesores `C ∈ u_*(B)_{δB−1}`.
Se escribe con `u` y no con `t` para no depender de Ax1; con Ax1 son los `C` con `C t B`. -/
def Ax3aPred : Prop := ∀ A B : 𝒞, ∃ C, δ C = δ B - 1 ∧ C ≤ᵤ B ∧ ¬ A ≤ᵤ C

/-- Por sucesores: ningún objeto `B` está encima de todos los sucesores `D ∈ u^*(A)_{δA+1}`. -/
def Ax3bSuc : Prop := ∀ A B : 𝒞, ∃ D, δ D = δ A + 1 ∧ A ≤ᵤ D ∧ ¬ D ≤ᵤ B

/-- Ax3.a entre niveles consecutivos, solo para pares con `δB − δA ≥ n`. -/
def Ax3aLejos (n : ℤ) : Prop := ∀ A B : 𝒞, δ A < δ B → δ A + n ≤ δ B → A ≤ᵤ B →
  ∃ C, δ C = δ B - 1 ∧ C ≤ᵤ B ∧ ∀ X, A ≤ᵤ X → C ≤ᵤ X → B ≤ᵤ X

/-- Ax3.b entre niveles consecutivos, solo para pares con `δB − δA ≥ n`. -/
def Ax3bLejos (n : ℤ) : Prop := ∀ A B : 𝒞, δ A < δ B → δ A + n ≤ δ B → A ≤ᵤ B →
  ∃ D, δ D = δ A + 1 ∧ A ≤ᵤ D ∧ ∀ X, X ≤ᵤ B → X ≤ᵤ D → X ≤ᵤ A

/-- Ax3.a completa (todo nivel `z`), pero solo para pares con `δB − δA ≤ n`. -/
def Ax3aCerca (n : ℤ) : Prop := ∀ A B : 𝒞, δ A < δ B → δ B ≤ δ A + n → A ≤ᵤ B → ∀ z, z < δ B →
  ∃ C, δ C = z ∧ C ≤ᵤ B ∧ ∀ X, A ≤ᵤ X → C ≤ᵤ X → B ≤ᵤ X

/-- Ax3.b completa (todo nivel `w`), pero solo para pares con `δB − δA ≤ n`. -/
def Ax3bCerca (n : ℤ) : Prop := ∀ A B : 𝒞, δ A < δ B → δ B ≤ δ A + n → A ≤ᵤ B → ∀ w, δ A < w →
  ∃ D, δ D = w ∧ A ≤ᵤ D ∧ ∀ X, X ≤ᵤ B → X ≤ᵤ D → X ≤ᵤ A

/-- Ax3.a completa con `C` secante a `A` (existe `m(A,C)`): dual exacto de Ax3.b. -/
def Ax3aSec : Prop := ∀ A B : 𝒞, δ A < δ B → A ≤ᵤ B → ∀ z, z < δ B →
  ∃ C, δ C = z ∧ C ≤ᵤ B ∧ mExiste A C ∧ ∀ X, A ≤ᵤ X → C ≤ᵤ X → B ≤ᵤ X

end Definiciones

variable {𝒞 : Type*} [EstructuraConglomerado 𝒞]

/-! ## Herramientas -/

theorem u_de_nivel {A B : 𝒞} (h : A ≤ᵤ B) (hd : δ B ≤ δ A) : B ≤ᵤ A :=
  prop13b (prop13c.1 ⟨le_antisymm h.1 hd, h⟩).symm

/-- Entre `A` y `B`, `AuB`, `δA < δB`, hay un predecesor inmediato de `B` encima de `A`. -/
theorem hay_pred {A B : 𝒞} (h : A ≤ᵤ B) (hd : δ A < δ B) :
    ∃ C, δ C = δ B - 1 ∧ A ≤ᵤ C ∧ t C B := by
  obtain ⟨-, D, hDδ, hDA, hDB, hDt⟩ := h
  have e : δ (D (δ B - 1)) = δ B - 1 := hDδ _ (by omega) (by omega)
  have ht := hDt (δ B - 1) (by omega) (by omega)
  rw [show δ B - 1 + 1 = δ B by ring] at ht
  refine ⟨D (δ B - 1), e, ?_, hDB.t_izq ht⟩
  refine ⟨by omega, D, fun i h1 h2 => hDδ i h1 (by omega), hDA, by rw [e]; exact cong_refl _,
    fun i h1 h2 => hDt i h1 (by omega)⟩

/-- Entre `A` y `B`, `AuB`, `δA < δB`, hay un objeto de nivel `δA + 1` encima de `A`. -/
theorem hay_suc {A B : 𝒞} (h : A ≤ᵤ B) (hd : δ A < δ B) :
    ∃ C, δ C = δ A + 1 ∧ A ≤ᵤ C ∧ C ≤ᵤ B := by
  obtain ⟨-, D, hDδ, hDA, hDB, hDt⟩ := h
  have e : δ (D (δ A + 1)) = δ A + 1 := hDδ _ (by omega) (by omega)
  refine ⟨D (δ A + 1), e, prop14a (prop13a (hDt _ le_rfl hd)) hDA, ?_⟩
  exact ⟨by omega, D, fun i h1 h2 => hDδ i (by omega) h2, by rw [e]; exact cong_refl _, hDB,
    fun i h1 h2 => hDt i (by omega) h2⟩

theorem mExiste_de {A B X : 𝒞} (h1 : X ≤ᵤ A) (h2 : X ≤ᵤ B) : mExiste A B :=
  ⟨X, mem_orbInf2.2 ⟨h1, h2⟩⟩

theorem cota_de {A B : 𝒞} (h : mExiste A B) : ∃ X, X ≤ᵤ A ∧ X ≤ᵤ B := by
  obtain ⟨X, h⟩ := h; exact ⟨X, mem_orbInf2.1 h⟩

/-! ## Equivalencias elementales entre las formas débiles -/

/-- `Ax3aUno ⟺ Ax3aLibre`, sin ningún otro axioma. -/
theorem uno_iff_libre : Ax3aUno 𝒞 ↔ Ax3aLibre 𝒞 := by
  constructor
  · intro h A B hAB hn
    have hlt : δ A < δ B := lt_of_le_of_ne hAB.1 fun e => hn (prop13c.1 ⟨e, hAB⟩)
    obtain ⟨C, hC, hCB, hX⟩ := h A B hlt hAB
    exact ⟨C, hCB, fun e => by have := e.1; omega, hX⟩
  · intro h A B hlt hAB
    obtain ⟨C, hCB, hn, hX⟩ := h A B hAB fun e => by have := e.1; omega
    have hlt' : δ C < δ B := lt_of_le_of_ne hCB.1 fun e => hn (prop13c.1 ⟨e, hCB⟩)
    obtain ⟨C', hC', hCC', ht⟩ := hay_pred hCB hlt'
    exact ⟨C', hC', prop13a ht, fun X h1 h2 => hX X h1 (prop15c hCC' h2)⟩

/-- `Ax3bUno ⟺ Ax3bLibre`, sin ningún otro axioma. -/
theorem unob_iff_libre : Ax3bUno 𝒞 ↔ Ax3bLibre 𝒞 := by
  constructor
  · intro h A B hAB hn
    have hlt : δ A < δ B := lt_of_le_of_ne hAB.1 fun e => hn (prop13c.1 ⟨e, hAB⟩)
    obtain ⟨D, hD, hAD, hX⟩ := h A B hlt hAB
    exact ⟨D, hAD, fun e => by have := e.1; omega, hX⟩
  · intro h A B hlt hAB
    obtain ⟨D, hAD, hn, hX⟩ := h A B hAB fun e => by have := e.1; omega
    have hlt' : δ A < δ D := lt_of_le_of_ne hAD.1 fun e => hn (prop13c.1 ⟨e, hAD⟩).symm
    obtain ⟨D', hD', hAD', hDD⟩ := hay_suc hAD hlt'
    exact ⟨D', hD', hAD', fun X h1 h2 => hX X h1 (prop15c h2 hDD)⟩

/-- La forma de niveles consecutivos da la de predecesores (solo con D1). -/
theorem pred_de_uno (h : Ax3aUno 𝒞) : Ax3aPred 𝒞 := by
  intro A B
  by_cases hAB : A ≤ᵤ B ∧ δ A < δ B
  · obtain ⟨C, hC, hCB, hX⟩ := h A B hAB.2 hAB.1
    refine ⟨C, hC, hCB, fun hAC => ?_⟩
    have := (hX C hAC (prop15a C)).1; omega
  · obtain ⟨-, C, hC, ht⟩ := D1 B
    have hC' : δ C = δ B - 1 := hC
    refine ⟨C, hC', prop13a ht, fun hAC => hAB ⟨prop15c hAC (prop13a ht), ?_⟩⟩
    have := hAC.1; omega

/-- La forma de niveles consecutivos da la de sucesores (solo con D1). -/
theorem suc_de_uno (h : Ax3bUno 𝒞) : Ax3bSuc 𝒞 := by
  intro A B
  by_cases hAB : A ≤ᵤ B ∧ δ A < δ B
  · obtain ⟨D, hD, hAD, hX⟩ := h A B hAB.2 hAB.1
    refine ⟨D, hD, hAD, fun hDB => ?_⟩
    have := (hX D hDB (prop15a D)).1; omega
  · obtain ⟨⟨D, hD, ht⟩, -⟩ := D1 A
    have hD' : δ D = δ A + 1 := hD
    refine ⟨D, hD', prop13a ht, fun hDB => hAB ⟨prop15c (prop13a ht) hDB, ?_⟩⟩
    have := hDB.1; omega

/-- Con Ax2, la forma de predecesores da la de niveles consecutivos. -/
theorem uno_de_pred [Ax2O 𝒞] (h : Ax3aPred 𝒞) : Ax3aUno 𝒞 := by
  intro A B hlt hAB
  obtain ⟨C, hC, hCB, hn⟩ := h A B
  refine ⟨C, hC, hCB, fun X h1 h2 => ?_⟩
  obtain ⟨E, hE⟩ := sup_of_ax2O A C
  have hEB := hE.2.2 B hAB hCB
  have : ¬ δ E ≤ δ C := fun e => hn (prop15c hE.1 (u_de_nivel hE.2.1 e))
  exact prop15c (u_de_nivel hEB (by omega)) (hE.2.2 X h1 h2)

/-- Con Ax2, la forma de sucesores da la de niveles consecutivos. -/
theorem unob_de_suc [Ax2O 𝒞] (h : Ax3bSuc 𝒞) : Ax3bUno 𝒞 := by
  intro A B hlt hAB
  obtain ⟨D, hD, hAD, hn⟩ := h A B
  refine ⟨D, hD, hAD, fun X h1 h2 => ?_⟩
  obtain ⟨I, hI⟩ := inf_of_ax2O (mExiste_de hAB hAD)
  have hAI := hI.2.2 A hAB hAD
  have : ¬ δ D ≤ δ I := fun e => hn (prop15c (u_de_nivel hI.2.1 e) hI.1)
  exact prop15c (hI.2.2 X h1 h2) (u_de_nivel hAI (by omega))

/-- `Ax3aUno ⟺ Ax3aPred` (con Ax2). -/
theorem uno_iff_pred [Ax2O 𝒞] : Ax3aUno 𝒞 ↔ Ax3aPred 𝒞 := ⟨pred_de_uno, uno_de_pred⟩

/-- `Ax3bUno ⟺ Ax3bSuc` (con Ax2). -/
theorem unob_iff_suc [Ax2O 𝒞] : Ax3bUno 𝒞 ↔ Ax3bSuc 𝒞 := ⟨suc_de_uno, unob_de_suc⟩

/-- Basta pedir la parte a) para pares alejados: `δB − δA ≥ n`, con `n` cualquiera. -/
theorem uno_iff_lejos (n : ℤ) : Ax3aUno 𝒞 ↔ Ax3aLejos 𝒞 n := by
  refine ⟨fun h A B hlt _ hAB => h A B hlt hAB, fun h A B hlt hAB => ?_⟩
  obtain ⟨A', hA', hAA⟩ := prop16b A (z := min (δ A) (δ B - n)) (min_le_left _ _)
  obtain ⟨C, hC, hCB, hX⟩ := h A' B (by omega) (by omega) (prop15c hAA hAB)
  exact ⟨C, hC, hCB, fun X h1 h2 => hX X (prop15c hAA h1) h2⟩

/-- Lo mismo para la parte b). -/
theorem unob_iff_lejos (n : ℤ) : Ax3bUno 𝒞 ↔ Ax3bLejos 𝒞 n := by
  refine ⟨fun h A B hlt _ hAB => h A B hlt hAB, fun h A B hlt hAB => ?_⟩
  obtain ⟨B', hB', hBB⟩ := prop16a B (y := max (δ B) (δ A + n)) (le_max_left _ _)
  obtain ⟨D, hD, hAD, hX⟩ := h A B' (by omega) (by omega) (prop15c hAB hBB)
  exact ⟨D, hD, hAD, fun X h1 h2 => hX X (prop15c h1 hBB) h2⟩

/-! ## Parte b): basta Ax2 -/

/-- **Ax3.b entre niveles consecutivos ⟹ Ax3.b completa**, solo con Ax2. -/
theorem ax3b_de_uno [Ax2O 𝒞] (h : Ax3bUno 𝒞) : Ax3b 𝒞 := by
  intro A B hlt hAB w hw
  have key : ∀ k : ℕ, ∃ D, δ D = δ A + k ∧ A ≤ᵤ D ∧ ∀ X, X ≤ᵤ B → X ≤ᵤ D → X ≤ᵤ A := by
    intro k
    induction k with
    | zero => exact ⟨A, by simp, prop15a A, fun X _ h => h⟩
    | succ k ih =>
      obtain ⟨D, hD, hAD, hX⟩ := ih
      obtain ⟨S, hS⟩ := sup_of_ax2O B D
      have hlt' : δ D < δ S := by
        by_contra hc
        have := (hX B (prop15a B) (prop15c hS.1 (u_de_nivel hS.2.1 (by omega)))).1
        omega
      obtain ⟨D', hD', hDD, hY⟩ := h D S hlt' hS.2.1
      exact ⟨D', by push_cast; omega, prop15c hAD hDD,
        fun X h1 h2 => hX X h1 (hY X (prop15c h1 hS.1) h2)⟩
  obtain ⟨D, hD, h1, h2⟩ := key (w - δ A).toNat
  exact ⟨D, by omega, h1, h2⟩

theorem ax3b_iff_uno [Ax2O 𝒞] : Ax3b 𝒞 ↔ Ax3bUno 𝒞 :=
  ⟨fun h A B hlt hAB => h A B hlt hAB _ (by omega), ax3b_de_uno⟩

/-! ## Parte a): con Ax2, Ax4 y Ax5 -/

theorem modular_su [ModularO 𝒞] {A B S I : 𝒞} (hS : EsSupU S A B) (hI : EsInfU I A B) :
    δ S + δ I = δ A + δ B := by
  have := ModularO.modular A B (mExiste_de hI.1 hI.2.1)
  rw [MValO_of_sup hS, mVal_of_inf hI] at this; omega

/-- El Ax5 con su nivel: un par sin cota inferior común tiene debajo un par no secante de nivel
`δA + δB + 1 − δ(A ↑ B)`. -/
theorem direccion_su [Ax2O 𝒞] [ModularO 𝒞] (h5 : Ax5i 𝒞) {A B S : 𝒞} (hn : ¬ mExiste A B)
    (hS : EsSupU S A B) : ∃ C D, C ≤ᵤ A ∧ D ≤ᵤ B ∧ δ C = δ A + δ B + 1 - δ S ∧ δ D = δ C ∧
      ∀ T, EsSupU T C D → δ T = δ C + 1 := by
  have h1 := ax5iii_de A B hn (h5 A B hn)
  obtain ⟨C, D, hCA, hDB, ⟨hd, hP⟩, hC⟩ := dComun_mem (h5 A B hn)
  rw [MValO_of_sup hS] at h1
  refine ⟨C, D, hCA, hDB, by omega, hd.symm, fun T hT => ?_⟩
  rcases hP with hc | ⟨-, hM⟩
  · exact absurd (mExiste_de hCA (prop15c (prop13b hc) hDB)) hn
  · rw [MValO_of_sup hT] at hM; exact hM

/-- Cambiar los dos objetos por congruentes no cambia el supremo. -/
theorem EsSupU.cambia {S A B A' B' : 𝒞} (h : EsSupU S A B) (ha : A' ≤ᵤ A) (hda : δ A' = δ A)
    (hb : B' ≤ᵤ B) (hdb : δ B' = δ B) : EsSupU S A' B' :=
  ⟨prop15c ha h.1, prop15c hb h.2.1, fun X h1 h2 =>
    h.2.2 X (prop15c (u_de_nivel ha hda.ge) h1) (prop15c (u_de_nivel hb hdb.ge) h2)⟩

/-- **Lema de corte con el Ax3 débil** (es el «lema de corte» del compendio, que allí usa Ax3.a
en `z = δA − 2`). Con Ax2, Ax4, Ax5 y el Ax3.a entre niveles consecutivos: si
`EuC`, hay un predecesor `C'` de `C` que no está encima de `E` y tiene una cota inferior común
con `E`. Por inducción en `δC − δE`. -/
theorem pred_secante [Ax2O 𝒞] [ModularO 𝒞] (h5 : Ax5i 𝒞) (h3 : Ax3aUno 𝒞) :
    ∀ (n : ℕ) (E C : 𝒞), E ≤ᵤ C → δ C = δ E + n →
      ∃ C', δ C' = δ C - 1 ∧ C' ≤ᵤ C ∧ ¬ E ≤ᵤ C' ∧ mExiste E C' := by
  intro n
  induction n with
  | zero =>
    intro E C hEC hd
    obtain ⟨-, C', hC', ht⟩ := D1 C
    have hC1 : δ C' = δ C - 1 := hC'
    refine ⟨C', hC1, prop13a ht, fun h => ?_, ?_⟩
    · have := h.1; simp at hd; omega
    · exact mExiste_de (prop15c (prop13a ht) (u_de_nivel hEC (by simp at hd; omega)))
        (prop15a C')
  | succ n ih =>
    intro E C hEC hd
    push_cast at hd
    obtain ⟨C₁, hC₁, hC₁C, hsup⟩ := h3 E C (by omega) hEC
    have hE1 : ¬ E ≤ᵤ C₁ := fun h => by have := (hsup C₁ h (prop15a _)).1; omega
    by_cases hm : mExiste E C₁
    · exact ⟨C₁, hC₁, hC₁C, hE1, hm⟩
    -- `E` y `C₁` no tienen cota inferior común: hay `E₁uC₁` del nivel de `E`
    have hS : EsSupU C E C₁ := ⟨hEC, hC₁C, hsup⟩
    obtain ⟨E₀, E₁, hE₀, hE₁, hn1, hn2, hT⟩ := direccion_su h5 hm hS
    have hdE₁ : δ E₁ = δ E := by omega
    -- hipótesis de inducción en el par `(E₁, C₁)`
    obtain ⟨C₂, hC₂, hC₂C₁, hE₁C₂, hm₂⟩ := ih E₁ C₁ hE₁ (by omega)
    obtain ⟨Z, hZ⟩ := inf_of_ax2O hm₂
    have hsC₁ : EsSupU C₁ E₁ C₂ := by
      obtain ⟨F, hF⟩ := sup_of_ax2O E₁ C₂
      have hFC := hF.2.2 C₁ hE₁ hC₂C₁
      have : ¬ δ F ≤ δ C₂ := fun e => hE₁C₂ (prop15c hF.1 (u_de_nivel hF.2.1 e))
      have hCF := u_de_nivel hFC (by omega)
      exact ⟨hE₁, hC₂C₁, fun X h1 h2 => prop15c hCF (hF.2.2 X h1 h2)⟩
    have hdZ : δ Z = δ E - 1 := by have := modular_su hsC₁ hZ; omega
    -- `E` y `Z` no tienen cota inferior común; su supremo tiene nivel `δE + 1`
    have hEZ : ¬ mExiste E Z := fun h => by
      obtain ⟨X, h1, h2⟩ := cota_de h
      exact hm (mExiste_de h1 (prop15c h2 (prop15c hZ.1 hE₁)))
    obtain ⟨G, hG⟩ := sup_of_ax2O E E₁
    have hdG : δ G = δ E + 1 := by
      have := hT G (hG.cambia hE₀ (by omega) (prop15a _) rfl); omega
    obtain ⟨G', hG'⟩ := sup_of_ax2O E Z
    have hGG := hG'.2.2 G hG.1 (prop15c hZ.1 hG.2.1)
    have hdG' : ¬ δ G' ≤ δ E := fun e =>
      hEZ (mExiste_de (prop15c hG'.2.1 (u_de_nivel hG'.1 e)) (prop15a Z))
    have hG2 : G ≤ᵤ G' := u_de_nivel hGG (by omega)
    have hd' : δ G' = δ E + 1 := by have := hGG.1; omega
    -- dirección común de `E` y `Z`: `Y ⋖ E`, y `H = Y ↑ Z` tiene el nivel de `E`
    obtain ⟨Y, Z', hY, hZ', hdY, hdZ', hT'⟩ := direccion_su h5 hEZ hG'
    obtain ⟨H, hH⟩ := sup_of_ax2O Y Z
    have hdH : δ H = δ E := by
      have := hT' H (hH.cambia (prop15a _) rfl hZ' (by omega)); omega
    -- `C' = C₂ ↑ H`
    obtain ⟨J, hJ⟩ := inf_of_ax2O (mExiste_de hZ.2.1 hH.2.1)
    have hZJ := (hJ.2.2 Z hZ.2.1 hH.2.1).1
    have hJH : ¬ δ H ≤ δ J := fun e => hm (mExiste_de hY
      (prop15c hH.1 (prop15c (u_de_nivel hJ.2.1 e) (prop15c hJ.1 hC₂C₁))))
    obtain ⟨W, hW⟩ := sup_of_ax2O C₂ H
    have hdW : δ W = δ C - 1 := by have := modular_su hW hJ; omega
    have hHC : H ≤ᵤ C := hH.2.2 C (prop15c hY hEC) (prop15c hZ.1 (prop15c hE₁ hC₁C))
    refine ⟨W, hdW, hW.2.2 C (prop15c hC₂C₁ hC₁C) hHC, fun hEW => ?_,
      mExiste_de hY (prop15c hH.1 hW.2.1)⟩
    have h1 : G ≤ᵤ W := prop15c hG2 (hG'.2.2 W hEW (prop15c hH.2.1 hW.2.1))
    have h2 : C₁ ≤ᵤ W := hsC₁.2.2 W (prop15c hG.2.1 h1) hW.1
    have := (hsup W hEW h2).1
    omega

/-- **Teorema principal.** Con Ax2, Ax4 y Ax5, el Ax3.a entre niveles consecutivos da el Ax3.a
completo, y además con `C` secante a `A` en todo nivel. -/
theorem ax3aSec_de_uno [Ax2O 𝒞] [ModularO 𝒞] (h5 : Ax5i 𝒞) (h3 : Ax3aUno 𝒞) : Ax3aSec 𝒞 := by
  intro A B hlt hAB z hz
  have key : ∀ k : ℕ, ∃ C, δ C = δ B - k ∧ C ≤ᵤ B ∧ mExiste A C ∧
      ∀ X, A ≤ᵤ X → C ≤ᵤ X → B ≤ᵤ X := by
    intro k
    induction k with
    | zero => exact ⟨B, by simp, prop15a B, mExiste_de (prop15a A) hAB, fun X _ h => h⟩
    | succ k ih =>
      obtain ⟨C, hC, hCB, hm, hX⟩ := ih
      obtain ⟨I, hI⟩ := inf_of_ax2O hm
      obtain ⟨C', hC', hCC, hn, hm'⟩ := pred_secante h5 h3 (δ C - δ I).toNat I C hI.2.1
        (by have := hI.2.1.1; omega)
      obtain ⟨X, h1, h2⟩ := cota_de hm'
      refine ⟨C', by push_cast; omega, prop15c hCC hCB, mExiste_de (prop15c h1 hI.1) h2,
        fun T hA hT => hX T hA ?_⟩
      obtain ⟨F, hF⟩ := sup_of_ax2O I C'
      have hFC := hF.2.2 C hI.2.1 hCC
      have : ¬ δ F ≤ δ C' := fun e => hn (prop15c hF.1 (u_de_nivel hF.2.1 e))
      exact prop15c (u_de_nivel hFC (by omega)) (hF.2.2 T (prop15c hI.1 hA) hT)
  obtain ⟨C, hC, h1, h2, h3⟩ := key (δ B - z).toNat
  exact ⟨C, by omega, h1, h2, h3⟩

/-- **Ax3.a entre niveles consecutivos ⟹ Ax3.a completa**, con Ax2, Ax4 y Ax5. -/
theorem ax3a_de_uno [Ax2O 𝒞] [ModularO 𝒞] (h5 : Ax5i 𝒞) (h3 : Ax3aUno 𝒞) : Ax3a 𝒞 :=
  fun A B hlt hAB z hz => by
    obtain ⟨C, h1, h2, -, h4⟩ := ax3aSec_de_uno h5 h3 A B hlt hAB z hz
    exact ⟨C, h1, h2, h4⟩

theorem ax3a_iff_uno [Ax2O 𝒞] [ModularO 𝒞] (h5 : Ax5i 𝒞) : Ax3a 𝒞 ↔ Ax3aUno 𝒞 :=
  ⟨fun h A B hlt hAB => h A B hlt hAB _ (by omega), ax3a_de_uno h5⟩

/-! ## Si todo par tiene cota inferior común, a) sale solo de Ax2 -/

/-- Sin Ax4 ni Ax5, pero con cota inferior común para todo par (caso del sistema oficial). -/
theorem ax3a_de_uno_secante [Ax2O 𝒞] (hm : ∀ A B : 𝒞, mExiste A B) (h3 : Ax3aUno 𝒞) :
    Ax3a 𝒞 := by
  intro A B hlt hAB z hz
  have key : ∀ k : ℕ, ∃ C, δ C = δ B - k ∧ C ≤ᵤ B ∧ ∀ X, A ≤ᵤ X → C ≤ᵤ X → B ≤ᵤ X := by
    intro k
    induction k with
    | zero => exact ⟨B, by simp, prop15a B, fun X _ h => h⟩
    | succ k ih =>
      obtain ⟨C, hC, hCB, hX⟩ := ih
      obtain ⟨I, hI⟩ := inf_of_ax2O (hm A C)
      have hlt' : δ I < δ C := by
        by_contra hc
        have := (hX A (prop15a A) (prop15c (u_de_nivel hI.2.1 (by omega)) hI.1)).1
        omega
      obtain ⟨C', hC', hCC, hY⟩ := h3 I C hlt' hI.2.1
      exact ⟨C', by push_cast; omega, prop15c hCC hCB,
        fun X h1 h2 => hX X h1 (hY X (prop15c hI.1 h1) h2)⟩
  obtain ⟨C, hC, h1, h2⟩ := key (δ B - z).toNat
  exact ⟨C, by omega, h1, h2⟩

/-! ## Propiedad fundamental de la congruencia: basta Ax2 y el Ax3 débil -/

/-- Si todo objeto de nivel `w` debajo de `C` está debajo de `B`, y `w ≤ δC`, entonces `CuB`.
Solo con Ax2 y Ax3.a entre niveles consecutivos. -/
theorem u_por_un_nivel [Ax2O 𝒞] (h3 : Ax3aUno 𝒞) {B : 𝒞} {w : ℤ} :
    ∀ (n : ℕ) (C : 𝒞), δ C = w + n → (∀ E, δ E = w → E ≤ᵤ C → E ≤ᵤ B) → C ≤ᵤ B := by
  intro n
  induction n with
  | zero => intro C hC h; exact h C (by simpa using hC) (prop15a C)
  | succ n ih =>
    intro C hC h
    push_cast at hC
    by_contra hn
    obtain ⟨E, hE, hEC⟩ := prop16b C (z := w) (by omega)
    obtain ⟨J, hJ⟩ := inf_of_ax2O (mExiste_de hEC (h E hE hEC))
    have hlt : δ J < δ C := by
      by_contra hc
      exact hn (prop15c (u_de_nivel hJ.1 (by omega)) hJ.2.1)
    obtain ⟨C', hC', hCC, hX⟩ := h3 J C hlt hJ.1
    have hCB := ih C' (by omega) fun F hF hFC => h F hF (prop15c hFC hCC)
    have := (hX J (prop15a J) (hJ.2.2 C' hCC hCB)).1
    omega

/-- Si `δA = δB` y `u_*(A)_w = u_*(B)_w` para algún `w < δA`, entonces `A ≅ B`
(la vuelta f) ⟹ a) de la propiedad fundamental). -/
theorem cong_por_un_nivel [Ax2O 𝒞] (h3 : Ax3aUno 𝒞) {A B : 𝒞} (hd : δ A = δ B) {w : ℤ}
    (hw : w < δ A) (h : uInf A w = uInf B w) : A ≅ₜ B :=
  prop13c.1 ⟨hd, u_por_un_nivel (w := w) h3 (δ A - w).toNat A (by omega) fun E hE hEA => by
    have : E ∈ uInf B w := h ▸ (show E ∈ uInf A w from ⟨hE, hEA⟩)
    exact this.2⟩

/-! ## El sistema mínimo con el Ax3 débil -/

/-- Sistema mínimo con el Ax3 entre niveles consecutivos. -/
def SistemaUno (𝒞 : Type*) [EstructuraConglomerado 𝒞] : Prop :=
  Ax1 𝒞 ∧ (∀ A B : 𝒞, Ax2bLibre A B) ∧ Ax3aUno 𝒞 ∧ Ax3bUno 𝒞 ∧ ModularO 𝒞 ∧ Ax5i 𝒞

/-- Sistema mínimo con el Ax3 sin niveles. -/
def SistemaLibre (𝒞 : Type*) [EstructuraConglomerado 𝒞] : Prop :=
  Ax1 𝒞 ∧ (∀ A B : 𝒞, Ax2bLibre A B) ∧ Ax3aLibre 𝒞 ∧ Ax3bLibre 𝒞 ∧ ModularO 𝒞 ∧ Ax5i 𝒞

/-- Sistema mínimo con el Ax3 por predecesores y sucesores. -/
def SistemaPred (𝒞 : Type*) [EstructuraConglomerado 𝒞] : Prop :=
  Ax1 𝒞 ∧ (∀ A B : 𝒞, Ax2bLibre A B) ∧ Ax3aPred 𝒞 ∧ Ax3bSuc 𝒞 ∧ ModularO 𝒞 ∧ Ax5i 𝒞

theorem ax2O_de_libre (h : ∀ A B : 𝒞, Ax2bLibre A B) : Ax2O 𝒞 :=
  ax2O_iff_ax2b.2 fun A B => ax2bLibre_iff.1 (h A B)

/-- **El sistema mínimo equivale al sistema con el Ax3 entre niveles consecutivos.** -/
theorem minimo_iff_uno : SistemaMinimo 𝒞 ↔ SistemaUno 𝒞 := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨h1, h2, fun A B hlt hAB => h3 A B hlt hAB _ (by omega),
      fun A B hlt hAB => h4 A B hlt hAB _ (by omega), h5, h6⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    have := ax2O_de_libre h2
    exact ⟨h1, h2, ax3a_de_uno h6 h3, ax3b_de_uno h4, h5, h6⟩

theorem minimo_iff_libre : SistemaMinimo 𝒞 ↔ SistemaLibre 𝒞 := by
  rw [minimo_iff_uno]; unfold SistemaUno SistemaLibre; rw [uno_iff_libre, unob_iff_libre]

theorem minimo_iff_pred : SistemaMinimo 𝒞 ↔ SistemaPred 𝒞 := by
  rw [minimo_iff_uno]
  constructor
  · rintro ⟨h1, h2, h3, h4, h⟩
    have := ax2O_de_libre h2
    exact ⟨h1, h2, pred_de_uno h3, suc_de_uno h4, h⟩
  · rintro ⟨h1, h2, h3, h4, h⟩
    have := ax2O_de_libre h2
    exact ⟨h1, h2, uno_de_pred h3, unob_de_suc h4, h⟩

/-- En todo modelo del sistema mínimo, el `C` del Ax3.a se puede tomar secante a `A`. -/
theorem minimo_secante (h : SistemaMinimo 𝒞) : Ax3aSec 𝒞 := by
  obtain ⟨-, h2, h3, -, h5, h6⟩ := minimo_iff_uno.1 h
  have := ax2O_de_libre h2
  exact ax3aSec_de_uno h6 h3

end Dimz.EstructuraConglomerado
