import Dimz.SistemaOpcion1
import Dimz.ModeloAfin
import Dimz.Obs65
import Dimz.Negativos

/-!
# Retrospectiva: resultados oficiales y sus equivalentes en la opción 1

Equivalentes que faltaban en la versión alternativa (`OrdenAlt`, `Opcion1`, `Direccion`,
`SistemaOpcion1`) para cerrar la comparación con la versión oficial. No cambia nada oficial.

* **Prop. 20.a**: con la opción 1 deja de ser igualdad, pero queda la cota
  `max(δA, δB) + 1 ≤ M(A,B)` para parejas sin `m` (`prop20aO`); es estricta en `Bloques`
  (`prop20aO_estricta`). Lo mismo para la Obs. 8.7 (`obs8_7O`) y la Prop. 40.b (`prop40bO`).
* **Ax2 débil** (`Ax2Debil`): `Ax2O ⟺ Ax2Simetrico + cota superior común`
  (`ax2O_iff_simetrico`), y `Ax2 oficial ⟺ Ax2O + (M por el orden = M de la Def. 14)`
  (`ax2_iff_ax2O_formula`).
* **Obs. 6.5 y `Obs65`**: sin `m`, `Ax3O.b` da parejas sin `m` en cualquier nivel más alto
  (`nivel_libre_sin_m`); `mismo_nivel_sin_m` falla (`mismo_nivel_sin_m_falla`); versión de
  `paso_sin_m` con el axioma modular (`paso_sin_mO`); en el modelo afín (`Sato.Afin ℚ`) hay
  parejas sin `m` y de niveles distintos (`obs6_5O`, `sin_m_niveles_distintos_afin`).
* **Cociente**: `⇧` es el supremo (`arribaO_isLUB`, `semilatticeSupO`, `arribaO_assoc`),
  `⇩` el ínfimo cuando existe (`abajoO_isGLB`), Prop. 40 en el cociente (`prop40aO_cociente`
  con el axioma modular, `prop40bO_cociente` como cota), Ax3 y Prop. 37 en el cociente
  (`ax3aO_cociente`, `ax3bO_cociente`, `prop37O_cociente`); `↓` deja de ser total
  (`existeInf_falla_afin`).
-/

set_option linter.style.show false

namespace Dimz

namespace EstructuraConglomerado

open Conglomerado

variable {𝒞 : Type*} [EstructuraConglomerado 𝒞]

/-! ## §4: Prop. 20 y Obs. 8.7 -/

/-- **Prop. 20.a, opción 1.** Si no existe `m(A,B)`, `M(A,B) ≥ máx{δA, δB} + 1`
(en la oficial era igualdad). -/
theorem prop20aO [Ax2O 𝒞] {A B : 𝒞} (h : ¬ mExiste A B) :
    max (δ A) (δ B) + 1 ≤ MValO A B := by
  obtain ⟨E, hE, hEe⟩ := (MValO_isLeast (Ax2O.cota A B)).1
  obtain ⟨hA, hB⟩ := mem_orbSup2.1 hE
  have hAE := obs3_1 hA
  have hBE := obs3_1 hB
  rw [← hEe]
  by_contra hlt
  rcases le_total (δ A) (δ B) with hAB | hAB
  · have hδ : δ B = δ E := by have := le_max_right (δ A) (δ B); omega
    have hBE' : B ≅ₜ E := prop13c.1 ⟨hδ, hB⟩
    exact h (prop22cO (prop15a A) (prop14b hA hBE'.symm))
  · have hδ : δ A = δ E := by have := le_max_left (δ A) (δ B); omega
    have hAE' : A ≅ₜ E := prop13c.1 ⟨hδ, hA⟩
    exact h (prop22cO (prop14b hB hAE'.symm) (prop15a B))

/-- **Obs. 8.7, opción 1.** Sin `m(A,B)`, `δ(A ⇧ B) ≥ máx{δA, δB} + 1`. -/
theorem obs8_7O [Ax2O 𝒞] {A B : 𝒞} (h : ¬ mExiste A B) :
    max (δ A) (δ B) + 1 ≤ δ (A ⇧ B) := by
  rw [(arriba_specO A B).1]; exact prop20aO h

/-- **Prop. 40.b, opción 1** (misma cota, leída con `⇧`). -/
theorem prop40bO [Ax2O 𝒞] {A B : 𝒞} (h : ¬ mExiste A B) :
    max (δ A) (δ B) + 1 ≤ δ (A ⇧ B) := obs8_7O h

/-! ## Ax2 débil: lugar exacto de la fórmula de la Def. 14 -/

/-- **`Ax2Debil`, opción 1.** `Ax2O` es exactamente `Ax2Simetrico` más la existencia de
cotas superiores comunes (la condición C2, `M = fórmula`, desaparece). -/
theorem ax2O_iff_simetrico :
    Ax2O 𝒞 ↔ Ax2Simetrico 𝒞 ∧ ∀ A B : 𝒞, (orbSup2 A B).Nonempty := by
  constructor
  · intro h
    refine ⟨⟨fun A B hm => ?_, fun A B _ => ?_⟩, h.cota⟩
    · obtain ⟨D, hD, heq⟩ := h.ax2a A B hm
      exact ⟨D, hD, fun z hz => (heq z hz).subset⟩
    · obtain ⟨E, hE, heq⟩ := h.ax2b A B
      exact ⟨E, hE, fun z hz => (heq z hz).subset⟩
  · rintro ⟨hs, hne⟩
    refine ax2_iff_reforzadoO.2 ⟨hs.ax2a, fun A B => ?_⟩
    obtain ⟨E, hE, hA, hB, huniv⟩ := ax2bDual_cota (hne A B)
    refine ⟨E, hE, hA, hB, fun z _ C hC => ?_⟩
    obtain ⟨hz, hAC, hBC⟩ := mem_uSup2.1 hC
    exact ⟨hz, huniv C hAC hBC⟩

/-- **Oficial = opción 1 + fórmula.** El Ax2 oficial equivale a `Ax2O` junto con
«`M` por el orden coincide con el `M` de la Def. 14» para toda pareja. -/
theorem ax2_iff_ax2O_formula :
    Ax2 𝒞 ↔ Ax2O 𝒞 ∧ ∀ A B : 𝒞, MValO A B = MVal A B := by
  rw [ax2_iff_simetrico, ax2O_iff_simetrico]
  simp only [MValO_eq_MSup]
  tauto

/-! ## Obs. 6.5 y los lemas de `Obs65` -/

/-- **Opción 1.** Si `P` y `Q` no tienen `m`, para todo `w > δP` hay `D ∈ [w]` con `PuD` y
sin `m(D,Q)`. Usa `Ax3O.b` con `E = P ⇧ Q`; no usa el axioma modular. -/
theorem nivel_libre_sin_m [Ax2O 𝒞] [Ax3O 𝒞] {P Q : 𝒞} (h : ¬ mExiste P Q) {w : ℤ}
    (hw : δ P < w) : ∃ D : 𝒞, δ D = w ∧ P ≤ᵤ D ∧ ¬ mExiste D Q := by
  set E := P ⇧ Q with hE
  have hPE : P ≤ᵤ E := (prop29bO P Q).1
  have hQE : Q ≤ᵤ E := (prop29bO P Q).2
  have hlt : δ P < δ E := by
    have h1 := obs8_7O h
    have h2 := le_max_left (δ P) (δ Q)
    rw [hE]; omega
  obtain ⟨D, hD, hm, hcong⟩ := Ax3O.ax3b P E hlt hPE w hw
  refine ⟨D, hD, obs6_2O hm hcong, ?_⟩
  rintro ⟨X, hX⟩
  rw [mem_orbInf2] at hX
  have hXE : X ≤ᵤ E := prop15c hX.2 hQE
  have hXED : X ≤ᵤ E ⇩ D := prop34bO hm hXE hX.1
  have hXP : X ≤ᵤ P := prop14b hXED hcong.symm
  exact h (le_mValO hXP hX.2).1

/-- **`mismo_nivel_sin_m` falla en la opción 1.** Si hay una pareja sin `m`, hay otra
pareja sin `m` con niveles distintos. -/
theorem mismo_nivel_sin_m_falla [Ax2O 𝒞] [Ax3O 𝒞] {P Q : 𝒞} (h : ¬ mExiste P Q) :
    ∃ D : 𝒞, ¬ mExiste D Q ∧ δ D ≠ δ Q := by
  have h1 := le_max_left (δ P) (δ Q)
  have h2 := le_max_right (δ P) (δ Q)
  obtain ⟨D, hD, -, hDQ⟩ := nivel_libre_sin_m h (w := max (δ P) (δ Q) + 1) (by omega)
  exact ⟨D, hDQ, by omega⟩

/-- **`paso_sin_m`, opción 1** (con el axioma modular en lugar de la Prop. 20.b). -/
theorem paso_sin_mO [Ax2O 𝒞] [Ax3O 𝒞] [ModularO 𝒞] {P Q : 𝒞} (h : ¬ mExiste P Q) {w : ℤ}
    (hw : δ P < w) :
    ∃ D : 𝒞, δ D = w ∧ ¬ mExiste D Q ∧ δ D + δ (P ⇧ Q) - δ P ≤ δ (D ⇧ Q) := by
  set E := P ⇧ Q with hE
  have hPE : P ≤ᵤ E := (prop29bO P Q).1
  have hQE : Q ≤ᵤ E := (prop29bO P Q).2
  have hlt : δ P < δ E := by
    have h1 := obs8_7O h
    have h2 := le_max_left (δ P) (δ Q)
    rw [hE]; omega
  obtain ⟨D, hD, hm, hcong⟩ := Ax3O.ax3b P E hlt hPE w hw
  refine ⟨D, hD, ?_, ?_⟩
  · rintro ⟨X, hX⟩
    rw [mem_orbInf2] at hX
    have hXE : X ≤ᵤ E := prop15c hX.2 hQE
    have hXED : X ≤ᵤ E ⇩ D := prop34bO hm hXE hX.1
    have hXP : X ≤ᵤ P := prop14b hXED hcong.symm
    exact h (le_mValO hXP hX.2).1
  · have hPD : P ≤ᵤ D := obs6_2O hm hcong
    have hPF : P ≤ᵤ D ⇧ Q := prop15c hPD (prop29bO D Q).1
    have hEF : E ≤ᵤ D ⇧ Q := prop34aO hPF (prop29bO D Q).2
    have hEDF : E ⇧ D ≤ᵤ D ⇧ Q := prop34aO hEF (prop29bO D Q).1
    have h1 : δ (E ⇧ D) = δ E + δ D - mVal E D := by
      rw [(arriba_specO E D).1, ModularO.modular E D hm]
    have h2 : mVal E D = δ P := by
      rw [← (abajo_specO hm).1]; exact hcong.1.symm
    have h3 := obs3_1 hEDF
    omega

/-! ## Ventanas (`Negativos`) con la opción 1 -/

/-- **`span_en_ventana`, opción 1** (con el axioma modular). -/
theorem span_en_ventanaO [Ax2O 𝒞] [ModularO 𝒞] {W A B : 𝒞} (hA : W ≤ᵤ A) (hB : W ≤ᵤ B) :
    δ (A ⇧ B) ≤ δ A + δ B - δ W := by
  obtain ⟨hm, hle⟩ := corte_en_ventana hA hB
  rw [formula_modularO hm, (abajo_specO hm).1]
  omega

/-- **`ax3_sale_de_la_ventana`, opción 1** (con los axiomas modular y de dirección). -/
theorem ax3_sale_de_la_ventanaO [Ax2O 𝒞] [Ax3O 𝒞] [ModularO 𝒞] [AxDireccion 𝒞] {W A B : 𝒞}
    (hWA : W ≤ᵤ A) (hAB : A ≤ᵤ B) (hlt : δ A < δ B) {z : ℤ} (hz : z < δ B - δ A + δ W) :
    ∃ C : 𝒞, δ C = z ∧ B ≅ₜ A ⇧ C ∧ ¬ W ≤ᵤ C := by
  have hW := hWA.1
  obtain ⟨C, hC, hcong, hi⟩ := corte_profundoO hAB hlt (n := z - δ B + δ A) (by omega)
  refine ⟨C, by omega, hcong, fun hWC => ?_⟩
  obtain ⟨hm, hle⟩ := corte_en_ventana hWA hWC
  rw [infimoIdeal_de_m hm] at hi
  omega

end EstructuraConglomerado

/-! ## El cociente `𝒞/≅` con la opción 1 -/

open Conglomerado EstructuraConglomerado

set_option warn.classDefReducibility false in
attribute [local instance] EstructuraConglomerado.congSetoid

variable {𝒞 : Type*} [EstructuraConglomerado 𝒞]

namespace Clase

/-- `⇧` respeta `≅`. -/
theorem arribaO_congr [Ax2O 𝒞] {A A' B B' : 𝒞} (hA : A ≅ₜ A') (hB : B ≅ₜ B') :
    A ⇧ B ≅ₜ A' ⇧ B' :=
  ((prop31bO hA).trans (prop29dO A' B)).trans ((prop31bO hB).trans (prop29dO B' A'))

/-- `⇧` en el cociente. -/
noncomputable def arribaO [Ax2O 𝒞] : Clase 𝒞 → Clase 𝒞 → Clase 𝒞 :=
  Quotient.map₂ flechaArribaO (fun _ _ hA _ _ hB => arribaO_congr hA hB)

@[simp] theorem mk_arribaO [Ax2O 𝒞] (A B : 𝒞) :
    arribaO (⟦A⟧ : Clase 𝒞) ⟦B⟧ = ⟦A ⇧ B⟧ := rfl

set_option warn.classDefReducibility false in
/-- **Cociente, opción 1.** Con `Ax2O`, `(𝒞/≅, u, ⇧)` es un semirretículo superior
(se da como definición, no como instancia, para no chocar con la oficial). -/
noncomputable def semilatticeSupO [Ax2O 𝒞] : SemilatticeSup (Clase 𝒞) where
  __ := Clase.partialOrder
  sup := arribaO
  le_sup_left a b := Quotient.inductionOn₂ a b fun A B => (prop29bO A B).1
  le_sup_right a b := Quotient.inductionOn₂ a b fun A B => (prop29bO A B).2
  sup_le a b c := Quotient.inductionOn₃ a b c fun _ _ _ h₁ h₂ => prop34aO h₁ h₂

/-- **Def. 15.b en el cociente, opción 1.** `A ⇧ B` es el supremo de `{A, B}`. -/
theorem arribaO_isLUB [Ax2O 𝒞] (a b : Clase 𝒞) : IsLUB {a, b} (arribaO a b) := by
  let _ := (semilatticeSupO : SemilatticeSup (Clase 𝒞))
  exact isLUB_pair

/-- Asociatividad de `⇧` en el cociente. -/
theorem arribaO_assoc [Ax2O 𝒞] (a b c : Clase 𝒞) :
    arribaO (arribaO a b) c = arribaO a (arribaO b c) := by
  let _ := (semilatticeSupO : SemilatticeSup (Clase 𝒞))
  exact sup_assoc a b c

/-- Fuera de su dominio, `A ⇩ B = A`. -/
theorem flechaAbajoO_of_not {A B : 𝒞} (h : ¬ mExiste A B) : A ⇩ B = A := by
  unfold flechaAbajoO
  simp only [h, ↓reduceDIte]

/-- `⇩` respeta `≅`. -/
theorem abajoO_congr [Ax2OriginalO 𝒞] {A A' B B' : 𝒞} (hA : A ≅ₜ A') (hB : B ≅ₜ B') :
    A ⇩ B ≅ₜ A' ⇩ B' := by
  by_cases h : mExiste A B
  · have h₁ : mExiste A' B := (prop25O hA).1.1 h
    have h₂ : mExiste B A' := (obs4_10O A' B).1.1 h₁
    have h₃ : mExiste B' A' := (prop25O hB).1.1 h₂
    exact (((prop31aO hA h).trans (prop30dO h₁)).trans (prop31aO hB h₂)).trans (prop30dO h₃)
  · have h' : ¬ mExiste A' B' := by
      intro h'
      have h₁ : mExiste B' A' := (obs4_10O A' B').1.1 h'
      have h₂ : mExiste B A' := (prop25O hB.symm).1.1 h₁
      have h₃ : mExiste A' B := (obs4_10O B A').1.1 h₂
      exact h ((prop25O hA.symm).1.1 h₃)
    rw [flechaAbajoO_of_not h, flechaAbajoO_of_not h']
    exact hA

/-- `⇩` en el cociente (con sentido solo si `ExisteInf a b`). -/
noncomputable def abajoO [Ax2OriginalO 𝒞] : Clase 𝒞 → Clase 𝒞 → Clase 𝒞 :=
  Quotient.map₂ flechaAbajoO (fun _ _ hA _ _ hB => abajoO_congr hA hB)

@[simp] theorem mk_abajoO [Ax2OriginalO 𝒞] (A B : 𝒞) :
    abajoO (⟦A⟧ : Clase 𝒞) ⟦B⟧ = ⟦A ⇩ B⟧ := rfl

/-- **Def. 15.a en el cociente, opción 1.** Si existe, `A ⇩ B` es el ínfimo de `{A, B}`. -/
theorem abajoO_isGLB [Ax2OriginalO 𝒞] {a b : Clase 𝒞} (h : ExisteInf a b) :
    IsGLB {a, b} (abajoO a b) := by
  induction a using Quotient.inductionOn
  induction b using Quotient.inductionOn
  rename_i A B
  have hm := existeInf_mk.1 h
  refine ⟨?_, fun c hc => ?_⟩
  · rintro x (rfl | rfl)
    · exact (prop30bO hm).1
    · exact (prop30bO hm).2
  · induction c using Quotient.inductionOn
    exact prop34bO hm (hc (Set.mem_insert _ _)) (hc (Set.mem_insert_of_mem _ rfl))

/-- **Prop. 40.a en el cociente, opción 1**: con el axioma modular. -/
theorem prop40aO_cociente [Ax2O 𝒞] [ModularO 𝒞] {a b : Clase 𝒞} (h : ExisteInf a b) :
    δC (arribaO a b) = δC a + δC b - δC (abajoO a b) := by
  induction a using Quotient.inductionOn
  induction b using Quotient.inductionOn
  exact formula_modularO (existeInf_mk.1 h)

/-- **Prop. 40.b en el cociente, opción 1**: queda como cota. -/
theorem prop40bO_cociente [Ax2O 𝒞] {a b : Clase 𝒞} (h : ¬ ExisteInf a b) :
    max (δC a) (δC b) + 1 ≤ δC (arribaO a b) := by
  induction a using Quotient.inductionOn
  induction b using Quotient.inductionOn
  exact obs8_7O (fun h' => h (existeInf_mk.2 h'))

/-- **Ax3.a en el cociente, opción 1.** -/
theorem ax3aO_cociente [Ax2O 𝒞] [Ax3O 𝒞] {a b : Clase 𝒞} (hδ : δC a < δC b) (hab : a ≤ b)
    {z : ℤ} (hz : z < δC b) : ∃ c : Clase 𝒞, δC c = z ∧ b = arribaO a c := by
  induction a using Quotient.inductionOn
  induction b using Quotient.inductionOn
  rename_i A B
  obtain ⟨C, hC, h⟩ := Ax3O.ax3a A B hδ hab z hz
  exact ⟨⟦C⟧, hC, mk_eq.2 h⟩

/-- **Ax3.b en el cociente, opción 1.** -/
theorem ax3bO_cociente [Ax2O 𝒞] [Ax3O 𝒞] {a b : Clase 𝒞} (hδ : δC a < δC b) (hab : a ≤ b)
    {w : ℤ} (hw : δC a < w) : ∃ d : Clase 𝒞, δC d = w ∧ ExisteInf b d ∧ a = abajoO b d := by
  induction a using Quotient.inductionOn
  induction b using Quotient.inductionOn
  rename_i A B
  obtain ⟨D, hD, hm, h⟩ := Ax3O.ax3b A B hδ hab w hw
  exact ⟨⟦D⟧, hD, existeInf_mk.2 hm, mk_eq.2 h⟩

/-- **Prop. 37 en el cociente, opción 1.** -/
theorem prop37O_cociente [Ax2O 𝒞] [Ax3O 𝒞] (a : Clase 𝒞) :
    (∀ y, δC a < y → ∃ b : Clase 𝒞, δC b = y ∧ ¬ a ≤ b) ∧
      (∀ y, y < δC a → ∃ b : Clase 𝒞, δC b = y ∧ ¬ b ≤ a) := by
  induction a using Quotient.inductionOn
  rename_i A
  refine ⟨fun y hy => ?_, fun y hy => ?_⟩
  · obtain ⟨B, hB, h⟩ := prop37aO A hy
    exact ⟨⟦B⟧, hB, h⟩
  · obtain ⟨B, hB, h⟩ := prop37bO A hy
    exact ⟨⟦B⟧, hB, h⟩

end Clase

/-! ## Modelo afín: lo que la opción 1 permite y la oficial no -/

/-- **Obs. 6.5, opción 1.** El modelo afín cumple el sistema completo de la opción 1 y tiene
parejas sin `m` (en la oficial, `mExiste_siempre` lo impedía). -/
theorem obs6_5O :
    (Ax1 (Sato.Afin ℚ) ∧ Ax2O (Sato.Afin ℚ) ∧ Ax3O (Sato.Afin ℚ) ∧ ModularO (Sato.Afin ℚ) ∧
      AxDireccion (Sato.Afin ℚ)) ∧ ∃ A B : Sato.Afin ℚ, ¬ mExiste A B :=
  Sato.consistencia_afin

/-- `mExiste_siempre` falla con la opción 1. -/
theorem mExiste_siempre_falla : ¬ ∀ A B : Sato.Afin ℚ, mExiste A B := by
  obtain ⟨-, A, B, h⟩ := Sato.consistencia_afin
  exact fun hall => h (hall A B)

/-- En el modelo afín hay parejas sin `m` de niveles distintos (falla `mismo_nivel_sin_m`). -/
theorem sin_m_niveles_distintos_afin :
    ∃ A B : Sato.Afin ℚ, ¬ mExiste A B ∧ δ A ≠ δ B := by
  obtain ⟨⟨-, h2, h3, -, -⟩, P, Q, h⟩ := Sato.consistencia_afin
  obtain ⟨D, hD, hne⟩ := @mismo_nivel_sin_m_falla _ _ h2 h3 P Q h
  exact ⟨D, Q, hD, hne⟩

/-- `↓` deja de ser total en el cociente (falla `Clase.existeInf_siempre`). -/
theorem existeInf_falla_afin : ∃ a b : Clase (Sato.Afin ℚ), ¬ Clase.ExisteInf a b := by
  obtain ⟨-, A, B, h⟩ := Sato.consistencia_afin
  exact ⟨⟦A⟧, ⟦B⟧, fun h' => h (Clase.existeInf_mk.1 h')⟩

/-- **Prop. 20.a estricta.** En `Bloques` (opción 1) hay una pareja sin `m` con
`M(A,B) = 2 > máx + 1 = 1`: la cota de `prop20aO` no se puede mejorar a igualdad. -/
theorem prop20aO_estricta :
    ∃ A B : Bloques, ¬ mExiste A B ∧ max (δ A) (δ B) + 1 < MValO A B :=
  ⟨_, _, Bloques.Q_sin_m, by rw [Bloques.delta_Q, Bloques.delta_Q, Bloques.MValO_Q]; decide⟩

end Dimz
