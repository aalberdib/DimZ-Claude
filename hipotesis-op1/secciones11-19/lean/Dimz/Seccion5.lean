import Dimz.Seccion4

/-!
# Dimensiones en ℤ, Sección 5: Operadores `↑` y `↓`

Formalización de la Sección 5 de *Dimensiones en ℤ* v6.1 (líneas 1157 a 1458 del .tex).

## Decisiones de representación

* El texto define `A ↑ B` como "el único" `E ∈ [M(A,B)]` con `AuE ∧ BuE`, aclarando en nota
  que es único **módulo `≅`**. En Lean se elige un representante con `Classical.choose`
  (`flechaArriba`, notación `A ↟ B`) y **todos los enunciados se dan módulo `≅ₜ`**, que es
  exactamente lo que el texto prueba. Lo mismo para `A ↓ B` (`flechaAbajo`, notación
  `A ↡ B`), que solo tiene sentido si existe `m(A,B)`; fuera de ese caso vale `A` y ningún
  enunciado lo usa.
* **Forma oficial desde el 16-dic:** `↑` y `↓` en el cociente `𝒞/≅`,
  en `Dimz/Cociente.lean`, con enunciados de igualdad. Las versiones con representante de este
  archivo se mantienen como puente: `⟦A⟧ ⊔ ⟦B⟧ = ⟦A ↟ B⟧` y `abajo ⟦A⟧ ⟦B⟧ = ⟦A ↡ B⟧` por
  definición.
* Se usan los símbolos `↟` y `↡` porque `↑` ya es la notación de coerción en Lean.
* `↟` necesita `Ax2` con igualdades, equivalente al reforzado (para que exista
  `E ∈ [M(A,B)]` con `AuE ∧ BuE`).
  `↡` existe sin Ax2 (Proposición 22.a); su unicidad usa Ax2.a.

## Hallazgos

* La Proposición 37 ("`u` cumple D2") usa Ax3, que está en la Sección 6. Aquí se prueba
  solo el caso de niveles adyacentes, que basta con D2 y Ax1 (`prop37_adyacente`).
* Erratas en el texto: 30.c (recíproco escrito con `≅ B` en vez de `≅ A`), 32.b
  (`C ↑ D ∈ [m(C,D)]` por `C ↓ D`), 33.b (índice `z` por `w`), 36.b (prueba escrita con `↑`)
  y 39.b (`DuA ∧ DuA` por `DuA ∧ DuB`). Se formaliza la lectura correcta.
* 29.e y 30.e necesitan `A, B ∈ [x]` (la prueba del texto lo supone).
* 32 se sigue directamente de que `≅` conserva `δ`.
-/

set_option linter.style.show false
set_option linter.style.numericProjections false

namespace Dimz

namespace EstructuraConglomerado

open Conglomerado

variable {𝒞 : Type*} [EstructuraConglomerado 𝒞]

/-! ## Definición 15 -/

/-- **Definición 15.b** (l. 1167). `A ↑ B`: un representante del único (módulo `≅`)
`E ∈ [M(A,B)]` con `AuE ∧ BuE`. -/
noncomputable def flechaArriba [Ax2 𝒞] (A B : 𝒞) : 𝒞 := Classical.choose (prop22b A B)

open Classical in
/-- **Definición 15.a** (l. 1165). `A ↓ B`: si existe `m(A,B)`, un representante del único
(módulo `≅`) `D ∈ [m(A,B)]` con `DuA ∧ DuB`. -/
noncomputable def flechaAbajo (A B : 𝒞) : 𝒞 :=
  if h : mExiste A B then Classical.choose (prop22a h) else A

@[inherit_doc] scoped infixl:65 " ↟ " => EstructuraConglomerado.flechaArriba
@[inherit_doc] scoped infixl:70 " ↡ " => EstructuraConglomerado.flechaAbajo

/-- **Obs 5.6** y **Proposición 29.b**. `δ(A ↑ B) = M(A,B)`, `Au(A ↑ B)` y `Bu(A ↑ B)`. -/
theorem arriba_spec [Ax2 𝒞] (A B : 𝒞) :
    δ (A ↟ B) = MVal A B ∧ A ≤ᵤ A ↟ B ∧ B ≤ᵤ A ↟ B :=
  Classical.choose_spec (prop22b A B)

/-- **Obs 5.6** y **Proposición 30.b**. Si existe `m(A,B)`: `δ(A ↓ B) = m(A,B)`,
`(A ↓ B)uA` y `(A ↓ B)uB`. -/
theorem abajo_spec {A B : 𝒞} (h : mExiste A B) :
    δ (A ↡ B) = mVal A B ∧ A ↡ B ≤ᵤ A ∧ A ↡ B ≤ᵤ B := by
  unfold flechaAbajo
  simp only [h, ↓reduceDIte]
  exact Classical.choose_spec (prop22a h)

/-- **Obs 5.8** (l. 1184). Si `E ∈ [M(A,B)]` cumple `AuE ∧ BuE`, entonces `E ≅ A ↑ B`. -/
theorem obs5_8 [Ax2 𝒞] {A B E : 𝒞} (hE : δ E = MVal A B) (hA : A ≤ᵤ E) (hB : B ≤ᵤ E) :
    E ≅ₜ A ↟ B := by
  obtain ⟨E₀, hE₀, hprop⟩ := prop26b (𝒞 := 𝒞) A B
  obtain ⟨h₁, h₂, h₃⟩ := arriba_spec A B
  exact (prop27b hE₀ hprop hE hA hB).symm.trans (prop27b hE₀ hprop h₁ h₂ h₃)

/-- **Obs 5.7** (l. 1182). Si existe `m(A,B)` y `D ∈ [m(A,B)]` cumple `DuA ∧ DuB`, entonces
`D ≅ A ↓ B`. -/
theorem obs5_7 [Ax2Original 𝒞] {A B D : 𝒞} (h : mExiste A B) (hD : δ D = mVal A B)
    (hA : D ≤ᵤ A) (hB : D ≤ᵤ B) : D ≅ₜ A ↡ B := by
  obtain ⟨D₀, hD₀, hprop⟩ := prop26a h
  obtain ⟨h₁, h₂, h₃⟩ := abajo_spec h
  exact (prop27a hD₀ hprop hD hA hB).symm.trans (prop27a hD₀ hprop h₁ h₂ h₃)

/-- **Obs 5.1** (l. 1176), parte de `M`: `u^*(A,B)_{M(A,B)}` no es vacío y todos sus
elementos son `≅`-equivalentes (el cociente tiene un solo elemento). -/
theorem obs5_1_M [Ax2 𝒞] (A B : 𝒞) :
    (uSup2 A B (MVal A B)).Nonempty ∧
      ∀ E ∈ uSup2 A B (MVal A B), ∀ E' ∈ uSup2 A B (MVal A B), E ≅ₜ E' := by
  refine ⟨(prop21b A B).1.2, fun E hE E' hE' => ?_⟩
  obtain ⟨h₁, h₂, h₃⟩ := mem_uSup2.1 hE
  obtain ⟨h₁', h₂', h₃'⟩ := mem_uSup2.1 hE'
  exact (obs5_8 h₁ h₂ h₃).trans (obs5_8 h₁' h₂' h₃').symm

/-- **Obs 5.1** (l. 1176), parte de `m`. -/
theorem obs5_1_m [Ax2Original 𝒞] {A B : 𝒞} (h : mExiste A B) :
    (uInf2 A B (mVal A B)).Nonempty ∧
      ∀ D ∈ uInf2 A B (mVal A B), ∀ D' ∈ uInf2 A B (mVal A B), D ≅ₜ D' := by
  refine ⟨(prop21a h).1.2, fun D hD D' hD' => ?_⟩
  obtain ⟨h₁, h₂, h₃⟩ := mem_uInf2.1 hD
  obtain ⟨h₁', h₂', h₃'⟩ := mem_uInf2.1 hD'
  exact (obs5_7 h h₁ h₂ h₃).trans (obs5_7 h h₁' h₂' h₃').symm

/-! ## Proposición 34: propiedad universal (se usa en casi todo lo demás) -/

/-- **Proposición 34.a** (l. 1336). Si `AuC` y `BuC`, entonces `(A ↑ B)uC`. -/
theorem prop34a [Ax2 𝒞] {A B C : 𝒞} (hA : A ≤ᵤ C) (hB : B ≤ᵤ C) : A ↟ B ≤ᵤ C := by
  obtain ⟨E₀, hE₀, hprop⟩ := prop26b (𝒞 := 𝒞) A B
  obtain ⟨h₁, h₂, h₃⟩ := arriba_spec A B
  exact prop14a (hprop C hA hB) (prop27b hE₀ hprop h₁ h₂ h₃)

/-- **Proposición 34.b** (l. 1337). Si existe `m(A,B)`, `CuA` y `CuB`, entonces
`Cu(A ↓ B)`. -/
theorem prop34b [Ax2Original 𝒞] {A B C : 𝒞} (h : mExiste A B) (hA : C ≤ᵤ A) (hB : C ≤ᵤ B) :
    C ≤ᵤ A ↡ B := by
  obtain ⟨D₀, hD₀, hprop⟩ := prop26a h
  obtain ⟨h₁, h₂, h₃⟩ := abajo_spec h
  exact prop14b (hprop C (le_mVal hA hB).2 hA hB) (prop27a hD₀ hprop h₁ h₂ h₃)

/-! ## Proposiciones 29 y 30 -/

/-- **Proposición 29.a** (l. 1194). `A ↑ A ≅ A`. -/
theorem prop29a [Ax2 𝒞] (A : 𝒞) : A ↟ A ≅ₜ A := by
  obtain ⟨h₁, h₂, -⟩ := arriba_spec A A
  have hM : MVal A A = δ A := (obs4_6 (cong_refl A)).2.2
  exact (prop13c.1 ⟨by rw [h₁, hM], h₂⟩).symm

/-- **Proposición 29.b** (l. 1195). `Au(A ↑ B)` y `Bu(A ↑ B)`. -/
theorem prop29b [Ax2 𝒞] (A B : 𝒞) : A ≤ᵤ A ↟ B ∧ B ≤ᵤ A ↟ B :=
  ⟨(arriba_spec A B).2.1, (arriba_spec A B).2.2⟩

/-- **Proposición 29.c** (l. 1196). `AuB ⟺ (A ↑ B) ≅ B`. -/
theorem prop29c [Ax2 𝒞] {A B : 𝒞} : A ≤ᵤ B ↔ A ↟ B ≅ₜ B := by
  obtain ⟨h₁, h₂, h₃⟩ := arriba_spec A B
  constructor
  · intro h
    have hM := (obs4_8 h).2.2
    exact (prop13c.1 ⟨by rw [h₁, hM], h₃⟩).symm
  · intro h
    exact prop14b h₂ h

/-- **Proposición 29.d** (l. 1197). `A ↑ B ≅ B ↑ A`. -/
theorem prop29d [Ax2 𝒞] (A B : 𝒞) : A ↟ B ≅ₜ B ↟ A := by
  obtain ⟨h₁, h₂, h₃⟩ := arriba_spec A B
  exact obs5_8 (by rw [h₁, (obs4_10 A B).2.2]) h₃ h₂

/-- **Proposición 29.e** (l. 1198). Para `A, B ∈ [x]`: `A ≅ B ⟺ (A ↑ B) ≅ A`.
(La hipótesis `δ A = δ B` está en la prueba del texto y es necesaria.) -/
theorem prop29e [Ax2 𝒞] {A B : 𝒞} (hAB : δ A = δ B) : A ≅ₜ B ↔ A ↟ B ≅ₜ A := by
  constructor
  · intro h
    exact (prop29c.1 (prop13b h)).trans h.symm
  · intro h
    have hBA : B ≤ᵤ A := prop14b (prop29b A B).2 h
    exact (prop13c.1 ⟨hAB.symm, hBA⟩).symm

/-- **Proposición 30.a** (l. 1226). `A ↓ A ≅ A` (siempre existe `m(A,A)`). -/
theorem prop30a (A : 𝒞) : A ↡ A ≅ₜ A := by
  have hex := (obs4_6 (cong_refl A)).1
  obtain ⟨h₁, h₂, -⟩ := abajo_spec hex
  exact prop13c.1 ⟨by rw [h₁, (obs4_6 (cong_refl A)).2.1], h₂⟩

/-- **Proposición 30.b** (l. 1227). Si existe `m(A,B)`: `(A ↓ B)uA` y `(A ↓ B)uB`. -/
theorem prop30b {A B : 𝒞} (h : mExiste A B) : A ↡ B ≤ᵤ A ∧ A ↡ B ≤ᵤ B :=
  ⟨(abajo_spec h).2.1, (abajo_spec h).2.2⟩

/-- **Proposición 30.c** (l. 1228). Si existe `m(A,B)`: `AuB ⟺ (A ↓ B) ≅ A`.
(El recíproco del texto dice `≅ B`; es errata.) -/
theorem prop30c {A B : 𝒞} (h : mExiste A B) : A ≤ᵤ B ↔ A ↡ B ≅ₜ A := by
  obtain ⟨h₁, h₂, h₃⟩ := abajo_spec h
  constructor
  · intro hAB
    exact prop13c.1 ⟨by rw [h₁, (obs4_8 hAB).2.1], h₂⟩
  · intro hc
    exact prop14a h₃ hc

/-- **Proposición 30.d** (l. 1229). Si existe `m(A,B)`: `A ↓ B ≅ B ↓ A`. -/
theorem prop30d [Ax2Original 𝒞] {A B : 𝒞} (h : mExiste A B) : A ↡ B ≅ₜ B ↡ A := by
  obtain ⟨h₁, h₂, h₃⟩ := abajo_spec h
  have h' : mExiste B A := (obs4_10 A B).1.1 h
  exact obs5_7 h' (by rw [h₁, (obs4_10 A B).2.1]) h₃ h₂

/-- **Proposición 30.e** (l. 1230). Para `A, B ∈ [x]` con `∃ m(A,B)`:
`A ≅ B ⟺ (A ↓ B) ≅ B`. -/
theorem prop30e {A B : 𝒞} (hAB : δ A = δ B) (h : mExiste A B) :
    A ≅ₜ B ↔ A ↡ B ≅ₜ B := by
  constructor
  · intro hc
    exact ((prop30c h).1 (prop13b hc)).trans hc
  · intro hc
    have hBA : B ≤ᵤ A := prop14a (prop30b h).1 hc
    exact (prop13c.1 ⟨hAB.symm, hBA⟩).symm

/-! ## Proposiciones 31 a 33 -/

/-- **Proposición 31.a** (l. 1259). Si `A ≅ B` y existe `m(A,C)`, entonces existe `m(B,C)` y
`A ↓ C ≅ B ↓ C`. -/
theorem prop31a [Ax2Original 𝒞] {A B C : 𝒞} (hAB : A ≅ₜ B) (h : mExiste A C) :
    A ↡ C ≅ₜ B ↡ C := by
  obtain ⟨hiff, hm, -⟩ := prop25 (C := C) hAB
  have h' := hiff.1 h
  obtain ⟨h₁, h₂, h₃⟩ := abajo_spec h
  exact obs5_7 h' (by rw [h₁, hm]) (prop14b h₂ hAB) h₃

/-- **Proposición 31.b** (l. 1260). Si `A ≅ B`, `A ↑ C ≅ B ↑ C`. -/
theorem prop31b [Ax2 𝒞] {A B C : 𝒞} (hAB : A ≅ₜ B) : A ↟ C ≅ₜ B ↟ C := by
  obtain ⟨-, -, hM⟩ := prop25 (C := C) hAB
  obtain ⟨h₁, h₂, h₃⟩ := arriba_spec A C
  exact obs5_8 (by rw [h₁, hM]) (prop14a h₂ hAB) h₃

/-- **Proposición 32.a** (l. 1281). `(A ↑ B) ≅ (C ↑ D) ⟹ M(A,B) = M(C,D)`.
Es inmediato porque `≅` conserva `δ`. -/
theorem prop32a [Ax2 𝒞] {A B C D : 𝒞} (h : A ↟ B ≅ₜ C ↟ D) : MVal A B = MVal C D := by
  rw [← (arriba_spec A B).1, ← (arriba_spec C D).1]
  exact h.1

/-- **Proposición 32.b** (l. 1282). Si existen `m(A,B)` y `m(C,D)`,
`(A ↓ B) ≅ (C ↓ D) ⟹ m(A,B) = m(C,D)`. -/
theorem prop32b {A B C D : 𝒞} (hAB : mExiste A B) (hCD : mExiste C D)
    (h : A ↡ B ≅ₜ C ↡ D) : mVal A B = mVal C D := by
  rw [← (abajo_spec hAB).1, ← (abajo_spec hCD).1]
  exact h.1

/-- **Proposición 33.a** (l. 1309). `u^*(A ↑ B)_z = u^*(A)_z ∩ u^*(B)_z`. (Vale para todo
`z`, no solo `z ≥ {x,y}`.) -/
theorem prop33a [Ax2 𝒞] (A B : 𝒞) (z : ℤ) : uSup (A ↟ B) z = uSup2 A B z := by
  ext D
  rw [mem_uSup2]
  constructor
  · rintro ⟨hz, hD⟩
    exact ⟨hz, prop15c (prop29b A B).1 hD, prop15c (prop29b A B).2 hD⟩
  · rintro ⟨hz, hA, hB⟩
    exact ⟨hz, prop34a hA hB⟩

/-- **Proposición 33.b** (l. 1310). Si existe `m(A,B)`,
`u_*(A ↓ B)_w = u_*(A)_w ∩ u_*(B)_w`. -/
theorem prop33b [Ax2Original 𝒞] {A B : 𝒞} (h : mExiste A B) (w : ℤ) :
    uInf (A ↡ B) w = uInf2 A B w := by
  ext D
  rw [mem_uInf2]
  constructor
  · rintro ⟨hw, hD⟩
    exact ⟨hw, prop15c hD (prop30b h).1, prop15c hD (prop30b h).2⟩
  · rintro ⟨hw, hA, hB⟩
    exact ⟨hw, prop34b h hA hB⟩

/-! ## Proposiciones 35, 36 y 38 -/

/-- **Proposición 35.a** (l. 1354). Si `AuB` y existe `m(A,C)`, entonces existe `m(B,C)` y
`(A ↓ C)u(B ↓ C)`. -/
theorem prop35a [Ax2Original 𝒞] {A B C : 𝒞} (hAB : A ≤ᵤ B) (h : mExiste A C) :
    mExiste B C ∧ A ↡ C ≤ᵤ B ↡ C := by
  have h' := (prop24a hAB h).1
  obtain ⟨h₂, h₃⟩ := prop30b h
  exact ⟨h', prop34b h' (prop15c h₂ hAB) h₃⟩

/-- **Proposición 35.b** (l. 1355). Si `AuB`, `(A ↑ C)u(B ↑ C)`. -/
theorem prop35b [Ax2 𝒞] {A B C : 𝒞} (hAB : A ≤ᵤ B) : A ↟ C ≤ᵤ B ↟ C :=
  prop34a (prop15c hAB (prop29b B C).1) (prop29b B C).2

/-- **Proposición 36.a** (l. 1373). Si `AuB` y `CuD`, `(A ↑ C)u(B ↑ D)`. -/
theorem prop36a [Ax2 𝒞] {A B C D : 𝒞} (hAB : A ≤ᵤ B) (hCD : C ≤ᵤ D) : A ↟ C ≤ᵤ B ↟ D :=
  prop34a (prop15c hAB (prop29b B D).1) (prop15c hCD (prop29b B D).2)

/-- **Proposición 36.b** (l. 1374). Si `AuB`, `CuD` y existe `m(A,C)`, entonces existe
`m(B,D)` y `(A ↓ C)u(B ↓ D)`. -/
theorem prop36b [Ax2Original 𝒞] {A B C D : 𝒞} (hAB : A ≤ᵤ B) (hCD : C ≤ᵤ D)
    (h : mExiste A C) : mExiste B D ∧ A ↡ C ≤ᵤ B ↡ D := by
  obtain ⟨h₂, h₃⟩ := prop30b h
  have hB : A ↡ C ≤ᵤ B := prop15c h₂ hAB
  have hD : A ↡ C ≤ᵤ D := prop15c h₃ hCD
  have h' : mExiste B D := prop22c hB hD
  exact ⟨h', prop34b h' hB hD⟩

/-- **Proposición 38.a** (l. 1410). Si `DuB`, `EuC` y `(B ↑ C)uA`, entonces `(D ↑ E)uA`. -/
theorem prop38a [Ax2 𝒞] {A B C D E : 𝒞} (hDB : D ≤ᵤ B) (hEC : E ≤ᵤ C)
    (h : B ↟ C ≤ᵤ A) : D ↟ E ≤ᵤ A :=
  prop15c (prop36a hDB hEC) h

/-- **Proposición 38.b** (l. 1411). Si `DuB`, `EuC`, existe `m(D,E)` y `Au(D ↓ E)`, entonces
`Au(B ↓ C)`. -/
theorem prop38b [Ax2Original 𝒞] {A B C D E : 𝒞} (hDB : D ≤ᵤ B) (hEC : E ≤ᵤ C)
    (h : mExiste D E) (hA : A ≤ᵤ D ↡ E) : A ≤ᵤ B ↡ C :=
  prop15c hA (prop36b hDB hEC h).2

/-! ## Proposición 37 (parcial) -/

/-- **Proposición 37**, caso de niveles adyacentes (l. 1388). El enunciado completo
(`∀ y > x, ∃ B ∈ [y], ¬ AuB`) se prueba en el texto con Ax3 (Sección 6) y queda para cuando
se formalice esa sección. El caso `y = x + 1` (y `y = x − 1`) sale de D2 y Ax1. -/
theorem prop37_adyacente [Ax1 𝒞] (A : 𝒞) :
    (∃ B : 𝒞, δ B = δ A + 1 ∧ ¬ A ≤ᵤ B) ∧ (∃ C : 𝒞, δ C = δ A - 1 ∧ ¬ C ≤ᵤ A) := by
  obtain ⟨⟨B, hB, hnB⟩, ⟨C, hC, hnC⟩⟩ := D2 A
  refine ⟨⟨B, hB, fun h => hnB ((prop13_nota hB).1 h)⟩, ⟨C, hC, fun h => hnC ?_⟩⟩
  exact (prop13_nota (by omega)).1 h

/-! ## Proposiciones 39 y 40 -/

/-- **Proposición 39.a** (l. 1425). `C ≅ A ↑ B` si y solo si `AuC`, `BuC` y `C` está por
debajo (por `u`) de toda cota superior común de `A` y `B`. -/
theorem prop39a [Ax2 𝒞] {A B C : 𝒞} :
    (A ≤ᵤ C ∧ B ≤ᵤ C ∧ ∀ D : 𝒞, A ≤ᵤ D → B ≤ᵤ D → C ≤ᵤ D) ↔ C ≅ₜ A ↟ B := by
  constructor
  · rintro ⟨hA, hB, hmin⟩
    obtain ⟨h₂, h₃⟩ := prop29b A B
    exact prop15b (hmin _ h₂ h₃) (prop34a hA hB)
  · intro h
    obtain ⟨h₂, h₃⟩ := prop29b A B
    exact ⟨prop14b h₂ h.symm, prop14b h₃ h.symm,
      fun D hA hB => prop14a (prop34a hA hB) h.symm⟩

/-- **Proposición 39.b** (l. 1427). Si existe `m(A,B)`: `C ≅ A ↓ B` si y solo si `CuA`, `CuB`
y toda cota inferior común está por debajo de `C`. (El texto escribe `DuA ∧ DuA`; es errata
por `DuA ∧ DuB`.) -/
theorem prop39b [Ax2Original 𝒞] {A B C : 𝒞} (h : mExiste A B) :
    (C ≤ᵤ A ∧ C ≤ᵤ B ∧ ∀ D : 𝒞, D ≤ᵤ A → D ≤ᵤ B → D ≤ᵤ C) ↔ C ≅ₜ A ↡ B := by
  constructor
  · rintro ⟨hA, hB, hmax⟩
    obtain ⟨h₂, h₃⟩ := prop30b h
    exact prop15b (prop34b h hA hB) (hmax _ h₂ h₃)
  · intro hc
    obtain ⟨h₂, h₃⟩ := prop30b h
    exact ⟨prop14a h₂ hc.symm, prop14a h₃ hc.symm,
      fun D hA hB => prop14b (prop34b h hA hB) hc.symm⟩

/-- **Proposición 40.a** (l. 1442). Si existe `m(A,B)`,
`δ(A ↑ B) = δ(A) + δ(B) − δ(A ↓ B)`. -/
theorem prop40a [Ax2 𝒞] {A B : 𝒞} (h : mExiste A B) :
    δ (A ↟ B) = δ A + δ B - δ (A ↡ B) := by
  rw [(arriba_spec A B).1, (abajo_spec h).1, prop20b h]

/-- **Proposición 40.b** (l. 1443). Si no existe `m(A,B)`,
`δ(A ↑ B) = max{δ(A), δ(B)} + 1`. -/
theorem prop40b [Ax2 𝒞] {A B : 𝒞} (h : ¬ mExiste A B) :
    δ (A ↟ B) = max (δ A) (δ B) + 1 := by
  rw [(arriba_spec A B).1, prop20a h]

end EstructuraConglomerado

end Dimz
