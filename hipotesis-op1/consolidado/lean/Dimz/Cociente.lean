import Dimz.Modelos34

/-!
# Dimensiones en ℤ: `↑` y `↓` en el cociente `𝒞/≅`

Decisión: trabajar `↑` y `↓` en el cociente `𝒞/≅`, sin
declarar que `≅` sea la identidad. La congruencia sigue siendo una relación en `𝒞`; aquí cada
clase de congruencia pasa a ser un solo objeto, y `A ↑ B` queda **único**, de modo que los
enunciados de la Sección 5 se escriben con igualdad.

## Contenido

* `Clase 𝒞 := 𝒞/≅` (cociente por `congSetoid`), con `δ` y `u` bajados al cociente
  (`δC`, y `≤`). Bajan porque respetan `≅` (Props. 13 y 14).
* `u` es un **orden parcial** en `𝒞/≅` (Prop. 15: reflexiva, transitiva y antisimétrica módulo
  `≅`, que en el cociente es antisimetría de verdad).
* Con Ax2, `↑` baja al cociente y `(𝒞/≅, u, ↑)` es un **semirretículo superior**
  (`SemilatticeSup` de Mathlib): `A ↑ B` es el supremo de `{A, B}` (Props. 29.b, 34.a).
  De ahí salen gratis la conmutatividad, la idempotencia y la **asociatividad** de `↑`.
* `↓` es parcial: existe si y solo si hay cota inferior común (`ExisteInf`). Con Ax2 original
  baja al cociente (`abajo`) y es el ínfimo de `{A, B}` cuando existe.
* Puente con la versión con representante de `Seccion5.lean`:
  `⟦A⟧ ⊔ ⟦B⟧ = ⟦A ↟ B⟧` y `abajo ⟦A⟧ ⟦B⟧ = ⟦A ↡ B⟧` valen por definición (`rfl`), así que las
  dos versiones coinciden y todo lo probado allá módulo `≅` es aquí una igualdad.
-/

set_option linter.style.show false

namespace Dimz

open Conglomerado EstructuraConglomerado

-- `congSetoid` (Sección 2) se usa aquí como instancia local para poder escribir `⟦A⟧`.
set_option warn.classDefReducibility false in
attribute [local instance] EstructuraConglomerado.congSetoid

variable {𝒞 : Type*} [EstructuraConglomerado 𝒞]

/-- El cociente `𝒞/≅`: cada clase de congruencia es un objeto. -/
abbrev Clase (𝒞 : Type*) [EstructuraConglomerado 𝒞] := Quotient (congSetoid (𝒞 := 𝒞))

namespace Clase

/-- Dos objetos dan la misma clase si y solo si son congruentes. -/
theorem mk_eq {A B : 𝒞} : (⟦A⟧ : Clase 𝒞) = ⟦B⟧ ↔ A ≅ₜ B := Quotient.eq

/-! ## `δ` y `u` en el cociente -/

/-- `δ` en el cociente (está bien definida porque `≅` conserva `δ`). -/
def δC (a : Clase 𝒞) : ℤ := Quotient.liftOn a δ (fun _ _ h => h.1)

@[simp] theorem δC_mk (A : 𝒞) : δC (⟦A⟧ : Clase 𝒞) = δ A := rfl

/-- `u` respeta `≅` en los dos lados (Prop. 14). -/
theorem U_congr {A A' B B' : 𝒞} (hA : A ≅ₜ A') (hB : B ≅ₜ B') : A ≤ᵤ B ↔ A' ≤ᵤ B' :=
  ⟨fun h => prop14b (prop14a h hA) hB, fun h => prop14b (prop14a h hA.symm) hB.symm⟩

/-- `u` en el cociente. -/
def leC (a b : Clase 𝒞) : Prop :=
  Quotient.liftOn₂ a b U (fun _ _ _ _ hA hB => propext (U_congr hA hB))

/-- **Proposición 15 en el cociente.** `u` es un orden parcial en `𝒞/≅`. -/
instance partialOrder : PartialOrder (Clase 𝒞) where
  le := leC
  le_refl a := Quotient.inductionOn a prop15a
  le_trans a b c := Quotient.inductionOn₃ a b c fun _ _ _ h₁ h₂ => prop15c h₁ h₂
  le_antisymm a b := Quotient.inductionOn₂ a b fun _ _ h₁ h₂ => Quotient.sound (prop15b h₁ h₂)

@[simp] theorem mk_le {A B : 𝒞} : (⟦A⟧ : Clase 𝒞) ≤ ⟦B⟧ ↔ A ≤ᵤ B := Iff.rfl

/-! ## `↑` en el cociente -/

/-- `↑` respeta `≅` en los dos argumentos (Props. 29.d y 31.b). -/
theorem arriba_congr [Ax2 𝒞] {A A' B B' : 𝒞} (hA : A ≅ₜ A') (hB : B ≅ₜ B') :
    A ↟ B ≅ₜ A' ↟ B' :=
  ((prop31b hA).trans (prop29d A' B)).trans ((prop31b hB).trans (prop29d B' A'))

/-- `↑` en el cociente. -/
noncomputable def arriba [Ax2 𝒞] : Clase 𝒞 → Clase 𝒞 → Clase 𝒞 :=
  Quotient.map₂ flechaArriba (fun _ _ hA _ _ hB => arriba_congr hA hB)

/-- **Proposiciones 29.b y 34.a en el cociente.** Con Ax2, `(𝒞/≅, u, ↑)` es un
semirretículo superior: `A ↑ B` es el supremo de `A` y `B`. -/
noncomputable instance semilatticeSup [Ax2 𝒞] : SemilatticeSup (Clase 𝒞) where
  __ := Clase.partialOrder
  sup := arriba
  le_sup_left a b := Quotient.inductionOn₂ a b fun A B => (prop29b A B).1
  le_sup_right a b := Quotient.inductionOn₂ a b fun A B => (prop29b A B).2
  sup_le a b c := Quotient.inductionOn₃ a b c fun _ _ _ h₁ h₂ => prop34a h₁ h₂

/-- **Puente con la Sección 5.** La clase de `A ↟ B` es el supremo de las clases. -/
@[simp] theorem mk_arriba [Ax2 𝒞] (A B : 𝒞) : (⟦A⟧ ⊔ ⟦B⟧ : Clase 𝒞) = ⟦A ↟ B⟧ := rfl

/-- **Definición 15.b en el cociente.** `A ↑ B` es el único supremo de `{A, B}`. -/
theorem arriba_isLUB [Ax2 𝒞] (a b : Clase 𝒞) : IsLUB {a, b} (a ⊔ b) := isLUB_pair

/-- **Proposición 29.a.** `A ↑ A = A`. -/
theorem prop29a_cociente [Ax2 𝒞] (a : Clase 𝒞) : a ⊔ a = a := sup_idem a

/-- **Proposición 29.c.** `AuB ⟺ A ↑ B = B`. -/
theorem prop29c_cociente [Ax2 𝒞] {a b : Clase 𝒞} : a ≤ b ↔ a ⊔ b = b := sup_eq_right.symm

/-- **Proposición 29.d.** `A ↑ B = B ↑ A`. -/
theorem prop29d_cociente [Ax2 𝒞] (a b : Clase 𝒞) : a ⊔ b = b ⊔ a := sup_comm a b

/-- **Proposición 29.e.** Para `A, B ∈ [x]`: `A = B ⟺ A ↑ B = A`. -/
theorem prop29e_cociente [Ax2 𝒞] {a b : Clase 𝒞} (h : δC a = δC b) : a = b ↔ a ⊔ b = a := by
  induction a using Quotient.inductionOn
  induction b using Quotient.inductionOn
  rw [mk_arriba, mk_eq, mk_eq]
  exact prop29e h

/-- **Asociatividad de `↑`** (consecuencia del semirretículo; no está en la Sección 5). -/
theorem arriba_assoc_cociente [Ax2 𝒞] (a b c : Clase 𝒞) : a ⊔ b ⊔ c = a ⊔ (b ⊔ c) :=
  sup_assoc a b c

/-- La asociatividad, leída en `𝒞`: `(A ↑ B) ↑ C ≅ A ↑ (B ↑ C)`. -/
theorem arriba_assoc [Ax2 𝒞] (A B C : 𝒞) : (A ↟ B) ↟ C ≅ₜ A ↟ (B ↟ C) :=
  mk_eq.1 (arriba_assoc_cociente ⟦A⟧ ⟦B⟧ ⟦C⟧)

/-- **Proposiciones 35.b y 36.a.** `↑` es monótona en los dos argumentos. -/
theorem prop36a_cociente [Ax2 𝒞] {a b c d : Clase 𝒞} (hab : a ≤ b) (hcd : c ≤ d) :
    a ⊔ c ≤ b ⊔ d := sup_le_sup hab hcd

/-! ## `↓` en el cociente (parcial) -/

/-- `A ↓ B` existe (en el cociente) cuando `A` y `B` tienen cota inferior común. -/
def ExisteInf (a b : Clase 𝒞) : Prop := ∃ c, c ≤ a ∧ c ≤ b

/-- **Proposición 19 / 22 en el cociente.** `↓` existe si y solo si existe `m(A,B)`. -/
theorem existeInf_mk {A B : 𝒞} : ExisteInf (⟦A⟧ : Clase 𝒞) ⟦B⟧ ↔ mExiste A B := by
  constructor
  · rintro ⟨c, h₁, h₂⟩
    induction c using Quotient.inductionOn
    exact prop22c h₁ h₂
  · intro h
    obtain ⟨D, -, hDA, hDB⟩ := prop22a h
    exact ⟨⟦D⟧, hDA, hDB⟩

/-- Fuera de su dominio, `flechaAbajo A B = A` (convención de `Seccion5`). -/
theorem flechaAbajo_of_not {A B : 𝒞} (h : ¬ mExiste A B) : A ↡ B = A := by
  unfold flechaAbajo
  simp only [h, ↓reduceDIte]

/-- `↓` respeta `≅` en los dos argumentos (Props. 25, 30.d y 31.a). -/
theorem abajo_congr [Ax2Original 𝒞] {A A' B B' : 𝒞} (hA : A ≅ₜ A') (hB : B ≅ₜ B') :
    A ↡ B ≅ₜ A' ↡ B' := by
  by_cases h : mExiste A B
  · have h₁ : mExiste A' B := (prop25 hA).1.1 h
    have h₂ : mExiste B A' := (obs4_10 A' B).1.1 h₁
    have h₃ : mExiste B' A' := (prop25 hB).1.1 h₂
    exact (((prop31a hA h).trans (prop30d h₁)).trans (prop31a hB h₂)).trans (prop30d h₃)
  · have h' : ¬ mExiste A' B' := by
      intro h'
      have h₁ : mExiste B' A' := (obs4_10 A' B').1.1 h'
      have h₂ : mExiste B A' := (prop25 hB.symm).1.1 h₁
      have h₃ : mExiste A' B := (obs4_10 B A').1.1 h₂
      exact h ((prop25 hA.symm).1.1 h₃)
    rw [flechaAbajo_of_not h, flechaAbajo_of_not h']
    exact hA

/-- `↓` en el cociente. Solo tiene sentido si `ExisteInf a b`; fuera de ese caso vale `a`
y ningún enunciado lo usa. -/
noncomputable def abajo [Ax2Original 𝒞] : Clase 𝒞 → Clase 𝒞 → Clase 𝒞 :=
  Quotient.map₂ flechaAbajo (fun _ _ hA _ _ hB => abajo_congr hA hB)

/-- **Puente con la Sección 5.** La clase de `A ↡ B` es `abajo` de las clases. -/
@[simp] theorem mk_abajo [Ax2Original 𝒞] (A B : 𝒞) :
    abajo (⟦A⟧ : Clase 𝒞) ⟦B⟧ = ⟦A ↡ B⟧ := rfl

/-- **Proposición 30.b.** `(A ↓ B)uA` y `(A ↓ B)uB`. -/
theorem abajo_le [Ax2Original 𝒞] {a b : Clase 𝒞} (h : ExisteInf a b) :
    abajo a b ≤ a ∧ abajo a b ≤ b := by
  induction a using Quotient.inductionOn
  induction b using Quotient.inductionOn
  exact prop30b (existeInf_mk.1 h)

/-- **Proposición 34.b.** Toda cota inferior común está por debajo de `A ↓ B`. -/
theorem le_abajo [Ax2Original 𝒞] {a b c : Clase 𝒞} (hA : c ≤ a) (hB : c ≤ b) :
    c ≤ abajo a b := by
  induction a using Quotient.inductionOn
  induction b using Quotient.inductionOn
  induction c using Quotient.inductionOn
  exact prop34b (prop22c hA hB) hA hB

/-- **Definición 15.a en el cociente.** Si existe, `A ↓ B` es el único ínfimo de `{A, B}`. -/
theorem abajo_isGLB [Ax2Original 𝒞] {a b : Clase 𝒞} (h : ExisteInf a b) :
    IsGLB {a, b} (abajo a b) := by
  refine ⟨?_, fun c hc => le_abajo (hc (Set.mem_insert a _)) (hc (Set.mem_insert_of_mem a rfl))⟩
  rintro x (rfl | rfl)
  · exact (abajo_le h).1
  · exact (abajo_le h).2

/-- `ExisteInf` es simétrica. -/
theorem existeInf_comm {a b : Clase 𝒞} : ExisteInf a b ↔ ExisteInf b a :=
  ⟨fun ⟨c, h₁, h₂⟩ => ⟨c, h₂, h₁⟩, fun ⟨c, h₁, h₂⟩ => ⟨c, h₂, h₁⟩⟩

/-- **Proposición 30.a.** `A ↓ A = A`. -/
theorem prop30a_cociente [Ax2Original 𝒞] (a : Clase 𝒞) : abajo a a = a :=
  le_antisymm (abajo_le ⟨a, le_rfl, le_rfl⟩).1 (le_abajo le_rfl le_rfl)

/-- **Proposición 30.c.** Si existe `A ↓ B`: `AuB ⟺ A ↓ B = A`. -/
theorem prop30c_cociente [Ax2Original 𝒞] {a b : Clase 𝒞} (h : ExisteInf a b) :
    a ≤ b ↔ abajo a b = a := by
  constructor
  · intro hab
    exact le_antisymm (abajo_le h).1 (le_abajo le_rfl hab)
  · intro he
    rw [← he]
    exact (abajo_le h).2

/-- **Proposición 30.d.** Si existe `A ↓ B`: `A ↓ B = B ↓ A`. -/
theorem prop30d_cociente [Ax2Original 𝒞] {a b : Clase 𝒞} (h : ExisteInf a b) :
    abajo a b = abajo b a := by
  have h' := existeInf_comm.1 h
  exact le_antisymm (le_abajo (abajo_le h).2 (abajo_le h).1)
    (le_abajo (abajo_le h').2 (abajo_le h').1)

/-- **Proposición 30.e.** Para `A, B ∈ [x]` con `A ↓ B`: `A = B ⟺ A ↓ B = B`. -/
theorem prop30e_cociente [Ax2Original 𝒞] {a b : Clase 𝒞} (hδ : δC a = δC b)
    (h : ExisteInf a b) : a = b ↔ abajo a b = b := by
  induction a using Quotient.inductionOn
  induction b using Quotient.inductionOn
  rw [mk_abajo, mk_eq, mk_eq]
  exact prop30e hδ (existeInf_mk.1 h)

/-- **Proposiciones 35.a y 36.b.** Si `AuB`, `CuD` y existe `A ↓ C`, entonces existe `B ↓ D` y
`(A ↓ C)u(B ↓ D)`. -/
theorem prop36b_cociente [Ax2Original 𝒞] {a b c d : Clase 𝒞} (hab : a ≤ b) (hcd : c ≤ d)
    (h : ExisteInf a c) : ExisteInf b d ∧ abajo a c ≤ abajo b d := by
  have h₁ : abajo a c ≤ b := (abajo_le h).1.trans hab
  have h₂ : abajo a c ≤ d := (abajo_le h).2.trans hcd
  exact ⟨⟨_, h₁, h₂⟩, le_abajo h₁ h₂⟩

/-! ## Proposición 40 en el cociente -/

/-- **Proposición 40.a.** Si existe `A ↓ B`, `δ(A ↑ B) = δ(A) + δ(B) − δ(A ↓ B)`. -/
theorem prop40a_cociente [Ax2 𝒞] {a b : Clase 𝒞} (h : ExisteInf a b) :
    δC (a ⊔ b) = δC a + δC b - δC (abajo a b) := by
  induction a using Quotient.inductionOn
  induction b using Quotient.inductionOn
  exact prop40a (existeInf_mk.1 h)

/-- **Proposición 40.b.** Si no existe `A ↓ B`, `δ(A ↑ B) = máx{δ(A), δ(B)} + 1`. -/
theorem prop40b_cociente [Ax2 𝒞] {a b : Clase 𝒞} (h : ¬ ExisteInf a b) :
    δC (a ⊔ b) = max (δC a) (δC b) + 1 := by
  induction a using Quotient.inductionOn
  induction b using Quotient.inductionOn
  exact prop40b (fun h' => h (existeInf_mk.2 h'))

end Clase

/-- En el modelo `ℤ × ℤ`, `𝒞/≅` es un semirretículo superior. -/
noncomputable example : SemilatticeSup (Clase ZZ) := inferInstance

end Dimz
