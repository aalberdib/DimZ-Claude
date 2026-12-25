import Morfismos.Rigidez
import Transitividad.PorDireccion

/-!
# El paralelismo se ve dentro de `C ↑ D`, y cuándo lo conserva una incrustación

`Testigo C D X`: `X` está debajo de `C ↑ D`, no está debajo de `C`, tiene `m` con `C` y no con `D`.

* `paraleloDir_iff_testigo`: si `C` y `D` son no secantes y no congruentes, `C ∥ D` si y solo si no hay
  testigos (de ninguno de los dos lados). Usa Ax2, Ax4 y Ax5.
* `testigo_bajo`: con Ax3.a, si hay un testigo lo hay en cada nivel menor.
* `conserva_iff`: una incrustación fuerte conserva `∥` si y solo si, para cada par no secante del dominio,
  un testigo en la meta obliga a que haya uno en el dominio.
-/

set_option linter.style.show false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Dimz.Morfismos

open Conglomerado EstructuraConglomerado

variable {𝒞 𝒜 : Type*} [EstructuraConglomerado 𝒞] [EstructuraConglomerado 𝒜]

/-- `X` corta de verdad a `C` y no a `D`, dentro de `C ↑ D`. -/
def Testigo [Ax2O 𝒞] (C D X : 𝒞) : Prop := X ≤ᵤ C ⇧ D ∧ ¬ X ≤ᵤ C ∧ mExiste X C ∧ ¬ mExiste X D

theorem mEx_symm {A B : 𝒞} (h : mExiste A B) : mExiste B A := by
  obtain ⟨Z, hZ⟩ := h
  obtain ⟨h1, h2⟩ := mem_orbInf2.1 hZ
  exact prop22c h2 h1

theorem mEx_mono {A A' B B' : 𝒞} (h : mExiste A B) (h1 : A ≤ᵤ A') (h2 : B ≤ᵤ B') :
    mExiste A' B' := by
  obtain ⟨Z, hZ⟩ := h
  obtain ⟨k1, k2⟩ := mem_orbInf2.1 hZ
  exact prop22c (prop15c k1 h1) (prop15c k2 h2)

section Uno

variable [Ax2O 𝒞] [ModularO 𝒞] [AxDireccion 𝒞]

theorem d_con {A B : 𝒞} (h : mExiste A B) : dComun A B = δ A + δ B - δ (A ⇧ B) := by
  have e := MValO_formula_mu A B
  rw [(arriba_specO A B).1]
  unfold infimoIdeal at e
  rw [if_pos h] at e
  omega

theorem d_sin {A B : 𝒞} (h : ¬ mExiste A B) : dComun A B = δ A + δ B - δ (A ⇧ B) + 1 := by
  have e := AxDireccion.sin_m A B h
  rw [(arriba_specO A B).1]
  omega

/-- Semimodularidad: `δ(A' ↑ B) − δA' ≤ δ(A ↑ B) − δA` si `A u A'`. -/
theorem semimod {A A' : 𝒞} (B : 𝒞) (h : A ≤ᵤ A') : δ (A' ⇧ B) - δ A' ≤ δ (A ⇧ B) - δ A := by
  have e := infimoIdeal_mono (B := B) h
  have e1 := MValO_formula_mu A B
  have e2 := MValO_formula_mu A' B
  rw [(arriba_specO A B).1, (arriba_specO A' B).1]
  omega

theorem arriba_comm (A B : 𝒞) : A ⇧ B ≅ₜ B ⇧ A :=
  prop15b (prop34aO (prop29bO B A).2 (prop29bO B A).1) (prop34aO (prop29bO A B).2 (prop29bO A B).1)

/-- Si `E` está un nivel sobre `C`, `X u E` y no `X u C`, entonces `C ↑ X ≅ E`. -/
theorem cubre {C E X : 𝒞} (hCE : C ≤ᵤ E) (hd : δ E = δ C + 1) (hX : X ≤ᵤ E) (hn : ¬ X ≤ᵤ C) :
    C ⇧ X ≅ₜ E := by
  have h1 : C ⇧ X ≤ᵤ E := prop34aO hCE hX
  have h2 := (prop29bO C X).1.1
  have h3 := h1.1
  have h4 : δ (C ⇧ X) ≠ δ C := fun e =>
    hn (prop14b (prop29bO C X).2 (prop13c.1 ⟨e.symm, (prop29bO C X).1⟩).symm)
  exact prop13c.1 ⟨by omega, h1⟩

/-- Igualdad de direcciones con los `X` de `C ↑ D`, y de ahí con todos: mitad del teorema. -/
theorem d_le_de_sin_testigo {C D : 𝒞} (hp : ParaleloO C D) (hne : ¬ C ≅ₜ D)
    (h1 : ∀ X, ¬ Testigo C D X) (h2 : ∀ X, ¬ Testigo D C X) (X : 𝒞) :
    dComun C X = dComun D X := by
  obtain ⟨hδ, hq⟩ := hp
  obtain ⟨hnm, hM⟩ := hq.resolve_left hne
  set E := C ⇧ D with hE
  have hCE : C ≤ᵤ E := (prop29bO C D).1
  have hDE : D ≤ᵤ E := (prop29bO C D).2
  have hdE : δ E = δ C + 1 := by rw [hE, (arriba_specO C D).1, hM]
  have hED : E ≅ₜ D ⇧ C := arriba_comm C D
  -- igualdad para `X` con `m(X,E)`
  by_cases hXE : mExiste X E
  · set Y := X ⇩ E with hY
    have y1 : Y ≤ᵤ X := (abajo_specO hXE).2.1
    have y2 : Y ≤ᵤ E := (abajo_specO hXE).2.2
    have y3 : ∀ Z, Z ≤ᵤ X → Z ≤ᵤ E → Z ≤ᵤ Y := fun Z => prop34bO hXE
    have hmod : δ (X ⇧ E) + δ Y = δ X + δ E := by
      have := ModularO.modular X E hXE
      rw [(arriba_specO X E).1, hY, (abajo_specO hXE).1]; omega
    -- valores de `d(F,X)` para `F` debajo de `E` con un nivel menos
    have val1 : ∀ F, F ≤ᵤ E → δ E = δ F + 1 → Y ≤ᵤ F → dComun F X = δ Y := by
      intro F hF hd hYF
      have hm : mExiste F X := prop22c hYF y1
      have hI : EsInfU Y F X := ⟨hYF, y1, fun Z z1 z2 => y3 Z z2 (prop15c z1 hF)⟩
      rw [AxDireccion.con_m F X hm, mVal_of_inf hI]
    have sup : ∀ F, F ≤ᵤ E → δ E = δ F + 1 → ¬ Y ≤ᵤ F → δ (F ⇧ X) = δ (X ⇧ E) := by
      intro F hF hd hYF
      have k := cubre hF hd y2 hYF
      have a1 : E ≤ᵤ F ⇧ X := prop15c (prop13b k.symm)
        (prop34aO (prop29bO F X).1 (prop15c y1 (prop29bO F X).2))
      have a2 : X ⇧ E ≤ᵤ F ⇧ X := prop34aO (prop29bO F X).2 a1
      have a3 : F ⇧ X ≤ᵤ X ⇧ E := prop34aO (prop15c hF (prop29bO X E).2) (prop29bO X E).1
      exact le_antisymm a3.1 a2.1
    have mm : ∀ F, F ≤ᵤ E → (mExiste F X ↔ mExiste Y F) := fun F hF => by
      constructor
      · rintro ⟨Z, hZ⟩
        obtain ⟨z1, z2⟩ := mem_orbInf2.1 hZ
        exact prop22c (y3 Z z2 (prop15c z1 hF)) z1
      · rintro ⟨Z, hZ⟩
        obtain ⟨z1, z2⟩ := mem_orbInf2.1 hZ
        exact prop22c z2 (prop15c z1 y1)
    have hdD : δ E = δ D + 1 := by omega
    -- valores fuera de `F`
    have val2 : ∀ F, F ≤ᵤ E → δ E = δ F + 1 → ¬ Y ≤ᵤ F → mExiste Y F → dComun F X = δ Y - 1 := by
      intro F hF hd hYF hm
      rw [d_con ((mm F hF).2 hm), sup F hF hd hYF]; omega
    have val3 : ∀ F, F ≤ᵤ E → δ E = δ F + 1 → ¬ Y ≤ᵤ F → ¬ mExiste Y F → dComun F X = δ Y := by
      intro F hF hd hYF hm
      rw [d_sin (fun q => hm ((mm F hF).1 q)), sup F hF hd hYF]; omega
    by_cases c1 : Y ≤ᵤ C
    · have c2 : ¬ mExiste Y D := fun q => hnm (mEx_mono q c1 (prop15a D))
      have c3 : ¬ Y ≤ᵤ D := fun q => c2 (prop22c (prop15a Y) q)
      rw [val1 C hCE hdE c1, val3 D hDE hdD c3 c2]
    · by_cases c2 : Y ≤ᵤ D
      · have c3 : ¬ mExiste Y C := fun q => hnm (mEx_symm (mEx_mono q c2 (prop15a C)))
        rw [val1 D hDE hdD c2, val3 C hCE hdE c1 c3]
      · by_cases c3 : mExiste Y C
        · have c4 : mExiste Y D := by
            by_contra q; exact h1 Y ⟨y2, c1, c3, q⟩
          rw [val2 C hCE hdE c1 c3, val2 D hDE hdD c2 c4]
        · have c4 : ¬ mExiste Y D := fun q => h2 Y ⟨prop14b y2 hED, c2, q, c3⟩
          rw [val3 C hCE hdE c1 c3, val3 D hDE hdD c2 c4]
  · -- `X` y `E` sin cota común
    have key : ∀ C D : 𝒞, C ≤ᵤ E → D ≤ᵤ E → δ E = δ C + 1 → δ E = δ D + 1 → C ⇧ D ≅ₜ E →
        ¬ mExiste C D → (∀ X, ¬ Testigo D C X) → ¬ D ≤ᵤ C ⇧ X → C ≤ᵤ D ⇧ X → False := by
      intro C D hCE hDE hdC hdD hCD hnm hT hDn hCy
      have hXC : ¬ mExiste X C := fun q => hXE (mEx_mono q (prop15a X) hCE)
      have hXD : ¬ mExiste D X := fun q => hXE (mEx_symm (mEx_mono q hDE (prop15a X)))
      -- `E ↑ X` está un nivel sobre `C ↑ X`
      have l1 : δ (E ⇧ X) = δ (D ⇧ X) := by
        have a : E ≤ᵤ D ⇧ X := prop15c (prop13b hCD.symm) (prop34aO hCy (prop29bO D X).1)
        exact le_antisymm (prop34aO a (prop29bO D X).2).1
          (prop34aO (prop15c hDE (prop29bO E X).1) (prop29bO E X).2).1
      have l2 : δ (C ⇧ X) < δ (E ⇧ X) := by
        have a : C ⇧ X ≤ᵤ E ⇧ X := prop34aO (prop15c hCE (prop29bO E X).1) (prop29bO E X).2
        exact lt_of_le_of_ne a.1 fun e =>
          hDn (prop15c (prop15c hDE (prop29bO E X).1) (prop13b (prop13c.1 ⟨e, a⟩).symm))
      have l3 := semimod X hCE
      -- un par no secante debajo de `D` y de `X`, en el nivel máximo
      obtain ⟨P, Q, hPD, hQX, hPQ, hPd⟩ : ∃ P Q, P ≤ᵤ D ∧ Q ≤ᵤ X ∧ ParaleloO P Q ∧
          δ P = dComun D X := by
        obtain ⟨P, Q, a, b, c, d⟩ := dComun_mem (AxDireccion.existe D X)
        exact ⟨P, Q, a, b, c, d⟩
      have hd := d_sin hXD
      have hPX : ¬ P ≤ᵤ X := fun q => hXD (prop22c hPD q)
      have hPQn : ¬ P ≅ₜ Q := fun q => hPX (prop15c (prop13b q) hQX)
      have hMPQ := (hPQ.2.resolve_left hPQn).2
      -- `δ(X ↑ P) = δX + 1`
      have l4 : δ (X ⇧ P) = δ X + 1 := by
        have a := semimod P hQX
        have b : δ (Q ⇧ P) = δ P + 1 := by
          rw [((arriba_comm Q P).1 : δ (Q ⇧ P) = δ (P ⇧ Q)), (arriba_specO P Q).1, hMPQ]
        have c := (prop29bO X P).1.1
        have e : δ X ≠ δ (X ⇧ P) := fun e =>
          hPX (prop14b (prop29bO X P).2 (prop13c.1 ⟨e, (prop29bO X P).1⟩).symm)
        have := hPQ.1
        omega
      have hPE : P ≤ᵤ E := prop15c hPD hDE
      have hmV : mExiste (X ⇧ P) E := prop22c (prop29bO X P).2 hPE
      set V := (X ⇧ P) ⇩ E with hV
      have v1 : V ≤ᵤ X ⇧ P := (abajo_specO hmV).2.1
      have v2 : V ≤ᵤ E := (abajo_specO hmV).2.2
      have v3 : P ≤ᵤ V := prop34bO hmV (prop29bO X P).2 hPE
      have l5 : δ V = δ P + 1 := by
        have a := ModularO.modular (X ⇧ P) E hmV
        have b : δ ((X ⇧ P) ⇧ E) = δ (E ⇧ X) := by
          have a1 : (X ⇧ P) ⇧ E ≤ᵤ E ⇧ X := prop34aO (prop34aO (prop29bO E X).2
            (prop15c hPE (prop29bO E X).1)) (prop29bO E X).1
          have a2 : E ⇧ X ≤ᵤ (X ⇧ P) ⇧ E := prop34aO (prop29bO _ _).2
            (prop15c (prop29bO X P).1 (prop29bO _ _).1)
          exact le_antisymm a1.1 a2.1
        rw [← (arriba_specO (X ⇧ P) E).1, b] at a
        rw [hV, (abajo_specO hmV).1]
        omega
      have hVD : ¬ V ≤ᵤ D := fun q => by
        have a := semimod X q
        have b : V ⇧ X ≤ᵤ X ⇧ P := prop34aO v1 (prop29bO X P).1
        have := b.1
        omega
      have hmVD : mExiste V D := prop22c v3 hPD
      by_cases hmVC : mExiste V C
      · obtain ⟨Z, hZ⟩ := hmVC
        obtain ⟨z1, z2⟩ := mem_orbInf2.1 hZ
        have hZX : ¬ Z ≤ᵤ X := fun q => hXC (prop22c q z2)
        have a : X ⇧ Z ≤ᵤ X ⇧ P := prop34aO (prop29bO X P).1 (prop15c z1 v1)
        have b := (prop29bO X Z).1.1
        have c : δ X ≠ δ (X ⇧ Z) := fun e =>
          hZX (prop14b (prop29bO X Z).2 (prop13c.1 ⟨e, (prop29bO X Z).1⟩).symm)
        have d := a.1
        have e : X ⇧ Z ≅ₜ X ⇧ P := prop13c.1 ⟨by omega, a⟩
        have f : P ≤ᵤ C ⇧ X := prop15c (prop14b (prop29bO X P).2 e.symm)
          (prop34aO (prop29bO C X).2 (prop15c z2 (prop29bO C X).1))
        have hPC : ¬ P ≤ᵤ C := fun q => hnm (prop22c q hPD)
        have g := cubre hCE hdC hPE hPC
        exact hDn (prop15c hDE (prop15c (prop13b g.symm) (prop34aO (prop29bO C X).1 f)))
      · exact hT V ⟨prop14b v2 (hCD.symm.trans (arriba_comm C D)), hVD, hmVD, hmVC⟩
    have hXC : ¬ mExiste C X := fun q => hXE (mEx_symm (mEx_mono q hCE (prop15a X)))
    have hXD : ¬ mExiste D X := fun q => hXE (mEx_symm (mEx_mono q hDE (prop15a X)))
    have k1 : D ≤ᵤ C ⇧ X ↔ C ≤ᵤ D ⇧ X := by
      constructor
      · intro q; by_contra q'
        exact key D C hDE hCE (by omega) hdE hED.symm (fun r => hnm (mEx_symm r)) h1 q' q
      · intro q; by_contra q'
        exact key C D hCE hDE hdE (by omega) (cong_refl _) hnm h2 q' q
    have k2 : δ (C ⇧ X) = δ (D ⇧ X) := by
      by_cases q : D ≤ᵤ C ⇧ X
      · exact le_antisymm (prop34aO (k1.1 q) (prop29bO D X).2).1 (prop34aO q (prop29bO C X).2).1
      · have q' : ¬ C ≤ᵤ D ⇧ X := fun r => q (k1.2 r)
        have f : ∀ F, F ≤ᵤ E → δ E = δ F + 1 → ¬ E ≤ᵤ F ⇧ X → δ (F ⇧ X) + 1 = δ (E ⇧ X) := by
          intro F hF hd hn
          have a := semimod X hF
          have b : F ⇧ X ≤ᵤ E ⇧ X := prop34aO (prop15c hF (prop29bO E X).1) (prop29bO E X).2
          have c : δ (F ⇧ X) ≠ δ (E ⇧ X) := fun e =>
            hn (prop14b (prop29bO E X).1 (prop13c.1 ⟨e, b⟩).symm)
          have := b.1
          omega
        have a := f C hCE hdE fun r => q (prop15c hDE r)
        have b := f D hDE (by omega) fun r => q' (prop15c hCE r)
        omega
    rw [d_sin hXC, d_sin hXD, k2, hδ]

/-- **El paralelismo se ve dentro de `C ↑ D`.** -/
theorem paraleloDir_iff_testigo {C D : 𝒞} (hp : ParaleloO C D) (hne : ¬ C ≅ₜ D) :
    ParaleloDir C D ↔ (∀ X, ¬ Testigo C D X) ∧ ∀ X, ¬ Testigo D C X := by
  have ida : ∀ {C D : 𝒞}, ParaleloO C D → ¬ C ≅ₜ D → ParaleloDir C D → ∀ X, ¬ Testigo C D X := by
    rintro C D ⟨hδ, hq⟩ hne h X ⟨x1, x2, x3, x4⟩
    obtain ⟨hnm, hM⟩ := hq.resolve_left hne
    have hCE : C ≤ᵤ C ⇧ D := (prop29bO C D).1
    have hDE : D ≤ᵤ C ⇧ D := (prop29bO C D).2
    have hdE : δ (C ⇧ D) = δ C + 1 := by rw [(arriba_specO C D).1, hM]
    have x5 : ¬ X ≤ᵤ D := fun q => x4 (prop22c (prop15a X) q)
    have a := (cubre hCE hdE x1 x2).1
    have b := (cubre hDE (by omega) x1 x5).1
    have e := h.2 X
    rw [d_con (mEx_symm x3), d_sin (fun q => x4 (mEx_symm q)), a, b] at e
    omega
  exact ⟨fun h => ⟨ida hp hne h, ida (paraleloO_symm hp) (fun e => hne e.symm) (paraleloDir_symm h)⟩,
    fun h => ⟨hp.1, d_le_de_sin_testigo hp hne h.1 h.2⟩⟩

/-- **Los testigos bajan**: con Ax3.a, si hay un testigo `X`, hay uno en cada nivel menor. -/
theorem testigo_bajo (h3 : Ax3aSec 𝒞) {C D X : 𝒞} (h : Testigo C D X) {z : ℤ} (hz : z < δ X) :
    ∃ Y, δ Y = z ∧ Y ≤ᵤ X ∧ Testigo C D Y := by
  obtain ⟨x1, x2, x3, x4⟩ := h
  have hZ := abajo_specO x3
  have hlt : δ (X ⇩ C) < δ X := lt_of_le_of_ne hZ.2.1.1 fun e =>
    x2 (prop15c (prop13b (prop13c.1 ⟨e, hZ.2.1⟩).symm) hZ.2.2)
  obtain ⟨A, a1, a2, a3, a4⟩ := h3 _ X hlt hZ.2.1 z hz
  refine ⟨A, a1, a2, prop15c a2 x1, fun q => ?_, mEx_mono (mEx_symm a3) (prop15a A) hZ.2.2,
    fun q => x4 (mEx_mono q a2 (prop15a D))⟩
  have : X ≤ᵤ X ⇩ C := a4 _ (prop15a _) (prop34bO x3 a2 q)
  exact absurd this.1 (by omega)

/-- **Criterio en niveles bajos**: para cualquier `N`, basta mirar los testigos de nivel `≤ N`. -/
theorem paraleloDir_iff_testigo_bajo (h3 : Ax3aSec 𝒞) (N : ℤ) {C D : 𝒞} (hp : ParaleloO C D)
    (hne : ¬ C ≅ₜ D) : ParaleloDir C D ↔
      ∀ X, δ X ≤ N → ¬ Testigo C D X ∧ ¬ Testigo D C X := by
  rw [paraleloDir_iff_testigo hp hne]
  constructor
  · exact fun h X _ => ⟨h.1 X, h.2 X⟩
  · intro h
    have key : ∀ C D X : 𝒞, Testigo C D X → ∃ Y, δ Y ≤ N ∧ Testigo C D Y := fun C D X hX => by
      by_cases q : δ X ≤ N
      · exact ⟨X, q, hX⟩
      · obtain ⟨Y, y1, -, y2⟩ := testigo_bajo h3 hX (z := N) (by omega)
        exact ⟨Y, y1.le, y2⟩
    exact ⟨fun X hX => by obtain ⟨Y, y1, y2⟩ := key _ _ X hX; exact (h Y y1).1 y2,
      fun X hX => by obtain ⟨Y, y1, y2⟩ := key _ _ X hX; exact (h Y y1).2 y2⟩

end Uno

/-! ## Incrustaciones -/

section Dos

variable [Ax2O 𝒞] [ModularO 𝒞] [AxDireccion 𝒞] [Ax2O 𝒜] [ModularO 𝒜] [AxDireccion 𝒜]
  {φ : 𝒞 → 𝒜}

/-- Un testigo del dominio va a un testigo de la meta, y uno de la meta que es imagen viene de uno. -/
theorem testigo_imagen (h : Incrustacion φ) (hf : ∀ A B, mExiste (φ A) (φ B) → mExiste A B)
    (C D X : 𝒞) : Testigo C D X ↔ Testigo (φ C) (φ D) (φ X) := by
  obtain ⟨s, hs, hu, hc, hM, hA, hI⟩ := h.conserva (axDireccion_iff_ax5i.1 inferInstance)
  have e : ∀ A B, mExiste A B ↔ mExiste (φ A) (φ B) := fun A B => ⟨fun q => (hI A B q).1, hf A B⟩
  unfold Testigo
  rw [hu X (C ⇧ D), hu X C, e, e]
  have k : φ X ≤ᵤ φ (C ⇧ D) ↔ φ X ≤ᵤ φ C ⇧ φ D :=
    ⟨fun q => prop14b q (hA C D), fun q => prop14b q (hA C D).symm⟩
  rw [k]

/-- **Cuándo una incrustación fuerte conserva el paralelismo**: exactamente cuando, para cada par no
secante del dominio, la existencia de un testigo en la meta obliga a que haya uno en el dominio. Con
Ax3.a en la meta basta mirar los testigos de nivel `≤ N`, para un `N` cualquiera. -/
theorem conserva_iff (h3 : Ax3aSec 𝒜) (N : ℤ) (h : Incrustacion φ)
    (hf : ∀ A B, mExiste (φ A) (φ B) → mExiste A B) :
    (∀ C D, ParaleloDir C D → ParaleloDir (φ C) (φ D)) ↔
      ∀ C D, ParaleloO C D → ¬ C ≅ₜ D →
        (∃ Y, δ Y ≤ N ∧ (Testigo (φ C) (φ D) Y ∨ Testigo (φ D) (φ C) Y)) →
          ∃ X, Testigo C D X ∨ Testigo D C X := by
  have hs0 := h.conserva (axDireccion_iff_ax5i.1 inferInstance)
  obtain ⟨s, hs, -, hc, -⟩ := hs0
  constructor
  · intro H C D hp hne ⟨Y, hN, hY⟩
    by_contra q
    push Not at q
    have k := H C D ((paraleloDir_iff_testigo hp hne).2 ⟨fun X => (q X).1, fun X => (q X).2⟩)
    have k' := (paraleloDir_iff_testigo ((h.fuerte hs hf C D).2.1 hp)
      (fun e => hne ((hc C D).2 e))).1 k
    exact hY.elim (k'.1 Y) (k'.2 Y)
  · intro H C D hd
    by_cases hne : C ≅ₜ D
    · have e := (hc C D).1 hne
      exact ⟨e.1, fun X => dComun_cong X e⟩
    have hp := paraleloO_de_dir hd
    refine (paraleloDir_iff_testigo_bajo h3 N ((h.fuerte hs hf C D).2.1 hp)
      (fun e => hne ((hc C D).2 e))).2 fun Y hN => ?_
    have k := (paraleloDir_iff_testigo hp hne).1 hd
    constructor
    · intro hY
      obtain ⟨X, hX⟩ := H C D hp hne ⟨Y, hN, Or.inl hY⟩
      exact hX.elim (k.1 X) (k.2 X)
    · intro hY
      obtain ⟨X, hX⟩ := H C D hp hne ⟨Y, hN, Or.inr hY⟩
      exact hX.elim (k.1 X) (k.2 X)

/-- **Condición suficiente sobre la imagen**: si todo `Y` de la meta queda determinado por los objetos
de la imagen que tiene debajo (`Y` no está debajo de `φB` ⟹ hay `X` con `φX u Y` y no `X u B`), la
incrustación fuerte conserva `∥`. -/
theorem conserva_de_densa (h3 : Ax3aSec 𝒜) (h : Incrustacion φ)
    (hf : ∀ A B, mExiste (φ A) (φ B) → mExiste A B)
    (hden : ∀ (Y : 𝒜) (B : 𝒞), ¬ Y ≤ᵤ φ B → ∃ X, φ X ≤ᵤ Y ∧ ¬ X ≤ᵤ B) :
    ∀ C D, ParaleloDir C D → ParaleloDir (φ C) (φ D) := by
  obtain ⟨s, hs, hu, hc, hM, hA, hI⟩ := h.conserva (axDireccion_iff_ax5i.1 inferInstance)
  have hbajo : ∀ Y : 𝒜, ∃ X, φ X ≤ᵤ Y := fun Y => by
    obtain ⟨B, hB⟩ := prop4_delta_sobreyectiva (𝒞 := 𝒞) (δ Y - s - 1)
    obtain ⟨X, hX, -⟩ := hden Y B fun q => by
      have := q.1
      rw [hs, hB] at this
      omega
    exact ⟨X, hX⟩
  have paso : ∀ C D : 𝒞, ∀ Y, Testigo (φ C) (φ D) Y → ∃ X, Testigo C D X := by
    rintro C D Y ⟨y1, y2, y3, y4⟩
    obtain ⟨R, hR⟩ := hbajo (Y ⇩ φ C)
    obtain ⟨X, hX, hXC⟩ := hden Y C y2
    have hZ := abajo_specO y3
    have r1 : φ R ≤ᵤ Y := prop15c hR hZ.2.1
    have r2 : R ≤ᵤ C := (hu _ _).2 (prop15c hR hZ.2.2)
    have x1 : φ (X ⇧ R) ≤ᵤ Y := prop15c (prop13b (hA X R)) (prop34aO hX r1)
    refine ⟨X ⇧ R, (testigo_imagen h hf C D _).2 ⟨prop15c x1 y1, fun q => hXC ?_, ?_,
      fun q => y4 (mEx_mono q x1 (prop15a _))⟩⟩
    · exact prop15c (prop29bO X R).1 ((hu _ _).2 q)
    · exact prop22c ((hu _ _).1 (prop29bO X R).2) ((hu _ _).1 r2)
  refine (conserva_iff h3 0 h hf).2 fun C D hp hne ⟨Y, _, hY⟩ => ?_
  rcases hY with hY | hY
  · obtain ⟨X, hX⟩ := paso C D Y hY; exact ⟨X, Or.inl hX⟩
  · obtain ⟨X, hX⟩ := paso D C Y hY; exact ⟨X, Or.inr hX⟩

/-- Si en la meta ser no secantes ya es ser paralelas, toda incrustación fuerte conserva `∥`. -/
theorem conserva_de_meta (h : Incrustacion φ) (hf : ∀ A B, mExiste (φ A) (φ B) → mExiste A B)
    (hm : ∀ A B : 𝒜, ParaleloO A B → ParaleloDir A B) :
    ∀ C D, ParaleloDir C D → ParaleloDir (φ C) (φ D) := fun C D hd => by
  obtain ⟨s, hs, -⟩ := h.conserva (axDireccion_iff_ax5i.1 inferInstance)
  exact hm _ _ ((h.fuerte hs hf C D).2.1 (paraleloO_de_dir hd))

/-- Una incrustación fuerte refleja `∥`. -/
theorem refleja_paralelas (h : Incrustacion φ) (hf : ∀ A B, mExiste (φ A) (φ B) → mExiste A B)
    {C D : 𝒞} (hd : ParaleloDir (φ C) (φ D)) : ParaleloDir C D := by
  obtain ⟨s, hs, -⟩ := h.conserva (axDireccion_iff_ax5i.1 inferInstance)
  refine ⟨by have := hd.1; rw [hs, hs] at this; omega, fun X => ?_⟩
  have := hd.2 (φ X)
  rw [(h.fuerte hs hf C X).1, (h.fuerte hs hf D X).1] at this
  omega

end Dos

end Dimz.Morfismos
