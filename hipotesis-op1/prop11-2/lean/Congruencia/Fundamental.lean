import Dimz.OrdenAlt

/-!
# Caracterizaciones de la congruencia (opción 1)

Para `A, B` del mismo nivel, la congruencia `A ≅ₜ B` (definida por los predecesores
inmediatos, `tInf`) se caracteriza de varias formas equivalentes:

* por el nivel del supremo: `M(A,B) = δA`;
* por el nivel del ínfimo: existe `m(A,B)` y `m(A,B) = δA`;
* por los sucesores inmediatos: `tSup A = tSup B` (usa Ax1);
* por las cotas superiores en **todos** los niveles mayores, o en **algún** nivel mayor;
* por las cotas inferiores en **todos** los niveles menores, o en **algún** nivel menor.

Las caracterizaciones por un solo nivel usan Ax3O (construcción); la de `tSup` usa además Ax1
(entre niveles consecutivos `u` coincide con `t`).
-/

namespace Dimz

namespace Congruencia

open Conglomerado EstructuraConglomerado

variable {𝒞 : Type*} [EstructuraConglomerado 𝒞]

/-! ## Nivel del supremo y del ínfimo -/

/-- Para `A, B` del mismo nivel: `M(A,B) = δA ⟺ A ≅ B`. Usa solo Ax2O. -/
theorem M_eq_iff [Ax2O 𝒞] {A B : 𝒞} (hAB : δ A = δ B) : MValO A B = δ A ↔ A ≅ₜ B := by
  constructor
  · intro hM
    by_contra hn
    have := (obs4_9O hAB hn).1
    omega
  · intro h
    exact (obs4_6O h).2.2

/-- Forma con el supremo: `δ(A ⇧ B) = δA ⟺ A ≅ B`. -/
theorem sup_nivel_iff [Ax2O 𝒞] {A B : 𝒞} (hAB : δ A = δ B) : δ (A ⇧ B) = δ A ↔ A ≅ₜ B := by
  rw [(arriba_specO A B).1]
  exact M_eq_iff hAB

/-- Para `A, B` del mismo nivel con `m(A,B)`: `m(A,B) = δA ⟺ A ≅ B`. No usa axiomas. -/
theorem m_eq_iff {A B : 𝒞} (hAB : δ A = δ B) (h : mExiste A B) : mVal A B = δ A ↔ A ≅ₜ B :=
  ⟨prop23O hAB h, fun hc => (obs4_6O hc).2.1⟩

/-- Forma con el ínfimo: si existe `m(A,B)`, `δ(A ⇩ B) = δA ⟺ A ≅ B`. -/
theorem inf_nivel_iff {A B : 𝒞} (hAB : δ A = δ B) (h : mExiste A B) :
    δ (A ⇩ B) = δ A ↔ A ≅ₜ B := by
  rw [(abajo_specO h).1]
  exact m_eq_iff hAB h

/-- Para `A, B` del mismo nivel: `A ≅ B ⟺ (existe m(A,B) y m(A,B) = δA)`. -/
theorem cong_iff_m {A B : 𝒞} (hAB : δ A = δ B) : A ≅ₜ B ↔ mExiste A B ∧ mVal A B = δ A :=
  ⟨fun hc => ⟨(obs4_6O hc).1, (obs4_6O hc).2.1⟩, fun ⟨h, hm⟩ => prop23O hAB h hm⟩

/-! ## Cotas en un solo nivel -/

/-- Si `A, B` (mismo nivel) tienen las mismas cotas inferiores en **algún** nivel `w < δA`,
son congruentes. Prueba: `D ≤ᵤ A` de nivel `w` (Prop. 16.b); Ax3O.a da `C` de nivel `w` con
`A ≅ D ⇧ C`; `C, D ≤ᵤ B`, luego `D ⇧ C ≤ᵤ B` y `A ≤ᵤ B`. Usa Ax2O y Ax3O. -/
theorem cong_of_uInf_existe [Ax2O 𝒞] [Ax3O 𝒞] {A B : 𝒞} (hAB : δ A = δ B)
    (h : ∃ w < δ A, ∀ X : 𝒞, δ X = w → (X ≤ᵤ A ↔ X ≤ᵤ B)) : A ≅ₜ B := by
  obtain ⟨w, hw, hX⟩ := h
  obtain ⟨D, hD, hDA⟩ := prop16b A (z := w) hw.le
  obtain ⟨C, hC, hcong⟩ := Ax3O.ax3a D A (by omega) hDA w (by omega)
  have hCA : C ≤ᵤ A := obs6_1O hcong
  have hDB : D ≤ᵤ B := (hX D hD).1 hDA
  have hCB : C ≤ᵤ B := (hX C hC).1 hCA
  have hAB' : A ≤ᵤ B := prop14a (prop34aO hDB hCB) hcong.symm
  exact prop13c.1 ⟨hAB, hAB'⟩

/-- Si `A, B` (mismo nivel) tienen las mismas cotas superiores en **algún** nivel `z > δA`,
son congruentes. Prueba dual con Ax3O.b. Usa Ax2O y Ax3O. -/
theorem cong_of_uSup_existe [Ax2O 𝒞] [Ax3O 𝒞] {A B : 𝒞} (hAB : δ A = δ B)
    (h : ∃ z > δ A, ∀ X : 𝒞, δ X = z → (A ≤ᵤ X ↔ B ≤ᵤ X)) : A ≅ₜ B := by
  obtain ⟨z, hz, hX⟩ := h
  obtain ⟨E, hE, hAE⟩ := prop16a A (y := z) hz.le
  obtain ⟨D, hD, hm, hcong⟩ := Ax3O.ax3b A E (by omega) hAE z (by omega)
  have hAD : A ≤ᵤ D := obs6_2O hm hcong
  have hBE : B ≤ᵤ E := (hX E hE).1 hAE
  have hBD : B ≤ᵤ D := (hX D hD).1 hAD
  have hBA : B ≤ᵤ A := prop14b (prop34bO hm hBE hBD) hcong.symm
  exact (prop13c.1 ⟨hAB.symm, hBA⟩).symm

/-- `A ≅ B ⟺` mismas cotas inferiores en algún nivel menor. -/
theorem cong_iff_uInf_existe [Ax2O 𝒞] [Ax3O 𝒞] {A B : 𝒞} (hAB : δ A = δ B) :
    A ≅ₜ B ↔ ∃ w < δ A, ∀ X : 𝒞, δ X = w → (X ≤ᵤ A ↔ X ≤ᵤ B) :=
  ⟨fun hc => ⟨δ A - 1, by omega, fun _ _ => ⟨fun h => prop14b h hc, fun h => prop14b h hc.symm⟩⟩,
    cong_of_uInf_existe hAB⟩

/-- `A ≅ B ⟺` mismas cotas superiores en algún nivel mayor. -/
theorem cong_iff_uSup_existe [Ax2O 𝒞] [Ax3O 𝒞] {A B : 𝒞} (hAB : δ A = δ B) :
    A ≅ₜ B ↔ ∃ z > δ A, ∀ X : 𝒞, δ X = z → (A ≤ᵤ X ↔ B ≤ᵤ X) :=
  ⟨fun hc => ⟨δ A + 1, by omega, fun _ _ => ⟨fun h => prop14a h hc, fun h => prop14a h hc.symm⟩⟩,
    cong_of_uSup_existe hAB⟩

/-- `A ≅ B ⟺` mismas cotas superiores en todos los niveles mayores. -/
theorem cong_iff_uSup_todo [Ax2O 𝒞] [Ax3O 𝒞] {A B : 𝒞} (hAB : δ A = δ B) :
    A ≅ₜ B ↔ ∀ z > δ A, ∀ X : 𝒞, δ X = z → (A ≤ᵤ X ↔ B ≤ᵤ X) := by
  constructor
  · intro hc _ _ _ _
    exact ⟨fun h => prop14a h hc, fun h => prop14a h hc.symm⟩
  · intro h
    exact cong_of_uSup_existe hAB ⟨δ A + 1, by omega, h _ (by omega)⟩

/-- `A ≅ B ⟺` mismas cotas inferiores en todos los niveles menores. -/
theorem cong_iff_uInf_todo [Ax2O 𝒞] [Ax3O 𝒞] {A B : 𝒞} (hAB : δ A = δ B) :
    A ≅ₜ B ↔ ∀ w < δ A, ∀ X : 𝒞, δ X = w → (X ≤ᵤ A ↔ X ≤ᵤ B) := by
  constructor
  · intro hc _ _ _ _
    exact ⟨fun h => prop14b h hc, fun h => prop14b h hc.symm⟩
  · intro h
    exact cong_of_uInf_existe hAB ⟨δ A - 1, by omega, h _ (by omega)⟩

/-! ## Sucesores inmediatos -/

/-- Con Ax1, la congruencia implica igualdad de sucesores inmediatos. -/
theorem tSup_eq_of_cong [Ax1 𝒞] {A B : 𝒞} (h : A ≅ₜ B) : tSup A = tSup B := by
  obtain ⟨h₁, h₂⟩ := (obs2_1 A B).1 h
  exact Set.Subset.antisymm (ax1_tSup h₂) (ax1_tSup h₁)

/-- **Congruencia por arriba**: para `A, B` del mismo nivel, `A ≅ B ⟺ tSup A = tSup B`.
El sentido `⟸` usa la caracterización por un nivel superior (`z = δA + 1`), donde por Ax1
`u` coincide con `t` (Nota a la Prop. 13). Usa Ax1, Ax2O y Ax3O. -/
theorem cong_iff_tSup [Ax1 𝒞] [Ax2O 𝒞] [Ax3O 𝒞] {A B : 𝒞} (hAB : δ A = δ B) :
    A ≅ₜ B ↔ tSup A = tSup B := by
  refine ⟨tSup_eq_of_cong, fun h => cong_of_uSup_existe hAB ⟨δ A + 1, by omega, ?_⟩⟩
  intro X hX
  rw [prop13_nota hX, prop13_nota (show δ X = δ B + 1 by omega)]
  have hmem : X ∈ tSup A ↔ X ∈ tSup B := by rw [h]
  simp only [tSup, Set.mem_ofPred_eq] at hmem
  constructor
  · intro hAX; exact (hmem.1 ⟨hX, hAX⟩).2
  · intro hBX; exact (hmem.2 ⟨by omega, hBX⟩).2

/-! ## Teorema fundamental de la congruencia -/

/-- **Teorema fundamental de la congruencia.** Para `A, B` del mismo nivel son equivalentes:
1. `A ≅ B` (definición: mismos predecesores inmediatos `tInf`);
2. `tInf A = tInf B`;
3. `tSup A = tSup B`;
4. mismas cotas superiores en todos los niveles mayores;
5. mismas cotas inferiores en todos los niveles menores;
6. mismas cotas inferiores en algún nivel menor;
7. mismas cotas superiores en algún nivel mayor;
8. `M(A,B) = δA`;
9. existe `m(A,B)` y `m(A,B) = δA`.
Usa Ax1, Ax2O y Ax3O. -/
theorem fundamental [Ax1 𝒞] [Ax2O 𝒞] [Ax3O 𝒞] {A B : 𝒞} (hAB : δ A = δ B) :
    List.TFAE [A ≅ₜ B,
      tInf A = tInf B,
      tSup A = tSup B,
      ∀ z > δ A, ∀ X : 𝒞, δ X = z → (A ≤ᵤ X ↔ B ≤ᵤ X),
      ∀ w < δ A, ∀ X : 𝒞, δ X = w → (X ≤ᵤ A ↔ X ≤ᵤ B),
      ∃ w < δ A, ∀ X : 𝒞, δ X = w → (X ≤ᵤ A ↔ X ≤ᵤ B),
      ∃ z > δ A, ∀ X : 𝒞, δ X = z → (A ≤ᵤ X ↔ B ≤ᵤ X),
      MValO A B = δ A,
      mExiste A B ∧ mVal A B = δ A] := by
  tfae_have 1 ↔ 2 := obs2_7 hAB
  tfae_have 1 ↔ 3 := cong_iff_tSup hAB
  tfae_have 1 ↔ 4 := cong_iff_uSup_todo hAB
  tfae_have 1 ↔ 5 := cong_iff_uInf_todo hAB
  tfae_have 1 ↔ 6 := cong_iff_uInf_existe hAB
  tfae_have 1 ↔ 7 := cong_iff_uSup_existe hAB
  tfae_have 1 ↔ 8 := (M_eq_iff hAB).symm
  tfae_have 1 ↔ 9 := cong_iff_m hAB
  tfae_finish

end Congruencia

end Dimz
