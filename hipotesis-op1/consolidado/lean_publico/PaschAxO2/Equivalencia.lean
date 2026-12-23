import Orden.Pasch
import OrdenFinal.Proyectividad

/-!
# Pasch en todas las cartas equivale a la perspectividad (AxO2)

Marco: retículo valuado de la opción 1 (`Resto.Valuado`). Todo se enuncia sobre un fondo `o`
de **cualquier nivel** `v o ∈ ℤ`, también negativo, y en un plano `P` sobre `o`. No se agrega
ningún axioma.

* `AxO1En S o P`, `AxO2En S o P`, `PaschEn S o P`: (O1), (O2) y II.4 (Pasch, en la forma de
  `Orden.hilbert_II4`) restringidos al plano `P` sobre `o`; `PaschEn` pide II.4 en **toda** carta
  de `P` (toda recta impropia `h ≤ P`).
* `paralela`: en una carta, la proyección paralela (centro `Z` en la recta impropia) conserva la
  relación «estar entre». Usa solo (O1) y Pasch, dos veces.
* `axO2En_de_pasch`: (O1) y Pasch en todas las cartas de `P` implican (O2) en `P`.
* `axO2_de_pasch`, `pasch_iff_AxO2`: versión global; con (O1), **Pasch en todas las cartas es
  equivalente a (O2)**. El recíproco es `Orden.hilbert_II4`.
-/

set_option linter.unusedSectionVars false

namespace PaschAxO2

open Orden Resto Resto.Valuado OrdenFinal

variable {α : Type*} [Lattice α] [Valuado α]

/-! ## Las condiciones restringidas a un plano -/

/-- (O1) en las rectas del plano `P` sobre `o`. -/
def AxO1En (S : α → α → α → α → Prop) (o P : α) : Prop :=
  ∀ ℓ : α, Rec o ℓ → ℓ ≤ P → Sep (Ptos o ℓ) (SepEn S o ℓ)

/-- (O2) en el plano `P` sobre `o`. -/
def AxO2En (S : α → α → α → α → Prop) (o P : α) : Prop :=
  ∀ ℓ m Z : α, Rec o ℓ → Rec o m → ℓ ≤ P → m ≤ P → Pto o Z → Z ≤ P → ¬ Z ≤ ℓ → ¬ Z ≤ m →
    ∀ a b c d, SepEn S o ℓ a b c d →
      SepEn S o m ((Z ⊔ a) ⊓ m) ((Z ⊔ b) ⊓ m) ((Z ⊔ c) ⊓ m) ((Z ⊔ d) ⊓ m)

/-- II.4 (Pasch) en **toda carta** del plano `P` sobre `o`: para toda recta impropia `h` de `P`. -/
def PaschEn (S : α → α → α → α → Prop) (o P : α) : Prop :=
  ∀ h : α, Rec o h → h ≤ P →
    ∀ A B C ℓ D : α, Afin o P h A → Afin o P h B → Afin o P h C → ¬ C ≤ A ⊔ B →
      Rec o ℓ → ℓ ≤ P → ℓ ≠ h → ¬ A ≤ ℓ → ¬ B ≤ ℓ → ¬ C ≤ ℓ → D ≤ ℓ →
      EntreAf S o h A D B →
      (∃ F, F ≤ ℓ ∧ EntreAf S o h A F C) ∨ (∃ E, E ≤ ℓ ∧ EntreAf S o h B E C)

/-- II.4 en todas las cartas de todos los planos sobre todos los fondos, de todo nivel. -/
def PaschCartas (S : α → α → α → α → Prop) : Prop := ∀ o P : α, Pla o P → PaschEn S o P

theorem axO1En_de (S : α → α → α → α → Prop) (h1 : AxO1 S) (o P : α) : AxO1En S o P :=
  fun ℓ hℓ _ => h1 o ℓ hℓ

theorem axO2_iff (S : α → α → α → α → Prop) : AxO2 S ↔ ∀ o P : α, Pla o P → AxO2En S o P :=
  ⟨fun h2 o P hP ℓ m Z => h2 o P ℓ m Z hP, fun h o P ℓ m Z hP => h o P hP ℓ m Z⟩

/-- **(O1) y (O2) dan Pasch en todas las cartas** (es `Orden.hilbert_II4`). -/
theorem pasch_de_O1_O2 {S : α → α → α → α → Prop} (h1 : AxO1 S) (h2 : AxO2 S) :
    PaschCartas S :=
  fun _ _ hP h hh hhP _ _ _ _ _ hA hB hC hnc hℓ hℓP hℓh hAℓ hBℓ hCℓ hDℓ hD =>
    hilbert_II4 h1 h2 hP hh hhP hA hB hC hnc hℓ hℓP hℓh hAℓ hBℓ hCℓ hDℓ hD

/-! ## Lemas de incidencia (sin orden) -/

section Incidencia

variable {o P : α}

/-- Dos rectas distintas por `Z` solo tienen a `Z` en común. -/
theorem solo_Z (hP : Pla o P) {Z X Y E : α} (hZ : Pto o Z) (hX : Pto o X) (hY : Pto o Y)
    (hZP : Z ≤ P) (hXP : X ≤ P) (hYP : Y ≤ P) (hZX : Z ≠ X) (hZY : Z ≠ Y)
    (hne : Z ⊔ X ≠ Z ⊔ Y) (hE : Pto o E) (h1 : E ≤ Z ⊔ X) (h2 : E ≤ Z ⊔ Y) : E = Z := by
  have rX := (pto_inf hZ hX hZX).2
  have rY := (pto_inf hZ hY hZY).2
  have e := corte_eq hP rX rY (sup_le hZP hXP) (sup_le hZP hYP) hne hZ le_sup_left le_sup_left
  exact pto_eq hE hZ (e ▸ le_inf h1 h2)

/-- Si `Y` está en la recta `Z ⊔ X`, es la misma recta. -/
theorem misma_recta {Z X Y : α} (hZ : Pto o Z) (hX : Pto o X) (hY : Pto o Y) (hZX : Z ≠ X)
    (hZY : Z ≠ Y) (hY' : Y ≤ Z ⊔ X) : Z ⊔ Y = Z ⊔ X :=
  sup_eq_rec (pto_inf hZ hX hZX).2 hZ hY le_sup_left hY' hZY

/-- Si `Z` no está en `ℓ`, la recta `Z ⊔ X` (con `X` en `ℓ`) corta a `ℓ` solo en `X`. -/
theorem no_en_rayo (hP : Pla o P) {ℓ Z X Y : α} (hℓ : Rec o ℓ) (hℓP : ℓ ≤ P) (hZ : Pto o Z)
    (hZP : Z ≤ P) (hZℓ : ¬ Z ≤ ℓ) (hX : X ∈ Ptos o ℓ) (hY : Y ∈ Ptos o ℓ) (hXY : X ≠ Y) :
    ¬ Y ≤ Z ⊔ X := by
  intro hle
  have hZX : Z ≠ X := fun e => hZℓ (e ▸ hX.2)
  have r := (pto_inf hZ hX.1 hZX).2
  have e := corte_eq hP r hℓ (sup_le hZP (hX.2.trans hℓP)) hℓP
    (fun e => hZℓ (e ▸ le_sup_left)) hX.1 le_sup_right hX.2
  exact hXY (pto_eq hY.1 hX.1 (e ▸ le_inf hle hY.2)).symm

/-- La proyección desde un punto `Z` de la recta impropia lleva puntos afines a puntos afines. -/
theorem afin_proy (hP : Pla o P) {h m Z X : α} (hh : Rec o h) (hhP : h ≤ P) (hZ : Pto o Z)
    (hZh : Z ≤ h) (hm : Rec o m) (hmP : m ≤ P) (hZm : ¬ Z ≤ m) (hX : Afin o P h X) :
    Afin o P h ((Z ⊔ X) ⊓ m) := by
  have hZP : Z ≤ P := hZh.trans hhP
  have hZX : Z ≠ X := fun e => hX.2.2 (e ▸ hZh)
  have r := (pto_inf hZ hX.1 hZX).2
  have pr : Z ⊔ X ≤ P := sup_le hZP hX.2.1
  have hpt := corte hP r hm pr hmP (fun e => hZm (e ▸ le_sup_left))
  refine ⟨hpt, inf_le_right.trans hmP, fun hle => ?_⟩
  have e := corte_eq hP r hh pr hhP (fun e => hX.2.2 (e ▸ le_sup_right)) hZ le_sup_left hZh
  have hle' : (Z ⊔ X) ⊓ m ≤ (Z ⊔ X) ⊓ h := le_inf inf_le_left hle
  rw [e] at hle'
  have : (Z ⊔ X) ⊓ m = Z := pto_eq hpt hZ hle'
  exact hZm (this ▸ inf_le_right)

end Incidencia

/-! ## II.1 dentro de un plano -/

section Plano

variable {S : α → α → α → α → Prop} {o P h : α}

theorem II1_en (h1 : AxO1En S o P) (hP : Pla o P) (hh : Rec o h) (hhP : h ≤ P) {A B C : α}
    (hA : Afin o P h A) (hC : Afin o P h C) (he : EntreAf S o h A B C) :
    A ≠ B ∧ A ≠ C ∧ B ≠ C ∧ Afin o P h B ∧ B ≤ A ⊔ C ∧ EntreAf S o h C B A := by
  have hAC := ne_de_entre hA he
  obtain ⟨hr, hrP, -, -, -, -⟩ := recta_afin hP hh hhP hA hC hAC
  have hs := h1 _ hr hrP
  obtain ⟨d1, d2, -, d4, -, d6⟩ := hs.dist he
  obtain ⟨-, -, hBm, -⟩ := hs.mem he
  refine ⟨d2, d1, d4.symm, afin_de_recta hP hh hhP hA hC hAC hBm.1 hBm.2 d6, hBm.2, ?_⟩
  have := hs.simA he
  unfold EntreAf; rw [sup_comm]; exact this

/-! ## La proyección paralela conserva «estar entre» -/

/-- Paso principal: si además `C` no está en `m`, la proyección paralela desde `Z ≤ h` conserva
«`B` entre `A` y `C`». Dos aplicaciones de Pasch: triángulos `A C C'` y `A C' A'`, recta `Z ⊔ B`. -/
theorem paralela_aux (h1 : AxO1En S o P) (hp : PaschEn S o P) (hP : Pla o P) (hh : Rec o h)
    (hhP : h ≤ P) {Z m A B C : α} (hZ : Pto o Z) (hZh : Z ≤ h) (hm : Rec o m) (hmP : m ≤ P)
    (hZm : ¬ Z ≤ m) (hZl : ¬ Z ≤ A ⊔ C) (hA : Afin o P h A) (hC : Afin o P h C)
    (he : EntreAf S o h A B C) (hCC : C ≠ (Z ⊔ C) ⊓ m) :
    EntreAf S o h ((Z ⊔ A) ⊓ m) ((Z ⊔ B) ⊓ m) ((Z ⊔ C) ⊓ m) := by
  obtain ⟨hAB, hAC, hBC, hBa, hBl, -⟩ := II1_en h1 hP hh hhP hA hC he
  obtain ⟨rl, pl, -, -, -, -⟩ := recta_afin hP hh hhP hA hC hAC
  have hZP : Z ≤ P := hZh.trans hhP
  have hZA : Z ≠ A := fun e => hA.2.2 (e ▸ hZh)
  have hZB : Z ≠ B := fun e => hBa.2.2 (e ▸ hZh)
  have hZC : Z ≠ C := fun e => hC.2.2 (e ▸ hZh)
  have mA : A ∈ Ptos o (A ⊔ C) := ⟨hA.1, le_sup_left⟩
  have mB : B ∈ Ptos o (A ⊔ C) := ⟨hBa.1, hBl⟩
  have mC : C ∈ Ptos o (A ⊔ C) := ⟨hC.1, le_sup_right⟩
  have hA' := afin_proy hP hh hhP hZ hZh hm hmP hZm hA
  have hC' := afin_proy hP hh hhP hZ hZh hm hmP hZm hC
  have hB' := afin_proy hP hh hhP hZ hZh hm hmP hZm hBa
  set A' := (Z ⊔ A) ⊓ m with eA'
  set B' := (Z ⊔ B) ⊓ m with eB'
  set C' := (Z ⊔ C) ⊓ m with eC'
  have hZA' : Z ≠ A' := fun e => hA'.2.2 (e ▸ hZh)
  have hZC' : Z ≠ C' := fun e => hC'.2.2 (e ▸ hZh)
  -- la recta `k = Z ⊔ B`
  have rk := (pto_inf hZ hBa.1 hZB).2
  have pk : Z ⊔ B ≤ P := sup_le hZP hBa.2.1
  have dkh : Z ⊔ B ≠ h := fun e => hBa.2.2 (e ▸ le_sup_right)
  have hAk : ¬ A ≤ Z ⊔ B := no_en_rayo hP rl pl hZ hZP hZl mB mA hAB.symm
  have hCk : ¬ C ≤ Z ⊔ B := no_en_rayo hP rl pl hZ hZP hZl mB mC hBC
  have dBC : Z ⊔ B ≠ Z ⊔ C := fun e => hCk (e ▸ le_sup_right)
  have dBA : Z ⊔ B ≠ Z ⊔ A := fun e => hAk (e ▸ le_sup_right)
  have hC'k : ¬ C' ≤ Z ⊔ B := fun hle =>
    hZC' (solo_Z hP hZ hBa.1 hC.1 hZP hBa.2.1 hC.2.1 hZB hZC dBC hC'.1 hle inf_le_left).symm
  have hC'l : ¬ C' ≤ A ⊔ C := fun hle =>
    hCC (pto_eq hC'.1 hC.1 (by
      have e := corte_eq hP (pto_inf hZ hC.1 hZC).2 rl (sup_le hZP hC.2.1) pl
        (fun e => hZl (e ▸ le_sup_left)) hC.1 le_sup_right le_sup_right
      exact e ▸ le_inf inf_le_left hle)).symm
  have eCC' : C ⊔ C' = Z ⊔ C :=
    sup_eq_rec (pto_inf hZ hC.1 hZC).2 hC.1 hC'.1 le_sup_right inf_le_left hCC
  have hBm' : Pto o B' := hB'.1
  -- primera aplicación de Pasch: triángulo `A C C'`, recta `Z ⊔ B`, `B` entre `A` y `C`
  rcases hp h hh hhP A C C' (Z ⊔ B) B hA hC hC' hC'l rk pk dkh hAk hCk hC'k le_sup_right he with
    ⟨F, hFk, hF⟩ | ⟨E, hEk, hE⟩
  swap
  · -- `E` entre `C` y `C'` estaría en `Z ⊔ C` y en `Z ⊔ B`: sería `Z`, que no es afín
    exfalso
    obtain ⟨-, -, -, hEa, hEl, -⟩ := II1_en h1 hP hh hhP hC hC' hE
    rw [eCC'] at hEl
    have := solo_Z hP hZ hBa.1 hC.1 hZP hBa.2.1 hC.2.1 hZB hZC dBC hEa.1 hEk hEl
    exact hEa.2.2 (this ▸ hZh)
  obtain ⟨hAF, hAC', -, hFa, hFl, -⟩ := II1_en h1 hP hh hhP hA hC' hF
  by_cases hAA : A = A'
  · -- `A` está en `m`: `F` es `B'`
    have eAm : A ⊔ C' = m := sup_eq_rec hm hA.1 hC'.1 (hAA ▸ inf_le_right) inf_le_right hAC'
    have hFB' : F = B' := pto_eq hFa.1 hBm' (le_inf hFk (eAm ▸ hFl))
    rw [← hAA, ← hFB']; exact hF
  · -- segunda aplicación de Pasch: triángulo `A C' A'`, recta `Z ⊔ B`, `F` entre `A` y `C'`
    have eAA' : A ⊔ A' = Z ⊔ A :=
      sup_eq_rec (pto_inf hZ hA.1 hZA).2 hA.1 hA'.1 le_sup_right inf_le_left hAA
    have hA'l : ¬ A' ≤ A ⊔ C' := by
      intro hle
      obtain ⟨rAC', -, -, -, -, -⟩ := recta_afin hP hh hhP hA hC' hAC'
      have hsub : Z ⊔ A ≤ A ⊔ C' := eAA' ▸ sup_le le_sup_left hle
      have e := rec_eq (pto_inf hZ hA.1 hZA).2 rAC' hsub
      have hC'A : C' ≤ Z ⊔ A := e ▸ le_sup_right
      have dAC : Z ⊔ A ≠ Z ⊔ C := fun e' =>
        no_en_rayo hP rl pl hZ hZP hZl mA mC hAC (e' ▸ le_sup_right)
      exact hZC' (solo_Z hP hZ hA.1 hC.1 hZP hA.2.1 hC.2.1 hZA hZC dAC hC'.1 hC'A
        inf_le_left).symm
    have hA'k : ¬ A' ≤ Z ⊔ B := fun hle =>
      hZA' (solo_Z hP hZ hBa.1 hA.1 hZP hBa.2.1 hA.2.1 hZB hZA dBA hA'.1 hle inf_le_left).symm
    rcases hp h hh hhP A C' A' (Z ⊔ B) F hA hC' hA' hA'l rk pk dkh hAk hC'k hA'k hFk hF with
      ⟨G, hGk, hG⟩ | ⟨E, hEk, hE⟩
    · -- `G` entre `A` y `A'` estaría en `Z ⊔ A` y en `Z ⊔ B`
      exfalso
      obtain ⟨-, -, -, hGa, hGl, -⟩ := II1_en h1 hP hh hhP hA hA' hG
      rw [eAA'] at hGl
      have := solo_Z hP hZ hBa.1 hA.1 hZP hBa.2.1 hA.2.1 hZB hZA dBA hGa.1 hGk hGl
      exact hGa.2.2 (this ▸ hZh)
    · -- `E` entre `C'` y `A'` está en `m` y en `Z ⊔ B`: es `B'`
      obtain ⟨hC'E, hC'A', -, hEa, hEl, hE'⟩ := II1_en h1 hP hh hhP hC' hA' hE
      have eCA : C' ⊔ A' = m := sup_eq_rec hm hC'.1 hA'.1 inf_le_right inf_le_right hC'A'
      have hEB' : E = B' := pto_eq hEa.1 hBm' (le_inf hEk (eCA ▸ hEl))
      rw [← hEB']; exact hE'

/-- **La proyección paralela conserva «estar entre»**: en la carta de recta impropia `h`, si
`Z ≤ h` no está en `A ⊔ C` ni en `m ≠ A ⊔ C`, y `B` está entre `A` y `C`, entonces la proyección
de `B` desde `Z` sobre `m` está entre las de `A` y `C`. Usa solo (O1) y Pasch en las cartas. -/
theorem paralela (h1 : AxO1En S o P) (hp : PaschEn S o P) (hP : Pla o P) (hh : Rec o h)
    (hhP : h ≤ P) {Z m A B C : α} (hZ : Pto o Z) (hZh : Z ≤ h) (hm : Rec o m) (hmP : m ≤ P)
    (hZm : ¬ Z ≤ m) (hZl : ¬ Z ≤ A ⊔ C) (hlm : A ⊔ C ≠ m) (hA : Afin o P h A)
    (hC : Afin o P h C) (he : EntreAf S o h A B C) :
    EntreAf S o h ((Z ⊔ A) ⊓ m) ((Z ⊔ B) ⊓ m) ((Z ⊔ C) ⊓ m) := by
  by_cases hCC : C = (Z ⊔ C) ⊓ m
  · have hAA : A ≠ (Z ⊔ A) ⊓ m := by
      intro hAA
      obtain ⟨-, hAC, -, -, -, -⟩ := II1_en h1 hP hh hhP hA hC he
      obtain ⟨rl, -, -, -, -, -⟩ := recta_afin hP hh hhP hA hC hAC
      exact hlm (rec_eq rl hm (sup_le (hAA ▸ inf_le_right) (hCC ▸ inf_le_right)))
    obtain ⟨-, -, -, -, -, he'⟩ := II1_en h1 hP hh hhP hA hC he
    have r := paralela_aux h1 hp hP hh hhP hZ hZh hm hmP hZm (by rwa [sup_comm]) hC hA he' hAA
    exact (II1_en h1 hP hh hhP (afin_proy hP hh hhP hZ hZh hm hmP hZm hC)
      (afin_proy hP hh hhP hZ hZh hm hmP hZm hA) r).2.2.2.2.2
  · exact paralela_aux h1 hp hP hh hhP hZ hZh hm hmP hZm hZl hA hC he hCC

/-! ## (O1) y Pasch en todas las cartas implican (O2) -/

/-- **Teorema principal (local)**: en un plano `P` sobre un fondo `o` de cualquier nivel, (O1) y
II.4 en todas las cartas de `P` implican (O2) en `P`. Para proyectar `ℓ` sobre `m` desde `Z`
con `AB // CD`, se usa la carta cuya recta impropia es `Z ⊔ D`: ahí la proyección es paralela y
`AB // CD` dice que `C` está entre `A` y `B`. -/
theorem axO2En_de_pasch (hP : Pla o P) (h1 : AxO1En S o P) (hp : PaschEn S o P) :
    AxO2En S o P := by
  intro ℓ m Z hℓ hm hℓP hmP hZ hZP hZℓ hZm a b c d hs
  have hsl := h1 ℓ hℓ hℓP
  obtain ⟨ha, hb, hc, hd⟩ := hsl.mem hs
  obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := hsl.dist hs
  by_cases hlm : ℓ = m
  · subst hlm
    rw [proy_fija hP hℓ hℓP hZ hZP hZℓ ha.1 ha.2, proy_fija hP hℓ hℓP hZ hZP hZℓ hb.1 hb.2,
      proy_fija hP hℓ hℓP hZ hZP hZℓ hc.1 hc.2, proy_fija hP hℓ hℓP hZ hZP hZℓ hd.1 hd.2]
    exact hs
  -- la carta con recta impropia `Z ⊔ d`
  have hZd : Z ≠ d := fun e => hZℓ (e ▸ hd.2)
  have rh := (pto_inf hZ hd.1 hZd).2
  have ph : Z ⊔ d ≤ P := sup_le hZP (hd.2.trans hℓP)
  have afin : ∀ {x}, x ∈ Ptos o ℓ → x ≠ d → Afin o P (Z ⊔ d) x := fun hx hxd =>
    ⟨hx.1, hx.2.trans hℓP, no_en_rayo hP hℓ hℓP hZ hZP hZℓ hd hx hxd.symm⟩
  have eab : a ⊔ b = ℓ := sup_eq_rec hℓ ha.1 hb.1 ha.2 hb.2 hab
  have eld : ℓ ⊓ (Z ⊔ d) = d :=
    corte_eq hP hℓ rh hℓP ph (fun e => hZℓ (e ▸ le_sup_left)) hd.1 hd.2 le_sup_right
  have he : EntreAf S o (Z ⊔ d) a c b := by
    unfold EntreAf; rw [eab, eld]; exact hs
  have r := paralela h1 hp hP rh ph hZ le_sup_left hm hmP hZm (by rw [eab]; exact hZℓ)
    (by rw [eab]; exact hlm) (afin ha had) (afin hb hbd) he
  -- la proyección es inyectiva: `a' ≠ b'`
  have pa := proy_pto hP hℓ hm hℓP hmP hZ hZP hZℓ hZm ha
  have pb := proy_pto hP hℓ hm hℓP hmP hZ hZP hZℓ hZm hb
  have hab' : (Z ⊔ a) ⊓ m ≠ (Z ⊔ b) ⊓ m := by
    intro e
    apply hab
    rw [← proy_vuelta hP hℓ hm hℓP hmP hZ hZP hZℓ hZm ha, e,
      proy_vuelta hP hℓ hm hℓP hmP hZ hZP hZℓ hZm hb]
  have eab' : (Z ⊔ a) ⊓ m ⊔ (Z ⊔ b) ⊓ m = m := sup_eq_rec hm pa.1 pb.1 pa.2 pb.2 hab'
  unfold EntreAf at r
  rw [eab', inf_comm m (Z ⊔ d)] at r
  exact r

end Plano

/-- **(O1) y Pasch en todas las cartas implican (O2)**, sobre todo fondo de todo nivel. -/
theorem axO2_de_pasch {S : α → α → α → α → Prop} (h1 : AxO1 S) (hp : PaschCartas S) :
    AxO2 S :=
  (axO2_iff S).2 fun o P hP => axO2En_de_pasch hP (axO1En_de S h1 o P) (hp o P hP)

/-- **Con (O1), II.4 en todas las cartas equivale a (O2).** -/
theorem pasch_iff_AxO2 {S : α → α → α → α → Prop} (h1 : AxO1 S) : PaschCartas S ↔ AxO2 S :=
  ⟨axO2_de_pasch h1, pasch_de_O1_O2 h1⟩

end PaschAxO2
