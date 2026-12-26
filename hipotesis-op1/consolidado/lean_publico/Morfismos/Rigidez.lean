import Morfismos.Basico
import Dimz.Ax45

/-!
# Teorema de rigidez

Sean `𝒞` con Ax2, Ax4 y Ax5 y `𝒜` con Ax2. Si `φ : 𝒞 → 𝒜` es relación-T y c-función
c-inyectiva, entonces refleja `u` y conserva `↑`, `M`; con Ax4 en `𝒜` conserva `↓` y `m`. No se usa
Ax3 ni Ax1. Las hipótesis sobre `𝒞` y `𝒜` son necesarias (`Morfismos/Limites.lean`).
-/

set_option linter.style.show false
set_option linter.style.numericProjections false

namespace Dimz.Morfismos

open Conglomerado EstructuraConglomerado

variable {𝒞 𝒜 : Type*} [EstructuraConglomerado 𝒞] [EstructuraConglomerado 𝒜]

/-- Un paso de la semimodularidad: si `L u D`, `δD = δL + 1`, `L u E` y no `D u E`, el supremo de
`D` y `E` está un nivel sobre `E`. -/
theorem sup_un_paso [Ax2O 𝒞] [ModularO 𝒞] {L D E S : 𝒞} (hLD : L ≤ᵤ D) (hd : δ D = δ L + 1)
    (hLE : L ≤ᵤ E) (hDE : ¬ D ≤ᵤ E) (hS : EsSupU S D E) : δ S = δ E + 1 := by
  obtain ⟨I, hI⟩ := inf_of_ax2O (prop22c hLD hLE)
  have h1 := modularO_of_sup_inf hS hI
  have h2 : δ L ≤ δ I := (hI.2.2 L hLD hLE).1
  have h3 : δ I ≤ δ D := hI.1.1
  have h4 : δ I ≠ δ D := fun e => hDE (prop14a hI.2.1 (prop13c.1 ⟨e, hI.1⟩))
  omega

/-- Avance por una cadena: `D` y `E` con `δ(D ↑ E) = δE + 1`, `E u B`, no `D u B`. Entonces lo mismo
vale para todo `F` entre `E` y `B`: `δ(D ↑ F) = δF + 1`. -/
theorem sup_avanza [Ax2O 𝒞] [ModularO 𝒞] {D E F S : 𝒞} (hS : EsSupU S D E) (hd : δ S = δ E + 1)
    (hEF : E ≤ᵤ F) (hDF : ¬ D ≤ᵤ F) {R : 𝒞} (hR : EsSupU R D F) : δ R = δ F + 1 := by
  have hSF : ¬ S ≤ᵤ F := fun h => hDF (prop15c hS.1 h)
  have hR' : EsSupU R S F := ⟨hS.2.2 _ hR.1 (prop15c hEF hR.2.1), hR.2.1,
    fun X h1 h2 => hR.2.2 X (prop15c hS.1 h1) h2⟩
  exact sup_un_paso hS.2.1 hd hEF hSF hR'

/-- **Lema del primer salto.** `φ` conserva `u`, traslada el nivel y es c-inyectiva. Si
`δ(D ↑ E) = δE + 1`, `E u B` y no `D u B`, entonces no `φD u φB`, salvo que ya `φD u φE`. -/
theorem salto [Ax2O 𝒞] [ModularO 𝒞] [Ax2O 𝒜] {φ : 𝒞 → 𝒜} (hm : Mono φ) {s : ℤ}
    (hs : Traslada φ s) (hi : CIny φ) {D B : 𝒞} (hDB : ¬ D ≤ᵤ B) :
    ∀ n : ℕ, ∀ E S : 𝒞, δ B - δ E = n → EsSupU S D E → δ S = δ E + 1 → E ≤ᵤ B →
      ¬ φ D ≤ᵤ φ E → ¬ φ D ≤ᵤ φ B := by
  intro n
  induction n with
  | zero =>
    intro E S hn _ _ hEB hne hc
    exact hne (prop14b hc (hm.esC _ _ (prop13c.1 ⟨by push_cast at hn; omega, hEB⟩).symm))
  | succ n ih =>
    intro E S hn hS hd hEB hne hc
    push_cast at hn
    -- `F` sucesor de `E` debajo de `B`
    obtain ⟨F, hF, hEF, hFB⟩ : ∃ F, δ F = δ E + 1 ∧ E ≤ᵤ F ∧ F ≤ᵤ B := by
      obtain ⟨F, h1, h2, h3⟩ := hay_suc hEB (by omega)
      exact ⟨F, h1, h2, h3⟩
    have hDF : ¬ D ≤ᵤ F := fun h => hDB (prop15c h hFB)
    obtain ⟨R, hR⟩ := sup_of_ax2O D F
    have hRd := sup_avanza hS hd hEF hDF hR
    by_cases hφ : φ D ≤ᵤ φ F
    · -- los dos son el supremo de `φD` y `φE`
      obtain ⟨T, hT⟩ := sup_of_ax2O (φ D) (φ E)
      have h1 : T ≤ᵤ φ F := hT.2.2 _ hφ (hm _ _ hEF)
      have h2 : T ≤ᵤ φ S := hT.2.2 _ (hm _ _ hS.1) (hm _ _ hS.2.1)
      have h3 : δ T ≠ δ (φ E) := fun e =>
        hne (prop14b hT.1 (prop13c.1 ⟨e.symm, hT.2.1⟩).symm)
      have h4 := hT.2.1.1
      have h5 := h1.1
      have h6 := h2.1
      rw [hs] at h3 h4
      rw [hs] at h5 h6
      have c1 : T ≅ₜ φ F := prop13c.1 ⟨by rw [hs]; omega, h1⟩
      have c2 : T ≅ₜ φ S := prop13c.1 ⟨by rw [hs]; omega, h2⟩
      have c3 : S ≅ₜ F := hi _ _ (c2.symm.trans c1)
      exact hDF (prop14b hS.1 c3)
    · exact ih F R (by omega) hR hRd hFB hφ hc

/-- **Rigidez, parte principal.** Entre `𝒞` con Ax2, Ax4, Ax5 y `𝒜` con Ax2, si `φ` conserva `u`,
traslada el nivel y es c-inyectiva, entonces refleja `u`. -/
theorem refleja_de_iny [Ax2O 𝒞] [ModularO 𝒞] [Ax2O 𝒜] (h5 : Ax5i 𝒞) {φ : 𝒞 → 𝒜} (hm : Mono φ)
    {s : ℤ} (hs : Traslada φ s) (hi : CIny φ) : Refleja φ := by
  intro A B hc
  by_contra hAB
  by_cases hex : mExiste A B
  · obtain ⟨I, hI⟩ := inf_of_ax2O hex
    have hIA : ¬ δ I = δ A := fun e => hAB (prop14a hI.2.1 (prop13c.1 ⟨e, hI.1⟩))
    obtain ⟨D, hD, hID, hDA⟩ := hay_suc hI.1 (lt_of_le_of_ne hI.1.1 hIA)
    have hDB : ¬ D ≤ᵤ B := fun h => by have := (hI.2.2 D hDA h).1; omega
    have hSup : EsSupU D D I := ⟨prop15a D, hID, fun X h _ => h⟩
    refine salto hm hs hi hDB (δ B - δ I).toNat I D ?_ hSup hD hI.2.1 ?_ (prop15c (hm _ _ hDA) hc)
    · have := hI.2.1.1; omega
    · intro h; have := h.1; rw [hs, hs] at this; omega
  · obtain ⟨z, C, D, hCA, hDB, ⟨hδ, hp⟩, -⟩ := h5 A B hex
    have hn : ¬ C ≅ₜ D := fun e => hex (prop22c hCA (prop14a hDB e.symm))
    have hM := (hp.resolve_left hn).2
    have hCB : ¬ C ≤ᵤ B := fun h => hex (prop22c hCA h)
    obtain ⟨S, hS⟩ := sup_of_ax2O C D
    refine salto hm hs hi hCB (δ B - δ D).toNat D S ?_ hS ?_ hDB ?_ (prop15c (hm _ _ hCA) hc)
    · have := hDB.1; omega
    · rw [← MValO_of_sup hS, hM, hδ]
    · intro h
      exact hn (hi _ _ (prop13c.1 ⟨by rw [hs, hs, hδ], h⟩))

/-- Reflejar `u` da: `φ` lleva supremos en supremos. -/
theorem sup_de_refleja [Ax2O 𝒞] [ModularO 𝒞] [Ax2O 𝒜] (h5 : Ax5i 𝒞) {φ : 𝒞 → 𝒜} (hm : Mono φ)
    {s : ℤ} (hs : Traslada φ s) (hr : Refleja φ) {A B E : 𝒞} (hE : EsSupU E A B) :
    EsSupU (φ E) (φ A) (φ B) := by
  -- avance: `T = φA ↑ φF` está al nivel de `φ(A ↑ F)` para `F` en una cadena hasta `B`
  have avance : ∀ n : ℕ, ∀ F G : 𝒞, δ B - δ F = n → F ≤ᵤ B → EsSupU G A F →
      EsSupU (φ G) (φ A) (φ F) → (∃ L, L ≤ᵤ F ∧ L ≤ᵤ G ∧ True) → EsSupU (φ E) (φ A) (φ B) := by
    intro n
    induction n with
    | zero =>
      intro F G hn hFB hG hφ _
      have hFB' : F ≅ₜ B := prop13c.1 ⟨by push_cast at hn; omega, hFB⟩
      have hGE : G ≅ₜ E := prop13d.1
        ⟨hG.2.2 _ hE.1 (prop14a hE.2.1 hFB'.symm), hE.2.2 _ hG.1 (prop14a hG.2.1 hFB')⟩
      have c1 := hm.esC _ _ hGE
      have c2 := hm.esC _ _ hFB'
      exact ⟨prop14b hφ.1 c1, prop14a (prop14b hφ.2.1 c1) c2,
        fun X h1 h2 => prop14a (hφ.2.2 X h1 (prop14a h2 c2.symm)) c1⟩
    | succ n ih =>
      intro F G hn hFB hG hφ _
      push_cast at hn
      obtain ⟨F', hF', hFF', hFB'⟩ := hay_suc hFB (by omega)
      obtain ⟨G', hG'⟩ := sup_of_ax2O A F'
      have hGG' : G ≤ᵤ G' := hG.2.2 _ hG'.1 (prop15c hFF' hG'.2.1)
      refine ih F' G' (by omega) hFB' hG' ?_ ⟨F', prop15a _, hG'.2.1, trivial⟩
      refine ⟨hm _ _ hG'.1, hm _ _ hG'.2.1, fun X h1 h2 => ?_⟩
      have hGX : φ G ≤ᵤ X := hφ.2.2 X h1 (prop15c (hm _ _ hFF') h2)
      by_cases hin : F' ≤ᵤ G
      · exact prop15c (hm _ _ (hG'.2.2 _ hG.1 hin)) hGX
      · -- `G'` es el supremo de `F'` y `G`, un nivel arriba de `G`
        have hG'' : EsSupU G' F' G := ⟨hG'.2.1, hGG',
          fun Y k1 k2 => hG'.2.2 Y (prop15c hG.1 k2) k1⟩
        have hd := sup_un_paso hFF' hF' hG.2.1 hin hG''
        obtain ⟨T, hT⟩ := sup_of_ax2O (φ F') (φ G)
        have k1 : T ≤ᵤ φ G' := hT.2.2 _ (hm _ _ hG'.2.1) (hm _ _ hGG')
        have k2 : δ T ≠ δ (φ G) := fun e =>
          hin (hr _ _ (prop14b hT.1 (prop13c.1 ⟨e.symm, hT.2.1⟩).symm))
        have k3 := hT.2.1.1
        have k4 := k1.1
        rw [hs] at k2 k3 k4
        have : T ≅ₜ φ G' := prop13c.1 ⟨by rw [hs]; omega, k1⟩
        exact prop14a (hT.2.2 X h2 hGX) this
  by_cases hex : mExiste A B
  · obtain ⟨I, hI⟩ := inf_of_ax2O hex
    have hG : EsSupU A A I := ⟨prop15a A, hI.1, fun X h _ => h⟩
    refine avance (δ B - δ I).toNat I A ?_ hI.2.1 hG
      ⟨prop15a _, hm _ _ hI.1, fun X h _ => h⟩ ⟨I, prop15a _, hI.1, trivial⟩
    have := hI.2.1.1; omega
  · obtain ⟨z, C, D, hCA, hDB, ⟨hδ, hp⟩, -⟩ := h5 A B hex
    have hn : ¬ C ≅ₜ D := fun e => hex (prop22c hCA (prop14a hDB e.symm))
    have hM := (hp.resolve_left hn).2
    have hDA : ¬ D ≤ᵤ A := fun h => hex (prop22c h hDB)
    obtain ⟨S, hS⟩ := sup_of_ax2O C D
    have hSd : δ S = δ C + 1 := by rw [← MValO_of_sup hS, hM]
    obtain ⟨G, hG⟩ := sup_of_ax2O A D
    have hSA : ¬ S ≤ᵤ A := fun h => hDA (prop15c hS.2.1 h)
    have hG' : EsSupU G S A := ⟨hS.2.2 _ (prop15c hCA hG.1) hG.2.1, hG.1,
      fun X k1 k2 => hG.2.2 X k2 (prop15c hS.2.1 k1)⟩
    have hGd := sup_un_paso hS.1 hSd hCA hSA hG'
    refine avance (δ B - δ D).toNat D G ?_ hDB hG ⟨hm _ _ hG.1, hm _ _ hG.2.1, fun X h1 h2 => ?_⟩
      ⟨D, prop15a _, hG.2.1, trivial⟩
    · have := hDB.1; omega
    · obtain ⟨T, hT⟩ := sup_of_ax2O (φ D) (φ A)
      have k1 : T ≤ᵤ φ G := hT.2.2 _ (hm _ _ hG.2.1) (hm _ _ hG.1)
      have k2 : δ T ≠ δ (φ A) := fun e =>
        hDA (hr _ _ (prop14b hT.1 (prop13c.1 ⟨e.symm, hT.2.1⟩).symm))
      have k3 := hT.2.1.1
      have k4 := k1.1
      rw [hs] at k2 k3 k4
      have : T ≅ₜ φ G := prop13c.1 ⟨by rw [hs]; omega, k1⟩
      exact prop14a (hT.2.2 X h2 h1) this

/-- Conservar `M` (con la traslación) obliga a reflejar `u`. No usa Ax4 ni Ax5. -/
theorem refleja_de_M [Ax2O 𝒞] {φ : 𝒞 → 𝒜} {s : ℤ} (hs : Traslada φ s)
    (hM : ∀ A B, MValO (φ A) (φ B) = MValO A B + s) : Refleja φ := by
  intro A B h
  have h1 : MValO (φ A) (φ B) ≤ δ (φ B) := MValO_le h (prop15a _)
  obtain ⟨E, hE⟩ := sup_of_ax2O A B
  rw [hM, hs, MValO_of_sup hE] at h1
  have h2 := hE.2.1.1
  exact prop14b hE.1 (prop13c.1 ⟨by omega, hE.2.1⟩).symm

/-- Llevar supremos en supremos conserva `M`. -/
theorem M_de_sup [Ax2O 𝒞] {φ : 𝒞 → 𝒜} {s : ℤ} (hs : Traslada φ s)
    (h : ∀ A B E, EsSupU E A B → EsSupU (φ E) (φ A) (φ B)) (A B : 𝒞) :
    MValO (φ A) (φ B) = MValO A B + s := by
  obtain ⟨E, hE⟩ := sup_of_ax2O A B
  rw [MValO_of_sup hE, MValO_of_sup (h _ _ _ hE), hs]

/-- **Teorema de rigidez.** Sean `𝒞` con Ax2, Ax4, Ax5 y `𝒜` con Ax2, y `φ` una relación-T que es
c-función, con traslación `s`. Son equivalentes: c-inyectiva; refleja `u`; lleva supremos en
supremos (`φ(A↑B) ≅ φA↑φB`); `M(φA,φB) = M(A,B) + s`. -/
theorem rigidez [Ax2O 𝒞] [ModularO 𝒞] [Ax2O 𝒜] (h5 : Ax5i 𝒞) {φ : 𝒞 → 𝒜} (ht : EsT φ)
    (hc : EsC φ) {s : ℤ} (hs : Traslada φ s) :
    List.TFAE [CIny φ, Refleja φ, ∀ A B E, EsSupU E A B → EsSupU (φ E) (φ A) (φ B),
      ∀ A B, MValO (φ A) (φ B) = MValO A B + s] := by
  have hm := ht.mono hc
  tfae_have 1 → 2 := refleja_de_iny h5 hm hs
  tfae_have 2 → 3 := fun h _ _ _ hE => sup_de_refleja h5 hm hs h hE
  tfae_have 3 → 4 := M_de_sup hs
  tfae_have 4 → 2 := refleja_de_M hs
  tfae_have 2 → 1 := fun h => h.cIny
  tfae_finish

/-- **Definición (incrustación)**: relación-T que es c-función c-inyectiva. -/
structure Incrustacion (φ : 𝒞 → 𝒜) : Prop where
  esT : EsT φ
  esC : EsC φ
  cIny : CIny φ

/-- Todo lo que conserva una incrustación entre modelos del sistema (Ax2, Ax4, Ax5 en el dominio;
Ax2, Ax4 en la meta), con la traslación `s`: `u` y `≅` en los dos sentidos, `M`, `↑`, y, para los
pares con `m`, `m` y `↓`. -/
theorem Incrustacion.conserva [Ax2O 𝒞] [ModularO 𝒞] [Ax2O 𝒜] [ModularO 𝒜] (h5 : Ax5i 𝒞)
    {φ : 𝒞 → 𝒜} (h : Incrustacion φ) : ∃ s, Traslada φ s ∧
      (∀ A B, A ≤ᵤ B ↔ φ A ≤ᵤ φ B) ∧ (∀ A B, A ≅ₜ B ↔ φ A ≅ₜ φ B) ∧
      (∀ A B, MValO (φ A) (φ B) = MValO A B + s) ∧ (∀ A B, φ (A ⇧ B) ≅ₜ φ A ⇧ φ B) ∧
      (∀ A B, mExiste A B → mExiste (φ A) (φ B) ∧ mVal (φ A) (φ B) = mVal A B + s ∧
        φ (A ⇩ B) ≅ₜ φ A ⇩ φ B) := by
  obtain ⟨s, hs⟩ := h.esT.traslada Ax2O.cota
  have hm := h.esT.mono h.esC
  have hr := refleja_de_iny h5 hm hs h.cIny
  have hsup : ∀ A B E, EsSupU E A B → EsSupU (φ E) (φ A) (φ B) :=
    fun _ _ _ hE => sup_de_refleja h5 hm hs hr hE
  have hM := M_de_sup hs hsup
  refine ⟨s, hs, fun A B => ⟨hm A B, hr A B⟩, fun A B => ⟨h.esC A B, h.cIny A B⟩, hM, ?_, ?_⟩
  · intro A B
    have k : φ A ⇧ φ B ≤ᵤ φ (A ⇧ B) :=
      prop34aO (hm _ _ (prop29bO A B).1) (hm _ _ (prop29bO A B).2)
    refine (prop13c.1 ⟨?_, k⟩).symm
    rw [(arriba_specO _ _).1, hM, hs, (arriba_specO _ _).1]
  · intro A B hex
    have k1 := hm _ _ (abajo_specO hex).2.1
    have k2 := hm _ _ (abajo_specO hex).2.2
    have hex' : mExiste (φ A) (φ B) := prop22c k1 k2
    have e1 := ModularO.modular A B hex
    have e2 := ModularO.modular (φ A) (φ B) hex'
    rw [hM, hs, hs] at e2
    have e3 : mVal (φ A) (φ B) = mVal A B + s := by omega
    refine ⟨hex', e3, prop13c.1 ⟨?_, prop34bO hex' k1 k2⟩⟩
    rw [(abajo_specO hex').1, e3, hs, (abajo_specO hex).1]

/-- Con Ax1 en el dominio, una incrustación también refleja `t`. -/
theorem Incrustacion.t_iff [Ax1 𝒞] [Ax2O 𝒞] [ModularO 𝒞] [Ax2O 𝒜] [ModularO 𝒜] (h5 : Ax5i 𝒞)
    {φ : 𝒞 → 𝒜} (h : Incrustacion φ) (A B : 𝒞) : t A B ↔ t (φ A) (φ B) := by
  refine ⟨h.esT A B, fun e => ?_⟩
  obtain ⟨s, hs, hu, -⟩ := h.conserva h5
  have := D0 _ _ e
  rw [hs, hs] at this
  exact (prop13_nota (by omega)).1 ((hu _ _).2 (prop13a e))

/-- **El ínfimo ideal `μ` se conserva siempre**, haya o no `m` en cada lado:
`μ(φA,φB) = μ(A,B) + s`. -/
theorem Incrustacion.mu [Ax2O 𝒞] [ModularO 𝒞] [AxDireccion 𝒞] [Ax2O 𝒜] [ModularO 𝒜]
    [AxDireccion 𝒜] {φ : 𝒞 → 𝒜} (h : Incrustacion φ) {s : ℤ} (hs : Traslada φ s) (A B : 𝒞) :
    infimoIdeal (φ A) (φ B) = infimoIdeal A B + s := by
  obtain ⟨s', hs', -, -, hM, -⟩ := h.conserva (axDireccion_iff_ax5i.1 inferInstance)
  have : s' = s := by have := hs A; have := hs' A; omega
  subst this
  have e1 := MValO_formula_mu A B
  have e2 := MValO_formula_mu (φ A) (φ B)
  rw [hM, hs, hs] at e2
  omega

/-- **Sin `m` en el dominio y con `m` en la meta**, `m(φA,φB) = μ(A,B) + s`: la meta realiza el
ínfimo ideal (así entran las paralelas de `Af K` en `Lin K`). -/
theorem Incrustacion.realiza [Ax2O 𝒞] [ModularO 𝒞] [AxDireccion 𝒞] [Ax2O 𝒜] [ModularO 𝒜]
    {φ : 𝒞 → 𝒜} (h : Incrustacion φ) {s : ℤ} (hs : Traslada φ s) {A B : 𝒞}
    (hex : mExiste (φ A) (φ B)) : mVal (φ A) (φ B) = infimoIdeal A B + s := by
  obtain ⟨s', hs', -, -, hM, -⟩ := h.conserva (axDireccion_iff_ax5i.1 inferInstance)
  have : s' = s := by have := hs A; have := hs' A; omega
  subst this
  have e1 := MValO_formula_mu A B
  have e2 := ModularO.modular (φ A) (φ B) hex
  rw [hM, hs, hs] at e2
  omega

/-- **Incrustación fuerte**: además refleja la existencia de `m`. Entonces conserva los pares no
secantes y el nivel `d` de la dirección común. -/
theorem Incrustacion.fuerte [Ax2O 𝒞] [ModularO 𝒞] [AxDireccion 𝒞] [Ax2O 𝒜] [ModularO 𝒜]
    [AxDireccion 𝒜] {φ : 𝒞 → 𝒜} (h : Incrustacion φ) {s : ℤ} (hs : Traslada φ s)
    (hf : ∀ A B, mExiste (φ A) (φ B) → mExiste A B) (A B : 𝒞) :
    dComun (φ A) (φ B) = dComun A B + s ∧ (ParaleloO A B ↔ ParaleloO (φ A) (φ B)) := by
  obtain ⟨s', hs', -, hcg, hM, -, hme⟩ := h.conserva (axDireccion_iff_ax5i.1 inferInstance)
  have : s' = s := by have := hs A; have := hs' A; omega
  subst this
  have hex : mExiste A B ↔ mExiste (φ A) (φ B) := ⟨fun k => (hme A B k).1, hf A B⟩
  constructor
  · by_cases k : mExiste A B
    · rw [AxDireccion.con_m A B k, AxDireccion.con_m _ _ (hex.1 k), (hme A B k).2.1]
    · have e1 := AxDireccion.sin_m A B k
      have e2 := AxDireccion.sin_m _ _ (fun q => k (hex.2 q))
      rw [hM, hs, hs] at e2
      omega
  · unfold ParaleloO
    rw [hs, hs, ← hcg, ← hex, hM]
    constructor
    · rintro ⟨a, b | ⟨b, c⟩⟩
      · exact ⟨by omega, Or.inl b⟩
      · exact ⟨by omega, Or.inr ⟨b, by omega⟩⟩
    · rintro ⟨a, b | ⟨b, c⟩⟩
      · exact ⟨by omega, Or.inl b⟩
      · exact ⟨by omega, Or.inr ⟨b, by omega⟩⟩

/-- En general (sin reflejar `m`), un par no secante va a un par no secante o a uno que se corta un
nivel abajo. -/
theorem Incrustacion.no_secantes [Ax2O 𝒞] [ModularO 𝒞] [Ax2O 𝒜] [ModularO 𝒜] (h5 : Ax5i 𝒞)
    {φ : 𝒞 → 𝒜} (h : Incrustacion φ) {A B : 𝒞} (hp : ParaleloO A B) (hn : ¬ A ≅ₜ B) :
    ParaleloO (φ A) (φ B) ∨ (mExiste (φ A) (φ B) ∧ mVal (φ A) (φ B) = δ (φ A) - 1) := by
  obtain ⟨s, hs, -, -, hM, -, -⟩ := h.conserva h5
  obtain ⟨hδ, hq⟩ := hp
  have hM' := (hq.resolve_left hn).2
  by_cases k : mExiste (φ A) (φ B)
  · right
    have e := ModularO.modular _ _ k
    rw [hM, hM', hs, hs] at e
    exact ⟨k, by rw [hs]; omega⟩
  · left
    exact ⟨by rw [hs, hs, hδ], Or.inr ⟨k, by rw [hM, hM', hs]; ring⟩⟩

end Dimz.Morfismos
