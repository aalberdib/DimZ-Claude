import Morfismos.Rigidez

/-!
# Qué axiomas pasan por un morfismo

`φ : 𝒰 → 𝒞` conserva y refleja `u` y traslada el nivel (`Encaje φ s`). No se pide nada a `𝒰`.

* `Encaje.ax2O`: si la imagen es cerrada por `↑` (módulo `≅`), `𝒰` cumple Ax2.
* `Encaje.modularO`: si además es cerrada por `↓` para los pares con `m` en `𝒰`, cumple Ax4.
* `Encaje.ax5i_iff`, `ax3aPred_iff`, `ax3bSuc_iff`: qué hay que pedir a la imagen para Ax5 y Ax3.
* `subconglomerado_iff`: caracterización completa.
* `iso_axiomas`: un isomorfismo módulo `≅` pasa Ax2–Ax5 en los dos sentidos; con `t ⟺` y
  sobreyectividad estricta, también Ax1.
-/

set_option linter.style.show false
set_option linter.style.numericProjections false

namespace Dimz.Morfismos

open Conglomerado EstructuraConglomerado

variable {𝒰 𝒞 : Type*} [EstructuraConglomerado 𝒰] [EstructuraConglomerado 𝒞]

/-- Conserva y refleja `u` y traslada el nivel en `s`. -/
structure Encaje (φ : 𝒰 → 𝒞) (s : ℤ) : Prop where
  u_iff : ∀ A B, A ≤ᵤ B ↔ φ A ≤ᵤ φ B
  nivel : Traslada φ s

namespace Encaje

variable {φ : 𝒰 → 𝒞} {s : ℤ} (h : Encaje φ s)
include h

theorem cong_iff (A B : 𝒰) : A ≅ₜ B ↔ φ A ≅ₜ φ B := by
  rw [← prop13d, ← prop13d, h.u_iff, h.u_iff]

/-- Un supremo de la meta que cae en la imagen es supremo en el dominio. -/
theorem sup_refleja {A B E : 𝒰} (hE : EsSupU (φ E) (φ A) (φ B)) : EsSupU E A B :=
  ⟨(h.u_iff _ _).2 hE.1, (h.u_iff _ _).2 hE.2.1,
    fun X h1 h2 => (h.u_iff _ _).2 (hE.2.2 _ ((h.u_iff _ _).1 h1) ((h.u_iff _ _).1 h2))⟩

theorem inf_refleja {A B I : 𝒰} (hI : EsInfU (φ I) (φ A) (φ B)) : EsInfU I A B :=
  ⟨(h.u_iff _ _).2 hI.1, (h.u_iff _ _).2 hI.2.1,
    fun X h1 h2 => (h.u_iff _ _).2 (hI.2.2 _ ((h.u_iff _ _).1 h1) ((h.u_iff _ _).1 h2))⟩

theorem mExiste_imagen {A B : 𝒰} (hm : mExiste A B) : mExiste (φ A) (φ B) := by
  obtain ⟨X, hX⟩ := hm
  obtain ⟨h1, h2⟩ := mem_orbInf2.1 hX
  exact prop22c ((h.u_iff _ _).1 h1) ((h.u_iff _ _).1 h2)

/-- **Ax2 se refleja si la imagen es cerrada por `↑`.** -/
theorem ax2O (hc : ∀ A B, ∃ E, EsSupU (φ E) (φ A) (φ B)) : Ax2O 𝒰 := by
  have hs : ∀ A B : 𝒰, ∃ E, EsSupU E A B := fun A B => by
    obtain ⟨E, hE⟩ := hc A B
    exact ⟨E, h.sup_refleja hE⟩
  refine ax2O_of hs fun A B hex => ?_
  obtain ⟨I, hI, -⟩ := inf_of_sups hs hex
  exact ⟨I, hI⟩

/-- Los supremos coinciden cuando la imagen es cerrada por `↑`. -/
theorem sup_conserva (hc : ∀ A B, ∃ E, EsSupU (φ E) (φ A) (φ B)) {A B E : 𝒰}
    (hE : EsSupU E A B) : EsSupU (φ E) (φ A) (φ B) := by
  obtain ⟨F, hF⟩ := hc A B
  have hF' := h.sup_refleja hF
  have c : F ≅ₜ E := prop13d.1 ⟨hF'.2.2 _ hE.1 hE.2.1, hE.2.2 _ hF'.1 hF'.2.1⟩
  have c' := (h.cong_iff _ _).1 c
  exact ⟨prop14b hF.1 c', prop14b hF.2.1 c', fun X h1 h2 => prop14a (hF.2.2 X h1 h2) c'⟩

theorem inf_conserva (hc : ∀ A B, mExiste A B → ∃ I, EsInfU (φ I) (φ A) (φ B)) {A B I : 𝒰}
    (hI : EsInfU I A B) : EsInfU (φ I) (φ A) (φ B) := by
  obtain ⟨F, hF⟩ := hc A B (prop22c hI.1 hI.2.1)
  have hF' := h.inf_refleja hF
  have c : F ≅ₜ I := prop13d.1 ⟨hI.2.2 _ hF'.1 hF'.2.1, hF'.2.2 _ hI.1 hI.2.1⟩
  have c' := (h.cong_iff _ _).1 c
  exact ⟨prop14a hF.1 c', prop14a hF.2.1 c', fun X h1 h2 => prop14b (hF.2.2 X h1 h2) c'⟩

/-- **Ax4 se refleja si la imagen es cerrada por `↑` y por `↓`** (para los pares con `m` en `𝒰`). -/
theorem modularO [Ax2O 𝒞] [ModularO 𝒞] (hc : ∀ A B, ∃ E, EsSupU (φ E) (φ A) (φ B))
    (hd : ∀ A B, mExiste A B → ∃ I, EsInfU (φ I) (φ A) (φ B)) : ModularO 𝒰 := by
  have := h.ax2O hc
  refine modularO_of (fun A B E I hE hI => ?_) sup_of_ax2O (fun A B hex => inf_of_ax2O hex)
  have e := modularO_of_sup_inf (h.sup_conserva hc hE) (h.inf_conserva hd hI)
  rw [h.nivel, h.nivel, h.nivel, h.nivel] at e
  omega

/-- **Ax5 en el dominio, leído en la imagen**: todo par sin cota inferior común en `𝒰` tiene debajo
`C, D` de `𝒰`, del mismo nivel, sin cota común en `𝒰` y con `δ(φC ↑ φD) = δ(φC) + 1`. -/
theorem ax5i_iff [Ax2O 𝒞] (hc : ∀ A B, ∃ E, EsSupU (φ E) (φ A) (φ B)) :
    Ax5i 𝒰 ↔ ∀ A B : 𝒰, ¬ mExiste A B → ∃ C D : 𝒰, C ≤ᵤ A ∧ D ≤ᵤ B ∧ δ C = δ D ∧
      ¬ mExiste C D ∧ MValO (φ C) (φ D) = δ (φ C) + 1 := by
  have := h.ax2O hc
  have hM : ∀ C D : 𝒰, MValO (φ C) (φ D) = MValO C D + s := fun C D => by
    obtain ⟨E, hE⟩ := sup_of_ax2O C D
    rw [MValO_of_sup hE, MValO_of_sup (h.sup_conserva hc hE), h.nivel]
  constructor
  · intro H A B hn
    obtain ⟨z, C, D, hCA, hDB, ⟨hδ, hp⟩, -⟩ := H A B hn
    have hnc : ¬ C ≅ₜ D := fun e => hn (prop22c hCA (prop14a hDB e.symm))
    obtain ⟨h1, h2⟩ := hp.resolve_left hnc
    exact ⟨C, D, hCA, hDB, hδ, h1, by rw [hM, h2, h.nivel]; ring⟩
  · intro H A B hn
    obtain ⟨C, D, hCA, hDB, hδ, h1, h2⟩ := H A B hn
    rw [hM, h.nivel] at h2
    exact ⟨δ C, C, D, hCA, hDB, ⟨hδ, Or.inr ⟨h1, by omega⟩⟩, rfl⟩

/-- Ax3.a (predecesores) leído en la imagen. -/
theorem ax3aPred_iff : Ax3aPred 𝒰 ↔
    ∀ A B : 𝒰, ∃ C : 𝒰, δ (φ C) = δ (φ B) - 1 ∧ φ C ≤ᵤ φ B ∧ ¬ φ A ≤ᵤ φ C := by
  constructor
  · intro H A B
    obtain ⟨C, h1, h2, h3⟩ := H A B
    exact ⟨C, by rw [h.nivel, h.nivel]; omega, (h.u_iff _ _).1 h2, fun e => h3 ((h.u_iff _ _).2 e)⟩
  · intro H A B
    obtain ⟨C, h1, h2, h3⟩ := H A B
    rw [h.nivel, h.nivel] at h1
    exact ⟨C, by omega, (h.u_iff _ _).2 h2, fun e => h3 ((h.u_iff _ _).1 e)⟩

/-- Ax3.b (sucesores) leído en la imagen. -/
theorem ax3bSuc_iff : Ax3bSuc 𝒰 ↔
    ∀ A B : 𝒰, ∃ D : 𝒰, δ (φ D) = δ (φ A) + 1 ∧ φ A ≤ᵤ φ D ∧ ¬ φ D ≤ᵤ φ B := by
  constructor
  · intro H A B
    obtain ⟨C, h1, h2, h3⟩ := H A B
    exact ⟨C, by rw [h.nivel, h.nivel]; omega, (h.u_iff _ _).1 h2, fun e => h3 ((h.u_iff _ _).2 e)⟩
  · intro H A B
    obtain ⟨C, h1, h2, h3⟩ := H A B
    rw [h.nivel, h.nivel] at h1
    exact ⟨C, by omega, (h.u_iff _ _).2 h2, fun e => h3 ((h.u_iff _ _).1 e)⟩

/-- **Ax1 se refleja si `φ` conserva y refleja `t` y conserva `≺`.** -/
theorem ax1 [Ax1 𝒞] (ht : ∀ A B, t A B ↔ t (φ A) (φ B)) (hp : ∀ A B, A ≺ₜ B → φ A ≺ₜ φ B) :
    Ax1 𝒰 where
  ax1 A B C hAB hC hBC hsc := by
    refine (ht _ _).2 (Ax1.ax1 (φ A) (φ B) (φ C) ?_ ?_ ((ht _ _).1 hBC) (hp _ _ hsc)) <;>
    · simp only [h.nivel A, h.nivel B, h.nivel C]; omega

/-- **Caracterización de los subconglomerados de incidencia** (Ax2, Ax4 y Ax5): el dominio los
cumple si y solo si la imagen es cerrada por `↑`, cerrada por `↓` para los pares con cota inferior
en `𝒰`, y cumple la condición de dirección. -/
theorem subconglomerado_iff [Ax2O 𝒞] [ModularO 𝒞] :
    (Ax2O 𝒰 ∧ ModularO 𝒰 ∧ Ax5i 𝒰) ↔
      (∀ A B, ∃ E, EsSupU (φ E) (φ A) (φ B)) ∧
      (∀ A B, mExiste A B → ∃ I, EsInfU (φ I) (φ A) (φ B)) ∧
      ∀ A B : 𝒰, ¬ mExiste A B → ∃ C D : 𝒰, C ≤ᵤ A ∧ D ≤ᵤ B ∧ δ C = δ D ∧ ¬ mExiste C D ∧
        MValO (φ C) (φ D) = δ (φ C) + 1 := by
  constructor
  · rintro ⟨h2, h4, h5⟩
    have hm : Mono φ := fun A B => (h.u_iff A B).1
    have hr : Refleja φ := fun A B => (h.u_iff A B).2
    have hc : ∀ A B, ∃ E, EsSupU (φ E) (φ A) (φ B) := fun A B => by
      obtain ⟨E, hE⟩ := sup_of_ax2O A B
      exact ⟨E, sup_de_refleja h5 hm h.nivel hr hE⟩
    refine ⟨hc, fun A B hex => ?_, (h.ax5i_iff hc).1 h5⟩
    obtain ⟨E, hE⟩ := sup_of_ax2O A B
    obtain ⟨I, hI⟩ := inf_of_ax2O hex
    obtain ⟨J, hJ⟩ := inf_of_ax2O (h.mExiste_imagen hex)
    have e1 := modularO_of_sup_inf hE hI
    have e2 := modularO_of_sup_inf (h.sup_conserva hc hE) hJ
    rw [h.nivel, h.nivel, h.nivel] at e2
    have hIJ : φ I ≤ᵤ J := hJ.2.2 _ (hm _ _ hI.1) (hm _ _ hI.2.1)
    have c : φ I ≅ₜ J := prop13c.1 ⟨by rw [h.nivel]; omega, hIJ⟩
    exact ⟨I, hm _ _ hI.1, hm _ _ hI.2.1, fun X h1 h2 => prop14b (hJ.2.2 X h1 h2) c.symm⟩
  · rintro ⟨hc, hd, h5⟩
    exact ⟨h.ax2O hc, h.modularO hc hd, (h.ax5i_iff hc).2 h5⟩

end Encaje

/-! ## Isomorfismos módulo `≅` -/

/-- El inverso módulo `≅`. -/
theorem Encaje.inverso {φ : 𝒰 → 𝒞} {s : ℤ} (h : Encaje φ s) (hs : CSobre φ) :
    ∃ ψ : 𝒞 → 𝒰, Encaje ψ (-s) ∧ CSobre ψ ∧ (∀ X, φ (ψ X) ≅ₜ X) ∧ ∀ A, ψ (φ A) ≅ₜ A := by
  choose ψ hψ using hs
  have k : ∀ A, ψ (φ A) ≅ₜ A := fun A => (h.cong_iff _ _).2 (hψ _)
  refine ⟨ψ, ⟨fun X Y => ?_, fun X => ?_⟩, fun A => ⟨φ A, k A⟩, hψ, k⟩
  · rw [h.u_iff]
    exact ⟨fun e => prop14b (prop14a e (hψ X).symm) (hψ Y).symm,
      fun e => prop14b (prop14a e (hψ X)) (hψ Y)⟩
  · have e1 := (hψ X).1
    rw [h.nivel] at e1
    omega

/-- Un isomorfismo módulo `≅` refleja cada uno de los axiomas Ax2, Ax3.a, Ax3.b, Ax4, Ax5. -/
theorem iso_refleja {φ : 𝒰 → 𝒞} {s : ℤ} (h : Encaje φ s) (hs : CSobre φ) [Ax2O 𝒞] :
    Ax2O 𝒰 ∧ (ModularO 𝒞 → ModularO 𝒰) ∧ (Ax5i 𝒞 → Ax5i 𝒰) ∧ (Ax3aPred 𝒞 → Ax3aPred 𝒰) ∧
      (Ax3bSuc 𝒞 → Ax3bSuc 𝒰) := by
  have hc : ∀ A B, ∃ E, EsSupU (φ E) (φ A) (φ B) := fun A B => by
    obtain ⟨S, hS⟩ := sup_of_ax2O (φ A) (φ B)
    obtain ⟨E, c⟩ := hs S
    exact ⟨E, prop14b hS.1 c.symm, prop14b hS.2.1 c.symm,
      fun X h1 h2 => prop14a (hS.2.2 X h1 h2) c.symm⟩
  have hex : ∀ A B, mExiste (φ A) (φ B) → mExiste A B := fun A B hm => by
    obtain ⟨X, hX⟩ := hm
    obtain ⟨h1, h2⟩ := mem_orbInf2.1 hX
    obtain ⟨C, c⟩ := hs X
    exact prop22c ((h.u_iff _ _).2 (prop14a h1 c.symm)) ((h.u_iff _ _).2 (prop14a h2 c.symm))
  have hd : ∀ A B, mExiste A B → ∃ I, EsInfU (φ I) (φ A) (φ B) := fun A B hm => by
    obtain ⟨S, hS⟩ := inf_of_ax2O (h.mExiste_imagen hm)
    obtain ⟨E, c⟩ := hs S
    exact ⟨E, prop14a hS.1 c.symm, prop14a hS.2.1 c.symm,
      fun X h1 h2 => prop14b (hS.2.2 X h1 h2) c.symm⟩
  refine ⟨h.ax2O hc, fun h4 => h.modularO hc hd, fun h5 => (h.ax5i_iff hc).2 ?_,
    fun h3 => h.ax3aPred_iff.2 ?_, fun h3 => h.ax3bSuc_iff.2 ?_⟩
  · intro A B hn
    obtain ⟨z, C', D', hCA, hDB, ⟨hδ, hp⟩, -⟩ := h5 (φ A) (φ B) fun k => hn (hex _ _ k)
    have hnc : ¬ C' ≅ₜ D' := fun e =>
      hn (hex _ _ (prop22c hCA (prop14a hDB e.symm)))
    obtain ⟨h1, h2⟩ := hp.resolve_left hnc
    obtain ⟨C, cC⟩ := hs C'
    obtain ⟨D, cD⟩ := hs D'
    have hP : ParaleloO (φ C) (φ D) :=
      paraleloO_cong cC.symm cD.symm ⟨hδ, Or.inr ⟨h1, h2⟩⟩
    have hnc' : ¬ φ C ≅ₜ φ D := fun e => hnc (cC.symm.trans (e.trans cD))
    obtain ⟨k1, k2⟩ := hP.2.resolve_left hnc'
    refine ⟨C, D, (h.u_iff _ _).2 (prop14a hCA cC.symm), (h.u_iff _ _).2 (prop14a hDB cD.symm), ?_,
      fun k => k1 (h.mExiste_imagen k), k2⟩
    have := hP.1
    rw [h.nivel, h.nivel] at this
    omega
  · intro A B
    obtain ⟨C', h1, h2, h3'⟩ := h3 (φ A) (φ B)
    obtain ⟨C, c⟩ := hs C'
    exact ⟨C, by rw [c.1, h1], prop14a h2 c.symm, fun e => h3' (prop14b e c)⟩
  · intro A B
    obtain ⟨C', h1, h2, h3'⟩ := h3 (φ A) (φ B)
    obtain ⟨C, c⟩ := hs C'
    exact ⟨C, by rw [c.1, h1], prop14b h2 c.symm, fun e => h3' (prop14a e c)⟩

/-- **Un isomorfismo módulo `≅` pasa Ax2, Ax3, Ax4 y Ax5 en los dos sentidos.** -/
theorem iso_axiomas {φ : 𝒰 → 𝒞} {s : ℤ} (h : Encaje φ s) (hs : CSobre φ) :
    (Ax2O 𝒰 ∧ ModularO 𝒰 ∧ Ax5i 𝒰 ∧ Ax3aPred 𝒰 ∧ Ax3bSuc 𝒰) ↔
      (Ax2O 𝒞 ∧ ModularO 𝒞 ∧ Ax5i 𝒞 ∧ Ax3aPred 𝒞 ∧ Ax3bSuc 𝒞) := by
  obtain ⟨ψ, hψ, hsψ, -, -⟩ := h.inverso hs
  constructor
  · rintro ⟨h2, h4, h5, h3a, h3b⟩
    obtain ⟨k2, k4, k5, ka, kb⟩ := iso_refleja hψ hsψ
    exact ⟨k2, k4 h4, k5 h5, ka h3a, kb h3b⟩
  · rintro ⟨h2, h4, h5, h3a, h3b⟩
    obtain ⟨k2, k4, k5, ka, kb⟩ := iso_refleja h hs
    exact ⟨k2, k4 h4, k5 h5, ka h3a, kb h3b⟩

/-- **Ax1 pasa en los dos sentidos** si `t ⟺ t'` y `φ` es sobreyectiva (sin esa
equivalencia falla: `duplicado_ax1`). -/
theorem ax1_iff {φ : 𝒰 → 𝒞} (hs : Function.Surjective φ) (ht : ∀ A B, t A B ↔ t (φ A) (φ B))
    {s : ℤ} (hn : Traslada φ s) : Ax1 𝒰 ↔ Ax1 𝒞 := by
  have hp : ∀ A B, A ≺ₜ B ↔ φ A ≺ₜ φ B := by
    intro A B
    rw [semicong_iff_sin_nivel, semicong_iff_sin_nivel, hn, hn]
    refine and_congr (by omega) ⟨fun H X hX => ?_, fun H C hC => ?_⟩
    · obtain ⟨C, rfl⟩ := hs X
      exact (ht _ _).1 (H C ((ht _ _).2 hX))
    · exact (ht _ _).2 (H _ ((ht _ _).1 hC))
  constructor
  · intro H
    refine ⟨fun X Y Z h1 h2 h3 h4 => ?_⟩
    obtain ⟨A, rfl⟩ := hs X
    obtain ⟨B, rfl⟩ := hs Y
    obtain ⟨C, rfl⟩ := hs Z
    rw [hn, hn] at h1 h2
    exact (ht _ _).1 (H.ax1 A B C (by omega) (by omega) ((ht _ _).2 h3) ((hp _ _).2 h4))
  · intro H
    refine ⟨fun A B C h1 h2 h3 h4 => ?_⟩
    exact (ht _ _).2 (H.ax1 _ _ _ (by rw [hn, hn]; omega) (by rw [hn, hn]; omega) ((ht _ _).1 h3)
      ((hp _ _).1 h4))

/-- **Corolario**: entre modelos del sistema, una relación-T que es c-función c-biyectiva es un
isomorfismo módulo `≅` (no hace falta suponer `A t B ⟺ φA t φB`). -/
theorem iso_de_T_biyectiva [Ax2O 𝒰] [ModularO 𝒰] [Ax2O 𝒞] [ModularO 𝒞] (h5 : Ax5i 𝒰)
    {φ : 𝒰 → 𝒞} (h : Incrustacion φ) (hs : CSobre φ) :
    ∃ s, Encaje φ s ∧ ∃ ψ : 𝒞 → 𝒰, Encaje ψ (-s) ∧ (∀ X, φ (ψ X) ≅ₜ X) ∧ ∀ A, ψ (φ A) ≅ₜ A := by
  obtain ⟨s, hn, hu, -⟩ := h.conserva h5
  have e : Encaje φ s := ⟨hu, hn⟩
  obtain ⟨ψ, k1, -, k2, k3⟩ := e.inverso hs
  exact ⟨s, e, ψ, k1, k2, k3⟩

/-! ## No hay cocientes propios con nivel -/

/-- **Núcleo trivial.** Una relación de equivalencia que respeta el nivel y es compatible con `↑`
no identifica objetos no congruentes. -/
theorem sin_cocientes [Ax2O 𝒞] (R : 𝒞 → 𝒞 → Prop) (hrefl : ∀ A, R A A)
    (htr : ∀ A B C, R A B → R B C → R A C) (hcg : ∀ A B, A ≅ₜ B → R A B)
    (hδ : ∀ A B, R A B → δ A = δ B) (hsup : ∀ A B C, R A B → R (A ⇧ C) (B ⇧ C)) (A B : 𝒞) :
    R A B ↔ A ≅ₜ B := by
  refine ⟨fun h => ?_, hcg A B⟩
  have h1 : R (A ⇧ B) (B ⇧ B) := hsup A B B h
  have h2 : R (A ⇧ B) B := htr _ _ _ h1 (hcg _ _ (prop29aO B))
  have h3 := hδ _ _ h2
  have c : B ≅ₜ A ⇧ B := prop13c.1 ⟨h3.symm, (prop29bO A B).2⟩
  exact prop13c.1 ⟨hδ _ _ h, prop14b (prop29bO A B).1 c.symm⟩

end Dimz.Morfismos
