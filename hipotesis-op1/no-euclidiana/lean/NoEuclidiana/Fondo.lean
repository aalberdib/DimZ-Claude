import NoEuclidiana.Generales

/-!
# Fondo ideal: definición y grupo I de Hilbert sobre un fondo

Sin axiomas nuevos: un **fondo** es solo una manera de elegir objetos del modelo.

Un fondo de nivel `n` (cualquier entero, también negativo) es un conjunto `F` de objetos tal que
* (cerrado hacia arriba) si `X ∈ F` y `X u Y`, entonces `Y ∈ F`;
* (encima del nivel) todo `X ∈ F` tiene nivel `≥ n + 1`;
* (ínfimo ideal) para `X, Y ∈ F`, `μ(X,Y) ≥ n`, donde `μ` es el ínfimo ideal de la teoría
  (`μ = d − ε`, el nivel del «corte», exista o no `m`);
* (puntos) todo `X ∈ F` tiene debajo un objeto de `F` de nivel `n + 1`.

Los objetos de `F` de nivel `n+1, n+2, n+3, n+4` son los **puntos, rectas, planos y espacios**
sobre el fondo. El fondo es **real** si hay un objeto debajo de todos los de `F` (el fondo de la
Sección de Hilbert del consolidado), e **ideal** si no lo hay: el fondo «existe» solo a través de
los objetos que tiene encima, como los puntos del infinito de la geometría proyectiva.

Resultados (sistema mínimo: Ax2, Ax4, Ax5):
* `sube_uno`: sobre un fondo, agregar un punto que no yace en `X` sube exactamente un nivel.
* `GI1`–`GI5` sobre todo fondo, real o ideal.
* `GI6`, `GI7`, `GI8` en todo espacio de dimensión 3 sobre el fondo cuya ventana es **generada**
  (definición `Generado`: ningún objeto propio de una subventana contiene todos sus puntos).
-/

set_option linter.style.show false
set_option linter.deprecated false
set_option linter.style.longLine false
set_option linter.unusedSectionVars false

namespace Dimz

open Conglomerado EstructuraConglomerado

namespace EstructuraConglomerado

variable {𝒞 : Type*} [EstructuraConglomerado 𝒞]

/-- **Fondo** de nivel `nivel`: un conjunto de objetos cerrado hacia arriba, encima del nivel,
con ínfimo ideal al menos `nivel` y con puntos debajo de cada objeto. -/
structure Fondo (𝒞 : Type*) [EstructuraConglomerado 𝒞] where
  /-- Los objetos sobre el fondo. -/
  sobre : Set 𝒞
  /-- El nivel del fondo. -/
  nivel : ℤ
  arriba : ∀ {X Y : 𝒞}, X ∈ sobre → X ≤ᵤ Y → Y ∈ sobre
  encima : ∀ {X : 𝒞}, X ∈ sobre → nivel + 1 ≤ δ X
  mu_ge : ∀ {X Y : 𝒞}, X ∈ sobre → Y ∈ sobre → nivel ≤ infimoIdeal X Y
  punto_bajo : ∀ {X : 𝒞}, X ∈ sobre → ∃ p ∈ sobre, δ p = nivel + 1 ∧ p ≤ᵤ X

namespace Fondo

variable (F : Fondo 𝒞)

/-- El fondo es **real** si algún objeto está debajo de todo lo que hay sobre él. -/
def Real : Prop := ∃ o : 𝒞, ∀ X ∈ F.sobre, o ≤ᵤ X

/-- El fondo es **ideal** si ningún objeto está debajo de todo lo que hay sobre él. -/
def Ideal : Prop := ¬ F.Real

def Punto (p : 𝒞) : Prop := p ∈ F.sobre ∧ δ p = F.nivel + 1
def Recta (r : 𝒞) : Prop := r ∈ F.sobre ∧ δ r = F.nivel + 2
def Plano (π : 𝒞) : Prop := π ∈ F.sobre ∧ δ π = F.nivel + 3
def Espacio3 (Ω : 𝒞) : Prop := Ω ∈ F.sobre ∧ δ Ω = F.nivel + 4

/-- La ventana `[F, Ω]` es **generada**: en toda subventana `[F, X]` (con `X u Ω`), ningún
objeto propio `Y` contiene a todos los puntos de `X`. -/
def Generado (Ω : 𝒞) : Prop :=
  ∀ X Y : 𝒞, X ∈ F.sobre → Y ∈ F.sobre → X ≤ᵤ Ω → Y ≤ᵤ X → ¬ Y ≅ₜ X →
    ∃ q, F.Punto q ∧ q ≤ᵤ X ∧ ¬ q ≤ᵤ Y

variable [Ax2O 𝒞] [ModularO 𝒞] [AxDireccion 𝒞]

variable {F}

/-- **Clave**: sobre un fondo, un punto que no yace en `X` sube a `X` exactamente un nivel. -/
theorem sube_uno {X p : 𝒞} (hX : X ∈ F.sobre) (hp : F.Punto p) (hn : ¬ p ≤ᵤ X) :
    δ (X ⇧ p) = δ X + 1 := by
  have hf := MValO_formula_mu X p
  have hmu := F.mu_ge hX hp.1
  obtain ⟨hs, hXs, hps⟩ := arriba_specO X p
  have hge : δ X ≤ δ (X ⇧ p) := hXs.1
  rcases lt_or_eq_of_le hge with h | h
  · rw [hs] at h ⊢; rw [hf, hp.2] at h ⊢; omega
  · exfalso
    exact hn (prop14b hps (cong_de_u_nivel hXs h).symm)

theorem sup_mem {X p : 𝒞} (hX : X ∈ F.sobre) : X ⇧ p ∈ F.sobre :=
  F.arriba hX (arriba_specO X p).2.1

/-- Dos puntos distintos: ninguno yace en el otro. -/
theorem no_yace {p q : 𝒞} (hp : F.Punto p) (hq : F.Punto q) (hne : ¬ p ≅ₜ q) : ¬ q ≤ᵤ p :=
  fun h => hne (cong_de_u_nivel h (by rw [hp.2, hq.2])).symm

/-- **GI1**: dos puntos distintos determinan la recta `p ⇧ q`. -/
theorem GI1 {p q : 𝒞} (hp : F.Punto p) (hq : F.Punto q) (hne : ¬ p ≅ₜ q) :
    F.Recta (p ⇧ q) ∧ p ≤ᵤ p ⇧ q ∧ q ≤ᵤ p ⇧ q := by
  refine ⟨⟨sup_mem hp.1, ?_⟩, (arriba_specO p q).2⟩
  rw [sube_uno hp.1 hq (no_yace hp hq hne), hp.2]; ring

/-- **GI2**: toda recta que contiene a dos puntos distintos es `p ⇧ q`. -/
theorem GI2 {p q r : 𝒞} (hp : F.Punto p) (hq : F.Punto q) (hne : ¬ p ≅ₜ q) (hr : F.Recta r)
    (hpr : p ≤ᵤ r) (hqr : q ≤ᵤ r) : r ≅ₜ p ⇧ q :=
  (cong_de_u_nivel (prop34aO hpr hqr) (by rw [(GI1 hp hq hne).1.2, hr.2])).symm

/-- **GI3**: tres puntos no colineales (`s` fuera de la recta `p ⇧ q`) determinan un plano. -/
theorem GI3 {p q s : 𝒞} (hp : F.Punto p) (hq : F.Punto q) (hs : F.Punto s) (hne : ¬ p ≅ₜ q)
    (hnc : ¬ s ≤ᵤ p ⇧ q) :
    F.Plano ((p ⇧ q) ⇧ s) ∧ p ≤ᵤ (p ⇧ q) ⇧ s ∧ q ≤ᵤ (p ⇧ q) ⇧ s ∧ s ≤ᵤ (p ⇧ q) ⇧ s := by
  have h1 := GI1 hp hq hne
  obtain ⟨-, hr, hs'⟩ := arriba_specO (p ⇧ q) s
  refine ⟨⟨sup_mem h1.1.1, ?_⟩, prop15c h1.2.1 hr, prop15c h1.2.2 hr, hs'⟩
  rw [sube_uno h1.1.1 hs hnc, h1.1.2]; ring

/-- **GI4**: todo plano que contiene a tres puntos no colineales es `(p ⇧ q) ⇧ s`. -/
theorem GI4 {p q s π : 𝒞} (hp : F.Punto p) (hq : F.Punto q) (hs : F.Punto s) (hne : ¬ p ≅ₜ q)
    (hnc : ¬ s ≤ᵤ p ⇧ q) (hπ : F.Plano π) (h1 : p ≤ᵤ π) (h2 : q ≤ᵤ π) (h3 : s ≤ᵤ π) :
    π ≅ₜ (p ⇧ q) ⇧ s :=
  (cong_de_u_nivel (prop34aO (prop34aO h1 h2) h3)
    (by rw [(GI3 hp hq hs hne hnc).1.2, hπ.2])).symm

/-- **GI5**: si dos puntos distintos de una recta yacen en un plano, la recta yace en el plano. -/
theorem GI5 {p q r π : 𝒞} (hp : F.Punto p) (hq : F.Punto q) (hne : ¬ p ≅ₜ q) (hr : F.Recta r)
    (hpr : p ≤ᵤ r) (hqr : q ≤ᵤ r) (hpπ : p ≤ᵤ π) (hqπ : q ≤ᵤ π) : r ≤ᵤ π :=
  prop15c (prop13b (GI2 hp hq hne hr hpr hqr)) (prop34aO hpπ hqπ)

/-- Dos objetos distintos del mismo nivel suben al menos un nivel. -/
theorem M_gt {A B : 𝒞} (hδ : δ A = δ B) (hne : ¬ A ≅ₜ B) : δ A < MValO A B := by
  obtain ⟨hs, hA, hB⟩ := arriba_specO A B
  rcases lt_or_eq_of_le hA.1 with h | h
  · rwa [hs] at h
  · exfalso
    exact hne ((cong_de_u_nivel hA h).trans (cong_de_u_nivel hB (by rw [← hδ, h])).symm)

/-- **GI7 (recta)**: en un espacio generado, toda recta tiene dos puntos distintos. -/
theorem GI7_recta {Ω r : 𝒞} (hg : F.Generado Ω) (hr : F.Recta r) (hrΩ : r ≤ᵤ Ω) :
    ∃ p q, F.Punto p ∧ F.Punto q ∧ p ≤ᵤ r ∧ q ≤ᵤ r ∧ ¬ p ≅ₜ q := by
  obtain ⟨p, hpF, hpδ, hpr⟩ := F.punto_bajo hr.1
  obtain ⟨q, hq, hqr, hqp⟩ := hg r p hr.1 hpF hrΩ hpr
    (fun h => by have := h.1; rw [hpδ, hr.2] at this; omega)
  exact ⟨p, q, ⟨hpF, hpδ⟩, hq, hpr, hqr, fun h => hqp (prop13b h.symm)⟩

/-- **GI7 (plano)**: en un espacio generado, todo plano tiene tres puntos no colineales. -/
theorem GI7_plano {Ω π : 𝒞} (hg : F.Generado Ω) (hπ : F.Plano π) (hπΩ : π ≤ᵤ Ω) :
    ∃ p q s, F.Punto p ∧ F.Punto q ∧ F.Punto s ∧ p ≤ᵤ π ∧ q ≤ᵤ π ∧ s ≤ᵤ π ∧
      ¬ p ≅ₜ q ∧ ¬ s ≤ᵤ p ⇧ q := by
  obtain ⟨p, hpF, hpδ, hpπ⟩ := F.punto_bajo hπ.1
  obtain ⟨q, hq, hqπ, hqp⟩ := hg π p hπ.1 hpF hπΩ hpπ
    (fun h => by have := h.1; rw [hpδ, hπ.2] at this; omega)
  have hne : ¬ p ≅ₜ q := fun h => hqp (prop13b h.symm)
  have h1 := GI1 ⟨hpF, hpδ⟩ hq hne
  obtain ⟨s, hs, hsπ, hsr⟩ := hg π (p ⇧ q) hπ.1 h1.1.1 hπΩ (prop34aO hpπ hqπ)
    (fun h => by have := h.1; rw [h1.1.2, hπ.2] at this; omega)
  exact ⟨p, q, s, ⟨hpF, hpδ⟩, hq, hs, hpπ, hqπ, hsπ, hne, hsr⟩

/-- **GI8**: un espacio generado de dimensión 3 tiene cuatro puntos no coplanares. -/
theorem GI8 {Ω : 𝒞} (hg : F.Generado Ω) (hΩ : F.Espacio3 Ω) :
    ∃ p q s w, F.Punto p ∧ F.Punto q ∧ F.Punto s ∧ F.Punto w ∧
      p ≤ᵤ Ω ∧ q ≤ᵤ Ω ∧ s ≤ᵤ Ω ∧ w ≤ᵤ Ω ∧
      ¬ p ≅ₜ q ∧ ¬ s ≤ᵤ p ⇧ q ∧ ¬ w ≤ᵤ (p ⇧ q) ⇧ s := by
  obtain ⟨p, hpF, hpδ, hpΩ⟩ := F.punto_bajo hΩ.1
  obtain ⟨q, hq, hqΩ, hqp⟩ := hg Ω p hΩ.1 hpF (prop15a Ω) hpΩ
    (fun h => by have := h.1; rw [hpδ, hΩ.2] at this; omega)
  have hne : ¬ p ≅ₜ q := fun h => hqp (prop13b h.symm)
  have h1 := GI1 ⟨hpF, hpδ⟩ hq hne
  obtain ⟨s, hs, hsΩ, hsr⟩ := hg Ω (p ⇧ q) hΩ.1 h1.1.1 (prop15a Ω) (prop34aO hpΩ hqΩ)
    (fun h => by have := h.1; rw [h1.1.2, hΩ.2] at this; omega)
  have h3 := GI3 ⟨hpF, hpδ⟩ hq hs hne hsr
  obtain ⟨w, hw, hwΩ, hwπ⟩ := hg Ω ((p ⇧ q) ⇧ s) hΩ.1 h3.1.1 (prop15a Ω)
    (prop34aO (prop34aO hpΩ hqΩ) hsΩ)
    (fun h => by have := h.1; rw [h3.1.2, hΩ.2] at this; omega)
  exact ⟨p, q, s, w, ⟨hpF, hpδ⟩, hq, hs, hw, hpΩ, hqΩ, hsΩ, hwΩ, hne, hsr, hwπ⟩

/-- **GI6**: en un espacio generado de dimensión 3, dos planos distintos con un punto común
tienen otro punto común. -/
theorem GI6 {Ω π σ p : 𝒞} (hg : F.Generado Ω) (hΩ : F.Espacio3 Ω) (hπ : F.Plano π)
    (hσ : F.Plano σ) (hπΩ : π ≤ᵤ Ω) (hσΩ : σ ≤ᵤ Ω) (hne : ¬ π ≅ₜ σ) (hp : F.Punto p)
    (hpπ : p ≤ᵤ π) (hpσ : p ≤ᵤ σ) :
    ∃ q, F.Punto q ∧ q ≤ᵤ π ∧ q ≤ᵤ σ ∧ ¬ q ≅ₜ p := by
  have hm : mExiste π σ := prop22cO hpπ hpσ
  have hle : MValO π σ ≤ δ Ω := MValO_le hπΩ hσΩ
  have hgt := M_gt (by rw [hπ.2, hσ.2]) hne
  have hmod := ModularO.modular π σ hm
  obtain ⟨D, hD, hDπ, hDσ, hinc⟩ := ax2a_cotaO hm
  have hδD : δ D = F.nivel + 2 := by rw [hΩ.2] at hle; rw [hπ.2] at hgt; rw [hπ.2, hσ.2] at hmod; omega
  have hpD : p ≤ᵤ D :=
    (hinc (δ p) (by rw [hp.2, hπ.2, hσ.2]; omega) (mem_uInf2.2 ⟨rfl, hpπ, hpσ⟩)).2
  have hDF : D ∈ F.sobre := F.arriba hp.1 hpD
  obtain ⟨q, hq, hqD, hqp⟩ := hg D p hDF hp.1 (prop15c hDπ hπΩ) hpD
    (fun h => by have := h.1; rw [hp.2, hδD] at this; omega)
  exact ⟨q, hq, prop15c hqD hDπ, prop15c hqD hDσ, fun h => hqp (prop13b h)⟩

/-- **Existencia de Playfair sobre el fondo**: por un punto de un plano, fuera de una recta del
plano, pasa una recta del plano paralela por dirección a ella. -/
def PlayfairExiste (F : Fondo 𝒞) : Prop :=
  ∀ π ℓ P : 𝒞, F.Plano π → F.Recta ℓ → F.Punto P → ℓ ≤ᵤ π → P ≤ᵤ π → ¬ P ≤ᵤ ℓ →
    ∃ ℓ', F.Recta ℓ' ∧ P ≤ᵤ ℓ' ∧ ℓ' ≤ᵤ π ∧ ParaleloDir ℓ' ℓ

/-- **Sobre un fondo real no hay paralelas**: si un objeto está debajo de todo el fondo, por un
punto fuera de una recta no pasa ninguna paralela por dirección a ella. -/
theorem real_sin_paralelas (hR : F.Real) {P ℓ ℓ' : 𝒞} (hP : F.Punto P) (hℓ : F.Recta ℓ)
    (hPℓ : ¬ P ≤ᵤ ℓ) (hPℓ' : P ≤ᵤ ℓ') : ¬ ParaleloDir ℓ' ℓ := by
  obtain ⟨o, ho⟩ := hR
  exact fun hd => hPℓ (playfair_existencia_falla_sobre_fondo (ho P hP.1) (ho ℓ hℓ.1) hPℓ' hd)

end Fondo

end EstructuraConglomerado

end Dimz
