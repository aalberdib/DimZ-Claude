import NoEuclidiana.Fondo

/-!
# Fondos descritos por sus puntos (todo modelo, todo nivel)

Sin axiomas nuevos y sin modelo ambiente. Un fondo de nivel `n` (cualquier `n ∈ ℤ`) queda
determinado por sus **puntos**, y las familias de puntos que dan fondos se reconocen con la sola
relación `u` y el nivel:

* `Alineables n p q`: `p` y `q` están debajo de un mismo objeto de nivel `≤ n + 2`.
* `alineables_iff_mu`: para objetos de nivel `n + 1`, eso equivale a `μ(p, q) ≥ n` (condición F3).
* `FamiliaPuntos`: objetos de nivel `n + 1` alineables dos a dos; `FamiliaPuntos.fondo` es el
  conjunto de los objetos que tienen debajo un punto de la familia, y es un fondo.
* `fondo_de_sus_puntos`: todo fondo es el fondo generado por sus puntos.
* `puntos_del_fondo`: los puntos del fondo generado son los congruentes con los de la familia.
* `ideal_iff`: el fondo generado es ideal si y solo si ningún objeto está debajo de todos los
  puntos de la familia.
* `fondoDe`: el fondo real de un objeto `o` (los objetos encima de `o` y de nivel mayor) es un
  fondo, y es real (formaliza el ejemplo del fondo real del consolidado).
* `NoDegenerado`: hay tres puntos no alineados. `degenerado_de_recta`: si todos los puntos están
  en una recta, el fondo es degenerado.
-/

set_option linter.style.show false
set_option linter.deprecated false
set_option linter.style.longLine false
set_option linter.unusedSectionVars false

namespace Dimz

open Conglomerado EstructuraConglomerado

namespace EstructuraConglomerado

variable {𝒞 : Type*} [EstructuraConglomerado 𝒞]

/-- `p` y `q` son **alineables sobre el nivel `n`**: hay un objeto de nivel `≤ n + 2` encima de
los dos. -/
def Alineables (n : ℤ) (p q : 𝒞) : Prop := ∃ L : 𝒞, p ≤ᵤ L ∧ q ≤ᵤ L ∧ δ L ≤ n + 2

theorem alineables_symm {n : ℤ} {p q : 𝒞} (h : Alineables n p q) : Alineables n q p := by
  obtain ⟨L, h1, h2, h3⟩ := h
  exact ⟨L, h2, h1, h3⟩

/-- Simetría del ínfimo ideal. -/
theorem infimoIdeal_comm' (A B : 𝒞) : infimoIdeal A B = infimoIdeal B A := by
  unfold infimoIdeal
  rw [dComun_comm]
  by_cases h : mExiste A B
  · rw [if_pos h, if_pos ((obs4_10O A B).1.1 h)]
  · rw [if_neg h, if_neg (fun h' => h ((obs4_10O B A).1.1 h'))]

/-- Monotonía del ínfimo ideal en los dos lugares (Ax5). -/
theorem infimoIdeal_mono2 [AxDireccion 𝒞] {A A' B B' : 𝒞} (hA : A ≤ᵤ A') (hB : B ≤ᵤ B') :
    infimoIdeal A B ≤ infimoIdeal A' B' := by
  have h1 := infimoIdeal_mono (B := B) hA
  have h2 := infimoIdeal_mono (B := A') hB
  rw [infimoIdeal_comm' B A', infimoIdeal_comm' B' A'] at h2
  omega

variable [Ax2O 𝒞] [ModularO 𝒞] [AxDireccion 𝒞]

/-- **Alineables = F3 para puntos**: para objetos de nivel `n + 1`, estar debajo de un objeto de
nivel `≤ n + 2` equivale a `μ(p, q) ≥ n`. -/
theorem alineables_iff_mu {n : ℤ} {p q : 𝒞} (hp : δ p = n + 1) (hq : δ q = n + 1) :
    Alineables n p q ↔ n ≤ infimoIdeal p q := by
  have hf := MValO_formula_mu p q
  constructor
  · rintro ⟨L, hpL, hqL, hL⟩
    have := MValO_le hpL hqL
    omega
  · intro h
    obtain ⟨hs, hpS, hqS⟩ := arriba_specO p q
    exact ⟨p ⇧ q, hpS, hqS, by omega⟩

/-- **Familia de puntos sobre el nivel `n`**: objetos de nivel `n + 1`, alineables dos a dos. -/
structure FamiliaPuntos (𝒞 : Type*) [EstructuraConglomerado 𝒞] where
  /-- Los puntos. -/
  pts : Set 𝒞
  /-- El nivel del fondo. -/
  nivel : ℤ
  nivel_pts : ∀ {p : 𝒞}, p ∈ pts → δ p = nivel + 1
  alin : ∀ {p q : 𝒞}, p ∈ pts → q ∈ pts → Alineables nivel p q

namespace FamiliaPuntos

/-- **El fondo generado por una familia de puntos**: los objetos que tienen debajo un punto de la
familia. -/
def fondo (P : FamiliaPuntos 𝒞) : Fondo 𝒞 where
  sobre := {X | ∃ p ∈ P.pts, p ≤ᵤ X}
  nivel := P.nivel
  arriba := by
    rintro X Y ⟨p, hp, hpX⟩ hXY
    exact ⟨p, hp, prop15c hpX hXY⟩
  encima := by
    rintro X ⟨p, hp, hpX⟩
    have := hpX.1
    rw [P.nivel_pts hp] at this
    exact this
  mu_ge := by
    rintro X Y ⟨p, hp, hpX⟩ ⟨q, hq, hqY⟩
    have h := (alineables_iff_mu (P.nivel_pts hp) (P.nivel_pts hq)).1 (P.alin hp hq)
    exact h.trans (infimoIdeal_mono2 hpX hqY)
  punto_bajo := by
    rintro X ⟨p, hp, hpX⟩
    exact ⟨p, ⟨p, hp, prop15a p⟩, P.nivel_pts hp, hpX⟩

theorem mem_fondo (P : FamiliaPuntos 𝒞) {X : 𝒞} : X ∈ P.fondo.sobre ↔ ∃ p ∈ P.pts, p ≤ᵤ X :=
  Iff.rfl

/-- Los puntos del fondo generado son exactamente los objetos congruentes con algún punto de la
familia. -/
theorem puntos_del_fondo (P : FamiliaPuntos 𝒞) {s : 𝒞} :
    P.fondo.Punto s ↔ ∃ p ∈ P.pts, p ≅ₜ s := by
  constructor
  · rintro ⟨⟨p, hp, hps⟩, hs⟩
    exact ⟨p, hp, cong_de_u_nivel hps (by rw [P.nivel_pts hp, hs]; rfl)⟩
  · rintro ⟨p, hp, hps⟩
    have h1 := (prop13b hps).1
    have h2 := (prop13b hps.symm).1
    refine ⟨⟨p, hp, prop13b hps⟩, ?_⟩
    show δ s = P.nivel + 1
    rw [← P.nivel_pts hp]; omega

/-- **Real o ideal se decide en los puntos**: el fondo generado es ideal si y solo si ningún
objeto está debajo de todos los puntos de la familia. -/
theorem ideal_iff (P : FamiliaPuntos 𝒞) :
    P.fondo.Ideal ↔ ¬ ∃ o : 𝒞, ∀ p ∈ P.pts, o ≤ᵤ p := by
  unfold Fondo.Ideal Fondo.Real
  constructor
  · rintro h ⟨o, ho⟩
    exact h ⟨o, fun X ⟨p, hp, hpX⟩ => prop15c (ho p hp) hpX⟩
  · rintro h ⟨o, ho⟩
    exact h ⟨o, fun p hp => ho p ⟨p, hp, prop15a p⟩⟩

end FamiliaPuntos

namespace Fondo

/-- Los puntos de un fondo forman una familia de puntos. -/
def puntos (F : Fondo 𝒞) : FamiliaPuntos 𝒞 where
  pts := {p | F.Punto p}
  nivel := F.nivel
  nivel_pts := fun hp => hp.2
  alin := fun hp hq => (alineables_iff_mu hp.2 hq.2).2 (F.mu_ge hp.1 hq.1)

/-- **Todo fondo es el fondo generado por sus puntos**: un objeto está sobre el fondo si y solo
si tiene debajo uno de sus puntos. -/
theorem fondo_de_sus_puntos (F : Fondo 𝒞) : F.puntos.fondo.sobre = F.sobre := by
  ext X
  constructor
  · rintro ⟨p, hp, hpX⟩
    exact F.arriba hp.1 hpX
  · intro hX
    obtain ⟨p, hpF, hpδ, hpX⟩ := F.punto_bajo hX
    exact ⟨p, ⟨hpF, hpδ⟩, hpX⟩

/-- **Descripción interna de los fondos**: un conjunto `F` con nivel `n` es un fondo si y solo si
es el conjunto de objetos que tienen debajo algún objeto de una familia de objetos de nivel
`n + 1` alineables dos a dos. -/
theorem fondo_iff (sobre : Set 𝒞) (n : ℤ) :
    (∃ F : Fondo 𝒞, F.sobre = sobre ∧ F.nivel = n) ↔
      ∃ P : FamiliaPuntos 𝒞, P.nivel = n ∧ P.fondo.sobre = sobre := by
  constructor
  · rintro ⟨F, rfl, rfl⟩
    exact ⟨F.puntos, rfl, fondo_de_sus_puntos F⟩
  · rintro ⟨P, rfl, rfl⟩
    exact ⟨P.fondo, rfl, rfl⟩

/-- El fondo es **ideal** si y solo si ningún objeto está debajo de todos sus puntos. -/
theorem ideal_iff_puntos (F : Fondo 𝒞) : F.Ideal ↔ ¬ ∃ o : 𝒞, ∀ p, F.Punto p → o ≤ᵤ p := by
  have h := F.puntos.ideal_iff
  have e : F.puntos.fondo.Ideal ↔ F.Ideal := by
    unfold Fondo.Ideal Fondo.Real
    rw [fondo_de_sus_puntos F]
  rw [← e, h]
  rfl

/-- El fondo es **no degenerado** si tiene tres puntos no alineados. -/
def NoDegenerado (F : Fondo 𝒞) : Prop :=
  ∃ p q r : 𝒞, F.Punto p ∧ F.Punto q ∧ F.Punto r ∧ ¬ p ≅ₜ q ∧ ¬ r ≤ᵤ p ⇧ q

/-- Si todos los puntos del fondo están debajo de una misma recta, el fondo es degenerado. -/
theorem degenerado_de_recta (F : Fondo 𝒞) {L : 𝒞} (hL : F.Recta L)
    (h : ∀ p, F.Punto p → p ≤ᵤ L) : ¬ F.NoDegenerado := by
  rintro ⟨p, q, r, hp, hq, hr, hne, hnc⟩
  have h1 := GI1 hp hq hne
  have hle : p ⇧ q ≤ᵤ L := prop34aO (h p hp) (h q hq)
  have hc : p ⇧ q ≅ₜ L := cong_de_u_nivel hle (by rw [h1.1.2, hL.2])
  exact hnc (prop14b (h r hr) hc.symm)

end Fondo


/-! ## El triángulo y el fondo máximo -/

/-- Los objetos de nivel `n + 1` alineables con `p`, `q` y `r`. Solo usa `u` y el nivel. -/
def ptsTri (n : ℤ) (p q r : 𝒞) : Set 𝒞 :=
  {s | δ s = n + 1 ∧ Alineables n s p ∧ Alineables n s q ∧ Alineables n s r}

/-- **Propiedad del triángulo**: si `p, q, r` son de nivel `n + 1`, alineables dos a dos y no
alineados, los objetos alineables con los tres son alineables entre sí. Vale en toda la familia
`LinΩ` (`Sato.trianguloCerrado_omega`); en general es una pregunta abierta. -/
def TrianguloCerrado (𝒞 : Type*) [EstructuraConglomerado 𝒞] [Ax2O 𝒞] : Prop :=
  ∀ (n : ℤ) (p q r : 𝒞), δ p = n + 1 → δ q = n + 1 → δ r = n + 1 → ¬ p ≅ₜ q → ¬ r ≤ᵤ p ⇧ q →
    Alineables n p q → Alineables n p r → Alineables n q r →
      ∀ s ∈ ptsTri n p q r, ∀ s' ∈ ptsTri n p q r, Alineables n s s'

/-- Con la propiedad del triángulo, los objetos alineables con un triángulo forman una familia
de puntos. -/
def familiaTri (hT : TrianguloCerrado 𝒞) {n : ℤ} {p q r : 𝒞} (dp : δ p = n + 1)
    (dq : δ q = n + 1) (dr : δ r = n + 1) (hpq : ¬ p ≅ₜ q) (hnc : ¬ r ≤ᵤ p ⇧ q)
    (apq : Alineables n p q) (apr : Alineables n p r) (aqr : Alineables n q r) :
    FamiliaPuntos 𝒞 where
  pts := ptsTri n p q r
  nivel := n
  nivel_pts := fun hs => hs.1
  alin := fun hs hs' => hT n p q r dp dq dr hpq hnc apq apr aqr _ hs _ hs'

namespace Fondo

/-- Los puntos de un fondo son alineables con todo punto del fondo. -/
theorem alin_de_fondo (F : Fondo 𝒞) {s p : 𝒞} (hs : F.Punto s) (hp : F.Punto p) :
    Alineables F.nivel s p := F.puntos.alin hs hp

/-- **El fondo máximo**: con la propiedad del triángulo, todo fondo `G` del mismo nivel que
contiene a un fondo no degenerado `F` está dentro del fondo generado por un triángulo de `F`. -/
theorem maximo (hT : TrianguloCerrado 𝒞) (F : Fondo 𝒞) {p q r : 𝒞} (hp : F.Punto p)
    (hq : F.Punto q) (hr : F.Punto r) (hpq : ¬ p ≅ₜ q) (hnc : ¬ r ≤ᵤ p ⇧ q) (G : Fondo 𝒞)
    (hG : G.nivel = F.nivel) (hFG : F.sobre ⊆ G.sobre) :
    G.sobre ⊆ (familiaTri hT hp.2 hq.2 hr.2 hpq hnc (F.alin_de_fondo hp hq)
      (F.alin_de_fondo hp hr) (F.alin_de_fondo hq hr)).fondo.sobre := by
  intro X hX
  obtain ⟨s, hsG, hsδ, hsX⟩ := G.punto_bajo hX
  have hs : G.Punto s := ⟨hsG, hsδ⟩
  have lift : ∀ {t : 𝒞}, F.Punto t → G.Punto t := fun ht => ⟨hFG ht.1, by rw [ht.2, hG]⟩
  refine ⟨s, ⟨by rw [hsδ, hG], ?_, ?_, ?_⟩, hsX⟩
  · exact hG ▸ G.alin_de_fondo hs (lift hp)
  · exact hG ▸ G.alin_de_fondo hs (lift hq)
  · exact hG ▸ G.alin_de_fondo hs (lift hr)

/-- Todo fondo no degenerado está dentro del fondo de cualquiera de sus triángulos. -/
theorem sub_tri (hT : TrianguloCerrado 𝒞) (F : Fondo 𝒞) {p q r : 𝒞} (hp : F.Punto p)
    (hq : F.Punto q) (hr : F.Punto r) (hpq : ¬ p ≅ₜ q) (hnc : ¬ r ≤ᵤ p ⇧ q) :
    F.sobre ⊆ (familiaTri hT hp.2 hq.2 hr.2 hpq hnc (F.alin_de_fondo hp hq)
      (F.alin_de_fondo hp hr) (F.alin_de_fondo hq hr)).fondo.sobre :=
  F.maximo hT hp hq hr hpq hnc F rfl subset_rfl

/-- **El fondo máximo no depende del triángulo**: dos triángulos de un mismo fondo generan el
mismo fondo. -/
theorem tri_unico (hT : TrianguloCerrado 𝒞) (F : Fondo 𝒞) {p q r p' q' r' : 𝒞}
    (hp : F.Punto p) (hq : F.Punto q) (hr : F.Punto r) (hpq : ¬ p ≅ₜ q) (hnc : ¬ r ≤ᵤ p ⇧ q)
    (hp' : F.Punto p') (hq' : F.Punto q') (hr' : F.Punto r') (hpq' : ¬ p' ≅ₜ q')
    (hnc' : ¬ r' ≤ᵤ p' ⇧ q') :
    (familiaTri hT hp.2 hq.2 hr.2 hpq hnc (F.alin_de_fondo hp hq)
      (F.alin_de_fondo hp hr) (F.alin_de_fondo hq hr)).fondo.sobre =
    (familiaTri hT hp'.2 hq'.2 hr'.2 hpq' hnc' (F.alin_de_fondo hp' hq')
      (F.alin_de_fondo hp' hr') (F.alin_de_fondo hq' hr')).fondo.sobre := by
  apply le_antisymm
  · exact F.maximo hT hp' hq' hr' hpq' hnc' _ rfl (F.sub_tri hT hp hq hr hpq hnc)
  · exact F.maximo hT hp hq hr hpq hnc _ rfl (F.sub_tri hT hp' hq' hr' hpq' hnc')

end Fondo

/-! ## El fondo real de un objeto -/

/-- Entre `o` y un objeto `X` de nivel mayor hay un objeto un nivel encima de `o`. -/
theorem punto_entre {o X : 𝒞} (h : o ≤ᵤ X) (hlt : δ o < δ X) :
    ∃ p, o ≤ᵤ p ∧ δ p = δ o + 1 ∧ p ≤ᵤ X := by
  obtain ⟨hle, D, hD, hDo, hDX, hDt⟩ := h
  have hp : δ (D (δ o + 1)) = δ o + 1 := hD _ (by omega) (by omega)
  have ht : t (D (δ o)) (D (δ o + 1)) := hDt _ le_rfl hlt
  refine ⟨D (δ o + 1), prop15c (prop13b hDo.symm) (prop13a ht), hp, ?_⟩
  refine ⟨by rw [hp]; omega, D, ?_, ?_, hDX, ?_⟩
  · intro i hi hi'
    exact hD i (by rw [hp] at hi; omega) hi'
  · rw [hp]; exact cong_refl _
  · intro i hi hi'
    exact hDt i (by rw [hp] at hi; omega) hi'

/-- Los puntos encima de un objeto `o`. -/
def familiaDe (o : 𝒞) : FamiliaPuntos 𝒞 where
  pts := {p | o ≤ᵤ p ∧ δ p = δ o + 1}
  nivel := δ o
  nivel_pts := fun hp => hp.2
  alin := by
    rintro p q ⟨hop, hp⟩ ⟨hoq, hq⟩
    refine (alineables_iff_mu hp hq).2 ?_
    obtain ⟨hm, hle⟩ := le_mValO hop hoq
    rw [infimoIdeal_de_m hm]
    exact hle

/-- **El fondo real de `o`**: los objetos encima de `o` y de nivel mayor que `δ o`. -/
def fondoDe (o : 𝒞) : Fondo 𝒞 := (familiaDe o).fondo

theorem mem_fondoDe {o X : 𝒞} : X ∈ (fondoDe o).sobre ↔ o ≤ᵤ X ∧ δ o < δ X := by
  constructor
  · rintro ⟨p, ⟨hop, hp⟩, hpX⟩
    exact ⟨prop15c hop hpX, by have := hpX.1; omega⟩
  · rintro ⟨hoX, hlt⟩
    obtain ⟨p, hop, hp, hpX⟩ := punto_entre hoX hlt
    exact ⟨p, ⟨hop, hp⟩, hpX⟩

theorem fondoDe_nivel (o : 𝒞) : (fondoDe o).nivel = δ o := rfl

/-- El fondo de un objeto es real. -/
theorem fondoDe_real (o : 𝒞) : (fondoDe o).Real :=
  ⟨o, fun _ hX => (mem_fondoDe.1 hX).1⟩

end EstructuraConglomerado

end Dimz
