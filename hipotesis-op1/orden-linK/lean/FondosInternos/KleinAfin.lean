import FondosInternos.Haz

/-!
# El subespacio oculto en Klein y en la región afín

* Klein (`a ≤ 0`): el fondo ideal `F_a` es no degenerado (`fondoKlein_noDegenerado`); el
  subespacio oculto de dos puntos distintos cualesquiera es la cola `S_a` (`klein_oculto`); y
  `F_a` es exactamente el fondo generado por los objetos alineables con tres puntos no alineados
  cualesquiera de `F_a` (`klein_triangulo`). Con `a = −5` los puntos tienen nivel `−4`.
* Región afín `Ω = {f : f(0) ≠ 0}`: un fondo no degenerado es ideal si y solo si su subespacio
  oculto está dentro del hiperplano `f(0) = 0` (`afin_ideal_iff`): los fondos ideales del
  afín son los «del infinito».
-/

set_option linter.style.show false
set_option linter.deprecated false
set_option linter.style.longLine false
set_option linter.unusedSectionVars false

namespace Dimz

namespace Sato

open Finsupp Module Conglomerado EstructuraConglomerado

/-! ## Klein -/

/-- `F_a` es no degenerado: tiene tres puntos no alineados (de hecho cuatro no coplanares). -/
theorem fondoKlein_noDegenerado {a : ℤ} (ha : a ≤ 0) : (fondoKlein ha).NoDegenerado := by
  obtain ⟨Ω, hΩ⟩ := espacio_klein ha
  obtain ⟨p, q, s, -, hp, hq, hs, -, -, -, -, -, hpq, hsr, -⟩ :=
    Fondo.GI8 (fondoKlein_generado ha Ω) hΩ
  exact ⟨p, q, s, hp, hq, hs, hpq, hsr⟩

/-- **El subespacio oculto de `F_a` es la cola `S_a`**: dos puntos distintos cualesquiera de
`F_a` se cortan exactamente en `S_a`. -/
theorem klein_oculto {a : ℤ} (ha : a ≤ 0) {p q : Klein} (hp : (fondoKlein ha).Punto p)
    (hq : (fondoKlein ha).Punto q) (hpq : ¬ p ≅ₜ q) : p.1 ⊓ q.1 = S ℚ a := by
  have hne : p.1 ≠ q.1 := fun h => hpq (cong_lin.2 h)
  have := inf_le_n p.2.1 q.2.1 hp.2 hq.2 hne
  have cS : Conm (S ℚ a) := ⟨a, a, le_rfl, le_rfl, le_rfl⟩
  refine (deq cS (cinf p.2.1 q.2.1) (le_inf hp.1 hq.1) ?_).symm
  rw [dimRel_S]
  exact this

/-- **`F_a` descrito sin el modelo ambiente**: para tres puntos no alineados cualesquiera de
`F_a`, el fondo generado por los objetos alineables con los tres es `F_a`. -/
theorem klein_triangulo {a : ℤ} (ha : a ≤ 0) {p q r : Klein} (hp : (fondoKlein ha).Punto p)
    (hq : (fondoKlein ha).Punto q) (hr : (fondoKlein ha).Punto r) (hpq : ¬ p ≅ₜ q)
    (hnc : ¬ r ≤ᵤ p ⇧ q) :
    (triangulo hp.2 hq.2 hr.2 hpq hnc ((fondoKlein ha).puntos.alin hp hq)
      ((fondoKlein ha).puntos.alin hp hr) ((fondoKlein ha).puntos.alin hq hr)).fondo.sobre =
      (fondoKlein ha).sobre := by
  rw [triangulo_eq_oculto (fondoKlein ha) hp hq hr hpq hnc (fondoKlein_ideal ha)]
  ext X
  rw [mem_fondoOculto, mem_fondoKlein, klein_oculto ha hp hq hpq]

/-- **`F_a` es máximo**: todo fondo del mismo nivel que contiene a `F_a` es `F_a`. -/
theorem klein_maximo {a : ℤ} (ha : a ≤ 0) (G : Fondo Klein) (hG : G.nivel = a)
    (hFG : (fondoKlein ha).sobre ⊆ G.sobre) : G.sobre = (fondoKlein ha).sobre := by
  obtain ⟨p, q, r, hp, hq, hr, hpq, hnc⟩ := fondoKlein_noDegenerado ha
  have hmax := Fondo.maximo trianguloCerrado_omega (fondoKlein ha) hp hq hr hpq hnc G hG hFG
  refine le_antisymm (fun X hX => ?_) hFG
  rw [← klein_triangulo ha hp hq hr hpq hnc]
  exact hmax hX

/-- Ejemplo en niveles negativos: con `a = −5`, puntos en el nivel `−4`. -/
theorem klein_triangulo_negativo :
    (fondoKlein (show (-5 : ℤ) ≤ 0 by norm_num)).nivel = -5 ∧
      (fondoKlein (show (-5 : ℤ) ≤ 0 by norm_num)).NoDegenerado ∧
      (fondoKlein (show (-5 : ℤ) ≤ 0 by norm_num)).Ideal :=
  ⟨rfl, fondoKlein_noDegenerado _, fondoKlein_ideal _⟩

/-! ## Región afín -/

variable {K : Type*} [Field K]

/-- La región afín `f(0) ≠ 0`. -/
def OmegaA : Set (ℤ →₀ K) := {f | f 0 ≠ 0}

instance factA : Fact (OmegaA : Set (ℤ →₀ K)).Nonempty :=
  ⟨⟨Finsupp.single 0 1, show (Finsupp.single (0 : ℤ) (1 : K)) 0 ≠ 0 by simp⟩⟩

/-- **Fondos ideales del afín**: un fondo no degenerado de `LinΩ` con `Ω = {f(0) ≠ 0}` es ideal
si y solo si su subespacio oculto está dentro del hiperplano `f(0) = 0`. -/
theorem afin_ideal_iff (F : Fondo (LinOmega K OmegaA)) {p q r : LinOmega K OmegaA}
    (hp : F.Punto p) (hq : F.Punto q) (hr : F.Punto r) (hpq : ¬ p ≅ₜ q) (hnc : ¬ r ≤ᵤ p ⇧ q) :
    F.Ideal ↔ ∀ f ∈ p.1 ⊓ q.1, f 0 = 0 := by
  rw [ideal_iff_oculto F hp hq hr hpq hnc]
  constructor
  · intro h f hf
    by_contra h0
    exact h ⟨cinf p.2.1 q.2.1, f, hf, h0⟩
  · rintro h ⟨-, f, hf, hfΩ⟩
    exact hfΩ (h f hf)

end Sato

end Dimz
