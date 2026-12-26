import CongruenciaGlobal.Sistema
import AnillosFondos.Enlace

/-!
# Todos los fondos y todos los techos

El orden dual cambia fondos por techos (`Sis.dual`), así que `sube` también baja los fondos. Con las dos
cosas hay una perpendicularidad euclídea en **cada** intervalo `[o, I]`, de cualquier nivel, y todas son
compatibles (`compatibles`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CongruenciaGlobal

open Module Congruencia Resto Resto.Valuado OrderDual

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- En `Kⁿ` hay una forma buena si `K` es pitagórico. -/
theorem hay_buena (hp : Pitagorico K) (n : ℕ) : ∃ B : LinearMap.BilinForm K (Fin n → K), Buena B :=
  ⟨escBase (Pi.basisFun K (Fin n)), escBase_escalar _, fun v => by
    rw [escBase_ap]; exact suma_cuadrados hp _ _⟩

section
variable {α : Type*} [Lattice α] [IsModularLattice α] {o I : α} {τ : α → α} {E : Type*} [AddCommGroup E]
  [Module K E] [FiniteDimensional K E]

/-- Coordenadas del intervalo dual. -/
def Marco.dual (C : Marco K o I E) {B : LinearMap.BilinForm K E} (hB : Buena B) :
    Marco K (toDual I) (toDual o) E where
  f x := ortoB B (C.f (ofDual x))
  g S := toDual (C.g (ortoB B S))
  lo S := C.hi _
  hi S := C.lo _
  gf {d} a b := by
    show toDual (C.g (ortoB B (ortoB B (C.f (ofDual d))))) = d
    rw [hB.ortoB_doble]; exact C.gf (d := ofDual d) b a
  fg S := by
    show ortoB B (C.f (C.g (ortoB B S))) = S
    rw [C.fg, hB.ortoB_doble]
  le {d d'} a b a' b' := by
    show ortoB B (C.f (ofDual d)) ≤ ortoB B (C.f (ofDual d')) ↔ ofDual d' ≤ ofDual d
    rw [← C.le (d := ofDual d') (d' := ofDual d) b' a' b a]
    exact ⟨fun h => by have := ortoB_anti (B := B) h; rwa [hB.ortoB_doble, hB.ortoB_doble] at this,
      fun h => ortoB_anti h⟩

theorem Euclid.dual (h : Euclid K o I τ) :
    Euclid K (toDual I) (toDual o) (fun x => toDual (τ (ofDual x))) := by
  obtain ⟨E, i1, i2, i3, C, B, hB, hD⟩ := h
  refine ⟨E, i1, i2, i3, C.dual hB, B, hB, fun d a b => ?_⟩
  show toDual (τ (ofDual d)) = toDual (C.g (ortoB B (ortoB B (ortoB B (C.f (ofDual d))))))
  rw [hB.ortoB_doble, hD (ofDual d) b a]

theorem Loc.dual (hp : Pitagorico K) (L : Loc K α) : Loc K αᵒᵈ := fun o I h => by
  obtain ⟨n, ⟨C⟩⟩ := L (ofDual I) (ofDual o) h
  obtain ⟨B, hB⟩ := hay_buena hp n
  exact ⟨n, ⟨C.dual hB⟩⟩

/-- El sistema dual: los techos pasan a ser fondos. -/
def Sis.dual {o₀ b₀ : α} (s : Sis K o₀ b₀) : Sis K (toDual b₀) (toDual o₀) where
  D := ofDual ⁻¹' s.U
  U := ofDual ⁻¹' s.D
  T x y d := toDual (s.T (ofDual y) (ofDual x) (ofDual d))
  oD := s.bU
  bU := s.oD
  leD o h := s.leU _ h
  leU b h := s.leD _ h
  infD o h o' h' := s.supU _ h _ h'
  supU b h b' h' := s.infD _ h _ h'
  eu o h b h' := (s.eu _ h' _ h).dual
  co o h o' h' b k b' k' hoo hbb d g g' := by
    have h1 : ofDual b' ≤ ofDual o' := show o' ≤ b' from g.trans g'
    have e := s.co (ofDual b) k (ofDual b') k' (ofDual o) h (ofDual o') h' hbb hoo (ofDual d) g' g
    show s.T (ofDual b') (ofDual o') (ofDual d) =
      s.T (ofDual b) (ofDual o) (ofDual d) ⊓ ofDual o' ⊔ ofDual b'
    rw [e, sup_comm _ (ofDual b'), sup_inf_assoc_of_le _ h1, sup_comm]

end

/-- Una familia `T o I` de perpendicularidades, una en cada intervalo `[o, I]`, es **compatible** si la de
cada subintervalo es la que inducen los intervalos que lo contienen. -/
structure Compatible {α : Type*} [Lattice α] (T : α → α → α → α) : Prop where
  induce : ∀ {o o' I' I : α}, o ≤ o' → o' ≤ I' → I' ≤ I → ∀ {d}, o' ≤ d → d ≤ I' →
    T o' I' d = (T o I d ⊔ o') ⊓ I'

/-- **Existe una familia compatible en todo el modelo.** Si toda ventana es el retículo de subespacios de un
`Kⁿ`, con `K` pitagórico, y hay ventanas de altura `≥ 3`, se puede elegir una perpendicularidad euclídea en
cada `[o, I]`, sobre fondos y techos de cualquier nivel, y todas son compatibles. -/
theorem compatibles {α : Type*} [Lattice α] [Valuado α] (hp : Pitagorico K) (L : Loc K α)
    (alt : ∃ a x y b : α, a < x ∧ x < y ∧ y < b) :
    ∃ T : α → α → α → α, Compatible T ∧ ∀ o I, o ≤ I → Euclid K o I (T o I) := by
  classical
  obtain ⟨o₀, x, y, b₀, a1, a2, a3⟩ := alt
  have ob := (a1.trans (a2.trans a3)).le
  obtain ⟨n, ⟨C⟩⟩ := L o₀ b₀ ob
  obtain ⟨B, hB⟩ := hay_buena hp n
  let τ : α → α := fun d => C.g (ortoB B (C.f d))
  have hτ : Euclid K o₀ b₀ τ := ⟨_, inferInstance, inferInstance, inferInstance, C, B, hB, fun _ _ _ => rfl⟩
  let s0 : Sis K o₀ b₀ :=
    { D := {o₀}, U := {b₀}, T := fun _ _ => τ, oD := rfl, bU := rfl
      leD := by rintro o rfl; exact le_rfl
      leU := by rintro o rfl; exact le_rfl
      infD := by rintro o rfl o' rfl; exact inf_idem _
      supU := by rintro o rfl o' rfl; exact sup_idem _
      eu := by rintro o rfl b rfl; exact hτ
      co := by
        rintro o rfl o' rfl b rfl b' rfl _ _ d g g'
        rw [sup_eq_left.2 (hτ.lo g g'), inf_eq_left.2 (hτ.hi g g')] }
  obtain ⟨s1, -, -, h1⟩ := sube hp L ⟨x, y, a1, a2, a3⟩ s0
  obtain ⟨s2, -, h2, h3⟩ := sube hp (L.dual hp) ⟨toDual y, toDual x, a3, a2, a1⟩ s1.dual
  -- fondos y techos grandes
  have ex : ∀ o I : α, ∃ o1 b1 : α, toDual o1 ∈ s2.U ∧ toDual b1 ∈ s2.D ∧ o1 ≤ o ∧ I ≤ b1 := by
    intro o I
    obtain ⟨b, hb, hIb⟩ := h1 (I ⊔ b₀) le_sup_right
    obtain ⟨y, hy, hoy⟩ := h3 (toDual (o ⊓ o₀)) (inf_le_right : o ⊓ o₀ ≤ o₀)
    exact ⟨ofDual y, b, hy, by rw [h2]; exact hb, (show ofDual y ≤ o ⊓ o₀ from hoy).trans inf_le_left,
      le_sup_left.trans hIb⟩
  let G : α → α → α → α := fun o1 b1 d => ofDual (s2.T (toDual b1) (toDual o1) (toDual d))
  have Geu : ∀ o1 b1, toDual o1 ∈ s2.U → toDual b1 ∈ s2.D → Euclid K o1 b1 (G o1 b1) :=
    fun o1 b1 h h' => (s2.eu _ h' _ h).dual
  -- lo que induce no depende de la ventana grande
  have Gco : ∀ o1 b1 o2 b2, toDual o1 ∈ s2.U → toDual b1 ∈ s2.D → toDual o2 ∈ s2.U → toDual b2 ∈ s2.D →
      o1 ≤ o2 → b2 ≤ b1 → ∀ d, o2 ≤ d → d ≤ b2 → G o2 b2 d = (G o1 b1 d ⊔ o2) ⊓ b2 := by
    intro o1 b1 o2 b2 k1 k2 k3 k4 ho hb d g g'
    have e := s2.co (toDual b1) k2 (toDual b2) k4 (toDual o1) k1 (toDual o2) k3 hb ho (toDual d) g' g
    have e' : G o2 b2 d = G o1 b1 d ⊓ b2 ⊔ o2 := e
    rw [e', sup_comm _ o2, ← sup_inf_assoc_of_le _ (g.trans g'), sup_comm]
  have ind : ∀ o1 b1 o2 b2, toDual o1 ∈ s2.U → toDual b1 ∈ s2.D → toDual o2 ∈ s2.U → toDual b2 ∈ s2.D →
      ∀ o I, o1 ≤ o → o2 ≤ o → o ≤ I → I ≤ b1 → I ≤ b2 → ∀ d, o ≤ d → d ≤ I →
        (G o1 b1 d ⊔ o) ⊓ I = (G o2 b2 d ⊔ o) ⊓ I := by
    intro o1 b1 o2 b2 k1 k2 k3 k4 o I e1 e2 e3 e4 e5 d g g'
    have m1 : toDual (o1 ⊓ o2) ∈ s2.U := s2.supU _ k1 _ k3
    have m2 : toDual (b1 ⊔ b2) ∈ s2.D := s2.infD _ k2 _ k4
    rw [Gco _ _ _ _ m1 m2 k1 k2 inf_le_left le_sup_left d (e1.trans g) (g'.trans e4),
      Gco _ _ _ _ m1 m2 k3 k4 inf_le_right le_sup_right d (e2.trans g) (g'.trans e5),
      recorta e1 e3 e4, recorta e2 e3 e5]
  choose p q p1 p2 p3 p4 using ex
  refine ⟨fun o I d => (G (p o I) (q o I) d ⊔ o) ⊓ I, ⟨?_⟩, fun o I h =>
    (Geu _ _ (p1 o I) (p2 o I)).sub (p3 o I) h (p4 o I)⟩
  intro o o' I' I ho hoI hI d g g'
  show _ = ((G (p o I) (q o I) d ⊔ o) ⊓ I ⊔ o') ⊓ I'
  rw [recorta ho hoI hI]
  exact ind _ _ _ _ (p1 _ _) (p2 _ _) (p1 _ _) (p2 _ _) o' I' (p3 _ _) ((p3 _ _).trans ho) hoI (p4 _ _)
    (hI.trans (p4 _ _)) d g g'

end CongruenciaGlobal
