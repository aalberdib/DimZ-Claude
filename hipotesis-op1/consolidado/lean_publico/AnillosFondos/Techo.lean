import AnillosFondos.PegaModelo

/-!
# Mismo techo, sin cota inferior común de los fondos

`[o₁, Ω]` y `[o₂, Ω]` son ventanas de altura `N₁, N₂ ≥ 3`, con anillos `D₁` y `D₂` y con un hiperplano
común `H`. `Global.lean` prueba `D₁ ≅ D₂` si los fondos tienen cota inferior común. Aquí se quita esa
hipótesis, con el Ax5 (`Direccion`).

* `mismo_techo_alto`: si alguna de las alturas es ≥ 4, `D₁ ≅ D₂`.
* `mismo_techo_tres`: si las dos son 3 y `o₁ ⊔ o₂` está dos niveles sobre los fondos, `D₁ ≅ D₂`.
* `mismo_techo_total`: el único caso que queda es `N₁ = N₂ = 3` con `o₁ ⊔ o₂` sucesor de `o₁` y de `o₂`
  (fondos paralelos). Ahí los anillos tienen el mismo cardinal, y nada más (`PegaTechoModelo.lean`).
* `techo_enlazados`: con alturas ≥ 4 basta que un hiperplano de cada una estén enlazados.
-/

set_option linter.unusedSectionVars false

namespace AnillosFondos

open Hilbert Hilbert.EstructuraO Resto Resto.Valuado HilbertIIIV Orden Module

universe u

/-! ## La unión dual, para ventanas generadas -/

section Dual

open OrderDual

variable {α : Type u} [Lattice α] [Valuado α]

/-- Dos ventanas con el mismo techo, generadas y con tres puntos por recta, y con un hiperplano de cada
una enlazados: `[o₁ ⊓ o₂, Ω]` también es generada y con tres puntos por recta. -/
theorem union_dual {o₁ o₂ Ω H₁ H₂ : α} (l₁ : o₁ ≤ Ω) (l₂ : o₂ ≤ Ω) (g₁ : Generada o₁ Ω)
    (g₂ : Generada o₂ Ω) (t₁ : TresPuntos o₁ Ω) (t₂ : TresPuntos o₂ Ω) (h₁ : o₁ ≤ H₁)
    (h₂ : o₂ ≤ H₂) (hH₁ : H₁ ≤ Ω) (hH₂ : H₂ ≤ Ω) (vH₁ : v H₁ + 1 = v Ω) (vH₂ : v H₂ + 1 = v Ω)
    (h : H₁ = H₂ ∨ ∃ H, H ≤ Ω ∧ v H + 1 = v Ω ∧ H₁ ⊓ H₂ ≤ H ∧ H ≠ H₁ ∧ H ≠ H₂) :
    Generada (o₁ ⊓ o₂) Ω ∧ TresPuntos (o₁ ⊓ o₂) Ω := by
  obtain ⟨g₁, t₁⟩ := dual_ventana l₁ g₁ t₁
  obtain ⟨g₂, t₂⟩ := dual_ventana l₂ g₂ t₂
  have pH {H : α} (hH : H ≤ Ω) (vH : v H + 1 = v Ω) : Pto (toDual Ω) (toDual H) :=
    ⟨hH, by rw [v_dual, v_dual]; omega⟩
  obtain ⟨g, t⟩ := union (α := αᵒᵈ) (o := toDual Ω) (Ω₁ := toDual o₁) (Ω₂ := toDual o₂)
    (p₁ := toDual H₁) (p₂ := toDual H₂) l₁ l₂ g₁ g₂ t₁ t₂ (pH hH₁ vH₁) (pH hH₂ vH₂) h₁ h₂ (by
      rcases h with rfl | ⟨H, a, b, c, d, e⟩
      · exact .inl rfl
      · exact .inr ⟨toDual H, pH a b, c, fun E => d (congrArg ofDual E),
          fun E => e (congrArg ofDual E)⟩)
  have ho : o₁ ⊓ o₂ ≤ Ω := inf_le_left.trans l₁
  obtain ⟨g, t⟩ := dual_ventana (α := αᵒᵈ) (o := toDual Ω) (Ω := toDual (o₁ ⊓ o₂)) ho g t
  have hp {x y : α} : Pto (toDual (toDual x)) (toDual (toDual y)) ↔ Pto x y := by
    unfold Pto; rw [v_dual, v_dual, v_dual, v_dual, neg_neg, neg_neg]; exact Iff.rfl
  refine ⟨fun y h1 h2 h3 => ?_, fun A B hA hB h1 h2 h3 => ?_⟩
  · obtain ⟨q, hq, h⟩ := g (toDual (toDual y)) h1 h2 h3
    exact ⟨ofDual (ofDual q), hp.1 hq, h⟩
  · obtain ⟨q, hq, h⟩ := t (toDual (toDual A)) (toDual (toDual B)) (hp.2 hA) (hp.2 hB) h1 h2 h3
    exact ⟨ofDual (ofDual q), hp.1 hq, h⟩

/-- Una ventana coordenada de altura ≥ 3 y otra generada con tres puntos por recta, con el mismo techo e
hiperplanos enlazados: si `[o₁ ⊓ o₂, Ω]` tiene altura ≥ 4, su anillo es el de la primera. -/
theorem baja_dual {D : Type u} [DivisionRing D] {o₁ o₂ Ω H₁ H₂ : α} {N : ℕ} (c : Coord D N o₁ Ω)
    (k : 3 ≤ N) (a : v Ω = v o₁ + N) (l₂ : o₂ ≤ Ω) (g₂ : Generada o₂ Ω) (t₂ : TresPuntos o₂ Ω)
    (h₁ : o₁ ≤ H₁) (h₂ : o₂ ≤ H₂) (hH₁ : H₁ ≤ Ω) (hH₂ : H₂ ≤ Ω) (vH₁ : v H₁ + 1 = v Ω)
    (vH₂ : v H₂ + 1 = v Ω)
    (h : H₁ = H₂ ∨ ∃ H, H ≤ Ω ∧ v H + 1 = v Ω ∧ H₁ ⊓ H₂ ≤ H ∧ H ≠ H₁ ∧ H ≠ H₂)
    (h4 : v (o₁ ⊓ o₂) + 4 ≤ v Ω) :
    ∃ M : ℕ, 4 ≤ M ∧ v Ω = v (o₁ ⊓ o₂) + M ∧ Coord D M (o₁ ⊓ o₂) Ω := by
  have l₁ := h₁.trans hH₁
  obtain ⟨g₁, t₁⟩ := c.generada a
  obtain ⟨g, t⟩ := union_dual l₁ l₂ g₁ g₂ t₁ t₂ h₁ h₂ hH₁ hH₂ vH₁ vH₂ h
  obtain ⟨M, hM⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ v Ω - v (o₁ ⊓ o₂) by omega)
  obtain ⟨K, _, hK⟩ := coord_de_ventana (inf_le_left.trans l₁) (N := M) (by omega) (by omega) g t
  obtain ⟨M₁, q₁⟩ := hK.sub inf_le_left l₁ le_rfl
  obtain ⟨f⟩ := c.unico q₁ k
  exact ⟨M, by omega, by omega, hK.congr f.symm⟩

end Dual

/-! ## El Ax5 en el cociente -/

/-- Tienen cota inferior común (existe `m`). -/
def Baja {P : Type*} [LE P] (a b : P) : Prop := ∃ c, c ≤ a ∧ c ≤ b

/-- **Ax5** en el cociente por congruencia: todo par sin `m` tiene debajo un par sin `m`, del mismo nivel y
con el supremo un nivel más arriba. -/
def Direccion (P : Type*) [EstructuraO P] : Prop :=
  ∀ a b : P, ¬ Baja a b → ∃ c d, c ≤ a ∧ d ≤ b ∧ δ c = δ d ∧ ¬ Baja c d ∧ δ (c ⊔ d) = δ c + 1

section Techo

variable {P : Type u} [EstructuraO P] [ModularO P] {D₁ D₂ : Type u} [DivisionRing D₁] [DivisionRing D₂]

omit [ModularO P] in
theorem Baja.symm {a b : P} (h : Baja a b) : Baja b a := h.imp fun _ h => ⟨h.2, h.1⟩

/-- **Paso con el Ax5.** Si `a` y `b` no tienen `m`, hay un sucesor `b'` de `b`, debajo de `a ⊔ b`, que
sí tiene `m` con `a`; y `a ⊔ b' = a ⊔ b`. -/
theorem sucesor_con_m (h5 : Direccion P) {a b : P} (h : ¬ Baja a b) :
    ∃ b', b ≤ b' ∧ δ b' = δ b + 1 ∧ b' ≤ a ⊔ b ∧ Baja a b' := by
  obtain ⟨c, d, hc, hd, e, hn, hs⟩ := h5 a b h
  refine ⟨b ⊔ c, le_sup_left, ?_, sup_le le_sup_right (hc.trans le_sup_left), c, hc, le_sup_right⟩
  obtain ⟨g, hg⟩ := inf_ex b (c ⊔ d) d hd le_sup_right
  have m := ModularO.modular _ _ _ hg
  have e1 : b ⊔ (c ⊔ d) = b ⊔ c := by
    rw [sup_comm c d, ← sup_assoc, sup_eq_left.2 hd]
  have h1 := δ_mono (le_glb hg hd le_sup_right)
  have h2 : g < c ⊔ d := by
    refine lt_of_le_of_ne (glb_le_right hg) fun E => h ⟨c, hc, ?_⟩
    exact le_sup_left.trans (E ▸ glb_le_left hg)
  have h3 := δ_lt h2
  rw [e1] at m
  omega

/-- **Mismo techo, con alguna altura ≥ 4**: `D₁ ≅ D₂`, tengan o no los fondos cota inferior común. -/
theorem mismo_techo_alto (h5 : Direccion P) {o₁ o₂ Ω H : P} {N₁ N₂ : ℕ} (c₁ : Coord D₁ N₁ o₁ Ω)
    (c₂ : Coord D₂ N₂ o₂ Ω) (k₁ : 3 ≤ N₁) (k₂ : 4 ≤ N₂) (a₁ : δ Ω = δ o₁ + N₁)
    (a₂ : δ Ω = δ o₂ + N₂) (h₁ : o₁ ≤ H) (h₂ : o₂ ≤ H) (hH : H ≤ Ω) (vH : δ H + 1 = δ Ω) :
    Nonempty (D₁ ≃+* D₂) := by
  by_cases hb : Baja o₁ o₂
  · obtain ⟨L, hL₁, hL₂⟩ := hb
    exact mismo_techo_general c₁ c₂ k₁ (by omega) a₁ a₂ hL₁ hL₂ h₁ h₂ hH vH
  obtain ⟨b, hb1, hb2, hb3, L, hL₁, hL₂⟩ := sucesor_con_m h5 hb
  have hbH : b ≤ H := hb3.trans (sup_le h₁ h₂)
  have hbΩ := hbH.trans hH
  obtain ⟨M, m, c⟩ := ((coord_sobre le_rfl (hb1.trans hbΩ)).1 c₂).altura a₂ (a := sobre b hb1)
    (b := sobre Ω (hb1.trans hbΩ)) hb1 hbΩ le_rfl
  rw [v_sobre, v_sobre] at m
  exact mismo_techo_general c₁ ((coord_sobre hb1 (hb1.trans hbΩ)).2 c) k₁ (by omega) a₁ m hL₁ hL₂ h₁
    hbH hH vH

/-- **Mismo techo, dos planos con `o₁ ⊔ o₂` dos niveles sobre `o₂`**: `D₁ ≅ D₂`. -/
theorem mismo_techo_tres (h5 : Direccion P) {o₁ o₂ Ω H : P} {N₁ N₂ : ℕ} (c₁ : Coord D₁ N₁ o₁ Ω)
    (c₂ : Coord D₂ N₂ o₂ Ω) (k₁ : 3 ≤ N₁) (k₂ : 3 ≤ N₂) (a₁ : δ Ω = δ o₁ + N₁)
    (a₂ : δ Ω = δ o₂ + N₂) (h₁ : o₁ ≤ H) (h₂ : o₂ ≤ H) (hH : H ≤ Ω) (vH : δ H + 1 = δ Ω)
    (hs : δ o₂ + 2 ≤ δ (o₁ ⊔ o₂)) : Nonempty (D₁ ≃+* D₂) := by
  by_cases hb : Baja o₁ o₂
  · obtain ⟨L, hL₁, hL₂⟩ := hb
    exact mismo_techo_general c₁ c₂ k₁ k₂ a₁ a₂ hL₁ hL₂ h₁ h₂ hH vH
  obtain ⟨b, hb1, hb2, hb3, L, hL₁, hL₂⟩ := sucesor_con_m h5 hb
  have hbH : b ≤ H := hb3.trans (sup_le h₁ h₂)
  have hbΩ := hbH.trans hH
  have hLΩ := hL₂.trans hbΩ
  -- la ventana `[b, Ω]` hereda el ser generada y los tres puntos por recta
  obtain ⟨M, m, c⟩ := ((coord_sobre le_rfl (hb1.trans hbΩ)).1 c₂).altura a₂ (a := sobre b hb1)
    (b := sobre Ω (hb1.trans hbΩ)) hb1 hbΩ le_rfl
  rw [v_sobre, v_sobre] at m
  have cb := (coord_sobre hL₂ hLΩ).1 ((coord_sobre hb1 (hb1.trans hbΩ)).2 c)
  obtain ⟨gb, tb⟩ := cb.generada m
  -- el fondo `o₁ ⊓ b` está un nivel más abajo que `o₁`
  let O : Arriba L := sobre o₁ hL₁
  let B : Arriba L := sobre b hL₂
  have md : v (O ⊔ B) + v (O ⊓ B) = v O + v B := Valuado.v_mod O B
  have e : δ (o₁ ⊔ b) = δ (o₁ ⊔ o₂) := by
    rw [le_antisymm (sup_le le_sup_left hb3) (sup_le_sup_left hb1 o₁)]
  have e1 : v (O ⊔ B) = δ (o₁ ⊔ o₂) := e
  have e2 : v O = δ o₁ := rfl
  have e3 : v B = δ b := rfl
  obtain ⟨M', k', m', c'⟩ := baja_dual (α := Arriba L) (o₂ := B) (Ω := sobre Ω hLΩ)
    (H₁ := sobre H (hL₁.trans h₁)) (H₂ := sobre H (hL₁.trans h₁)) ((coord_sobre hL₁ hLΩ).1 c₁) k₁ a₁
    hbΩ gb tb h₁ hbH hH hH vH vH (.inl rfl) (by
      show v (O ⊓ B) + 4 ≤ δ Ω
      omega)
  have c'' : Coord D₁ M' (O ⊓ B).1 Ω := (coord_sobre (O ⊓ B).2 hLΩ).2 c'
  obtain ⟨f⟩ := mismo_techo_alto h5 c₂ c'' k₂ k' a₂ m' h₂
    ((show (O ⊓ B).1 ≤ o₁ from (inf_le_left : O ⊓ B ≤ O)).trans h₁) hH vH
  exact ⟨f.symm⟩

/-- **Mismo techo, caso general.** Dos ventanas `[o₁, Ω]`, `[o₂, Ω]` de alturas ≥ 3, con anillos `D₁` y `D₂`
y un hiperplano común: `D₁ ≅ D₂`, salvo si las dos alturas son 3, los fondos no tienen cota inferior común y
`o₁ ⊔ o₂` es sucesor de los dos (fondos paralelos). En ese caso `D₁` y `D₂` tienen el mismo cardinal. -/
theorem mismo_techo_total (h5 : Direccion P) {o₁ o₂ Ω H : P} {N₁ N₂ : ℕ} (c₁ : Coord D₁ N₁ o₁ Ω)
    (c₂ : Coord D₂ N₂ o₂ Ω) (k₁ : 3 ≤ N₁) (k₂ : 3 ≤ N₂) (a₁ : δ Ω = δ o₁ + N₁)
    (a₂ : δ Ω = δ o₂ + N₂) (h₁ : o₁ ≤ H) (h₂ : o₂ ≤ H) (hH : H ≤ Ω) (vH : δ H + 1 = δ Ω) :
    Nonempty (D₁ ≃+* D₂) ∨ (N₁ = 3 ∧ N₂ = 3 ∧ ¬ Baja o₁ o₂ ∧ δ o₁ = δ o₂ ∧
      δ (o₁ ⊔ o₂) = δ o₁ + 1 ∧ Nonempty (D₁ ≃ D₂)) := by
  by_cases h4 : 4 ≤ N₂
  · exact .inl (mismo_techo_alto h5 c₁ c₂ k₁ h4 a₁ a₂ h₁ h₂ hH vH)
  by_cases h4' : 4 ≤ N₁
  · obtain ⟨f⟩ := mismo_techo_alto h5 c₂ c₁ k₂ h4' a₂ a₁ h₂ h₁ hH vH
    exact .inl ⟨f.symm⟩
  by_cases hs : δ o₂ + 2 ≤ δ (o₁ ⊔ o₂)
  · exact .inl (mismo_techo_tres h5 c₁ c₂ k₁ k₂ a₁ a₂ h₁ h₂ hH vH hs)
  by_cases hb : Baja o₁ o₂
  · obtain ⟨L, hL₁, hL₂⟩ := hb
    exact .inl (mismo_techo_general c₁ c₂ k₁ k₂ a₁ a₂ hL₁ hL₂ h₁ h₂ hH vH)
  have hlt : δ o₁ < δ (o₁ ⊔ o₂) := δ_lt (lt_of_le_of_ne le_sup_left fun E =>
    hb ⟨o₂, E ▸ le_sup_right, le_rfl⟩)
  have hj : o₁ ⊔ o₂ ≤ Ω := (sup_le h₁ h₂).trans hH
  refine .inr ⟨by omega, by omega, hb, by omega, by omega, ?_⟩
  have aux {D : Type u} [DivisionRing D] {o : P} {N : ℕ} (c : Coord D N o Ω) (a : δ Ω = δ o + N)
      (l : o ≤ o₁ ⊔ o₂) (h : δ (o₁ ⊔ o₂) + 2 = δ Ω) : Coord D 2 (o₁ ⊔ o₂) Ω := by
    obtain ⟨M, m, c'⟩ := ((coord_sobre le_rfl (l.trans hj)).1 c).altura a (a := sobre _ l)
      (b := sobre Ω (l.trans hj)) l hj le_rfl
    rw [v_sobre, v_sobre] at m
    obtain rfl : M = 2 := by omega
    exact (coord_sobre l (l.trans hj)).2 c'
  exact solape_dos_cardinal (aux c₁ a₁ le_sup_left (by omega)) (aux c₂ a₂ le_sup_right (by omega))

/-- Con anillos finitos no hay excepción. -/
theorem mismo_techo_finito [Finite D₁] (h5 : Direccion P) {o₁ o₂ Ω H : P} {N₁ N₂ : ℕ}
    (c₁ : Coord D₁ N₁ o₁ Ω) (c₂ : Coord D₂ N₂ o₂ Ω) (k₁ : 3 ≤ N₁) (k₂ : 3 ≤ N₂)
    (a₁ : δ Ω = δ o₁ + N₁) (a₂ : δ Ω = δ o₂ + N₂) (h₁ : o₁ ≤ H) (h₂ : o₂ ≤ H) (hH : H ≤ Ω)
    (vH : δ H + 1 = δ Ω) : Nonempty (D₁ ≃+* D₂) := by
  rcases mismo_techo_total h5 c₁ c₂ k₁ k₂ a₁ a₂ h₁ h₂ hH vH with h | ⟨-, -, -, -, -, ⟨f⟩⟩
  · exact h
  have : Finite D₂ := Finite.of_equiv _ f
  let _ := Fintype.ofFinite D₁
  let _ := Fintype.ofFinite D₂
  let _ : Field D₁ := littleWedderburn D₁
  let _ : Field D₂ := littleWedderburn D₂
  exact ⟨FiniteField.ringEquivOfCardEq (Fintype.card_congr f)⟩

/-! ## Hiperplanos enlazados -/

/-- La ventana de altura 2 con tres hiperplanos distintos es generada y con tres puntos por recta. -/
theorem haz {α : Type u} [Lattice α] [Valuado α] {K H₁ H₂ H Ω : α} (p₁ : Pto K H₁) (p₂ : Pto K H₂)
    (p : Pto K H) (l₁ : H₁ ≤ Ω) (l₂ : H₂ ≤ Ω) (l : H ≤ Ω) (vK : v K + 2 = v Ω) (h12 : H₁ ≠ H₂)
    (h1 : H ≠ H₁) (h2 : H ≠ H₂) : Generada K Ω ∧ TresPuntos K Ω := by
  have sup {A B : α} (a : Pto K A) (b : Pto K B) (lA : A ≤ Ω) (lB : B ≤ Ω) (h : A ≠ B) :
      A ⊔ B = Ω := by
    refine eq_of_le_v (sup_le lA lB) ?_
    have := v_lt_of_lt_of_le le_sup_left fun e : A = A ⊔ B => h (pto_eq b a (e ▸ le_sup_right)).symm
    have := v_mono (sup_le lA lB)
    have := a.2
    omega
  refine ⟨fun y _ hy hne => ?_, fun A B a b lA lB hne => ?_⟩
  · by_cases k : H₁ ≤ y
    · exact ⟨H₂, p₂, l₂, fun k' => hne (le_antisymm hy (sup p₁ p₂ l₁ l₂ h12 ▸ sup_le k k'))⟩
    · exact ⟨H₁, p₁, l₁, k⟩
  · rw [sup a b lA lB hne]
    by_cases c1 : H₁ = A ∨ H₁ = B
    · by_cases c2 : H₂ = A ∨ H₂ = B
      · refine ⟨H, p, l, ?_, ?_⟩ <;> rintro rfl <;> rcases c1 with c1 | c1 <;>
          rcases c2 with c2 | c2 <;> first
            | exact h1 c1.symm
            | exact h2 c2.symm
            | exact h12 (c1.trans c2.symm)
      · push Not at c2; exact ⟨H₂, p₂, l₂, c2.1, c2.2⟩
    · push Not at c1; exact ⟨H₁, p₁, l₁, c1.1, c1.2⟩

/-- Una ventana de altura ≥ 4 pasa, con su mismo anillo, a una con fondo debajo de `K`, si `K` está dos
niveles bajo el techo, dentro de un hiperplano de la ventana, y en tres hiperplanos. -/
theorem baja_a_haz {D : Type u} [DivisionRing D] (h5 : Direccion P) {o Ω K H₁ H₂ H : P} {N : ℕ}
    (c : Coord D N o Ω) (k : 4 ≤ N) (a : δ Ω = δ o + N) (h₁ : o ≤ H₁) (p₁ : PtoN δ K H₁)
    (p₂ : PtoN δ K H₂) (p : PtoN δ K H) (l₁ : H₁ ≤ Ω) (l₂ : H₂ ≤ Ω) (l : H ≤ Ω)
    (vK : δ K + 2 = δ Ω) (h12 : H₁ ≠ H₂) (n1 : H ≠ H₁) (n2 : H ≠ H₂) :
    ∃ (x : P) (M : ℕ), x ≤ K ∧ 4 ≤ M ∧ δ Ω = δ x + M ∧ Coord D M x Ω := by
  have v₁ := p₁.2
  -- el caso con cota inferior común
  have main {b : P} {M : ℕ} (cb : Coord D M b Ω) (kM : 3 ≤ M) (ab : δ Ω = δ b + M) (hb : b ≤ H₁)
      (hB : Baja K b) (h4 : δ b + 4 ≤ δ Ω ∨ ¬ b ≤ K ∧ δ b + 3 ≤ δ Ω) :
      ∃ (x : P) (M : ℕ), x ≤ K ∧ 4 ≤ M ∧ δ Ω = δ x + M ∧ Coord D M x Ω := by
    obtain ⟨L, hK, hL⟩ := hB
    have hLΩ := hL.trans (hb.trans l₁)
    let s (x : P) (h : L ≤ x) : Arriba L := sobre x h
    have np {A B : P} (e : A ≠ B) (hA : L ≤ A) (hB : L ≤ B) : s A hA ≠ s B hB :=
      fun E => e (congrArg Subtype.val E)
    obtain ⟨g, t⟩ := haz (α := Arriba L) (K := s K hK) (H₁ := s H₁ (hK.trans p₁.1))
      (H₂ := s H₂ (hK.trans p₂.1)) (H := s H (hK.trans p.1)) (Ω := s Ω hLΩ) p₁ p₂ p l₁ l₂ l vK
      (np h12 _ _) (np n1 _ _) (np n2 _ _)
    have h4' : v (s b hL ⊓ s K hK) + 4 ≤ v (s Ω hLΩ) := by
      have e1 : v (s b hL) = δ b := rfl
      have e2 : v (s Ω hLΩ) = δ Ω := rfl
      rcases h4 with h4 | ⟨h4, h4'⟩
      · have := v_mono (inf_le_left : s b hL ⊓ s K hK ≤ s b hL); omega
      · have := v_lt_of_lt_of_le (inf_le_left : s b hL ⊓ s K hK ≤ s b hL) fun e =>
          h4 (show s b hL ≤ s K hK from inf_eq_left.1 e)
        omega
    have v1 : v (s H₁ (hK.trans p₁.1)) + 1 = v (s Ω hLΩ) := by show δ H₁ + 1 = δ Ω; omega
    obtain ⟨M', k', m', c'⟩ := baja_dual (α := Arriba L) (o₂ := s K hK) (Ω := s Ω hLΩ)
      (H₁ := s H₁ (hK.trans p₁.1)) (H₂ := s H₁ (hK.trans p₁.1)) ((coord_sobre hL hLΩ).1 cb) kM ab
      (show K ≤ Ω from p₁.1.trans l₁) g t hb p₁.1 l₁ l₁ v1 v1 (.inl rfl) h4'
    exact ⟨(s b hL ⊓ s K hK).1, M', (inf_le_right : s b hL ⊓ s K hK ≤ s K hK), k', m',
      (coord_sobre (s b hL ⊓ s K hK).2 hLΩ).2 c'⟩
  by_cases hB : Baja K o
  · exact main c (by omega) a h₁ hB (.inl (by omega))
  obtain ⟨b, hb1, hb2, hb3, hb4⟩ := sucesor_con_m h5 hB
  have hbH : b ≤ H₁ := hb3.trans (sup_le p₁.1 h₁)
  have hbΩ := hbH.trans l₁
  obtain ⟨M, m, c'⟩ := ((coord_sobre le_rfl (hb1.trans hbΩ)).1 c).altura a (a := sobre b hb1)
    (b := sobre Ω (hb1.trans hbΩ)) hb1 hbΩ le_rfl
  rw [v_sobre, v_sobre] at m
  exact main ((coord_sobre hb1 (hb1.trans hbΩ)).2 c') (by omega) m hbH hb4
    (.inr ⟨fun h => hB ⟨o, hb1.trans h, le_rfl⟩, by omega⟩)

/-- **Mismo techo, hiperplanos enlazados.** Con alturas ≥ 4 basta que un hiperplano de una ventana y uno
de la otra estén en un haz con un tercer hiperplano: `D₁ ≅ D₂`, tengan o no los fondos cota inferior común. -/
theorem techo_enlazados (h5 : Direccion P) {o₁ o₂ Ω K H₁ H₂ H : P} {N₁ N₂ : ℕ}
    (c₁ : Coord D₁ N₁ o₁ Ω) (c₂ : Coord D₂ N₂ o₂ Ω) (k₁ : 4 ≤ N₁) (k₂ : 4 ≤ N₂)
    (a₁ : δ Ω = δ o₁ + N₁) (a₂ : δ Ω = δ o₂ + N₂) (h₁ : o₁ ≤ H₁) (h₂ : o₂ ≤ H₂)
    (p₁ : PtoN δ K H₁) (p₂ : PtoN δ K H₂) (p : PtoN δ K H) (l₁ : H₁ ≤ Ω) (l₂ : H₂ ≤ Ω) (l : H ≤ Ω)
    (vK : δ K + 2 = δ Ω) (h12 : H₁ ≠ H₂) (n1 : H ≠ H₁) (n2 : H ≠ H₂) :
    Nonempty (D₁ ≃+* D₂) := by
  obtain ⟨x, M, hx, kM, m, c⟩ := baja_a_haz h5 c₁ k₁ a₁ h₁ p₁ p₂ p l₁ l₂ l vK h12 n1 n2
  obtain ⟨x', M', hx', kM', m', c'⟩ := baja_a_haz h5 c₂ k₂ a₂ h₂ p₂ p₁ p l₂ l₁ l vK h12.symm n2 n1
  have := p₁.2
  exact mismo_techo_alto h5 c c' (by omega) kM' m m' (hx.trans p₁.1) (hx'.trans p₁.1) l₁ (by omega)

end Techo

end AnillosFondos
