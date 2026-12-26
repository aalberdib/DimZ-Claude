import Morfismos.Dual
import Dimz.SistemaOpcion1

/-!
# Morfismos reticulares

`Reticular φ`: lleva supremos (de `u`) en supremos e ínfimos en ínfimos. No se pide nada sobre `δ`.

* `Reticular.mono`, `esC`, `conserva`: conserva `u`, `≅`, `↑` y, para los pares con `m`, `↓`.
* `imagen_reticular`: si es sobreyectivo módulo `≅` y el dominio cumple Ax2, Ax4 y Ax5, **la meta
  cumple Ax2, Ax4 y Ax5**. Ax4 se obtiene sin suponer nada del nivel.
* `proyeccion_no_ax3`: `2^a·3^b·5^c⋯ ↦ (a,b)`, de `ℚ₊` sobre `ℤ × ℤ`, es reticular y sobreyectiva, y
  la imagen no cumple Ax3.
-/

set_option linter.style.show false
set_option linter.unusedVariables false

namespace Dimz.Morfismos

open Conglomerado EstructuraConglomerado

variable {𝒞 𝒜 ℬ : Type*} [EstructuraConglomerado 𝒞] [EstructuraConglomerado 𝒜]
  [EstructuraConglomerado ℬ]

/-- Morfismo reticular. -/
structure Reticular (φ : 𝒞 → 𝒜) : Prop where
  sup : ∀ {A B E}, EsSupU E A B → EsSupU (φ E) (φ A) (φ B)
  inf : ∀ {A B I}, EsInfU I A B → EsInfU (φ I) (φ A) (φ B)

namespace Reticular

theorem mono {φ : 𝒞 → 𝒜} (h : Reticular φ) {A B : 𝒞} (e : A ≤ᵤ B) : φ A ≤ᵤ φ B :=
  (h.sup (E := B) ⟨e, prop13b (cong_refl B), fun _ _ k => k⟩).1

theorem esC {φ : 𝒞 → 𝒜} (h : Reticular φ) : EsC φ := fun A B e =>
  prop15b (h.mono (prop13b e)) (h.mono (prop13b e.symm))

theorem comp {φ : 𝒞 → 𝒜} {ψ : 𝒜 → ℬ} (h : Reticular φ) (k : Reticular ψ) : Reticular (ψ ∘ φ) :=
  ⟨fun e => k.sup (h.sup e), fun e => k.inf (h.inf e)⟩

theorem conserva [Ax2O 𝒞] [Ax2O 𝒜] {φ : 𝒞 → 𝒜} (h : Reticular φ) (A B : 𝒞) :
    φ (A ⇧ B) ≅ₜ φ A ⇧ φ B ∧
      (mExiste A B → mExiste (φ A) (φ B) ∧ φ (A ⇩ B) ≅ₜ φ A ⇩ φ B) := by
  constructor
  · have hE : EsSupU (A ⇧ B) A B := ⟨(prop29bO A B).1, (prop29bO A B).2, fun _ => prop34aO⟩
    have k := h.sup hE
    exact prop15b (k.2.2 _ (prop29bO _ _).1 (prop29bO _ _).2) (prop34aO k.1 k.2.1)
  · intro hex
    have hI : EsInfU (A ⇩ B) A B :=
      ⟨(abajo_specO hex).2.1, (abajo_specO hex).2.2, fun _ => prop34bO hex⟩
    have k := h.inf hI
    have hex' : mExiste (φ A) (φ B) := prop22c k.1 k.2.1
    exact ⟨hex', prop15b (prop34bO hex' k.1 k.2.1)
      (k.2.2 _ (abajo_specO hex').2.1 (abajo_specO hex').2.2)⟩

end Reticular

/-- Comparación de niveles de dos intervalos: si a cada `X` de `[I,A]` le corresponde un `Y` sobre
`B`, de forma creciente y sin confundir clases, entonces `δA − δI ≤ δE − δB`. -/
theorem compara {I A B E : 𝒜} (hIA : I ≤ᵤ A) (R : 𝒜 → 𝒜 → Prop)
    (hR : ∀ X, I ≤ᵤ X → X ≤ᵤ A → ∃ Y, R X Y ∧ B ≤ᵤ Y ∧ Y ≤ᵤ E)
    (hm : ∀ X X' Y Y', R X Y → R X' Y' → X ≤ᵤ X' → Y ≤ᵤ Y' ∧ (Y ≅ₜ Y' → X ≅ₜ X')) :
    δ A - δ I ≤ δ E - δ B := by
  obtain ⟨hle, D, hD, hDI, hDA, hs⟩ := hIA
  have paso : ∀ i, δ I ≤ i → i < δ A → D i ≤ᵤ D (i + 1) := fun i h1 h2 => prop13a (hs i h1 h2)
  have hge : ∀ n : ℕ, δ I + n ≤ δ A → I ≤ᵤ D (δ I + n) := by
    intro n
    induction n with
    | zero => intro _; simpa using prop13b hDI.symm
    | succ n ih =>
      intro hn
      push_cast at hn ⊢
      rw [← add_assoc]
      exact prop15c (ih (by omega)) (paso _ (by omega) (by omega))
  have hle' : ∀ n : ℕ, δ I ≤ δ A - n → D (δ A - n) ≤ᵤ A := by
    intro n
    induction n with
    | zero => intro _; simpa using prop13b hDA
    | succ n ih =>
      intro hn
      push_cast at hn ⊢
      have := paso (δ A - (n + 1)) (by omega) (by omega)
      rw [show δ A - ((n : ℤ) + 1) + 1 = δ A - n by ring] at this
      exact prop15c this (ih (by omega))
  have key : ∀ n : ℕ, δ I + n ≤ δ A → ∃ Y, R (D (δ I + n)) Y ∧ Y ≤ᵤ E ∧ δ B + n ≤ δ Y := by
    intro n
    induction n with
    | zero =>
      intro hn
      obtain ⟨Y, h1, h2, h3⟩ := hR (D (δ I + (0 : ℕ))) (hge 0 hn) (by
        have := hle' (δ A - δ I).toNat (by omega)
        rwa [show δ A - ((δ A - δ I).toNat : ℤ) = δ I + (0 : ℕ) by push_cast; omega] at this)
      exact ⟨Y, h1, h3, by have := obs3_1 h2; push_cast; omega⟩
    | succ n ih =>
      intro hn
      push_cast at hn
      obtain ⟨Y, h1, h2, h3⟩ := ih (by omega)
      obtain ⟨Y', k1, k2, k3⟩ := hR (D (δ I + (n + 1 : ℕ))) (hge (n + 1) (by push_cast; omega)) (by
        have := hle' (δ A - δ I - (n + 1)).toNat (by omega)
        rwa [show δ A - ((δ A - δ I - (n + 1)).toNat : ℤ) = δ I + (n + 1 : ℕ) by push_cast; omega]
          at this)
      have hu : D (δ I + n) ≤ᵤ D (δ I + (n + 1 : ℕ)) := by
        have := paso (δ I + n) (by omega) (by omega)
        rwa [show δ I + (n : ℤ) + 1 = δ I + (n + 1 : ℕ) by push_cast; ring] at this
      obtain ⟨j1, j2⟩ := hm _ _ _ _ h1 k1 hu
      refine ⟨Y', k1, k3, ?_⟩
      have := obs3_1 j1
      have hne : δ Y ≠ δ Y' := fun e => by
        have := (j2 (prop13c.1 ⟨e, j1⟩)).1
        rw [hD _ (by omega) (by omega), hD _ (by push_cast; omega) (by push_cast; omega)] at this
        push_cast at this; omega
      push_cast; omega
  obtain ⟨Y, -, h2, h3⟩ := key (δ A - δ I).toNat (by omega)
  have := obs3_1 h2
  omega

theorem sup_mono {X X' B Y Y' : 𝒜} (h : EsSupU Y X B) (h' : EsSupU Y' X' B) (e : X ≤ᵤ X') :
    Y ≤ᵤ Y' := h.2.2 _ (prop15c e h'.1) h'.2.1

theorem inf_mono {X X' B Y Y' : 𝒜} (h : EsInfU Y X B) (h' : EsInfU Y' X' B) (e : X ≤ᵤ X') :
    Y ≤ᵤ Y' := h'.2.2 _ (prop15c h.1 e) h.2.1

theorem inf_unico {X X' B Y Y' : 𝒜} (h : EsInfU X Y B) (h' : EsInfU X' Y' B) (e : Y ≅ₜ Y') :
    X ≅ₜ X' :=
  prop15b (inf_mono h h' (prop13b e)) (inf_mono h' h (prop13b e.symm))

theorem sup_unico {X X' B Y Y' : 𝒜} (h : EsSupU X Y B) (h' : EsSupU X' Y' B) (e : Y ≅ₜ Y') :
    X ≅ₜ X' :=
  prop15b (sup_mono h h' (prop13b e)) (sup_mono h' h (prop13b e.symm))

/-- **Imagen reticular.** `𝒞` con Ax2, Ax4 y Ax5; `φ` reticular y sobreyectivo módulo `≅`. Entonces
la meta cumple Ax2, Ax4 y Ax5. No se supone nada sobre el nivel de las imágenes ni que haya `m`. -/
theorem imagen_reticular [Ax2O 𝒞] [ModularO 𝒞] (h5 : Ax5i 𝒞)
    {φ : 𝒞 → 𝒜} (h : Reticular φ) (hs : CSobre φ) : Ax2O 𝒜 ∧ ModularO 𝒜 ∧ Ax5i 𝒜 := by
  have sup_c : ∀ a b : 𝒞, EsSupU (a ⇧ b) a b := fun a b =>
    ⟨(prop29bO a b).1, (prop29bO a b).2, fun _ => prop34aO⟩
  have inf_c : ∀ a b : 𝒞, mExiste a b → EsInfU (a ⇩ b) a b := fun a b hm =>
    ⟨(abajo_specO hm).2.1, (abajo_specO hm).2.2, fun _ => prop34bO hm⟩
  have sc : ∀ {E A B A' B' : 𝒜}, EsSupU E A B → A ≅ₜ A' → B ≅ₜ B' → EsSupU E A' B' :=
    fun k e1 e2 => ⟨prop15c (prop13b e1.symm) k.1, prop15c (prop13b e2.symm) k.2.1, fun X h1 h2 =>
      k.2.2 X (prop15c (prop13b e1) h1) (prop15c (prop13b e2) h2)⟩
  have ic : ∀ {E A B A' B' : 𝒜}, EsInfU E A B → A ≅ₜ A' → B ≅ₜ B' → EsInfU E A' B' :=
    fun k e1 e2 => ⟨prop15c k.1 (prop13b e1), prop15c k.2.1 (prop13b e2), fun X h1 h2 =>
      k.2.2 X (prop15c h1 (prop13b e1.symm)) (prop15c h2 (prop13b e2.symm))⟩
  have hsup : ∀ A B : 𝒜, ∃ E, EsSupU E A B := fun A B => by
    obtain ⟨a, ha⟩ := hs A
    obtain ⟨b, hb⟩ := hs B
    exact ⟨_, sc (h.sup (sup_c a b)) ha hb⟩
  -- un par con cota inferior común se levanta a un par con `m`
  have levanta : ∀ A B Z : 𝒜, Z ≤ᵤ A → Z ≤ᵤ B →
      ∃ a b : 𝒞, φ a ≅ₜ A ∧ φ b ≅ₜ B ∧ mExiste a b := fun A B Z h1 h2 => by
    obtain ⟨z, hz⟩ := hs Z
    have k : ∀ X : 𝒜, Z ≤ᵤ X → ∃ x, φ x ≅ₜ X ∧ z ≤ᵤ x := fun X hX => by
      obtain ⟨x, hx⟩ := hs X
      have j := sc (h.sup (sup_c x z)) hx hz
      exact ⟨x ⇧ z, prop15b (j.2.2 _ (prop13b (cong_refl _)) hX) j.1, (sup_c x z).2.1⟩
    obtain ⟨a, ha, za⟩ := k A h1
    obtain ⟨b, hb, zb⟩ := k B h2
    exact ⟨a, b, ha, hb, prop22c za zb⟩
  have hinf : ∀ A B : 𝒜, mExiste A B → ∃ I, EsInfU I A B := fun A B hm => by
    obtain ⟨Z, hZ⟩ := hm
    obtain ⟨z1, z2⟩ := mem_orbInf2.1 hZ
    obtain ⟨a, b, ha, hb, hab⟩ := levanta A B Z z1 z2
    exact ⟨_, ic (h.inf (inf_c a b hab)) ha hb⟩
  have h2O : Ax2O 𝒜 := ax2O_of hsup hinf
  refine ⟨h2O, modularO_of (fun A B E I hE hI => ?_) hsup hinf, fun A B hn => ?_⟩
  swap
  · -- Ax5
    obtain ⟨a, ha⟩ := hs A
    obtain ⟨b, hb⟩ := hs B
    have hab : ¬ mExiste a b := fun hm => by
      have j := ic (h.inf (inf_c a b hm)) ha hb
      exact hn (prop22c j.1 j.2.1)
    obtain ⟨z, c, d, hca, hdb, ⟨hδ, hp⟩, -⟩ := h5 a b hab
    have hcd : ¬ c ≅ₜ d := fun e => hab (prop22c hca (prop14a hdb e.symm))
    have hM := (hp.resolve_left hcd).2
    have hcA : φ c ≤ᵤ A := prop15c (h.mono hca) (prop13b ha)
    have hdB : φ d ≤ᵤ B := prop15c (h.mono hdb) (prop13b hb)
    have hn' : ¬ mExiste (φ c) (φ d) := fun ⟨Z, hZ⟩ => by
      obtain ⟨z1, z2⟩ := mem_orbInf2.1 hZ
      exact hn (prop22c (prop15c z1 hcA) (prop15c z2 hdB))
    have hS := h.sup (sup_c c d)
    have hδs : δ (c ⇧ d) = δ c + 1 := by rw [(arriba_specO c d).1, hM]
    -- si `x u s` con un solo nivel de diferencia, `φs` está un nivel sobre `φx`
    have cubre : ∀ x s : 𝒞, x ≤ᵤ s → δ s = δ x + 1 → ¬ φ s ≤ᵤ φ x → δ (φ s) = δ (φ x) + 1 := by
      intro x s hxs hd hne
      have hle := (h.mono hxs).1
      have hlt : δ (φ x) < δ (φ s) := lt_of_le_of_ne hle fun e =>
        hne (prop13b (prop13c.1 ⟨e, h.mono hxs⟩).symm)
      obtain ⟨Y, hY, hxY, hYs⟩ := hay_suc (h.mono hxs) hlt
      obtain ⟨y, hy⟩ := hs Y
      have m1 : mExiste (y ⇧ x) s := prop22c (sup_c y x).2.1 hxs
      have e1 : φ (y ⇧ x) ≅ₜ Y := by
        have j := sc (h.sup (sup_c y x)) hy (cong_refl _)
        exact prop15b (j.2.2 _ (prop13b (cong_refl _)) hxY) j.1
      have e2 : φ ((y ⇧ x) ⇩ s) ≅ₜ Y := by
        have j := ic (h.inf (inf_c _ _ m1)) e1 (cong_refl _)
        exact prop15b j.1 (j.2.2 _ (prop13b (cong_refl _)) hYs)
      have g1 : x ≤ᵤ (y ⇧ x) ⇩ s := (inf_c _ _ m1).2.2 _ (sup_c y x).2.1 hxs
      have g2 : (y ⇧ x) ⇩ s ≤ᵤ s := (inf_c _ _ m1).2.1
      have l1 := g1.1
      have l2 := g2.1
      rcases (by omega : δ ((y ⇧ x) ⇩ s) = δ x ∨ δ ((y ⇧ x) ⇩ s) = δ s) with q | q
      · have := (h.esC _ _ (prop13c.1 ⟨q.symm, g1⟩)).trans e2
        have := this.1; omega
      · have := e2.symm.trans (h.esC _ _ (prop13c.1 ⟨q, g2⟩))
        have := this.1; omega
    have l1 : δ (φ (c ⇧ d)) = δ (φ c) + 1 := cubre _ _ (sup_c c d).1 hδs fun e =>
      hn' (prop22c (prop15c hS.2.1 e) (prop13b (cong_refl _)))
    have l2 : δ (φ (c ⇧ d)) = δ (φ d) + 1 := cubre _ _ (sup_c c d).2.1 (by omega) fun e =>
      hn' (prop22c (prop13b (cong_refl _)) (prop15c hS.1 e))
    exact ⟨δ (φ c), φ c, φ d, hcA, hdB,
      ⟨by omega, Or.inr ⟨hn', by rw [MValO_of_sup hS, l1]⟩⟩, rfl⟩
  obtain ⟨a, b, ha, hb, hab⟩ := levanta A B I hI.1 hI.2.1
  have hba : mExiste b a := prop22c (inf_c a b hab).2.1 (inf_c a b hab).1
  have hEab : EsSupU (φ (a ⇧ b)) A B := sc (h.sup (sup_c a b)) ha hb
  have jba := ic (h.inf (inf_c b a hba)) hb ha
  have eE : E ≅ₜ φ (a ⇧ b) := sup_unico hE hEab (cong_refl _)
  -- cada `X` de `[I,A]` es `(X ∨ B) ∧ A`
  have h1 : δ A - δ I ≤ δ E - δ B := by
    refine compara hI.1 (fun X Y => EsSupU Y X B ∧ EsInfU X Y A) (fun X hX1 hX2 => ?_) ?_
    · obtain ⟨x, hx⟩ := hs X
      have m1 : mExiste (x ⇧ (b ⇩ a)) a := prop22c (sup_c _ _).2.1 (inf_c b a hba).2.1
      let x' := (x ⇧ (b ⇩ a)) ⇩ a
      have q1 : x' ≤ᵤ a := (inf_c _ _ m1).2.1
      have q2 : b ⇩ a ≤ᵤ x' := (inf_c _ _ m1).2.2 _ (sup_c _ _).2.1 (inf_c b a hba).2.1
      have m2 : mExiste x' b := prop22c q2 (inf_c b a hba).1
      have m3 : mExiste (x' ⇧ b) a := prop22c (sup_c x' b).1 q1
      have e1 : φ (x ⇧ (b ⇩ a)) ≅ₜ X := by
        have k := sc (h.sup (sup_c x (b ⇩ a))) hx (cong_refl _)
        refine prop15b (k.2.2 _ (prop13b (cong_refl _)) ?_) k.1
        exact prop15c (hI.2.2 _ jba.2.1 jba.1) hX1
      have e2 : φ x' ≅ₜ X := by
        have k := ic (h.inf (inf_c (x ⇧ (b ⇩ a)) a m1)) e1 ha
        exact prop15b k.1 (k.2.2 _ (prop13b (cong_refl _)) hX2)
      have d := (ley_modular_dedekind q1 m2 hba).2
      have d' : x' ⇧ (b ⇩ a) ≅ₜ x' :=
        prop15b (prop34aO (prop13b (cong_refl _)) q2) (prop29bO _ _).1
      have k1 := sc (h.sup (sup_c x' b)) e2 hb
      have k2 := ic (h.inf (inf_c (x' ⇧ b) a m3)) (cong_refl _) ha
      refine ⟨φ (x' ⇧ b), ⟨k1, ?_⟩, k1.2.1, k1.2.2 _ (prop15c hX2 hE.1) hE.2.1⟩
      have e3 : φ ((x' ⇧ b) ⇩ a) ≅ₜ X := (h.esC _ _ (d.symm.trans d')).trans e2
      exact ⟨prop15c (prop13b e3.symm) k2.1, prop15c (prop13b e3.symm) k2.2.1, fun Z z1 z2 =>
        prop15c (k2.2.2 Z z1 z2) (prop13b e3)⟩
    · rintro X X' Y Y' ⟨p1, p2⟩ ⟨p1', p2'⟩ e
      exact ⟨sup_mono p1 p1' e, fun e' => inf_unico p2 p2' e'⟩
  -- cada `Y` de `[B,E]` es `(Y ∧ A) ∨ B`
  have h2 : δ E - δ B ≤ δ A - δ I := by
    refine compara hE.2.1 (fun Y X => EsInfU X Y A ∧ EsSupU Y X B) (fun Y hY1 hY2 => ?_) ?_
    · obtain ⟨y, hy⟩ := hs Y
      have m1 : mExiste (y ⇧ b) (b ⇧ a) := prop22c (sup_c y b).2.1 (sup_c b a).1
      let y' := (y ⇧ b) ⇩ (b ⇧ a)
      have q1 : b ≤ᵤ y' := (inf_c _ _ m1).2.2 _ (sup_c _ _).2.1 (sup_c b a).1
      have q2 : y' ≤ᵤ b ⇧ a := (inf_c _ _ m1).2.1
      have m2 : mExiste a y' := prop22c (inf_c b a hba).2.1 (prop15c (inf_c b a hba).1 q1)
      have m3 : mExiste (b ⇧ a) y' := prop22c (sup_c b a).1 q1
      have e1 : φ (y ⇧ b) ≅ₜ Y := by
        have k := sc (h.sup (sup_c y b)) hy hb
        exact prop15b (k.2.2 _ (prop13b (cong_refl _)) hY1) k.1
      have e2 : φ y' ≅ₜ Y := by
        have k := ic (h.inf (inf_c (y ⇧ b) (b ⇧ a) m1)) e1 (cong_refl _)
        refine prop15b k.1 (k.2.2 _ (prop13b (cong_refl _)) ?_)
        have j := sc (h.sup (sup_c b a)) hb ha
        exact prop15c hY2 (hE.2.2 _ j.2.1 j.1)
      have d := (ley_modular_dedekind q1 hba m2).2
      have d' : (b ⇧ a) ⇩ y' ≅ₜ y' :=
        prop15b (inf_c _ _ m3).2.1 ((inf_c _ _ m3).2.2 _ q2 (prop13b (cong_refl _)))
      have k1 := ic (h.inf (inf_c a y' m2)) ha e2
      have k2 := sc (h.sup (sup_c b (a ⇩ y'))) hb (cong_refl _)
      refine ⟨φ (a ⇩ y'), ⟨⟨k1.2.1, k1.1, fun Z z1 z2 => k1.2.2 Z z2 z1⟩, ?_⟩,
        k1.2.2 _ hI.1 (prop15c hI.2.1 hY1), k1.1⟩
      have e3 : φ (b ⇧ (a ⇩ y')) ≅ₜ Y := (h.esC _ _ (d.trans d')).trans e2
      exact ⟨prop15c k2.2.1 (prop13b e3), prop15c k2.1 (prop13b e3), fun Z z1 z2 =>
        prop15c (prop13b e3.symm) (k2.2.2 Z z2 z1)⟩
    · rintro Y Y' X X' ⟨p1, p2⟩ ⟨p1', p2'⟩ e
      exact ⟨inf_mono p1 p1' e, fun e' => sup_unico p2 p2' e'⟩
  omega

/-! ## Ax3 no pasa a la imagen -/

/-- `q ↦ (v₂(q), v₃(q))`. -/
def proy (A : Qpos) : ZZ := ⟨A.v 0, A.v 1⟩

theorem sup_Qpos {A B E : Qpos} (h : EsSupU E A B) : E.v = A.v ⊔ B.v :=
  le_antisymm ((Libre.u_iff _ _).1 (h.2.2 ⟨A.v ⊔ B.v, ()⟩ ((Libre.u_iff _ _).2 le_sup_left)
    ((Libre.u_iff _ _).2 le_sup_right)))
    (sup_le ((Libre.u_iff _ _).1 h.1) ((Libre.u_iff _ _).1 h.2.1))

theorem inf_Qpos' {A B E : Qpos} (h : EsInfU E A B) : E.v = A.v ⊓ B.v :=
  le_antisymm (le_inf ((Libre.u_iff _ _).1 h.1) ((Libre.u_iff _ _).1 h.2.1))
    ((Libre.u_iff _ _).1 (h.2.2 ⟨A.v ⊓ B.v, ()⟩ ((Libre.u_iff _ _).2 inf_le_left)
    ((Libre.u_iff _ _).2 inf_le_right)))

/-- La proyección es reticular y sobreyectiva, y su imagen `ℤ × ℤ` cumple Ax1, Ax2, Ax4, Ax5 pero
no Ax3. -/
theorem proyeccion_no_ax3 : Reticular proy ∧ Function.Surjective proy ∧ ¬ Ax3O ZZ := by
  refine ⟨⟨fun {A B E} h => ?_, fun {A B E} h => ?_⟩, fun p => ?_, ZZ_opcion1.2.2.2.2⟩
  · have e := sup_Qpos h
    have e0 : E.v 0 = max (A.v 0) (B.v 0) := by rw [e]; rfl
    have e1 : E.v 1 = max (A.v 1) (B.v 1) := by rw [e]; rfl
    unfold EsSupU proy
    simp only [ZZ.u_iff]
    refine ⟨by omega, by omega, fun X h1 h2 => by omega⟩
  · have e := inf_Qpos' h
    have e0 : E.v 0 = min (A.v 0) (B.v 0) := by rw [e]; rfl
    have e1 : E.v 1 = min (A.v 1) (B.v 1) := by rw [e]; rfl
    unfold EsInfU proy
    simp only [ZZ.u_iff]
    refine ⟨by omega, by omega, fun X h1 h2 => by omega⟩
  · refine ⟨⟨Finsupp.single 0 p.x + Finsupp.single 1 p.y, ()⟩, ?_⟩
    apply ZZ.ext <;> simp [proy, Finsupp.single_apply]

end Dimz.Morfismos
