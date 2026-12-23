import HilbertIIIV.Pequenos

/-!
# El espacio afín de una ventana: incidencia

Marco de `Orden.Pasch` (retículo valuado de la opción 1), sobre un fondo `o` de **cualquier nivel**
`v o ∈ ℤ`, también negativo. `EspAf o Ω I`: ventana generada `[o, Ω]` con tres puntos por recta,
en la que todo plano cumple Desargues, y un hiperplano impropio `I` (`v I + 1 = v Ω`). Si la altura
es ≥ 4, Desargues es teorema (`EspAf.de_altura`). Puntos afines: `Afin o Ω I X`, es decir, puntos
`X ≤ Ω` fuera de `I`.

* `prisma`: el lema del prisma (paralelismo de la tercera cara, fuera de un plano).
* `T_indep`: la traslación a lo largo de una recta no depende del plano que se use.
* `mul_indep`: lo mismo para las homotecias (el producto).

No se agrega ningún axioma.
-/

set_option linter.unusedSectionVars false

namespace HilbertIIIV

open Resto Resto.Valuado Orden

variable {α : Type*} [Lattice α] [Valuado α]

/-- **Espacio afín de una ventana**: ventana generada `[o, Ω]` con tres puntos por recta, planos
desarguesianos, altura ≥ 3 y un hiperplano impropio `I`. -/
structure EspAf (o Ω I : α) : Prop where
  gen : Generada o Ω
  tres : TresPuntos o Ω
  des : ∀ π, Pla o π → π ≤ Ω → DesPl o π
  alt : v o + 3 ≤ v Ω
  oI : o ≤ I
  hI : I ≤ Ω
  vI : v I + 1 = v Ω

namespace EspAf

variable {o Ω I : α}

/-- En altura ≥ 4 Desargues no es hipótesis: es teorema. -/
theorem de_altura (hg : Generada o Ω) (h3 : TresPuntos o Ω) (h4 : v o + 4 ≤ v Ω) (hoI : o ≤ I)
    (hI : I ≤ Ω) (hvI : v I + 1 = v Ω) : EspAf o Ω I :=
  ⟨hg, h3, fun _ hπ hπΩ => desPl_de_ventana hg h3 h4 hπ hπΩ, by omega, hoI, hI, hvI⟩

theorem v_inf (S : EspAf o Ω I) {y : α} (hy : y ≤ Ω) (hyI : ¬ y ≤ I) : v (y ⊓ I) + 1 = v y := by
  have h := Valuado.v_mod y I
  have h1 : v I < v (y ⊔ I) :=
    v_lt_of_lt_of_le le_sup_right (fun e => hyI (e ▸ le_sup_left))
  have h2 := v_mono (sup_le hy S.hI)
  have := S.vI
  omega

theorem rec_inf (S : EspAf o Ω I) {π : α} (hπ : Pla o π) (hπΩ : π ≤ Ω) (hπI : ¬ π ≤ I) :
    Rec o (π ⊓ I) := by
  have := S.v_inf hπΩ hπI
  have h2 := hπ.2
  exact ⟨le_inf hπ.1 S.oI, by omega⟩

/-- La carta de un plano `π` de la ventana, con recta impropia `π ⊓ I`. -/
theorem carta (S : EspAf o Ω I) {π X : α} (hπ : Pla o π) (hπΩ : π ≤ Ω) (hX : Afin o Ω I X)
    (hXπ : X ≤ π) : Carta o π (π ⊓ I) :=
  .de_tres hπ (S.rec_inf hπ hπΩ fun h => hX.2.2 (hXπ.trans h)) inf_le_left (S.des π hπ hπΩ)
    ⟨X, hX.1, hXπ, fun h => hX.2.2 (h.trans inf_le_right)⟩ (puntos_de_ventana S.gen S.tres hπΩ)

/-- Punto afín del espacio que está en `π`: punto afín de la carta. -/
theorem baja {π X : α} (hX : Afin o Ω I X) (hXπ : X ≤ π) : Afin o π (π ⊓ I) X :=
  ⟨hX.1, hXπ, fun h => hX.2.2 (h.trans inf_le_right)⟩

theorem subeA {π X : α} (hπΩ : π ≤ Ω) (hX : Afin o π (π ⊓ I) X) : Afin o Ω I X :=
  ⟨hX.1, hX.2.1.trans hπΩ, fun h => hX.2.2 (le_inf hX.2.1 h)⟩

theorem inf_pl {π y : α} (h : y ≤ π) : y ⊓ (π ⊓ I) = y ⊓ I := by
  rw [← inf_assoc, inf_eq_left.2 h]

/-- Todo objeto de la ventana se puede agrandar hasta un nivel dado. -/
theorem crece (S : EspAf o Ω I) {z : ℤ} (hz : z ≤ v Ω) :
    ∀ (n : ℕ) (y : α), o ≤ y → y ≤ Ω → v y + n = z → ∃ w, y ≤ w ∧ w ≤ Ω ∧ v w = z := by
  intro n
  induction n with
  | zero => intro y _ hy h; exact ⟨y, le_rfl, hy, by simpa using h⟩
  | succ n ih =>
    intro y hoy hy h
    push_cast at h
    have hne : y ≠ Ω := fun e => by rw [e] at h; omega
    obtain ⟨q, hq, hqΩ, hqy⟩ := S.gen y hoy hy hne
    have := (sube_uno hoy hq hqy).1
    obtain ⟨w, h1, h2, h3⟩ := ih (y ⊔ q) (hoy.trans le_sup_left) (sup_le hy hqΩ) (by omega)
    exact ⟨w, le_sup_left.trans h1, h2, h3⟩

/-- Tres puntos están en un plano de la ventana. -/
theorem plano3 (S : EspAf o Ω I) {A B C : α} (hA : Afin o Ω I A) (hB : Afin o Ω I B)
    (hC : Afin o Ω I C) : ∃ π, Pla o π ∧ π ≤ Ω ∧ A ≤ π ∧ B ≤ π ∧ C ≤ π := by
  have h1 := Valuado.v_mod A B
  have h2 := Valuado.v_mod (A ⊔ B) C
  have h3 := v_mono (le_inf hA.1.1 hB.1.1)
  have h4 := v_mono (le_inf (hA.1.1.trans (le_sup_left (b := B))) hC.1.1)
  have a := hA.1.2; have b := hB.1.2; have c := hC.1.2
  obtain ⟨w, h5, h6, h7⟩ := S.crece S.alt (v o + 3 - v (A ⊔ B ⊔ C)).toNat (A ⊔ B ⊔ C)
    (hA.1.1.trans (le_sup_left.trans le_sup_left)) (sup_le (sup_le hA.2.1 hB.2.1) hC.2.1)
    (by omega)
  exact ⟨w, ⟨(hA.1.1.trans (le_sup_left.trans le_sup_left)).trans h5, h7⟩, h6,
    (le_sup_left.trans le_sup_left).trans h5, (le_sup_right.trans le_sup_left).trans h5,
    le_sup_right.trans h5⟩

/-- Dirección de una recta por dos puntos afines. -/
theorem dir (S : EspAf o Ω I) {A B : α} (hA : Afin o Ω I A) (hB : Afin o Ω I B) (hAB : A ≠ B) :
    Pto o ((A ⊔ B) ⊓ I) := by
  have r := (pto_inf hA.1 hB.1 hAB).2
  have := S.v_inf (sup_le hA.2.1 hB.2.1) (fun h => hA.2.2 (le_sup_left.trans h))
  have h2 := r.2
  exact ⟨le_inf r.1 S.oI, by omega⟩

theorem linea_dir (S : EspAf o Ω I) {A B : α} (hA : Afin o Ω I A) (hB : Afin o Ω I B)
    (hAB : A ≠ B) : A ⊔ (A ⊔ B) ⊓ I = A ⊔ B := by
  have hd := S.dir hA hB hAB
  have hne : A ≠ (A ⊔ B) ⊓ I := fun e => hA.2.2 (e ▸ inf_le_right)
  exact rec_eq (pto_inf hA.1 hd hne).2 (pto_inf hA.1 hB.1 hAB).2 (sup_le le_sup_left inf_le_left)

theorem linea_dir' (S : EspAf o Ω I) {A B : α} (hA : Afin o Ω I A) (hB : Afin o Ω I B)
    (hAB : A ≠ B) : B ⊔ (A ⊔ B) ⊓ I = A ⊔ B := by
  rw [sup_comm A B]; exact S.linea_dir hB hA (Ne.symm hAB)

/-- `B` está en la recta por `A` con la dirección de `A ⊔ B`. -/
theorem en_dir (S : EspAf o Ω I) {A B d : α} (hA : Afin o Ω I A) (hB : Afin o Ω I B)
    (hAB : A ≠ B) (hd : (A ⊔ B) ⊓ I = d) : B ≤ A ⊔ d := by
  rw [← hd, S.linea_dir hA hB hAB]; exact le_sup_right

/-- Tres puntos no alineados generan un plano. -/
theorem plano_nc {A B C : α} (hA : Pto o A) (hB : Pto o B) (hC : Pto o C) (hAB : A ≠ B)
    (hn : ¬ C ≤ A ⊔ B) : Pla o (A ⊔ B ⊔ C) :=
  plano_recta_punto (pto_inf hA hB hAB).2 hC hn

theorem pla_eq {X Y : α} (hX : Pla o X) (hY : Pla o Y) (h : X ≤ Y) : X = Y :=
  eq_of_le_v h (by rw [hX.2, hY.2])

/-- **Lema del prisma.** Los triángulos `ABC` y `A'B'C'` tienen `AB ∥ A'B'` y `AC ∥ A'C'`, y los
lados `BC`, `B'C'` están en un objeto `ρ` (un plano) que no contiene a `A`. Entonces `BC ∥ B'C'`. -/
theorem prisma (S : EspAf o Ω I) {A B C A' B' C' ρ : α} (hA : Afin o Ω I A) (hB : Afin o Ω I B)
    (hC : Afin o Ω I C) (hA' : Afin o Ω I A') (hB' : Afin o Ω I B') (hC' : Afin o Ω I C')
    (hAB : A ≠ B) (hn : ¬ C ≤ A ⊔ B) (hBρ : B ≤ ρ) (hCρ : C ≤ ρ) (hB'ρ : B' ≤ ρ)
    (hC'ρ : C' ≤ ρ) (hAρ : ¬ A ≤ ρ) (hBC' : B' ≠ C') (h1 : B' ≤ A' ⊔ (A ⊔ B) ⊓ I)
    (h2 : C' ≤ A' ⊔ (A ⊔ C) ⊓ I) : (B' ⊔ C') ⊓ I = (B ⊔ C) ⊓ I := by
  have hBC : B ≠ C := fun e => hn (e ▸ le_sup_right)
  have hσ := plano_nc hA.1 hB.1 hC.1 hAB hn
  set s := (A ⊔ B) ⊓ I ⊔ (A ⊔ C) ⊓ I with hs
  have hsI : s ≤ I := sup_le inf_le_right inf_le_right
  have hsσ : s ≤ A ⊔ B ⊔ C :=
    sup_le (inf_le_left.trans le_sup_left)
      (inf_le_left.trans (sup_le (le_sup_left.trans le_sup_left) le_sup_right))
  have hAI : A' ⊓ I ≤ s := by
    have h3 := S.v_inf hA'.2.1 hA'.2.2
    have h4 := hA'.1.2
    have e : o = A' ⊓ I := eq_of_le_v (le_inf hA'.1.1 S.oI) (by omega)
    rw [← e]
    exact (le_inf (hA.1.1.trans le_sup_left) S.oI).trans le_sup_left
  have hz : (B' ⊔ C') ⊓ I ≤ s := by
    have h3 : B' ⊔ C' ≤ s ⊔ A' :=
      sup_le (h1.trans (sup_le le_sup_right (le_sup_left.trans le_sup_left)))
        (h2.trans (sup_le le_sup_right (le_sup_right.trans le_sup_left)))
    calc (B' ⊔ C') ⊓ I ≤ (s ⊔ A') ⊓ I := inf_le_inf_right _ h3
      _ = s ⊔ (A' ⊓ I) := Valuado.modular A' hsI
      _ ≤ s := sup_le le_rfl hAI
  have hσρ : B ⊔ C = (A ⊔ B ⊔ C) ⊓ ρ := by
    have h3 : B ⊔ C ≤ (A ⊔ B ⊔ C) ⊓ ρ :=
      le_inf (sup_le (le_sup_right.trans le_sup_left) le_sup_right) (sup_le hBρ hCρ)
    refine eq_of_le_v h3 ?_
    have h4 := v_mono h3
    have h5 : v ((A ⊔ B ⊔ C) ⊓ ρ) < v (A ⊔ B ⊔ C) :=
      v_lt_of_lt_of_le inf_le_left
        (fun e => hAρ ((le_sup_left.trans le_sup_left).trans (inf_eq_left.1 e)))
    have h6 := hσ.2
    have h7 := (pto_inf hB.1 hC.1 hBC).2.2
    omega
  refine pto_eq (S.dir hB' hC' hBC') (S.dir hB hC hBC) (le_inf ?_ inf_le_right)
  rw [hσρ]
  exact le_inf (hz.trans hsσ) (inf_le_left.trans (sup_le hB'ρ hC'ρ))

/-! ## Las construcciones del plano no dependen del plano -/

theorem tr_pl {π A B X : α} (hA : A ≤ π) (hB : B ≤ π) (hX : X ≤ π) :
    Carta.tr (π ⊓ I) A B X = Carta.tr I A B X := by
  unfold Carta.tr; rw [inf_pl (sup_le hA hB), inf_pl (sup_le hA hX)]

theorem hm_pl {π O A B X : α} (hA : A ≤ π) (hX : X ≤ π) :
    Carta.hm (π ⊓ I) O A B X = Carta.hm I O A B X := by
  unfold Carta.hm; rw [inf_pl (sup_le hA hX)]

/-- Especificación de `tr` en el espacio. -/
theorem tr_spec (S : EspAf o Ω I) {A B X : α} (hA : Afin o Ω I A) (hB : Afin o Ω I B)
    (hX : Afin o Ω I X) (hAB : A ≠ B) (hXl : ¬ X ≤ A ⊔ B) :
    Afin o Ω I (Carta.tr I A B X) ∧ Carta.tr I A B X ≤ X ⊔ (A ⊔ B) ⊓ I ∧
      Carta.tr I A B X ≤ B ⊔ (A ⊔ X) ⊓ I ∧ Carta.tr I A B X ≠ X ∧ Carta.tr I A B X ≠ B ∧
      ¬ Carta.tr I A B X ≤ A ⊔ B ∧ (X ⊔ Carta.tr I A B X) ⊓ I = (A ⊔ B) ⊓ I ∧
      (B ⊔ Carta.tr I A B X) ⊓ I = (A ⊔ X) ⊓ I := by
  obtain ⟨π, hπ, hπΩ, a, b, x⟩ := S.plano3 hA hB hX
  have H := S.carta hπ hπΩ hA a
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := H.tr_spec (baja hA a) (baja hB b) (baja hX x) hAB hXl
  have e := inf_pl (I := I) (sup_le x h0.2.1)
  have e' := inf_pl (I := I) (sup_le b h0.2.1)
  have h0' := subeA hπΩ h0
  rw [tr_pl a b x] at *
  rw [inf_pl (sup_le a b)] at h1 h6
  rw [inf_pl (sup_le a x)] at h2 h7
  exact ⟨h0', h1, h2, h3, h4, h5, e ▸ h6, e' ▸ h7⟩

theorem tr_unico (S : EspAf o Ω I) {A B Y Z : α} (hA : Afin o Ω I A) (hB : Afin o Ω I B)
    (hY : Afin o Ω I Y) (hAB : A ≠ B) (hYl : ¬ Y ≤ A ⊔ B) (hZ : Pto o Z)
    (h1 : Z ≤ Y ⊔ (A ⊔ B) ⊓ I) (h2 : Z ≤ B ⊔ (A ⊔ Y) ⊓ I) : Z = Carta.tr I A B Y := by
  obtain ⟨π, hπ, hπΩ, a, b, y⟩ := S.plano3 hA hB hY
  have H := S.carta hπ hπΩ hA a
  rw [← tr_pl a b y]
  exact H.tr_unico (baja hA a) (baja hB b) (baja hY y) hAB hYl hZ
    (by rw [inf_pl (sup_le a b)]; exact h1) (by rw [inf_pl (sup_le a y)]; exact h2)

/-- Un punto de un plano y otro de fuera: su recta corta al plano solo en el primero. -/
theorem no_alineado {π A W X : α} (hA : Pto o A) (hAπ : A ≤ π) (hW : Pto o W) (hWπ : ¬ W ≤ π)
    (hX : Pto o X) (hXπ : X ≤ π) (hne : X ≠ A) : ¬ X ≤ A ⊔ W :=
  fun h => hne (fuera_corta hA hAπ hW hWπ hX hXπ h)

/-- **La traslación no depende del plano.** -/
theorem T_indep (S : EspAf o Ω I) {A B X π₁ π₂ : α} (hA : Afin o Ω I A) (hB : Afin o Ω I B)
    (hX : Afin o Ω I X) (h₁ : Pla o π₁) (h₁Ω : π₁ ≤ Ω) (h₂ : Pla o π₂) (h₂Ω : π₂ ≤ Ω)
    (a₁ : A ≤ π₁) (b₁ : B ≤ π₁) (x₁ : X ≤ π₁) (a₂ : A ≤ π₂) (b₂ : B ≤ π₂) (x₂ : X ≤ π₂) :
    T o π₁ (π₁ ⊓ I) A B X = T o π₂ (π₂ ⊓ I) A B X := by
  by_cases hAB : A = B
  · subst hAB; rw [Carta.T_igual, Carta.T_igual]
  by_cases hXl : X ≤ A ⊔ B
  swap
  · rw [Carta.T_fuera hAB hXl, Carta.T_fuera hAB hXl, tr_pl a₁ b₁ x₁, tr_pl a₂ b₂ x₂]
  by_cases hππ : π₁ = π₂
  · subst hππ; rfl
  have H₁ := S.carta h₁ h₁Ω hA a₁
  have H₂ := S.carta h₂ h₂Ω hA a₂
  have rAB := (pto_inf hA.1 hB.1 hAB).2
  obtain ⟨W₁, hW₁', w₁⟩ := H₁.libre1 rAB
  obtain ⟨W₂, hW₂', w₂⟩ := H₂.libre1 rAB
  have hW₁ := subeA h₁Ω hW₁'
  have hW₂ := subeA h₂Ω hW₂'
  have e₁ : A ⊔ B ⊔ W₁ = π₁ :=
    pla_eq (plano_nc hA.1 hB.1 hW₁.1 hAB w₁) h₁ (sup_le (sup_le a₁ b₁) hW₁'.2.1)
  have e₂ : A ⊔ B ⊔ W₂ = π₂ :=
    pla_eq (plano_nc hA.1 hB.1 hW₂.1 hAB w₂) h₂ (sup_le (sup_le a₂ b₂) hW₂'.2.1)
  have f₁ : ¬ W₁ ≤ π₂ := fun h => hππ (pla_eq h₁ h₂ (e₁ ▸ sup_le (sup_le a₂ b₂) h))
  have f₂ : ¬ W₂ ≤ π₁ := fun h => hππ (pla_eq h₂ h₁ (e₂ ▸ sup_le (sup_le a₁ b₁) h)).symm
  set d := (A ⊔ B) ⊓ I with hd
  have pd : Pto o d := S.dir hA hB hAB
  have eAd : A ⊔ d = A ⊔ B := S.linea_dir hA hB hAB
  -- `X` no está en la paralela por `W`
  have aux {W π : α} (hπ : Pla o π) (hπΩ : π ≤ Ω) (a : A ≤ π) (b : B ≤ π) (x : X ≤ π)
      (hW : Afin o Ω I W) (wπ : W ≤ π) (w : ¬ W ≤ A ⊔ B) : ¬ X ≤ W ⊔ d := by
    intro hXW
    have H := S.carta hπ hπΩ hA a
    have := H.paralelas_corte (baja hA a) (baja hW wπ) pd
      (le_inf (inf_le_left.trans (sup_le a b)) inf_le_right) (eAd ▸ w) hX.1 (eAd ▸ hXl) hXW
    exact hX.2.2 (this ▸ inf_le_right)
  have g₁ := aux h₁ h₁Ω a₁ b₁ x₁ hW₁ hW₁'.2.1 w₁
  have g₂ := aux h₂ h₂Ω a₂ b₂ x₂ hW₂ hW₂'.2.1 w₂
  obtain ⟨p₁, p₁1, p₁2, p₁3, p₁4, p₁5, p₁6, p₁7⟩ := S.tr_spec hA hB hW₁ hAB w₁
  obtain ⟨p₂, p₂1, p₂2, p₂3, p₂4, p₂5, p₂6, p₂7⟩ := S.tr_spec hA hB hW₂ hAB w₂
  have dπ₁ : d ≤ π₁ := inf_le_left.trans (sup_le a₁ b₁)
  have dπ₂ : d ≤ π₂ := inf_le_left.trans (sup_le a₂ b₂)
  have q₁ := p₁1.trans (sup_le hW₁'.2.1 dπ₁)
  have q₂ := p₂1.trans (sup_le hW₂'.2.1 dπ₂)
  rw [H₁.T_rep (baja hA a₁) (baja hB b₁) hW₁' (baja hX x₁) hAB w₁
      (by rw [inf_pl (sup_le a₁ b₁)]; exact g₁),
    H₂.T_rep (baja hA a₂) (baja hB b₂) hW₂' (baja hX x₂) hAB w₂
      (by rw [inf_pl (sup_le a₂ b₂)]; exact g₂),
    tr_pl a₁ b₁ hW₁'.2.1, tr_pl a₂ b₂ hW₂'.2.1, tr_pl hW₁'.2.1 q₁ x₁, tr_pl hW₂'.2.1 q₂ x₂]
  set V₁ := Carta.tr I A B W₁
  set V₂ := Carta.tr I A B W₂
  have l₁ : W₁ ⊔ V₁ = W₁ ⊔ d := by rw [hd, ← p₁6, S.linea_dir hW₁ p₁ (Ne.symm p₁3)]
  have l₂ : W₂ ⊔ V₂ = W₂ ⊔ d := by rw [hd, ← p₂6, S.linea_dir hW₂ p₂ (Ne.symm p₂3)]
  obtain ⟨r, r1, r2, r3, r4, r5, r6, r7⟩ := S.tr_spec hW₁ p₁ hX (Ne.symm p₁3) (l₁ ▸ g₁)
  rw [p₁6] at r1
  set R := Carta.tr I W₁ V₁ X
  have hXdl : X ⊔ d ≤ A ⊔ B := sup_le hXl inf_le_left
  have hRl : R ≤ A ⊔ B := r1.trans hXdl
  -- paso 1: `V₁V₂ ∥ W₁W₂`
  have nW : W₁ ≠ W₂ := fun e => f₁ (e ▸ hW₂'.2.1)
  have nd : ¬ d ≤ W₁ ⊔ W₂ := by
    intro h
    have hdW : d ≠ W₁ := fun e => hW₁.2.2 (e ▸ inf_le_right)
    exact no_alineado hW₁.1 hW₁'.2.1 hW₂.1 f₂ pd dπ₁ hdW h
  have hρ := plano_nc hW₁.1 hW₂.1 pd nW nd
  have nA : ¬ A ≤ W₁ ⊔ W₂ ⊔ d := by
    intro h
    have hAB' : A ⊔ B ≤ W₁ ⊔ W₂ ⊔ d := eAd ▸ sup_le h le_sup_right
    have k₁ := pla_eq h₁ hρ (e₁ ▸ sup_le hAB' (le_sup_left.trans le_sup_left))
    exact f₂ (k₁ ▸ le_sup_right.trans le_sup_left)
  have nV : V₁ ≠ V₂ := by
    intro e
    have h := le_inf q₁ (e ▸ q₂)
    have hle : A ⊔ B ≤ π₁ ⊓ π₂ := le_inf (sup_le a₁ b₁) (sup_le a₂ b₂)
    have h3 : v (π₁ ⊓ π₂) < v π₁ :=
      v_lt_of_lt_of_le inf_le_left fun e => hππ (pla_eq h₁ h₂ (inf_eq_left.1 e))
    have h4 := v_mono hle
    have h5 := h₁.2; have h6 := rAB.2
    have := eq_of_le_v hle (by omega)
    exact p₁5 (this ▸ h)
  have nAW : A ≠ W₁ := fun e => w₁ (e ▸ le_sup_left)
  have s1 := S.prisma hA hW₁ hW₂ hB p₁ p₂ nAW
    (fun h => f₂ (h.trans (sup_le a₁ hW₁'.2.1))) (le_sup_left.trans le_sup_left)
    (le_sup_right.trans le_sup_left)
    (p₁1.trans (sup_le (le_sup_left.trans le_sup_left) le_sup_right))
    (p₂1.trans (sup_le (le_sup_right.trans le_sup_left) le_sup_right)) nA nV p₁2 p₂2
  -- paso 2: `V₂R ∥ W₂X`
  have nXW : ¬ X ≤ W₁ ⊔ W₂ :=
    no_alineado hW₁.1 hW₁'.2.1 hW₂.1 f₂ hX.1 x₁ (fun e => g₁ (e ▸ le_sup_left))
  have nVR : V₂ ≠ R := fun e => p₂5 (e ▸ hRl)
  have s2 := S.prisma hW₁ hW₂ hX p₁ p₂ r nW nXW hW₂'.2.1 x₂ q₂
    (hRl.trans (sup_le a₂ b₂)) f₁ nVR (S.en_dir p₁ p₂ nV s1) r2
  exact S.tr_unico hW₂ p₂ hX (Ne.symm p₂3) (l₂ ▸ g₂) r.1 (by rw [p₂6]; exact r1)
    (S.en_dir p₂ r nVR s2)

/-- Especificación de `hm` en el espacio. -/
theorem hm_spec (S : EspAf o Ω I) {O A B X : α} (hO : Afin o Ω I O) (hA : Afin o Ω I A)
    (hB : Afin o Ω I B) (hX : Afin o Ω I X) (hOA : O ≠ A) (hOB : O ≠ B) (hBl : B ≤ O ⊔ A)
    (hXl : ¬ X ≤ O ⊔ A) :
    Afin o Ω I (Carta.hm I O A B X) ∧ Carta.hm I O A B X ≤ O ⊔ X ∧
      Carta.hm I O A B X ≤ B ⊔ (A ⊔ X) ⊓ I ∧ Carta.hm I O A B X ≠ O ∧
      ¬ Carta.hm I O A B X ≤ O ⊔ A := by
  obtain ⟨π, hπ, hπΩ, c, a, x⟩ := S.plano3 hO hA hX
  have b := hBl.trans (sup_le c a)
  have H := S.carta hπ hπΩ hA a
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ :=
    H.hm_spec (baja hO c) (baja hA a) (baja hB b) (baja hX x) hOA hOB hBl hXl
  have h0' := subeA hπΩ h0
  rw [hm_pl a x] at *
  rw [inf_pl (sup_le a x)] at h2
  exact ⟨h0', h1, h2, h3, h4⟩

theorem hm_unico (S : EspAf o Ω I) {O A B X Z : α} (hO : Afin o Ω I O) (hA : Afin o Ω I A)
    (hB : Afin o Ω I B) (hX : Afin o Ω I X) (hOA : O ≠ A) (hOB : O ≠ B) (hBl : B ≤ O ⊔ A)
    (hXl : ¬ X ≤ O ⊔ A) (hZ : Pto o Z) (h1 : Z ≤ O ⊔ X) (h2 : Z ≤ B ⊔ (A ⊔ X) ⊓ I) :
    Z = Carta.hm I O A B X := by
  obtain ⟨π, hπ, hπΩ, c, a, x⟩ := S.plano3 hO hA hX
  have b := hBl.trans (sup_le c a)
  have H := S.carta hπ hπΩ hA a
  rw [← hm_pl a x]
  exact H.hm_unico (baja hO c) (baja hA a) (baja hB b) (baja hX x) hOA hOB hBl hXl hZ h1
    (by rw [inf_pl (sup_le a x)]; exact h2)

/-- **Transporte de una homotecia.** Si `E ↦ a` lleva `P` a `P'`, y `X` está en un plano por
`O, P` que no contiene a `E`, la imagen de `X` por `E ↦ a` es la de `P ↦ P'`. -/
theorem hm_transporte (S : EspAf o Ω I) {O E a P X ρ : α} (hO : Afin o Ω I O) (hE : Afin o Ω I E)
    (ha : Afin o Ω I a) (hP : Afin o Ω I P) (hX : Afin o Ω I X) (hOE : O ≠ E) (hOa : O ≠ a)
    (hal : a ≤ O ⊔ E) (hOρ : O ≤ ρ) (hPρ : P ≤ ρ) (hXρ : X ≤ ρ)
    (hEρ : ¬ E ≤ ρ) (hOP : O ≠ P) (hXP : ¬ X ≤ O ⊔ P) :
    Carta.hm I O E a X = Carta.hm I O P (Carta.hm I O E a P) X := by
  have fuera {Y : α} (hY : Afin o Ω I Y) (hYρ : Y ≤ ρ) (hOY : O ≠ Y) : ¬ Y ≤ O ⊔ E :=
    no_alineado hO.1 hOρ hE.1 hEρ hY.1 hYρ (Ne.symm hOY)
  have hOX : O ≠ X := fun e => hXP (e ▸ le_sup_left)
  have hPX : P ≠ X := fun e => hXP (e ▸ le_sup_right)
  obtain ⟨p, p1, p2, p3, -⟩ := S.hm_spec hO hE ha hP hOE hOa hal (fuera hP hPρ hOP)
  obtain ⟨x, x1, x2, x3, -⟩ := S.hm_spec hO hE ha hX hOE hOa hal (fuera hX hXρ hOX)
  set P' := Carta.hm I O E a P
  set X' := Carta.hm I O E a X
  have hne : P' ≠ X' := by
    intro e
    have rOP := (pto_inf hO.1 hP.1 hOP).2
    have e1 : O ⊔ P' = O ⊔ P := sup_eq_rec rOP hO.1 p.1 le_sup_left p1 (Ne.symm p3)
    have e2 : O ⊔ P' = O ⊔ X :=
      sup_eq_rec (pto_inf hO.1 hX.1 hOX).2 hO.1 p.1 le_sup_left (e ▸ x1) (Ne.symm p3)
    exact hXP (e1 ▸ e2 ▸ le_sup_right)
  have hEP : E ≠ P := fun e => hEρ (e ▸ hPρ)
  have hnX : ¬ X ≤ E ⊔ P := by
    rw [sup_comm]; exact no_alineado hP.1 hPρ hE.1 hEρ hX.1 hXρ (Ne.symm hPX)
  have s := S.prisma hE hP hX ha p x hEP hnX hPρ hXρ (p1.trans (sup_le hOρ hPρ))
    (x1.trans (sup_le hOρ hXρ)) hEρ hne p2 x2
  exact S.hm_unico hO hP p hX hOP (Ne.symm p3) p1 hXP x.1 x1 (S.en_dir p x hne s)

/-- **El producto no depende del plano.** -/
theorem mul_indep (S : EspAf o Ω I) {O E a X π₁ π₂ : α} (hO : Afin o Ω I O) (hE : Afin o Ω I E)
    (ha : Afin o Ω I a) (hX : Afin o Ω I X) (hOE : O ≠ E) (hal : a ≤ O ⊔ E)
    (h₁ : Pla o π₁) (h₁Ω : π₁ ≤ Ω) (h₂ : Pla o π₂) (h₂Ω : π₂ ≤ Ω)
    (c₁ : O ≤ π₁) (e₁ : E ≤ π₁) (x₁ : X ≤ π₁) (c₂ : O ≤ π₂) (e₂ : E ≤ π₂) (x₂ : X ≤ π₂) :
    mul o π₁ (π₁ ⊓ I) O E a X = mul o π₂ (π₂ ⊓ I) O E a X := by
  by_cases haO : a = O
  · subst haO; rw [Carta.mul_cero_izq, Carta.mul_cero_izq]
  rw [Carta.mul_de haO, Carta.mul_de haO]
  by_cases hEa : E = a
  · subst hEa; rw [Carta.Hm_igual, Carta.Hm_igual]
  by_cases hXl : X ≤ O ⊔ E
  swap
  · rw [Carta.Hm_fuera hEa hXl, Carta.Hm_fuera hEa hXl, hm_pl e₁ x₁, hm_pl e₂ x₂]
  by_cases hππ : π₁ = π₂
  · subst hππ; rfl
  have hOa : O ≠ a := Ne.symm haO
  have H₁ := S.carta h₁ h₁Ω hO c₁
  have H₂ := S.carta h₂ h₂Ω hO c₂
  have a₁ := hal.trans (sup_le c₁ e₁)
  have a₂ := hal.trans (sup_le c₂ e₂)
  have K₁ : Carta.Hom o π₁ (π₁ ⊓ I) O E a := ⟨baja hO c₁, baja hE e₁, baja ha a₁, hOE, hOa, hal⟩
  have K₂ : Carta.Hom o π₂ (π₂ ⊓ I) O E a := ⟨baja hO c₂, baja hE e₂, baja ha a₂, hOE, hOa, hal⟩
  by_cases hXO : X = O
  · subst hXO; rw [H₁.Hm_O K₁, H₂.Hm_O K₂]
  have rOE := (pto_inf hO.1 hE.1 hOE).2
  have eOX : O ⊔ X = O ⊔ E := sup_eq_rec rOE hO.1 hX.1 le_sup_left hXl (Ne.symm hXO)
  obtain ⟨W₁, hW₁', w₁⟩ := H₁.libre1 rOE
  obtain ⟨W₂, hW₂', w₂⟩ := H₂.libre1 rOE
  have hW₁ := subeA h₁Ω hW₁'
  have hW₂ := subeA h₂Ω hW₂'
  have g₁ : O ⊔ E ⊔ W₁ = π₁ :=
    pla_eq (plano_nc hO.1 hE.1 hW₁.1 hOE w₁) h₁ (sup_le (sup_le c₁ e₁) hW₁'.2.1)
  have g₂ : O ⊔ E ⊔ W₂ = π₂ :=
    pla_eq (plano_nc hO.1 hE.1 hW₂.1 hOE w₂) h₂ (sup_le (sup_le c₂ e₂) hW₂'.2.1)
  have f₁ : ¬ W₁ ≤ π₂ := fun h => hππ (pla_eq h₁ h₂ (g₁ ▸ sup_le (sup_le c₂ e₂) h))
  have f₂ : ¬ W₂ ≤ π₁ := fun h => hππ (pla_eq h₂ h₁ (g₂ ▸ sup_le (sup_le c₁ e₁) h)).symm
  have hOW₁ : O ≠ W₁ := fun e => w₁ (e ▸ le_sup_left)
  have hOW₂ : O ≠ W₂ := fun e => w₂ (e ▸ le_sup_left)
  have aux {W : α} (hW : Afin o Ω I W) (hOW : O ≠ W) (w : ¬ W ≤ O ⊔ E) : ¬ X ≤ O ⊔ W := by
    intro h
    have : O ⊔ X = O ⊔ W :=
      sup_eq_rec (pto_inf hO.1 hW.1 hOW).2 hO.1 hX.1 le_sup_left h (Ne.symm hXO)
    exact w (eOX ▸ this ▸ le_sup_right)
  have n₁ := aux hW₁ hOW₁ w₁
  have n₂ := aux hW₂ hOW₂ w₂
  obtain ⟨p₁, p₁1, -, p₁3, -⟩ := S.hm_spec hO hE ha hW₁ hOE hOa hal w₁
  obtain ⟨p₂, p₂1, -, p₂3, -⟩ := S.hm_spec hO hE ha hW₂ hOE hOa hal w₂
  rw [H₁.Hm_rep K₁ hW₁' (baja hX x₁) hEa w₁ n₁, H₂.Hm_rep K₂ hW₂' (baja hX x₂) hEa w₂ n₂,
    hm_pl e₁ hW₁'.2.1, hm_pl e₂ hW₂'.2.1, hm_pl hW₁'.2.1 x₁, hm_pl hW₂'.2.1 x₂]
  -- plano `O W₁ W₂`, que no contiene a `E`
  have nW : ¬ W₂ ≤ O ⊔ W₁ := fun h => f₂ (h.trans (sup_le c₁ hW₁'.2.1))
  have hρ := plano_nc hO.1 hW₁.1 hW₂.1 hOW₁ nW
  have nE : ¬ E ≤ O ⊔ W₁ ⊔ W₂ := by
    intro h
    have k := pla_eq h₁ hρ (g₁ ▸ sup_le (sup_le (le_sup_left.trans le_sup_left) h)
      (le_sup_right.trans le_sup_left))
    exact f₂ (k ▸ le_sup_right)
  have s1 := S.hm_transporte hO hE ha hW₁ hW₂ hOE hOa hal (le_sup_left.trans le_sup_left)
    (le_sup_right.trans le_sup_left) le_sup_right nE hOW₁ nW
  -- ahora `W₁ ↦ V₁`, plano `π₂`
  have s2 := S.hm_transporte hO hW₁ p₁ hW₂ hX hOW₁ (Ne.symm p₁3) p₁1 c₂ hW₂'.2.1 x₂ f₁ hOW₂ n₂
  rw [s2, ← s1]

end EspAf

end HilbertIIIV
