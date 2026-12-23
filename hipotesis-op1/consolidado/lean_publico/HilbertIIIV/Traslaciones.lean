import HilbertIIIV.Libre

/-!
# Veblen–Young, mitad algebraica (etapa 1): traslaciones de un plano desarguesiano

Marco de `Orden.Pasch` (retículo valuado de la opción 1), sobre un fondo `o` de **cualquier
nivel**. Se fija un plano `π` que cumple Desargues (por ejemplo, todo plano de una ventana
generada de altura ≥ 4 con tres puntos por recta: `desPl_de_ventana`) y una recta impropia
`h ≤ π`. Los puntos afines son los puntos de `π` fuera de `h` (`Afin`).

* `desargues_paralelas`: Desargues con centro impropio (el "pequeño Desargues" afín).
* `tr A B X`: la traslación que lleva `A` a `B`, aplicada a `X` fuera de la recta `AB`
  (cuarto vértice del paralelogramo `A B X'X`).
* `tr_cambio`: la traslación queda determinada por cualquier par `X ↦ tr A B X`.

No se agrega ningún axioma.
-/

set_option linter.unusedSectionVars false

namespace HilbertIIIV

open Resto Resto.Valuado Orden

variable {α : Type*} [Lattice α] [Valuado α]

/-! ## Desargues en un plano, como propiedad -/

/-- **El plano `π` cumple Desargues** (configuraciones no degeneradas). -/
def DesPl (o π : α) : Prop :=
  ∀ O P Q R P' Q' R' : α, Pto o O → Pto o P → Pto o Q → Pto o R → Pto o P' → Pto o Q' →
    Pto o R' → O ≤ π → P ≤ π → Q ≤ π → R ≤ π → P' ≤ π → Q' ≤ π → R' ≤ π →
    O ≠ P → O ≠ Q → O ≠ R → O ≠ P' → O ≠ Q' → O ≠ R' → P ≠ P' → Q ≠ Q' → R ≠ R' →
    P ≠ Q → ¬ R ≤ P ⊔ Q → P' ≠ Q' → ¬ R' ≤ P' ⊔ Q' →
    P' ≤ O ⊔ P → Q' ≤ O ⊔ Q → R' ≤ O ⊔ R →
    P ⊔ Q ≠ P' ⊔ Q' → P ⊔ R ≠ P' ⊔ R' → Q ⊔ R ≠ Q' ⊔ R' →
    ∃ ℓ, Rec o ℓ ∧ ℓ ≤ π ∧ (P ⊔ Q) ⊓ (P' ⊔ Q') ≤ ℓ ∧ (P ⊔ R) ⊓ (P' ⊔ R') ≤ ℓ ∧
      (Q ⊔ R) ⊓ (Q' ⊔ R') ≤ ℓ

/-- Todo plano de una ventana generada de altura ≥ 4 con tres puntos por recta cumple Desargues. -/
theorem desPl_de_ventana {o Ω π : α} (hg : Generada o Ω) (h3 : TresPuntos o Ω)
    (h4 : v o + 4 ≤ v Ω) (hπ : Pla o π) (hπΩ : π ≤ Ω) : DesPl o π := by
  intro O P Q R P' Q' R' hO hP hQ hR hP' hQ' hR' hOπ hPπ hQπ hRπ hP'π hQ'π hR'π
    hOP hOQ hOR hOP' hOQ' hOR' hPP hQQ hRR hPQ hRPQ hPQ' hRPQ' hPl hQl hRl l1 l2 l3
  exact desargues_en_ventana hg h3 h4 hπ hπΩ hO hP hQ hR hP' hQ' hR' hOπ hPπ hQπ hRπ hP'π
    hQ'π hR'π hOP hOQ hOR hOP' hOQ' hOR' hPP hQQ hRR hPQ hRPQ hPQ' hRPQ' hPl hQl hRl l1 l2 l3

/-! ## La carta: plano desarguesiano con recta impropia -/

/-- Plano `π` desarguesiano con una recta impropia `h`. -/
structure Carta (o π h : α) : Prop where
  pla : Pla o π
  rh : Rec o h
  hle : h ≤ π
  des : DesPl o π
  /-- Elección genérica: hay un punto afín fuera de hasta seis objetos que no contienen a `π`.
  Se deduce de que toda recta de `π` tenga al menos 8 puntos (`Carta.de_puntos`); excluye
  solo los planos finitos de orden ≤ 5. -/
  libre : ∀ L : List α, L.length ≤ 6 → (∀ l ∈ L, ¬ π ≤ l) → ∃ Z, Afin o π h Z ∧ ∀ l ∈ L, ¬ Z ≤ l

variable {o π h : α}

/-- **Carta desde el número de puntos**: plano desarguesiano con un punto afín y al menos 8
puntos por recta. -/
theorem Carta.de_puntos (hπ : Pla o π) (hh : Rec o h) (hhπ : h ≤ π) (hd : DesPl o π)
    (hA : ∃ P, Afin o π h P) (h8 : Puntos o π 8) : Carta o π h :=
  ⟨hπ, hh, hhπ, hd, fun L hl hL => libre_de_puntos hπ hh hhπ hA L (Puntos.mono h8 (by omega)) hL⟩

namespace Carta

/-- Dos rectas distintas del plano con un punto común: ese punto es su único punto común. -/
theorem unico (H : Carta o π h) {L M X Y : α} (hL : Rec o L) (hM : Rec o M) (hLπ : L ≤ π)
    (hMπ : M ≤ π) (hne : L ≠ M) (hX : Pto o X) (hXL : X ≤ L) (hXM : X ≤ M) (hY : Pto o Y)
    (hYL : Y ≤ L) (hYM : Y ≤ M) : Y = X := by
  by_contra hYX
  exact hne ((sup_eq_rec hL hY hX hYL hXL hYX).symm.trans (sup_eq_rec hM hY hX hYM hXM hYX))

/-- La dirección (punto impropio) de la recta por dos puntos afines distintos. -/
theorem dir (H : Carta o π h) {A B : α} (hA : Afin o π h A) (hB : Afin o π h B) (hAB : A ≠ B) :
    Pto o ((A ⊔ B) ⊓ h) :=
  (recta_afin H.pla H.rh H.hle hA hB hAB).2.2.2.1

/-- La recta por un punto afín `A` con dirección `d ≤ h`. -/
theorem por_dir (H : Carta o π h) {A d : α} (hA : Afin o π h A) (hd : Pto o d) (hdh : d ≤ h) :
    A ≠ d ∧ Rec o (A ⊔ d) ∧ A ⊔ d ≤ π ∧ A ⊔ d ≠ h ∧ (A ⊔ d) ⊓ h = d := by
  have hAd : A ≠ d := fun e => hA.2.2 (e ▸ hdh)
  have r := (pto_inf hA.1 hd hAd).2
  have hle : A ⊔ d ≤ π := sup_le hA.2.1 (hdh.trans H.hle)
  have hne : A ⊔ d ≠ h := fun e => hA.2.2 (e ▸ le_sup_left)
  exact ⟨hAd, r, hle, hne, corte_eq H.pla r H.rh hle H.hle hne hd le_sup_right hdh⟩

/-- Si un punto afín está en la recta `A ⊔ d` (dirección `d`), esa recta es `A ⊔` el punto. -/
theorem recta_dir (H : Carta o π h) {A B d : α} (hA : Afin o π h A) (hB : Afin o π h B)
    (hAB : A ≠ B) (hd : Pto o d) (hdh : d ≤ h) (hBl : B ≤ A ⊔ d) : A ⊔ B = A ⊔ d :=
  sup_eq_rec (H.por_dir hA hd hdh).2.1 hA.1 hB.1 le_sup_left hBl hAB

/-- La dirección de `A ⊔ B` cuando `B ≤ A ⊔ d`. -/
theorem dir_eq (H : Carta o π h) {A B d : α} (hA : Afin o π h A) (hB : Afin o π h B)
    (hAB : A ≠ B) (hd : Pto o d) (hdh : d ≤ h) (hBl : B ≤ A ⊔ d) : (A ⊔ B) ⊓ h = d := by
  rw [H.recta_dir hA hB hAB hd hdh hBl]; exact (H.por_dir hA hd hdh).2.2.2.2

/-- La recta por `A` con la dirección de `A ⊔ B` es `A ⊔ B`. -/
theorem linea_dir (H : Carta o π h) {A B : α} (hA : Afin o π h A) (hB : Afin o π h B)
    (hAB : A ≠ B) : A ⊔ (A ⊔ B) ⊓ h = A ⊔ B :=
  rec_eq (H.por_dir hA (H.dir hA hB hAB) inf_le_right).2.1 (recta_afin H.pla H.rh H.hle hA hB hAB).1
    (sup_le le_sup_left inf_le_left)

theorem linea_dir' (H : Carta o π h) {A B : α} (hA : Afin o π h A) (hB : Afin o π h B)
    (hAB : A ≠ B) : B ⊔ (A ⊔ B) ⊓ h = A ⊔ B :=
  rec_eq (H.por_dir hB (H.dir hA hB hAB) inf_le_right).2.1 (recta_afin H.pla H.rh H.hle hA hB hAB).1
    (sup_le le_sup_right inf_le_left)

/-- Dos rectas con un punto afín común y la misma dirección son iguales. -/
theorem misma_dir (H : Carta o π h) {A B C : α} (hA : Afin o π h A) (hB : Afin o π h B)
    (hC : Afin o π h C) (hAB : A ≠ B) (hAC : A ≠ C) (e : (A ⊔ B) ⊓ h = (A ⊔ C) ⊓ h) :
    C ≤ A ⊔ B := by
  have e1 := H.linea_dir hA hB hAB
  have e2 := H.linea_dir hA hC hAC
  rw [e] at e1
  calc C ≤ A ⊔ C := le_sup_right
    _ = A ⊔ (A ⊔ C) ⊓ h := e2.symm
    _ = A ⊔ B := e1

/-- Dos paralelas distintas `A ⊔ d`, `X ⊔ d` solo comparten el punto impropio `d`. -/
theorem paralelas_corte (H : Carta o π h) {A X d Y : α} (hA : Afin o π h A) (hX : Afin o π h X)
    (hd : Pto o d) (hdh : d ≤ h) (hXA : ¬ X ≤ A ⊔ d) (hY : Pto o Y) (h1 : Y ≤ A ⊔ d)
    (h2 : Y ≤ X ⊔ d) : Y = d := by
  have pA := H.por_dir hA hd hdh
  have pX := H.por_dir hX hd hdh
  exact H.unico pA.2.1 pX.2.1 pA.2.2.1 pX.2.2.1 (fun e => hXA (e ▸ le_sup_left)) hd le_sup_right
    le_sup_right hY h1 h2

/-! ## Desargues con centro impropio -/

/-- **Pequeño Desargues (afín).** Triángulos `ABC`, `A'B'C'` de puntos afines, con
`AA' ∥ BB' ∥ CC'` (tres paralelas distintas de dirección `d`), `AB ∥ A'B'` y `AC ∥ A'C'`.
Entonces `BC ∥ B'C'`. -/
theorem desargues_paralelas (H : Carta o π h) {d A B C A' B' C' : α} (hd : Pto o d)
    (hdh : d ≤ h) (hA : Afin o π h A) (hB : Afin o π h B) (hC : Afin o π h C)
    (hA' : Afin o π h A') (hB' : Afin o π h B') (hC' : Afin o π h C')
    (hAA : A ≠ A') (hBB : B ≠ B') (hCC : C ≠ C')
    (hAl : A' ≤ A ⊔ d) (hBl : B' ≤ B ⊔ d) (hCl : C' ≤ C ⊔ d)
    (hAB : A ≠ B) (hCAB : ¬ C ≤ A ⊔ B)
    (hBdA : ¬ B ≤ A ⊔ d) (hCdA : ¬ C ≤ A ⊔ d) (hCdB : ¬ C ≤ B ⊔ d)
    (pAB : (A ⊔ B) ⊓ h = (A' ⊔ B') ⊓ h) (pAC : (A ⊔ C) ⊓ h = (A' ⊔ C') ⊓ h) :
    (B ⊔ C) ⊓ h = (B' ⊔ C') ⊓ h := by
  have hAC : A ≠ C := fun e => hCAB (e ▸ le_sup_left)
  have hBC : B ≠ C := fun e => hCAB (e ▸ le_sup_right)
  have hdA : d ≠ A := fun e => hA.2.2 (e ▸ hdh)
  have hdB : d ≠ B := fun e => hB.2.2 (e ▸ hdh)
  have hdC : d ≠ C := fun e => hC.2.2 (e ▸ hdh)
  have hdA' : d ≠ A' := fun e => hA'.2.2 (e ▸ hdh)
  have hdB' : d ≠ B' := fun e => hB'.2.2 (e ▸ hdh)
  have hdC' : d ≠ C' := fun e => hC'.2.2 (e ▸ hdh)
  have hA'B' : A' ≠ B' := fun e => hA'.2.2 (H.paralelas_corte hA hB hd hdh hBdA hA'.1 hAl
    (e ▸ hBl) ▸ hdh)
  have hA'C' : A' ≠ C' := fun e => hA'.2.2 (H.paralelas_corte hA hC hd hdh hCdA hA'.1 hAl
    (e ▸ hCl) ▸ hdh)
  have hB'C' : B' ≠ C' := fun e => hB'.2.2 (H.paralelas_corte hB hC hd hdh hCdB hB'.1 hBl
    (e ▸ hCl) ▸ hdh)
  have rAB := recta_afin H.pla H.rh H.hle hA hB hAB
  have rAC := recta_afin H.pla H.rh H.hle hA hC hAC
  have rBC := recta_afin H.pla H.rh H.hle hB hC hBC
  have rAB' := recta_afin H.pla H.rh H.hle hA' hB' hA'B'
  have rAC' := recta_afin H.pla H.rh H.hle hA' hC' hA'C'
  have rBC' := recta_afin H.pla H.rh H.hle hB' hC' hB'C'
  have pA := H.por_dir hA hd hdh
  have pB := H.por_dir hB hd hdh
  -- lados distintos
  have lado {P Q P' : α} (hP : Afin o π h P) (hQ : Afin o π h Q) (hP' : Afin o π h P')
      (hPQ : P ≠ Q) (hPP : P ≠ P') (hQl : ¬ Q ≤ P ⊔ d) (hP'l : P' ≤ P ⊔ d) (hP'Q : P' ≤ P ⊔ Q) :
      False := by
    have rPQ := recta_afin H.pla H.rh H.hle hP hQ hPQ
    have pP := H.por_dir hP hd hdh
    exact hPP (H.unico rPQ.1 pP.2.1 rPQ.2.1 pP.2.2.1 (fun e => hQl (e ▸ le_sup_right)) hP.1
      le_sup_left le_sup_left hP'.1 hP'Q hP'l).symm
  have l1 : A ⊔ B ≠ A' ⊔ B' := fun e => lado hA hB hA' hAB hAA hBdA hAl (e ▸ le_sup_left)
  have l2 : A ⊔ C ≠ A' ⊔ C' := fun e => lado hA hC hA' hAC hAA hCdA hAl (e ▸ le_sup_left)
  have l3 : B ⊔ C ≠ B' ⊔ C' := fun e => lado hB hC hB' hBC hBB hCdB hBl (e ▸ le_sup_left)
  -- `A'B'C'` no degenerado
  have hC'AB : ¬ C' ≤ A' ⊔ B' := by
    intro hc
    have e : A' ⊔ C' = A' ⊔ B' := sup_eq_rec rAB'.1 hA'.1 hC'.1 le_sup_left hc hA'C'
    exact hCAB (H.misma_dir hA hB hC hAB hAC (by rw [pAB, pAC, e]))
  -- Desargues con centro `d`
  obtain ⟨ℓ, hℓ, hℓπ, hX, hY, hZ⟩ := H.des d A B C A' B' C' hd hA.1 hB.1 hC.1 hA'.1 hB'.1
    hC'.1 (hdh.trans H.hle) hA.2.1 hB.2.1 hC.2.1 hA'.2.1 hB'.2.1 hC'.2.1 hdA hdB hdC hdA' hdB'
    hdC' hAA hBB hCC hAB hCAB hA'B' hC'AB (sup_comm A d ▸ hAl) (sup_comm B d ▸ hBl)
    (sup_comm C d ▸ hCl) l1 l2 l3
  -- los dos primeros cortes son las direcciones `x`, `y`
  have ex : (A ⊔ B) ⊓ (A' ⊔ B') = (A ⊔ B) ⊓ h :=
    corte_eq H.pla rAB.1 rAB'.1 rAB.2.1 rAB'.2.1 l1 rAB.2.2.2.1 inf_le_left
      (pAB ▸ inf_le_left)
  have ey : (A ⊔ C) ⊓ (A' ⊔ C') = (A ⊔ C) ⊓ h :=
    corte_eq H.pla rAC.1 rAC'.1 rAC.2.1 rAC'.2.1 l2 rAC.2.2.2.1 inf_le_left
      (pAC ▸ inf_le_left)
  rw [ex] at hX
  rw [ey] at hY
  have hxy : (A ⊔ B) ⊓ h ≠ (A ⊔ C) ⊓ h := fun e => hCAB (H.misma_dir hA hB hC hAB hAC e)
  have eℓ : ℓ = h := by
    have e1 := sup_eq_rec hℓ rAB.2.2.2.1 rAC.2.2.2.1 hX hY hxy
    have e2 := sup_eq_rec H.rh rAB.2.2.2.1 rAC.2.2.2.1 inf_le_right inf_le_right hxy
    exact e1.symm.trans e2
  rw [eℓ] at hZ
  have hZp : Pto o ((B ⊔ C) ⊓ (B' ⊔ C')) :=
    corte H.pla rBC.1 rBC'.1 rBC.2.1 rBC'.2.1 l3
  have e1 := corte_eq H.pla rBC.1 H.rh rBC.2.1 H.hle rBC.2.2.1 hZp inf_le_left hZ
  have e2 := corte_eq H.pla rBC'.1 H.rh rBC'.2.1 H.hle rBC'.2.2.1 hZp inf_le_right hZ
  rw [e1, e2]

/-! ## La traslación por un paralelogramo -/

/-- `tr h A B X`: el cuarto vértice del paralelogramo `A B Y X` (la imagen de `X` por la
traslación que lleva `A` a `B`), para `X` fuera de la recta `AB`. -/
def tr (h A B X : α) : α := (X ⊔ (A ⊔ B) ⊓ h) ⊓ (B ⊔ (A ⊔ X) ⊓ h)

theorem tr_spec (H : Carta o π h) {A B X : α} (hA : Afin o π h A) (hB : Afin o π h B)
    (hX : Afin o π h X) (hAB : A ≠ B) (hXl : ¬ X ≤ A ⊔ B) :
    Afin o π h (tr h A B X) ∧ tr h A B X ≤ X ⊔ (A ⊔ B) ⊓ h ∧
      tr h A B X ≤ B ⊔ (A ⊔ X) ⊓ h ∧ tr h A B X ≠ X ∧ tr h A B X ≠ B ∧
      ¬ tr h A B X ≤ A ⊔ B ∧ (X ⊔ tr h A B X) ⊓ h = (A ⊔ B) ⊓ h ∧
      (B ⊔ tr h A B X) ⊓ h = (A ⊔ X) ⊓ h := by
  have hAX : A ≠ X := fun e => hXl (e ▸ le_sup_left)
  have hd := H.dir hA hB hAB
  have he := H.dir hA hX hAX
  have pX := H.por_dir hX hd inf_le_right
  have pB := H.por_dir hB he inf_le_right
  have eB : B ⊔ (A ⊔ B) ⊓ h = A ⊔ B := H.linea_dir' hA hB hAB
  have eX : X ⊔ (A ⊔ X) ⊓ h = A ⊔ X := H.linea_dir' hA hX hAX
  -- `B` no está en la paralela a `AB` por `X`
  have hBX : ¬ B ≤ X ⊔ (A ⊔ B) ⊓ h := by
    intro hB'
    have hBX' : B ≠ X := fun e => hXl (e ▸ le_sup_right)
    have : B ⊔ (A ⊔ B) ⊓ h = X ⊔ (A ⊔ B) ⊓ h :=
      rec_eq (H.por_dir hB hd inf_le_right).2.1 pX.2.1 (sup_le hB' le_sup_right)
    exact hXl (eB ▸ this ▸ le_sup_left)
  have hne : X ⊔ (A ⊔ B) ⊓ h ≠ B ⊔ (A ⊔ X) ⊓ h := fun e => hBX (e ▸ le_sup_left)
  have hY : Pto o (tr h A B X) := corte H.pla pX.2.1 pB.2.1 pX.2.2.1 pB.2.2.1 hne
  have hYπ : tr h A B X ≤ π := inf_le_left.trans pX.2.2.1
  have h1 : tr h A B X ≤ X ⊔ (A ⊔ B) ⊓ h := inf_le_left
  have h2 : tr h A B X ≤ B ⊔ (A ⊔ X) ⊓ h := inf_le_right
  have hYh : ¬ tr h A B X ≤ h := by
    intro hYh
    have e1 := H.unico pX.2.1 H.rh pX.2.2.1 H.hle pX.2.2.2.1 hd le_sup_right inf_le_right hY h1 hYh
    have e2 := H.unico pB.2.1 H.rh pB.2.2.1 H.hle pB.2.2.2.1 he le_sup_right inf_le_right hY h2 hYh
    exact hXl (H.misma_dir hA hB hX hAB hAX (e1.symm.trans e2))
  have hYa : Afin o π h (tr h A B X) := ⟨hY, hYπ, hYh⟩
  have hYX : tr h A B X ≠ X := by
    intro e
    have hXB : X ≤ B ⊔ (A ⊔ X) ⊓ h := calc X = tr h A B X := e.symm
      _ ≤ _ := h2
    have : X ⊔ (A ⊔ X) ⊓ h = B ⊔ (A ⊔ X) ⊓ h :=
      rec_eq (H.por_dir hX he inf_le_right).2.1 pB.2.1 (sup_le hXB le_sup_right)
    have hBAX : B ≤ A ⊔ X := eX ▸ this ▸ le_sup_left
    have : A ⊔ B = A ⊔ X :=
      sup_eq_rec (recta_afin H.pla H.rh H.hle hA hX hAX).1 hA.1 hB.1 le_sup_left hBAX hAB
    exact hXl (this ▸ le_sup_right)
  have hYB : tr h A B X ≠ B := fun e => hBX (calc B = tr h A B X := e.symm
    _ ≤ _ := h1)
  have hYl : ¬ tr h A B X ≤ A ⊔ B := by
    intro hYl
    have hXd : ¬ X ≤ B ⊔ (A ⊔ B) ⊓ h := by rw [eB]; exact hXl
    have := H.paralelas_corte hB hX hd inf_le_right hXd hY (by rw [eB]; exact hYl) h1
    exact hYh (this ▸ inf_le_right)
  refine ⟨hYa, h1, h2, hYX, hYB, hYl, ?_, ?_⟩
  · exact H.dir_eq hX hYa (Ne.symm hYX) hd inf_le_right h1
  · exact H.dir_eq hB hYa (Ne.symm hYB) he inf_le_right h2

/-- **La traslación queda determinada por cualquier par.** Si `X'` es la imagen de `X` por la
traslación `A ↦ B`, la traslación `X ↦ X'` da la misma imagen de `Y` (para `Y` en posición
general). -/
theorem tr_cambio (H : Carta o π h) {A B X Y : α} (hA : Afin o π h A) (hB : Afin o π h B)
    (hX : Afin o π h X) (hY : Afin o π h Y) (hAB : A ≠ B) (hXl : ¬ X ≤ A ⊔ B)
    (hYl : ¬ Y ≤ A ⊔ B) (hYX : ¬ Y ≤ X ⊔ (A ⊔ B) ⊓ h) (hYAX : ¬ Y ≤ A ⊔ X) :
    tr h X (tr h A B X) Y = tr h A B Y := by
  have hAX : A ≠ X := fun e => hXl (e ▸ le_sup_left)
  have hd := H.dir hA hB hAB
  obtain ⟨hX', hX'1, hX'2, hX'X, -, -, dXX, dBX⟩ := H.tr_spec hA hB hX hAB hXl
  obtain ⟨hY', hY'1, hY'2, hY'Y, -, -, -, dBY⟩ := H.tr_spec hA hB hY hAB hYl
  set d := (A ⊔ B) ⊓ h
  set X' := tr h A B X
  set Y' := tr h A B Y
  have eA : A ⊔ d = A ⊔ B := H.linea_dir hA hB hAB
  have hAY : A ≠ Y := fun e => hYl (e ▸ le_sup_left)
  -- pequeño Desargues: `XY ∥ X'Y'`
  have par : (X ⊔ Y) ⊓ h = (X' ⊔ Y') ⊓ h :=
    H.desargues_paralelas hd inf_le_right hA hX hY hB hX' hY' hAB (Ne.symm hX'X) (Ne.symm hY'Y)
      (eA ▸ le_sup_right) hX'1 hY'1 hAX hYAX (eA ▸ hXl) (eA ▸ hYl) hYX dBX.symm dBY.symm
  -- `X' ≠ Y'`, en paralelas distintas
  have hX'Y' : X' ≠ Y' := by
    intro e
    have := H.paralelas_corte hX hY hd inf_le_right hYX hX'.1 hX'1 (e ▸ hY'1)
    exact hX'.2.2 (this ▸ inf_le_right)
  have hXY : X ≠ Y := fun e => hYX (e ▸ le_sup_left)
  -- la traslación `X ↦ X'` aplicada a `Y`
  show (Y ⊔ (X ⊔ X') ⊓ h) ⊓ (X' ⊔ (X ⊔ Y) ⊓ h) = Y'
  rw [dXX, par, H.linea_dir hX' hY' hX'Y']
  have pY := H.por_dir hY hd inf_le_right
  have rXY' := recta_afin H.pla H.rh H.hle hX' hY' hX'Y'
  have hX'Yd : ¬ X' ≤ Y ⊔ d := by
    intro hh
    have hXYd : ¬ X ≤ Y ⊔ d := by
      intro hh'
      have : Y ⊔ d = X ⊔ d := rec_eq pY.2.1 (H.por_dir hX hd inf_le_right).2.1
        (sup_le (by
          have := rec_eq (H.por_dir hX hd inf_le_right).2.1 pY.2.1 (sup_le hh' le_sup_right)
          exact this ▸ le_sup_left) le_sup_right)
      exact hYX (this ▸ le_sup_left)
    have := H.paralelas_corte hY hX hd inf_le_right hXYd hX'.1 hh hX'1
    exact hX'.2.2 (this ▸ inf_le_right)
  have hne : Y ⊔ d ≠ X' ⊔ Y' := fun e => hX'Yd (e ▸ le_sup_left)
  exact corte_eq H.pla pY.2.1 rXY'.1 pY.2.2.1 rXY'.2.1 hne hY'.1 hY'1 le_sup_right

/-! ## Lemas de posición general -/

theorem no_plano (H : Carta o π h) {l : α} (hl : Rec o l) : ¬ π ≤ l := by
  intro hle
  have := v_mono hle
  rw [H.pla.2, hl.2] at this; omega

theorem par_simetrica (H : Carta o π h) {Y W d : α} (hY : Afin o π h Y) (hW : Afin o π h W)
    (hd : Pto o d) (hdh : d ≤ h) (hYW : Y ≤ W ⊔ d) : W ≤ Y ⊔ d := by
  have e := rec_eq (H.por_dir hY hd hdh).2.1 (H.por_dir hW hd hdh).2.1 (sup_le hYW le_sup_right)
  rw [e]; exact le_sup_left

theorem recta_simetrica {P Y W : α} (hP : Pto o P) (hY : Pto o Y) (hW : Pto o W) (hPY : P ≠ Y)
    (hPW : P ≠ W) (hYW : Y ≤ P ⊔ W) : W ≤ P ⊔ Y := by
  have e := rec_eq (pto_inf hP hY hPY).2 (pto_inf hP hW hPW).2 (sup_le le_sup_left hYW)
  rw [e]; exact le_sup_right

/-- `tr A B X` vuelve: la traslación `X ↦ X'` lleva `A` a `B`. -/
theorem tr_simetrico (H : Carta o π h) {A B X : α} (hA : Afin o π h A) (hB : Afin o π h B)
    (hX : Afin o π h X) (hAB : A ≠ B) (hXl : ¬ X ≤ A ⊔ B) :
    tr h X (tr h A B X) A = B := by
  obtain ⟨hX', h1, h2, hX'X, hX'B, -, dXX, dBX⟩ := H.tr_spec hA hB hX hAB hXl
  have hAX : A ≠ X := fun e => hXl (e ▸ le_sup_left)
  show (A ⊔ (X ⊔ tr h A B X) ⊓ h) ⊓ (tr h A B X ⊔ (X ⊔ A) ⊓ h) = B
  rw [dXX, H.linea_dir hA hB hAB, sup_comm X A]
  have e1 : tr h A B X ⊔ (A ⊔ X) ⊓ h = B ⊔ (A ⊔ X) ⊓ h := by
    rw [← dBX, H.linea_dir' hB hX' (Ne.symm hX'B), H.linea_dir hB hX' (Ne.symm hX'B)]
  rw [e1]
  have hd := H.dir hA hX hAX
  have pB := H.por_dir hB hd inf_le_right
  have rAB := recta_afin H.pla H.rh H.hle hA hB hAB
  have hne : A ⊔ B ≠ B ⊔ (A ⊔ X) ⊓ h := by
    intro e
    have : (A ⊔ X) ⊓ h ≤ A ⊔ B := e ▸ le_sup_right
    have e2 : A ⊔ (A ⊔ X) ⊓ h ≤ A ⊔ B := sup_le le_sup_left this
    rw [H.linea_dir hA hX hAX] at e2
    exact hXl (le_sup_right.trans e2)
  exact corte_eq H.pla rAB.1 pB.2.1 rAB.2.1 pB.2.2.1 hne hB.1 le_sup_right le_sup_left

/-- La recta `Q ⊔ tr P P' Q` es la paralela a `PP'` por `Q`. -/
theorem linea_tr (H : Carta o π h) {P P' Q : α} (hP : Afin o π h P) (hP' : Afin o π h P')
    (hQ : Afin o π h Q) (hPP : P ≠ P') (hQl : ¬ Q ≤ P ⊔ P') :
    Q ⊔ tr h P P' Q = Q ⊔ (P ⊔ P') ⊓ h := by
  obtain ⟨hQ', -, -, hQ'Q, -, -, dQQ, -⟩ := H.tr_spec hP hP' hQ hPP hQl
  rw [← dQQ, H.linea_dir hQ hQ' (Ne.symm hQ'Q)]

/-- **Dos pares equivalentes dan la misma traslación.** Si `Q' = tr P P' Q`, las traslaciones
`P ↦ P'` y `Q ↦ Q'` coinciden en todo punto fuera de las dos paralelas `PP'` y `QQ'`. -/
theorem tr_dos_pares (H : Carta o π h) {P P' Q Y : α} (hP : Afin o π h P) (hP' : Afin o π h P')
    (hQ : Afin o π h Q) (hY : Afin o π h Y) (hPP : P ≠ P') (hQl : ¬ Q ≤ P ⊔ P')
    (hYl : ¬ Y ≤ P ⊔ P') (hYQ : ¬ Y ≤ Q ⊔ (P ⊔ P') ⊓ h) :
    tr h Q (tr h P P' Q) Y = tr h P P' Y := by
  by_cases hYPQ : Y ≤ P ⊔ Q
  swap
  · exact H.tr_cambio hP hP' hQ hY hPP hQl hYl hYQ hYPQ
  set d := (P ⊔ P') ⊓ h
  have hd := H.dir hP hP' hPP
  have hPQ : P ≠ Q := fun e => hQl (e ▸ le_sup_left)
  have hPY : P ≠ Y := fun e => hYl (e ▸ le_sup_left)
  have rPQ := recta_afin H.pla H.rh H.hle hP hQ hPQ
  have pQ := H.por_dir hQ hd inf_le_right
  have pY := H.por_dir hY hd inf_le_right
  have rPP := recta_afin H.pla H.rh H.hle hP hP' hPP
  obtain ⟨W, hW, hWL⟩ := H.libre [P ⊔ P', Q ⊔ d, Y ⊔ d, P ⊔ Q] (by simp)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨H.no_plano rPP.1, H.no_plano pQ.2.1, H.no_plano pY.2.1, H.no_plano rPQ.1⟩)
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hWL
  obtain ⟨hW1, hW2, hW3, hW4⟩ := hWL
  have hYW : ¬ Y ≤ W ⊔ d := fun hh => hW3 (H.par_simetrica hY hW hd inf_le_right hh)
  have ePY : P ⊔ Y = P ⊔ Q := sup_eq_rec rPQ.1 hP.1 hY.1 le_sup_left hYPQ hPY
  have hPW : P ≠ W := fun e => hW4 (e ▸ le_sup_left)
  have hYPW : ¬ Y ≤ P ⊔ W := fun hh =>
    hW4 (ePY ▸ recta_simetrica hP.1 hY.1 hW.1 hPY hPW hh)
  -- `Q ⊔ Y = P ⊔ Q` también
  have hQY : Q ≠ Y := fun e => hYQ (e ▸ le_sup_left)
  have eQY : Q ⊔ Y = P ⊔ Q := sup_eq_rec rPQ.1 hQ.1 hY.1 le_sup_right hYPQ hQY
  have hQW : Q ≠ W := fun e => hW4 (e ▸ le_sup_right)
  have hYQW : ¬ Y ≤ Q ⊔ W := fun hh =>
    hW4 (eQY ▸ recta_simetrica hQ.1 hY.1 hW.1 hQY hQW hh)
  obtain ⟨hQ', -, -, hQ'Q, -, -, dQQ, -⟩ := H.tr_spec hP hP' hQ hPP hQl
  set Q' := tr h P P' Q
  have eQQ : Q ⊔ Q' = Q ⊔ d := H.linea_tr hP hP' hQ hPP hQl
  -- `W' = tr P P' W = tr Q Q' W`
  have e1 : tr h W (tr h P P' W) Y = tr h P P' Y := H.tr_cambio hP hP' hW hY hPP hW1 hYl hYW hYPW
  have e2 : tr h Q Q' W = tr h P P' W := H.tr_cambio hP hP' hQ hW hPP hQl hW1 hW2 hW4
  have e3 : tr h W (tr h Q Q' W) Y = tr h Q Q' Y :=
    H.tr_cambio hQ hQ' hW hY (Ne.symm hQ'Q) (eQQ ▸ hW2) (eQQ ▸ hYQ) (dQQ ▸ hYW) hYQW
  rw [← e3, e2, e1]

end Carta

/-! ## La traslación total -/

open Classical in
/-- Un punto auxiliar fuera de la recta `AB`. -/
noncomputable def aux (o π h A B : α) : α :=
  if hex : ∃ Z, Afin o π h Z ∧ ¬ Z ≤ A ⊔ B then Classical.choose hex else A

open Classical in
/-- **La traslación que lleva `A` a `B`**, definida en todo punto afín: fuera de la recta `AB`
por el paralelogramo, y sobre ella a través del punto auxiliar. -/
noncomputable def T (o π h A B Y : α) : α :=
  if A = B then Y else if Y ≤ A ⊔ B then
    Carta.tr h (aux o π h A B) (Carta.tr h A B (aux o π h A B)) Y
  else Carta.tr h A B Y

namespace Carta

theorem aux_spec (H : Carta o π h) {A B : α} (hA : Afin o π h A) (hB : Afin o π h B)
    (hAB : A ≠ B) : Afin o π h (aux o π h A B) ∧ ¬ aux o π h A B ≤ A ⊔ B := by
  have rAB := recta_afin H.pla H.rh H.hle hA hB hAB
  obtain ⟨Z, hZ, hZL⟩ := H.libre [A ⊔ B] (by simp) (by simpa using H.no_plano rAB.1)
  have hex : ∃ Z, Afin o π h Z ∧ ¬ Z ≤ A ⊔ B := ⟨Z, hZ, by simpa using hZL⟩
  rw [aux, dif_pos hex]
  exact Classical.choose_spec hex

theorem T_igual (A Y : α) : T o π h A A Y = Y := by simp [T]

theorem T_fuera {A B Y : α} (hAB : A ≠ B) (hY : ¬ Y ≤ A ⊔ B) : T o π h A B Y = tr h A B Y := by
  simp [T, hAB, hY]

theorem T_sobre {A B Y : α} (hAB : A ≠ B) (hY : Y ≤ A ⊔ B) :
    T o π h A B Y = tr h (aux o π h A B) (tr h A B (aux o π h A B)) Y := by
  simp [T, hAB, hY]

/-- **La traslación `A ↦ B` se calcula con cualquier punto `W` fuera de `AB`** (para los `Y`
fuera de la paralela a `AB` por `W`). -/
theorem T_rep (H : Carta o π h) {A B W Y : α} (hA : Afin o π h A) (hB : Afin o π h B)
    (hW : Afin o π h W) (hY : Afin o π h Y) (hAB : A ≠ B) (hWl : ¬ W ≤ A ⊔ B)
    (hYW : ¬ Y ≤ W ⊔ (A ⊔ B) ⊓ h) : T o π h A B Y = tr h W (tr h A B W) Y := by
  set d := (A ⊔ B) ⊓ h
  have hd := H.dir hA hB hAB
  by_cases hYl : Y ≤ A ⊔ B
  swap
  · rw [T_fuera hAB hYl]; exact (H.tr_dos_pares hA hB hW hY hAB hWl hYl hYW).symm
  rw [T_sobre hAB hYl]
  obtain ⟨hZ, hZl⟩ := H.aux_spec hA hB hAB
  set Z := aux o π h A B
  have rAB := recta_afin H.pla H.rh H.hle hA hB hAB
  have pZ := H.por_dir hZ hd inf_le_right
  have pW := H.por_dir hW hd inf_le_right
  have pY := H.por_dir hY hd inf_le_right
  obtain ⟨W2, hW2, hL⟩ := H.libre [A ⊔ B, Z ⊔ d, W ⊔ d, Y ⊔ d] (by simp)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨H.no_plano rAB.1, H.no_plano pZ.2.1, H.no_plano pW.2.1, H.no_plano pY.2.1⟩)
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hL
  obtain ⟨h1, h2, h3, h4⟩ := hL
  have eA : A ⊔ d = A ⊔ B := H.linea_dir hA hB hAB
  obtain ⟨hZ', -, -, hZ'Z, -, -, dZZ, -⟩ := H.tr_spec hA hB hZ hAB hZl
  obtain ⟨hW', -, -, hW'W, -, -, dWW, -⟩ := H.tr_spec hA hB hW hAB hWl
  have eZ := H.linea_tr hA hB hZ hAB hZl
  have eW := H.linea_tr hA hB hW hAB hWl
  have hYW2 : ¬ Y ≤ W2 ⊔ d := fun hh => h4 (H.par_simetrica hY hW2 hd inf_le_right hh)
  have hYZ : ¬ Y ≤ Z ⊔ d := by
    intro hh
    have hZA : ¬ Z ≤ A ⊔ d := eA ▸ hZl
    have := H.paralelas_corte hA hZ hd inf_le_right hZA hY.1 (by rw [eA]; exact hYl) hh
    exact hY.2.2 (this ▸ inf_le_right)
  -- `tr Z Z' W2 = tr A B W2 = tr W W' W2`
  have a : tr h Z (tr h A B Z) W2 = tr h A B W2 := H.tr_dos_pares hA hB hZ hW2 hAB hZl h1 h2
  have b : tr h W (tr h A B W) W2 = tr h A B W2 := H.tr_dos_pares hA hB hW hW2 hAB hWl h1 h3
  have c : tr h W2 (tr h Z (tr h A B Z) W2) Y = tr h Z (tr h A B Z) Y :=
    H.tr_dos_pares hZ hZ' hW2 hY (Ne.symm hZ'Z) (eZ ▸ h2) (eZ ▸ hYZ) (dZZ ▸ hYW2)
  have e : tr h W2 (tr h W (tr h A B W) W2) Y = tr h W (tr h A B W) Y :=
    H.tr_dos_pares hW hW' hW2 hY (Ne.symm hW'W) (eW ▸ h3) (eW ▸ hYW) (dWW ▸ hYW2)
  rw [← c, a, ← e, b]

/-- La traslación `A ↦ B` lleva cada punto afín `X` a un punto afín de la paralela a `AB` por
`X`, distinto de `X`. -/
theorem T_spec (H : Carta o π h) {A B X : α} (hA : Afin o π h A) (hB : Afin o π h B)
    (hX : Afin o π h X) (hAB : A ≠ B) :
    Afin o π h (T o π h A B X) ∧ T o π h A B X ≠ X ∧ T o π h A B X ≤ X ⊔ (A ⊔ B) ⊓ h := by
  set d := (A ⊔ B) ⊓ h
  have hd := H.dir hA hB hAB
  have rAB := recta_afin H.pla H.rh H.hle hA hB hAB
  have pX := H.por_dir hX hd inf_le_right
  obtain ⟨W, hW, hL⟩ := H.libre [A ⊔ B, X ⊔ d] (by simp)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨H.no_plano rAB.1, H.no_plano pX.2.1⟩)
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hL
  have hXW : ¬ X ≤ W ⊔ d := fun hh => hL.2 (H.par_simetrica hX hW hd inf_le_right hh)
  rw [H.T_rep hA hB hW hX hAB hL.1 hXW]
  obtain ⟨hW', -, -, hW'W, -, -, dWW, -⟩ := H.tr_spec hA hB hW hAB hL.1
  have eW := H.linea_tr hA hB hW hAB hL.1
  obtain ⟨hX', h1, -, hX'X, -, -, -, -⟩ :=
    H.tr_spec hW hW' hX (Ne.symm hW'W) (eW ▸ hXW)
  exact ⟨hX', hX'X, by have := h1; rwa [dWW] at this⟩

/-- La traslación `A ↦ B` lleva `A` a `B`. -/
theorem T_A (H : Carta o π h) {A B : α} (hA : Afin o π h A) (hB : Afin o π h B) :
    T o π h A B A = B := by
  by_cases hAB : A = B
  · subst hAB; exact T_igual A A
  have rAB := recta_afin H.pla H.rh H.hle hA hB hAB
  obtain ⟨W, hW, hL⟩ := H.libre [A ⊔ B] (by simp) (by simpa using H.no_plano rAB.1)
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hL
  have hd := H.dir hA hB hAB
  have hAW : ¬ A ≤ W ⊔ (A ⊔ B) ⊓ h := by
    intro hh
    have := H.par_simetrica hA hW hd inf_le_right hh
    rw [H.linea_dir hA hB hAB] at this
    exact hL this
  rw [H.T_rep hA hB hW hA hAB hL hAW]
  exact H.tr_simetrico hA hB hW hAB hL

/-- **La traslación queda determinada por cualquier par**: `T A B = T X (T A B X)`. -/
theorem T_cambio (H : Carta o π h) {A B X Y : α} (hA : Afin o π h A) (hB : Afin o π h B)
    (hX : Afin o π h X) (hY : Afin o π h Y) :
    T o π h X (T o π h A B X) Y = T o π h A B Y := by
  by_cases hAB : A = B
  · subst hAB; rw [T_igual, T_igual, T_igual]
  set d := (A ⊔ B) ⊓ h
  have hd := H.dir hA hB hAB
  have rAB := recta_afin H.pla H.rh H.hle hA hB hAB
  obtain ⟨hX', hX'X, hX'l⟩ := H.T_spec hA hB hX hAB
  set X' := T o π h A B X
  have eXX : X ⊔ X' = X ⊔ d :=
    sup_eq_rec (H.por_dir hX hd inf_le_right).2.1 hX.1 hX'.1 le_sup_left hX'l (Ne.symm hX'X)
  have dXX : (X ⊔ X') ⊓ h = d := by rw [eXX]; exact (H.por_dir hX hd inf_le_right).2.2.2.2
  have pX := H.por_dir hX hd inf_le_right
  have pY := H.por_dir hY hd inf_le_right
  obtain ⟨W, hW, hL⟩ := H.libre [A ⊔ B, X ⊔ d, Y ⊔ d] (by simp)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨H.no_plano rAB.1, H.no_plano pX.2.1, H.no_plano pY.2.1⟩)
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hL
  obtain ⟨h1, h2, h3⟩ := hL
  have hYW : ¬ Y ≤ W ⊔ d := fun hh => h3 (H.par_simetrica hY hW hd inf_le_right hh)
  have hXW : ¬ X ≤ W ⊔ d := fun hh => h2 (H.par_simetrica hX hW hd inf_le_right hh)
  obtain ⟨hW', -, -, hW'W, -, -, dWW, -⟩ := H.tr_spec hA hB hW hAB h1
  have eW := H.linea_tr hA hB hW hAB h1
  -- `X' = tr W W' X`, luego `tr X X' W = W'`
  have eX' : X' = tr h W (tr h A B W) X := H.T_rep hA hB hW hX hAB h1 hXW
  have hXl : ¬ X ≤ W ⊔ tr h A B W := eW ▸ hXW
  have eW' : tr h X X' W = tr h A B W := by
    rw [eX']; exact H.tr_simetrico hW hW' hX (Ne.symm hW'W) hXl
  rw [H.T_rep hA hB hW hY hAB h1 hYW,
    H.T_rep hX hX' hW hY (Ne.symm hX'X) (eXX ▸ h2) (dXX ▸ hYW), eW']

/-! ## Composición de traslaciones -/

/-- `tr A B Y` es el único punto en la paralela a `AB` por `Y` y en la paralela a `AY` por `B`. -/
theorem tr_unico (H : Carta o π h) {A B Y Z : α} (hA : Afin o π h A) (hB : Afin o π h B)
    (hY : Afin o π h Y) (hAB : A ≠ B) (hYl : ¬ Y ≤ A ⊔ B) (hZ : Pto o Z)
    (h1 : Z ≤ Y ⊔ (A ⊔ B) ⊓ h) (h2 : Z ≤ B ⊔ (A ⊔ Y) ⊓ h) : Z = tr h A B Y := by
  have hAY : A ≠ Y := fun e => hYl (e ▸ le_sup_left)
  have hd := H.dir hA hB hAB
  have he := H.dir hA hY hAY
  have pY := H.por_dir hY hd inf_le_right
  have pB := H.por_dir hB he inf_le_right
  obtain ⟨hT, t1, t2, -⟩ := H.tr_spec hA hB hY hAB hYl
  have hne : Y ⊔ (A ⊔ B) ⊓ h ≠ B ⊔ (A ⊔ Y) ⊓ h := by
    intro e
    have hBl : B ≤ Y ⊔ (A ⊔ B) ⊓ h := e ▸ le_sup_left
    have := H.par_simetrica hB hY hd inf_le_right hBl
    rw [H.linea_dir' hA hB hAB] at this
    exact hYl this
  exact H.unico pY.2.1 pB.2.1 pY.2.2.1 pB.2.2.1 hne hT.1 t1 t2 hZ h1 h2

/-- Composición, caso genérico: `A, B, C` no alineados e `Y` fuera de `AB`, `AC` y de la
paralela a `BC` por `A`. -/
theorem tr_comp_gen (H : Carta o π h) {A B C Y : α} (hA : Afin o π h A) (hB : Afin o π h B)
    (hC : Afin o π h C) (hY : Afin o π h Y) (hAB : A ≠ B) (hC3 : ¬ C ≤ A ⊔ B)
    (hY1 : ¬ Y ≤ A ⊔ B) (hY2 : ¬ Y ≤ A ⊔ C) (hY3 : ¬ Y ≤ A ⊔ (B ⊔ C) ⊓ h) :
    ¬ tr h A B Y ≤ B ⊔ C ∧ tr h B C (tr h A B Y) = tr h A C Y := by
  have hAC : A ≠ C := fun e => hC3 (e ▸ le_sup_left)
  have hBC : B ≠ C := fun e => hC3 (e ▸ le_sup_right)
  have hAY : A ≠ Y := fun e => hY1 (e ▸ le_sup_left)
  set e := (A ⊔ Y) ⊓ h
  have he := H.dir hA hY hAY
  obtain ⟨hY', h1, h2, hY'Y, hY'B, -, dYY, dBY⟩ := H.tr_spec hA hB hY hAB hY1
  set Y1 := tr h A B Y
  have pB := H.por_dir hB he inf_le_right
  have rBC := recta_afin H.pla H.rh H.hle hB hC hBC
  have eAe : A ⊔ e = A ⊔ Y := H.linea_dir hA hY hAY
  have hCBe : ¬ C ≤ B ⊔ e := by
    intro hh
    have e1 : (B ⊔ C) ⊓ h = e := H.dir_eq hB hC hBC he inf_le_right hh
    apply hY3; rw [e1, eAe]; exact le_sup_right
  have hY1BC : ¬ Y1 ≤ B ⊔ C := by
    intro hh
    have := H.unico rBC.1 pB.2.1 rBC.2.1 pB.2.2.1 (fun e' => hCBe (e' ▸ le_sup_right)) hB.1
      le_sup_left le_sup_left hY'.1 hh h2
    exact hY'B this
  refine ⟨hY1BC, ?_⟩
  obtain ⟨hY2', g1, g2, hY2Y, -, hY2l, dY12, -⟩ := H.tr_spec hB hC hY' hBC hY1BC
  set Y2 := tr h B C Y1
  have hCY2 : C ≠ Y2 := fun e' => hY2l (e' ▸ le_sup_right)
  have hY2e : Y2 ≤ C ⊔ e := by have := g2; rwa [dBY] at this
  have hABe : ¬ A ≤ B ⊔ e := by
    intro hh
    have := H.par_simetrica hA hB he inf_le_right hh
    rw [eAe] at this
    have : A ⊔ B = A ⊔ Y := sup_eq_rec (recta_afin H.pla H.rh H.hle hA hY hAY).1 hA.1 hB.1
      le_sup_left this hAB
    exact hY1 (this ▸ le_sup_right)
  have hCAe : ¬ C ≤ A ⊔ e := by
    intro hh
    rw [eAe] at hh
    have : A ⊔ C = A ⊔ Y := sup_eq_rec (recta_afin H.pla H.rh H.hle hA hY hAY).1 hA.1 hC.1
      le_sup_left hh hAC
    exact hY2 (this ▸ le_sup_right)
  have hBA : ¬ C ≤ B ⊔ A := by rw [sup_comm]; exact hC3
  have par : (A ⊔ C) ⊓ h = (Y ⊔ Y2) ⊓ h :=
    H.desargues_paralelas he inf_le_right hB hA hC hY' hY hY2' (Ne.symm hY'B) hAY hCY2
      h2 (by rw [eAe]; exact le_sup_right) hY2e (Ne.symm hAB) hBA hABe hCBe hCAe
      (by rw [sup_comm B A, sup_comm Y1 Y, dYY]) (by rw [dY12])
  have hYY2 : Y ≠ Y2 := by
    intro e'
    have : Y ≤ C ⊔ e := e' ▸ hY2e
    have := H.par_simetrica hY hC he inf_le_right this
    rw [H.linea_dir' hA hY hAY] at this
    exact hCAe (by rw [eAe]; exact this)
  have hdAC := H.dir hA hC hAC
  have hl : Y2 ≤ Y ⊔ (A ⊔ C) ⊓ h := by
    rw [par, H.linea_dir hY hY2' hYY2]; exact le_sup_right
  exact H.tr_unico hA hC hY hAC hY2 hY2'.1 hl hY2e

/-- La recta de `X` a su trasladado es la paralela a `AB` por `X`. -/
theorem linea_T (H : Carta o π h) {A B X : α} (hA : Afin o π h A) (hB : Afin o π h B)
    (hX : Afin o π h X) (hAB : A ≠ B) :
    X ⊔ T o π h A B X = X ⊔ (A ⊔ B) ⊓ h ∧ (X ⊔ T o π h A B X) ⊓ h = (A ⊔ B) ⊓ h := by
  obtain ⟨hX', hX'X, hl⟩ := H.T_spec hA hB hX hAB
  have hd := H.dir hA hB hAB
  have p := H.por_dir hX hd inf_le_right
  have e := sup_eq_rec p.2.1 hX.1 hX'.1 le_sup_left hl (Ne.symm hX'X)
  exact ⟨e, by rw [e]; exact p.2.2.2.2⟩

/-- Si `Y` está en la paralela a `d` por `P`, `P` está en la paralela a `d` por `Y`
(forma contrapuesta, para listas de posición general). -/
theorem fuera_par (H : Carta o π h) {P Y d : α} (hP : Afin o π h P) (hY : Afin o π h Y)
    (hd : Pto o d) (hdh : d ≤ h) (hPY : ¬ P ≤ Y ⊔ d) : ¬ Y ≤ P ⊔ d :=
  fun hh => hPY (H.par_simetrica hY hP hd hdh hh)

/-- **Composición de traslaciones (triángulo no degenerado)**: `T B C ∘ T A B = T A C`. -/
theorem T_comp_nc (H : Carta o π h) {A B C Y : α} (hA : Afin o π h A) (hB : Afin o π h B)
    (hC : Afin o π h C) (hY : Afin o π h Y) (hAB : A ≠ B) (hC3 : ¬ C ≤ A ⊔ B) :
    T o π h B C (T o π h A B Y) = T o π h A C Y := by
  have hAC : A ≠ C := fun e => hC3 (e ▸ le_sup_left)
  have hBC : B ≠ C := fun e => hC3 (e ▸ le_sup_right)
  have dAB := H.dir hA hB hAB
  have dAC := H.dir hA hC hAC
  have dBC := H.dir hB hC hBC
  have rAB := recta_afin H.pla H.rh H.hle hA hB hAB
  have rAC := recta_afin H.pla H.rh H.hle hA hC hAC
  have p1 := H.por_dir hA dBC inf_le_right
  have q1 := H.por_dir hY dAB inf_le_right
  have q2 := H.por_dir hY dAC inf_le_right
  have q3 := H.por_dir hY dBC inf_le_right
  obtain ⟨P, hP, hL⟩ := H.libre [A ⊔ B, A ⊔ C, A ⊔ (B ⊔ C) ⊓ h, Y ⊔ (A ⊔ B) ⊓ h,
      Y ⊔ (A ⊔ C) ⊓ h, Y ⊔ (B ⊔ C) ⊓ h] (by simp)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨H.no_plano rAB.1, H.no_plano rAC.1, H.no_plano p1.2.1, H.no_plano q1.2.1,
          H.no_plano q2.2.1, H.no_plano q3.2.1⟩)
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hL
  obtain ⟨l1, l2, l3, l4, l5, l6⟩ := hL
  obtain ⟨g1, g2⟩ := H.tr_comp_gen hA hB hC hP hAB hC3 l1 l2 l3
  -- los trasladados de `P`
  have eP1 : T o π h A B P = tr h A B P := T_fuera hAB l1
  have eP2 : T o π h B C (T o π h A B P) = T o π h A C P := by
    rw [eP1, T_fuera hBC g1, g2, T_fuera hAC l2]
  set P1 := T o π h A B P
  set P2 := T o π h A C P
  obtain ⟨hP1, hP1P, -⟩ := H.T_spec hA hB hP hAB
  obtain ⟨hP2, hP2P, -⟩ := H.T_spec hA hC hP hAC
  obtain ⟨e1, f1⟩ := H.linea_T hA hB hP hAB
  obtain ⟨e2, f2⟩ := H.linea_T hA hC hP hAC
  obtain ⟨e3, f3⟩ := H.linea_T hB hC hP1 hBC
  rw [eP2] at e3 f3
  -- cambio de base: todo se calcula desde `P`
  rw [← H.T_cambio hB hC hP1 (H.T_spec hA hB hY hAB).1, eP2, ← H.T_cambio hA hB hP hY,
    ← H.T_cambio hA hC hP hY]
  -- `P, P1, P2` no alineados
  have hP12 : ¬ P2 ≤ P ⊔ P1 := by
    intro hh
    rw [e1] at hh
    have hdd : (A ⊔ B) ⊓ h ≠ (A ⊔ C) ⊓ h := fun e => hC3 (H.misma_dir hA hB hC hAB hAC e)
    have := H.unico (H.por_dir hP dAB inf_le_right).2.1 (H.por_dir hP dAC inf_le_right).2.1
      (H.por_dir hP dAB inf_le_right).2.2.1 (H.por_dir hP dAC inf_le_right).2.2.1
      (fun e => hdd (by
        have a1 := (H.por_dir hP dAB inf_le_right).2.2.2.2
        have a2 := (H.por_dir hP dAC inf_le_right).2.2.2.2
        rw [e] at a1; exact a1.symm.trans a2)) hP.1 le_sup_left le_sup_left hP2.1 hh
      (e2 ▸ le_sup_right)
    exact hP2P this
  have y1 : ¬ Y ≤ P ⊔ P1 := by rw [e1]; exact H.fuera_par hP hY dAB inf_le_right l4
  have y2 : ¬ Y ≤ P ⊔ P2 := by rw [e2]; exact H.fuera_par hP hY dAC inf_le_right l5
  have y3 : ¬ Y ≤ P ⊔ (P1 ⊔ P2) ⊓ h := by rw [f3]; exact H.fuera_par hP hY dBC inf_le_right l6
  obtain ⟨k1, k2⟩ := H.tr_comp_gen hP hP1 hP2 hY (Ne.symm hP1P) hP12 y1 y2 y3
  have hP1P2 : P1 ≠ P2 := fun e => hP12 (by rw [← e]; exact le_sup_right)
  rw [T_fuera (Ne.symm hP1P) y1, T_fuera hP1P2 k1, k2,
    T_fuera (Ne.symm hP2P) y2]

/-- La traslación inversa, fuera de la recta. -/
theorem T_inv_fuera (H : Carta o π h) {A B Y : α} (hA : Afin o π h A) (hB : Afin o π h B)
    (hY : Afin o π h Y) (hAB : A ≠ B) (hYl : ¬ Y ≤ A ⊔ B) :
    T o π h B A (T o π h A B Y) = Y := by
  obtain ⟨hY', h1, h2, hY'Y, -, hY'l, dYY, dBY⟩ := H.tr_spec hA hB hY hAB hYl
  rw [T_fuera hAB hYl, T_fuera (Ne.symm hAB) (by rw [sup_comm]; exact hY'l)]
  have hd := H.dir hA hB hAB
  have k1 : Y ≤ tr h A B Y ⊔ (B ⊔ A) ⊓ h := by
    rw [sup_comm B A]; exact H.par_simetrica hY' hY hd inf_le_right h1
  have k2 : Y ≤ A ⊔ (B ⊔ tr h A B Y) ⊓ h := by
    rw [dBY, H.linea_dir hA hY (fun e => hYl (e ▸ le_sup_left))]; exact le_sup_right
  exact (H.tr_unico hB hA hY' (Ne.symm hAB) (by rw [sup_comm]; exact hY'l) hY.1 k1 k2).symm

/-- **La traslación inversa**: `T B A ∘ T A B = id`. -/
theorem T_inv (H : Carta o π h) {A B Y : α} (hA : Afin o π h A) (hB : Afin o π h B)
    (hY : Afin o π h Y) : T o π h B A (T o π h A B Y) = Y := by
  by_cases hAB : A = B
  · subst hAB; rw [T_igual, T_igual]
  by_cases hYl : Y ≤ A ⊔ B
  swap
  · exact H.T_inv_fuera hA hB hY hAB hYl
  have rAB := recta_afin H.pla H.rh H.hle hA hB hAB
  obtain ⟨W, hW, hL⟩ := H.libre [A ⊔ B] (by simp) (by simpa using H.no_plano rAB.1)
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hL
  obtain ⟨hW', hW'W, -⟩ := H.T_spec hA hB hW hAB
  have e1 : T o π h B A (T o π h A B W) = W := H.T_inv_fuera hA hB hW hAB hL
  obtain ⟨eWW, fWW⟩ := H.linea_T hA hB hW hAB
  have hd := H.dir hA hB hAB
  have hYW : ¬ Y ≤ W ⊔ T o π h A B W := by
    rw [eWW]
    intro hh
    have hWA : ¬ W ≤ A ⊔ (A ⊔ B) ⊓ h := by rw [H.linea_dir hA hB hAB]; exact hL
    have := H.paralelas_corte hA hW hd inf_le_right hWA hY.1
      (by rw [H.linea_dir hA hB hAB]; exact hYl) hh
    exact hY.2.2 (this ▸ inf_le_right)
  have hZ := (H.T_spec hW hW' hY (Ne.symm hW'W)).1
  rw [← H.T_cambio hA hB hW hY, ← H.T_cambio hB hA hW' hZ, e1]
  exact H.T_inv_fuera hW hW' hY (Ne.symm hW'W) hYW

/-- **Composición de traslaciones**: `T B C ∘ T A B = T A C`, para todos `A, B, C` afines. -/
theorem T_comp (H : Carta o π h) {A B C Y : α} (hA : Afin o π h A) (hB : Afin o π h B)
    (hC : Afin o π h C) (hY : Afin o π h Y) :
    T o π h B C (T o π h A B Y) = T o π h A C Y := by
  by_cases hAB : A = B
  · subst hAB; rw [T_igual]
  by_cases hBC : B = C
  · subst hBC; rw [T_igual]
  by_cases hAC : A = C
  · subst hAC; rw [T_igual]; exact H.T_inv hA hB hY
  by_cases hC3 : C ≤ A ⊔ B
  swap
  · exact H.T_comp_nc hA hB hC hY hAB hC3
  have rAB := recta_afin H.pla H.rh H.hle hA hB hAB
  obtain ⟨D, hD, hL⟩ := H.libre [A ⊔ B] (by simp) (by simpa using H.no_plano rAB.1)
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hL
  have hAD : A ≠ D := fun e => hL (e ▸ le_sup_left)
  have hBD : B ≠ D := fun e => hL (e ▸ le_sup_right)
  have rAD := recta_afin H.pla H.rh H.hle hA hD hAD
  have eAC : A ⊔ C = A ⊔ B := sup_eq_rec rAB.1 hA.1 hC.1 le_sup_left hC3 hAC
  have eBC : B ⊔ C = A ⊔ B := sup_eq_rec rAB.1 hB.1 hC.1 le_sup_right hC3 hBC
  have n1 : ¬ B ≤ A ⊔ D := by
    intro hh
    have : A ⊔ B = A ⊔ D := sup_eq_rec rAD.1 hA.1 hB.1 le_sup_left hh hAB
    exact hL (this ▸ le_sup_right)
  have n2 : ¬ C ≤ D ⊔ B := by
    intro hh
    have rDB := recta_afin H.pla H.rh H.hle hD hB (Ne.symm hBD)
    have : B ⊔ C = D ⊔ B := sup_eq_rec rDB.1 hB.1 hC.1 le_sup_right hh hBC
    exact hL (eBC ▸ this ▸ le_sup_left)
  have n3 : ¬ C ≤ A ⊔ D := by
    intro hh
    have : A ⊔ C = A ⊔ D := sup_eq_rec rAD.1 hA.1 hC.1 le_sup_left hh hAC
    exact hL (eAC ▸ this ▸ le_sup_right)
  have hZ := (H.T_spec hA hD hY hAD).1
  rw [← H.T_comp_nc hA hD hB hY hAD n1, H.T_comp_nc hD hB hC hZ (Ne.symm hBD) n2,
    H.T_comp_nc hA hD hC hY hAD n3]

end Carta

/-! ## El grupo de los puntos: suma con origen `O` -/

/-- `X + Y` con origen `O`: el trasladado de `Y` por la traslación `O ↦ X`. -/
noncomputable def suma (o π h O X Y : α) : α := T o π h O X Y

/-- `−X`: la imagen de `O` por la traslación `X ↦ O`. -/
noncomputable def neg (o π h O X : α) : α := T o π h X O O

namespace Carta

variable {O : α}

theorem suma_afin (H : Carta o π h) (hO : Afin o π h O) {X Y : α} (hX : Afin o π h X)
    (hY : Afin o π h Y) : Afin o π h (suma o π h O X Y) := by
  by_cases hOX : O = X
  · subst hOX; rw [suma, T_igual]; exact hY
  exact (H.T_spec hO hX hY hOX).1

theorem neg_afin (H : Carta o π h) (hO : Afin o π h O) {X : α} (hX : Afin o π h X) :
    Afin o π h (neg o π h O X) := by
  by_cases hOX : X = O
  · subst hOX; rw [neg, T_igual]; exact hO
  exact (H.T_spec hX hO hO hOX).1

theorem cero_suma (X : α) : suma o π h O O X = X := T_igual O X

theorem suma_cero (H : Carta o π h) (hO : Afin o π h O) {X : α} (hX : Afin o π h X) :
    suma o π h O X O = X := H.T_A hO hX

/-- **Asociatividad.** -/
theorem suma_asoc (H : Carta o π h) (hO : Afin o π h O) {X Y Z : α} (hX : Afin o π h X)
    (hY : Afin o π h Y) (hZ : Afin o π h Z) :
    suma o π h O (suma o π h O X Y) Z = suma o π h O X (suma o π h O Y Z) := by
  have hW := H.suma_afin hO hX hY
  have hV := H.suma_afin hO hY hZ
  unfold suma at hW hV ⊢
  rw [← H.T_comp hO hY hW hZ, H.T_cambio hO hX hY hV]

theorem suma_neg (H : Carta o π h) (hO : Afin o π h O) {X : α} (hX : Afin o π h X) :
    suma o π h O X (neg o π h O X) = O := by
  unfold suma neg; rw [H.T_comp hX hO hX hO, T_igual]

theorem neg_suma (H : Carta o π h) (hO : Afin o π h O) {X : α} (hX : Afin o π h X) :
    suma o π h O (neg o π h O X) X = O := by
  unfold suma neg; rw [H.T_cambio hX hO hO hX, H.T_A hX hO]

/-- La recta `L` por `O` es cerrada bajo la suma. -/
theorem suma_linea (H : Carta o π h) (hO : Afin o π h O) {L X Y : α} (hL : Rec o L)
    (hOL : O ≤ L) (hX : Afin o π h X) (hY : Afin o π h Y) (hXL : X ≤ L) (hYL : Y ≤ L) :
    suma o π h O X Y ≤ L := by
  by_cases hOX : O = X
  · subst hOX; rw [cero_suma]; exact hYL
  have eL : O ⊔ X = L := sup_eq_rec hL hO.1 hX.1 hOL hXL hOX
  have hd := H.dir hO hX hOX
  have p := H.por_dir hY hd inf_le_right
  have e : Y ⊔ (O ⊔ X) ⊓ h = L :=
    rec_eq p.2.1 hL (sup_le hYL (inf_le_left.trans eL.le))
  exact e ▸ (H.T_spec hO hX hY hOX).2.2

theorem neg_linea (H : Carta o π h) (hO : Afin o π h O) {L X : α} (hL : Rec o L)
    (hOL : O ≤ L) (hX : Afin o π h X) (hXL : X ≤ L) : neg o π h O X ≤ L := by
  by_cases hOX : X = O
  · subst hOX; rw [neg, T_igual]; exact hOL
  have eL : X ⊔ O = L := sup_eq_rec hL hX.1 hO.1 hXL hOL hOX
  have hd := H.dir hX hO hOX
  have p := H.por_dir hO hd inf_le_right
  have e : O ⊔ (X ⊔ O) ⊓ h = L := rec_eq p.2.1 hL (sup_le hOL (inf_le_left.trans eL.le))
  exact e ▸ (H.T_spec hX hO hO hOX).2.2

/-- Conmutatividad para `O, X, Y` no alineados: los dos paralelogramos coinciden. -/
theorem suma_conm_nc (H : Carta o π h) (hO : Afin o π h O) {X Y : α} (hX : Afin o π h X)
    (hY : Afin o π h Y) (hOX : O ≠ X) (hYl : ¬ Y ≤ O ⊔ X) :
    suma o π h O X Y = suma o π h O Y X := by
  have hOY : O ≠ Y := fun e => hYl (e ▸ le_sup_left)
  have hXl : ¬ X ≤ O ⊔ Y := by
    intro hh
    have rOY := recta_afin H.pla H.rh H.hle hO hY hOY
    have : O ⊔ X = O ⊔ Y := sup_eq_rec rOY.1 hO.1 hX.1 le_sup_left hh hOX
    exact hYl (this ▸ le_sup_right)
  unfold suma
  rw [T_fuera hOX hYl, T_fuera hOY hXl]
  exact inf_comm _ _

/-- **Conmutatividad.** -/
theorem suma_conm (H : Carta o π h) (hO : Afin o π h O) {X Y : α} (hX : Afin o π h X)
    (hY : Afin o π h Y) : suma o π h O X Y = suma o π h O Y X := by
  by_cases hOX : O = X
  · subst hOX; rw [cero_suma, H.suma_cero hO hY]
  by_cases hYl : Y ≤ O ⊔ X
  swap
  · exact H.suma_conm_nc hO hX hY hOX hYl
  have rOX := recta_afin H.pla H.rh H.hle hO hX hOX
  obtain ⟨P, hP, hL⟩ := H.libre [O ⊔ X] (by simp) (by simpa using H.no_plano rOX.1)
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hL
  have hnP := H.neg_afin hO hP
  set Q := suma o π h O Y (neg o π h O P)
  have hQ : Afin o π h Q := H.suma_afin hO hY hnP
  have hQP : suma o π h O Q P = Y := by
    rw [H.suma_asoc hO hY hnP hP, H.neg_suma hO hP, H.suma_cero hO hY]
  have hQl : ¬ Q ≤ O ⊔ X := by
    intro hh
    apply hL
    have e : P = suma o π h O (neg o π h O Q) Y := by
      rw [← hQP, ← H.suma_asoc hO (H.neg_afin hO hQ) hQ hP, H.neg_suma hO hQ, cero_suma]
    rw [e]
    exact H.suma_linea hO rOX.1 le_sup_left (H.neg_afin hO hQ) hY
      (H.neg_linea hO rOX.1 le_sup_left hQ hh) hYl
  rw [← hQP, ← H.suma_asoc hO hX hQ hP, H.suma_conm_nc hO hX hQ hOX hQl,
    H.suma_asoc hO hQ hX hP, H.suma_conm_nc hO hX hP hOX hL, ← H.suma_asoc hO hQ hP hX]

/-! ## El grupo abeliano de los puntos afines -/

/-- Los puntos afines del plano. -/
def Pts (o π h : α) : Type _ := {X : α // Afin o π h X}

/-- **Los puntos afines con origen `O` forman un grupo abeliano** (isomorfo al grupo de
traslaciones del plano). -/
noncomputable def grupo (H : Carta o π h) (hO : Afin o π h O) : AddCommGroup (Pts o π h) :=
  letI : Zero (Pts o π h) := ⟨⟨O, hO⟩⟩
  letI : Add (Pts o π h) := ⟨fun X Y => ⟨suma o π h O X.1 Y.1, H.suma_afin hO X.2 Y.2⟩⟩
  letI : Neg (Pts o π h) := ⟨fun X => ⟨neg o π h O X.1, H.neg_afin hO X.2⟩⟩
  { add := (· + ·)
    zero := 0
    neg := Neg.neg
    add_assoc := fun X Y Z => Subtype.ext (H.suma_asoc hO X.2 Y.2 Z.2)
    zero_add := fun X => Subtype.ext (cero_suma X.1)
    add_zero := fun X => Subtype.ext (H.suma_cero hO X.2)
    neg_add_cancel := fun X => Subtype.ext (H.neg_suma hO X.2)
    add_comm := fun X Y => Subtype.ext (H.suma_conm hO X.2 Y.2)
    nsmul := nsmulRec
    zsmul := zsmulRec }

/-- **Cada recta por `O` es un subgrupo**: la suma de una recta (la que se usa para
coordenar). -/
noncomputable def subgrupo (H : Carta o π h) (hO : Afin o π h O) {L : α} (hL : Rec o L)
    (hOL : O ≤ L) : @AddSubgroup (Pts o π h) (H.grupo hO).toAddGroup :=
  letI := H.grupo hO
  { carrier := {X | X.1 ≤ L}
    add_mem' := fun {X Y} hX hY => H.suma_linea hO hL hOL X.2 Y.2 hX hY
    zero_mem' := hOL
    neg_mem' := fun {X} hX => H.neg_linea hO hL hOL X.2 hX }

end Carta

end HilbertIIIV

