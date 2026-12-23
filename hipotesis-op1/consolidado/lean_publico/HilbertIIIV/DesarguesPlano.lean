import HilbertIIIV.Coordenadas

/-!
# Veblen–Young, parte geométrica: Desargues en todo plano de un espacio

Marco de `Orden.Pasch` (retículo valuado de la opción 1). **Todo vale sobre un fondo `o` de
cualquier nivel `v o ∈ ℤ`, también negativo.** No se agrega ningún axioma.

El teorema de Veblen–Young tiene dos partes:

1. **Geométrica**: en un espacio proyectivo de dimensión ≥ 3 cuyas rectas tienen al menos tres
   puntos, todo plano cumple Desargues.
2. **Algebraica**: un plano (o espacio) desarguesiano se coordena con un anillo de división `D`
   (cálculo de segmentos de Hilbert o de von Staudt).

Aquí se prueba la parte 1 dentro de la teoría:

* `desargues_plano`: si `π` es un plano dentro de un espacio `Ω` (ventana de altura 4) y hay un
  punto `V` fuera de `π` con un tercer punto `V'` en la recta `O ⊔ V`, Desargues vale en `π`.
* `desargues_en_ventana`: en una ventana generada de altura ≥ 4 cuyas rectas tienen tres puntos,
  **todo plano cumple Desargues**.

La prueba levanta la configuración: aplica Desargues espacial (`desargues_espacial`) a los tres
pares de triángulos `PQV/P'Q'V'`, `PRV/P'R'V'`, `QRV/Q'R'V'` en perspectiva desde `O`, y corta el
plano de los tres puntos nuevos `U₁, U₂, U₃` con `π`.

Esto completa `NoEuclidiana/PlanoNoDesargues.lean`: un plano sin Desargues solo puede vivir en
ventanas de altura 4 que **no** tienen tres puntos en cada recta (reducibles).
-/

set_option linter.unusedSectionVars false

namespace HilbertIIIV

open Resto Resto.Valuado Orden

variable {α : Type*} [Lattice α] [Valuado α]

/-! ## Lemas de incidencia -/

/-- Una recta que une un punto `A` de `π` con un punto `V` fuera de `π` corta a `π` solo en `A`. -/
theorem fuera_corta {o π A V X : α} (hA : Pto o A) (hAπ : A ≤ π) (hV : Pto o V)
    (hVπ : ¬ V ≤ π) (hX : Pto o X) (hXπ : X ≤ π) (hXl : X ≤ A ⊔ V) : X = A := by
  by_contra hne
  have hAV : A ≠ V := fun e => hVπ (e ▸ hAπ)
  have l := (pto_inf hA hV hAV).2
  have e : X ⊔ A = A ⊔ V := sup_eq_rec l hX hA hXl le_sup_left hne
  have h : A ⊔ V ≤ π := e ▸ sup_le hXπ hAπ
  exact hVπ (le_sup_right.trans h)

/-- Dos planos distintos de un espacio se cortan en una recta. -/
theorem rec_inf_planos {o Ω σ π : α} (hΩ : Esp o Ω) (hσ : Pla o σ) (hπ : Pla o π)
    (hne : σ ≠ π) (hσΩ : σ ≤ Ω) (hπΩ : π ≤ Ω) : Rec o (σ ⊓ π) := by
  have hne' : σ ⊔ π ≠ σ := fun e => hne (eq_of_le_v (e ▸ le_sup_right) (by rw [hπ.2, hσ.2])).symm
  have h1 := v_lt_of_lt_of_le le_sup_left hne'.symm
  have h2 := v_mono (sup_le hσΩ hπΩ)
  have hm := Valuado.v_mod σ π
  rw [hσ.2, hπ.2] at hm
  rw [hσ.2] at h1
  rw [hΩ.2] at h2
  exact ⟨le_inf hσ.1 hπ.1, by omega⟩

/-- Si los lados `PQ` y `P'Q'` de triángulos en perspectiva desde `O` son distintos, `Q` no está
en la recta `OP`. -/
theorem lado_no_centro {o O P Q P' Q' : α} (hO : Pto o O) (hP : Pto o P) (hQ : Pto o Q)
    (hP' : Pto o P') (hQ' : Pto o Q') (hOP : O ≠ P) (hOQ : O ≠ Q) (hPQ : P ≠ Q) (hPQ' : P' ≠ Q')
    (hPl : P' ≤ O ⊔ P) (hQl : Q' ≤ O ⊔ Q) (hlados : P ⊔ Q ≠ P' ⊔ Q') : ¬ Q ≤ O ⊔ P := by
  intro hQOP
  have l := (pto_inf hO hP hOP).2
  have e1 : P ⊔ Q = O ⊔ P := sup_eq_rec l hP hQ le_sup_right hQOP hPQ
  have e2 : O ⊔ Q = O ⊔ P := sup_eq_rec l hO hQ le_sup_left hQOP hOQ
  have e3 : P' ⊔ Q' = O ⊔ P := sup_eq_rec l hP' hQ' hPl (e2 ▸ hQl) hPQ'
  exact hlados (e1.trans e3.symm)

/-- `V'` en la recta `OV`, distinto de `O`, con `O ∈ π` y `V ∉ π`, tampoco está en `π`. -/
theorem fuera_tercero {o π O V V' : α} (hO : Pto o O) (hOπ : O ≤ π) (hV : Pto o V)
    (hVπ : ¬ V ≤ π) (hV' : Pto o V') (hV'l : V' ≤ O ⊔ V) (hV'O : V' ≠ O) : ¬ V' ≤ π := by
  intro h
  exact hV'O (fuera_corta hO hOπ hV hVπ hV' h hV'l)

/-! ## Un paso: Desargues espacial para `ABV` y `A'B'V'` -/

/-- Datos comunes: plano `π` en el espacio `Ω`, centro `O ∈ π`, `V ∉ π` y `V'` tercer punto de
`OV`. Para dos vértices `A, B` y sus correspondientes `A', B'`, el corte de los lados `AB, A'B'`
y los puntos `U_A = (A ⊔ V) ⊓ (A' ⊔ V')`, `U_B` están en una recta. -/
theorem paso_espacial {o Ω π O A B A' B' V V' : α} (hΩ : Esp o Ω) (hπ : Pla o π) (hπΩ : π ≤ Ω)
    (hO : Pto o O) (hA : Pto o A) (hB : Pto o B) (hA' : Pto o A') (hB' : Pto o B')
    (hOπ : O ≤ π) (hAπ : A ≤ π) (hBπ : B ≤ π) (hA'π : A' ≤ π) (hB'π : B' ≤ π)
    (hV : Pto o V) (hVΩ : V ≤ Ω) (hVπ : ¬ V ≤ π) (hV' : Pto o V') (hV'l : V' ≤ O ⊔ V)
    (hV'O : V' ≠ O) (hOA : O ≠ A) (hOB : O ≠ B) (hAA : A ≠ A') (hBB : B ≠ B')
    (hAB : A ≠ B) (hAB' : A' ≠ B') (hAl : A' ≤ O ⊔ A) (hBl : B' ≤ O ⊔ B)
    (hlados : A ⊔ B ≠ A' ⊔ B') :
    ∃ L, Rec o L ∧ (A ⊔ B) ⊓ (A' ⊔ B') ≤ L ∧ Pto o ((A ⊔ V) ⊓ (A' ⊔ V')) ∧
      Pto o ((B ⊔ V) ⊓ (B' ⊔ V')) ∧ (A ⊔ V) ⊓ (A' ⊔ V') ≤ L ∧ (B ⊔ V) ⊓ (B' ⊔ V') ≤ L := by
  have hV'π := fuera_tercero hO hOπ hV hVπ hV' hV'l hV'O
  have hAV : A ≠ V := fun e => hVπ (e ▸ hAπ)
  have hBV : B ≠ V := fun e => hVπ (e ▸ hBπ)
  have hAV' : A' ≠ V' := fun e => hV'π (e ▸ hA'π)
  have hBV' : B' ≠ V' := fun e => hV'π (e ▸ hB'π)
  have hOV : O ≠ V := fun e => hVπ (e ▸ hOπ)
  have rAB := (pto_inf hA hB hAB).2
  have rAB' := (pto_inf hA' hB' hAB').2
  have hABπ : A ⊔ B ≤ π := sup_le hAπ hBπ
  have hABπ' : A' ⊔ B' ≤ π := sup_le hA'π hB'π
  have hσ : Pla o (A ⊔ B ⊔ V) := plano_recta_punto rAB hV fun h => hVπ (h.trans hABπ)
  have hσ' : Pla o (A' ⊔ B' ⊔ V') := plano_recta_punto rAB' hV' fun h => hV'π (h.trans hABπ')
  have hOVΩ : O ⊔ V ≤ Ω := sup_le (hOπ.trans hπΩ) hVΩ
  have hσΩ : A ⊔ B ⊔ V ≤ Ω := sup_le (hABπ.trans hπΩ) hVΩ
  have hσΩ' : A' ⊔ B' ⊔ V' ≤ Ω := sup_le (hABπ'.trans hπΩ) (hV'l.trans hOVΩ)
  have hσπ : A ⊔ B ⊔ V ≠ π := fun e => hVπ (e ▸ le_sup_right)
  have hσσ : A ⊔ B ⊔ V ≠ A' ⊔ B' ⊔ V' := by
    intro e
    have r := rec_inf_planos hΩ hσ hπ hσπ hσΩ hπΩ
    have e1 : A ⊔ B = (A ⊔ B ⊔ V) ⊓ π := rec_eq rAB r (le_inf le_sup_left hABπ)
    have e2 : A' ⊔ B' = (A ⊔ B ⊔ V) ⊓ π := rec_eq rAB' r (le_inf (e ▸ le_sup_left) hABπ')
    exact hlados (e1.trans e2.symm)
  have hbpa := lado_no_centro hO hA hB hA' hB' hOA hOB hAB hAB' hAl hBl hlados
  have hcpa : ¬ V ≤ O ⊔ A := fun h => hVπ (h.trans (sup_le hOπ hAπ))
  have hcpb : ¬ V ≤ O ⊔ B := fun h => hVπ (h.trans (sup_le hOπ hBπ))
  have lac : A ⊔ V ≠ A' ⊔ V' := fun e =>
    hAA (fuera_corta hA hAπ hV hVπ hA' hA'π (e ▸ le_sup_left)).symm
  have lbc : B ⊔ V ≠ B' ⊔ V' := fun e =>
    hBB (fuera_corta hB hBπ hV hVπ hB' hB'π (e ▸ le_sup_left)).symm
  obtain ⟨hL, -, hUA, hUB, hX, hUAL, hUBL⟩ :=
    desargues_espacial hΩ hO hA hB hV hA' hB' hV' hσ hσ' hσσ hσΩ hσΩ' hOA hOB hbpa hcpa hcpb
      hAl hBl hV'l hAB hAV hBV hAB' hAV' hBV' hlados lac lbc
  exact ⟨_, hL, hX, hUA, hUB, hUAL, hUBL⟩

/-- `U_A = (A ⊔ V) ⊓ (A' ⊔ V')` no es `V` (si `O ≠ A'`). -/
theorem U_ne_V {o π O A' V V' : α} (hO : Pto o O) (hOπ : O ≤ π) (hA' : Pto o A')
    (hA'π : A' ≤ π) (hV : Pto o V) (hVπ : ¬ V ≤ π) (hV' : Pto o V') (hV'l : V' ≤ O ⊔ V)
    (hV'O : V' ≠ O) (hV'V : V' ≠ V) (hOA' : O ≠ A') : ¬ V ≤ A' ⊔ V' := by
  intro h
  have hV'π := fuera_tercero hO hOπ hV hVπ hV' hV'l hV'O
  have hAV' : A' ≠ V' := fun e => hV'π (e ▸ hA'π)
  have hOV : O ≠ V := fun e => hVπ (e ▸ hOπ)
  have l := (pto_inf hA' hV' hAV').2
  have lOV := (pto_inf hO hV hOV).2
  have e1 : V ⊔ V' = A' ⊔ V' := sup_eq_rec l hV hV' h le_sup_right (Ne.symm hV'V)
  have e2 : V ⊔ V' = O ⊔ V := sup_eq_rec lOV hV hV' le_sup_right hV'l (Ne.symm hV'V)
  have hA'l : A' ≤ O ⊔ V := e2 ▸ e1 ▸ le_sup_left
  exact hOA' (fuera_corta hO hOπ hV hVπ hA' hA'π hA'l).symm

/-! ## Desargues plano -/

/-- **Desargues en un plano de un espacio.** `π` plano dentro del espacio `Ω`; triángulos `PQR`,
`P'Q'R'` de `π` en perspectiva desde `O`, no degenerados y con lados correspondientes distintos;
`V` un punto de `Ω` fuera de `π` y `V'` un tercer punto de la recta `OV`. Entonces los tres cortes
de lados correspondientes están en una recta de `π`. -/
theorem desargues_plano {o Ω π O P Q R P' Q' R' V V' : α} (hΩ : Esp o Ω) (hπ : Pla o π)
    (hπΩ : π ≤ Ω)
    (hO : Pto o O) (hP : Pto o P) (hQ : Pto o Q) (hR : Pto o R) (hP' : Pto o P')
    (hQ' : Pto o Q') (hR' : Pto o R')
    (hOπ : O ≤ π) (hPπ : P ≤ π) (hQπ : Q ≤ π) (hRπ : R ≤ π) (hP'π : P' ≤ π) (hQ'π : Q' ≤ π)
    (hR'π : R' ≤ π)
    (hOP : O ≠ P) (hOQ : O ≠ Q) (hOR : O ≠ R) (hOP' : O ≠ P') (hOQ' : O ≠ Q') (hOR' : O ≠ R')
    (hPP : P ≠ P') (hQQ : Q ≠ Q') (hRR : R ≠ R')
    (hPQ : P ≠ Q) (hRPQ : ¬ R ≤ P ⊔ Q) (hPQ' : P' ≠ Q') (hRPQ' : ¬ R' ≤ P' ⊔ Q')
    (hPl : P' ≤ O ⊔ P) (hQl : Q' ≤ O ⊔ Q) (hRl : R' ≤ O ⊔ R)
    (l1 : P ⊔ Q ≠ P' ⊔ Q') (l2 : P ⊔ R ≠ P' ⊔ R') (l3 : Q ⊔ R ≠ Q' ⊔ R')
    (hV : Pto o V) (hVΩ : V ≤ Ω) (hVπ : ¬ V ≤ π) (hV' : Pto o V') (hV'l : V' ≤ O ⊔ V)
    (hV'O : V' ≠ O) (hV'V : V' ≠ V) :
    ∃ ℓ, Rec o ℓ ∧ ℓ ≤ π ∧ (P ⊔ Q) ⊓ (P' ⊔ Q') ≤ ℓ ∧ (P ⊔ R) ⊓ (P' ⊔ R') ≤ ℓ ∧
      (Q ⊔ R) ⊓ (Q' ⊔ R') ≤ ℓ := by
  have hPR : P ≠ R := fun e => hRPQ (e ▸ le_sup_left)
  have hQR : Q ≠ R := fun e => hRPQ (e ▸ le_sup_right)
  have hPR' : P' ≠ R' := fun e => hRPQ' (e ▸ le_sup_left)
  have hQR' : Q' ≠ R' := fun e => hRPQ' (e ▸ le_sup_right)
  have hV'π := fuera_tercero hO hOπ hV hVπ hV' hV'l hV'O
  -- los tres pasos espaciales
  obtain ⟨L1, rL1, hX1, hU1, hU2, hU1L1, hU2L1⟩ := paso_espacial hΩ hπ hπΩ hO hP hQ hP' hQ'
    hOπ hPπ hQπ hP'π hQ'π hV hVΩ hVπ hV' hV'l hV'O hOP hOQ hPP hQQ hPQ hPQ' hPl hQl l1
  obtain ⟨L2, rL2, hY2, -, hU3, hU1L2, hU3L2⟩ := paso_espacial hΩ hπ hπΩ hO hP hR hP' hR'
    hOπ hPπ hRπ hP'π hR'π hV hVΩ hVπ hV' hV'l hV'O hOP hOR hPP hRR hPR hPR' hPl hRl l2
  obtain ⟨L3, rL3, hZ3, -, -, hU2L3, hU3L3⟩ := paso_espacial hΩ hπ hπΩ hO hQ hR hQ' hR'
    hOπ hQπ hRπ hQ'π hR'π hV hVΩ hVπ hV' hV'l hV'O hOQ hOR hQQ hRR hQR hQR' hQl hRl l3
  set U1 := (P ⊔ V) ⊓ (P' ⊔ V')
  set U2 := (Q ⊔ V) ⊓ (Q' ⊔ V')
  set U3 := (R ⊔ V) ⊓ (R' ⊔ V')
  set X := (P ⊔ Q) ⊓ (P' ⊔ Q')
  set Y := (P ⊔ R) ⊓ (P' ⊔ R')
  set Z := (Q ⊔ R) ⊓ (Q' ⊔ R')
  -- los `U` no son `V`, no están en `π` y son distintos
  have n1 : U1 ≠ V := fun e => U_ne_V hO hOπ hP' hP'π hV hVπ hV' hV'l hV'O hV'V hOP'
    (e ▸ inf_le_right)
  have n2 : U2 ≠ V := fun e => U_ne_V hO hOπ hQ' hQ'π hV hVπ hV' hV'l hV'O hV'V hOQ'
    (e ▸ inf_le_right)
  have n3 : U3 ≠ V := fun e => U_ne_V hO hOπ hR' hR'π hV hVπ hV' hV'l hV'O hV'V hOR'
    (e ▸ inf_le_right)
  have fuera {A A' U : α} (hA : Pto o A) (hAπ : A ≤ π) (hA' : Pto o A') (hA'π : A' ≤ π)
      (hAA : A ≠ A') (hU : Pto o U) (h1 : U ≤ A ⊔ V) (h2 : U ≤ A' ⊔ V') : ¬ U ≤ π := by
    intro hUπ
    have e1 := fuera_corta hA hAπ hV hVπ hU hUπ h1
    have e2 := fuera_corta hA' hA'π hV' hV'π hU hUπ h2
    exact hAA (e1.symm.trans e2)
  have f1 := fuera hP hPπ hP' hP'π hPP hU1 inf_le_left inf_le_right
  have dist {A B U W : α} (hA : Pto o A) (hAπ : A ≤ π) (hB : Pto o B) (hBπ : B ≤ π)
      (hAB : A ≠ B) (hU : Pto o U) (hW : Pto o W) (hUA : U ≤ A ⊔ V) (hWB : W ≤ B ⊔ V)
      (hUV : U ≠ V) : U ≠ W := by
    intro e
    have hAV : A ≠ V := fun e' => hVπ (e' ▸ hAπ)
    have hBV : B ≠ V := fun e' => hVπ (e' ▸ hBπ)
    have lA := (pto_inf hA hV hAV).2
    have lB := (pto_inf hB hV hBV).2
    have e1 : U ⊔ V = A ⊔ V := sup_eq_rec lA hU hV hUA le_sup_right hUV
    have e2 : U ⊔ V = B ⊔ V := sup_eq_rec lB hU hV (e ▸ hWB) le_sup_right hUV
    have hBl : B ≤ A ⊔ V := e1 ▸ e2 ▸ le_sup_left
    exact hAB (fuera_corta hA hAπ hV hVπ hB hBπ hBl).symm
  have d12 := dist hP hPπ hQ hQπ hPQ hU1 hU2 inf_le_left inf_le_left n1
  have d13 := dist hP hPπ hR hRπ hPR hU1 hU3 inf_le_left inf_le_left n1
  have d23 := dist hQ hQπ hR hRπ hQR hU2 hU3 inf_le_left inf_le_left n2
  -- las tres rectas `L_i` son las rectas por los `U`
  have e1 : U1 ⊔ U2 = L1 := sup_eq_rec rL1 hU1 hU2 hU1L1 hU2L1 d12
  have e2 : U1 ⊔ U3 = L2 := sup_eq_rec rL2 hU1 hU3 hU1L2 hU3L2 d13
  have e3 : U2 ⊔ U3 = L3 := sup_eq_rec rL3 hU2 hU3 hU2L3 hU3L3 d23
  have hXπ : X ≤ π := inf_le_left.trans (sup_le hPπ hQπ)
  have hYπ : Y ≤ π := inf_le_left.trans (sup_le hPπ hRπ)
  have hZπ : Z ≤ π := inf_le_left.trans (sup_le hQπ hRπ)
  have hX : Pto o X := corte_lados hO hP hQ hP' hQ' hOP
    (lado_no_centro hO hP hQ hP' hQ' hOP hOQ hPQ hPQ' hPl hQl l1) hPl hQl hPQ hPQ' l1
  have r12 := (pto_inf hU1 hU2 d12).2
  by_cases hcol : U3 ≤ U1 ⊔ U2
  · -- los `U` alineados en `m = U1 ⊔ U2`: los tres cortes son un mismo punto
    have hXm : X ≤ U1 ⊔ U2 := e1 ▸ hX1
    have hYm : Y ≤ U1 ⊔ U2 := (e2 ▸ hY2).trans (sup_le le_sup_left hcol)
    have hZm : Z ≤ U1 ⊔ U2 := (e3 ▸ hZ3).trans (sup_le le_sup_right hcol)
    have hm : ¬ U1 ⊔ U2 ≤ π := fun h => f1 (le_sup_left.trans h)
    have igual {W : α} (hW : Pto o W) (hWπ : W ≤ π) (hWm : W ≤ U1 ⊔ U2) : W = X := by
      by_contra hne
      exact hm (sup_eq_rec r12 hW hX hWm hXm hne ▸ sup_le hWπ hXπ)
    have hY : Pto o Y := corte_lados hO hP hR hP' hR' hOP
      (lado_no_centro hO hP hR hP' hR' hOP hOR hPR hPR' hPl hRl l2) hPl hRl hPR hPR' l2
    have hZ : Pto o Z := corte_lados hO hQ hR hQ' hR' hOQ
      (lado_no_centro hO hQ hR hQ' hR' hOQ hOR hQR hQR' hQl hRl l3) hQl hRl hQR hQR' l3
    have eY := igual hY hYπ hYm
    have eZ := igual hZ hZπ hZm
    -- una recta de `π` por `X`
    by_cases hXP : X = P
    · refine ⟨X ⊔ Q, ?_, sup_le hXπ hQπ, le_sup_left, eY ▸ le_sup_left, eZ ▸ le_sup_left⟩
      exact (pto_inf hX hQ (fun e => hPQ (hXP.symm.trans e))).2
    · exact ⟨X ⊔ P, (pto_inf hX hP hXP).2, sup_le hXπ hPπ, le_sup_left, eY ▸ le_sup_left,
        eZ ▸ le_sup_left⟩
  · -- los `U` generan un plano `τ ≠ π`; la recta es `τ ⊓ π`
    have hτ : Pla o (U1 ⊔ U2 ⊔ U3) := plano_recta_punto r12 hU3 hcol
    have hτπ : U1 ⊔ U2 ⊔ U3 ≠ π := fun e => f1 (e ▸ le_sup_left.trans le_sup_left)
    have hOVΩ : O ⊔ V ≤ Ω := sup_le (hOπ.trans hπΩ) hVΩ
    have hUΩ {A A' : α} (hAπ : A ≤ π) : (A ⊔ V) ⊓ (A' ⊔ V') ≤ Ω :=
      inf_le_left.trans (sup_le (hAπ.trans hπΩ) hVΩ)
    have hτΩ : U1 ⊔ U2 ⊔ U3 ≤ Ω := sup_le (sup_le (hUΩ hPπ) (hUΩ hQπ)) (hUΩ hRπ)
    have r := rec_inf_planos hΩ hτ hπ hτπ hτΩ hπΩ
    refine ⟨_, r, inf_le_right, le_inf ?_ hXπ, le_inf ?_ hYπ, le_inf ?_ hZπ⟩
    · exact (e1 ▸ hX1).trans le_sup_left
    · exact (e2 ▸ hY2).trans (sup_le (le_sup_left.trans le_sup_left) le_sup_right)
    · exact (e3 ▸ hZ3).trans (sup_le (le_sup_right.trans le_sup_left) le_sup_right)

/-! ## En una ventana generada con tres puntos por recta -/

/-- Toda recta de la ventana `[o, Ω]` tiene un tercer punto. -/
def TresPuntos (o Ω : α) : Prop :=
  ∀ a b, Pto o a → Pto o b → a ≤ Ω → b ≤ Ω → a ≠ b → ∃ c, Pto o c ∧ c ≤ a ⊔ b ∧ c ≠ a ∧ c ≠ b

/-- **Veblen–Young, parte geométrica.** En una ventana generada `[o, Ω]` de altura ≥ 4 en la que
toda recta tiene tres puntos, **todo plano `π ≤ Ω` cumple Desargues**, en el nivel `v o` que sea. -/
theorem desargues_en_ventana {o Ω π O P Q R P' Q' R' : α} (hg : Generada o Ω) (h3 : TresPuntos o Ω)
    (h4 : v o + 4 ≤ v Ω) (hπ : Pla o π) (hπΩ : π ≤ Ω)
    (hO : Pto o O) (hP : Pto o P) (hQ : Pto o Q) (hR : Pto o R) (hP' : Pto o P')
    (hQ' : Pto o Q') (hR' : Pto o R')
    (hOπ : O ≤ π) (hPπ : P ≤ π) (hQπ : Q ≤ π) (hRπ : R ≤ π) (hP'π : P' ≤ π) (hQ'π : Q' ≤ π)
    (hR'π : R' ≤ π)
    (hOP : O ≠ P) (hOQ : O ≠ Q) (hOR : O ≠ R) (hOP' : O ≠ P') (hOQ' : O ≠ Q') (hOR' : O ≠ R')
    (hPP : P ≠ P') (hQQ : Q ≠ Q') (hRR : R ≠ R')
    (hPQ : P ≠ Q) (hRPQ : ¬ R ≤ P ⊔ Q) (hPQ' : P' ≠ Q') (hRPQ' : ¬ R' ≤ P' ⊔ Q')
    (hPl : P' ≤ O ⊔ P) (hQl : Q' ≤ O ⊔ Q) (hRl : R' ≤ O ⊔ R)
    (l1 : P ⊔ Q ≠ P' ⊔ Q') (l2 : P ⊔ R ≠ P' ⊔ R') (l3 : Q ⊔ R ≠ Q' ⊔ R') :
    ∃ ℓ, Rec o ℓ ∧ ℓ ≤ π ∧ (P ⊔ Q) ⊓ (P' ⊔ Q') ≤ ℓ ∧ (P ⊔ R) ⊓ (P' ⊔ R') ≤ ℓ ∧
      (Q ⊔ R) ⊓ (Q' ⊔ R') ≤ ℓ := by
  -- un punto `V` de la ventana fuera de `π`
  have hπne : π ≠ Ω := fun e => by rw [← e, hπ.2] at h4; omega
  obtain ⟨V, hV, hVΩ, hVπ⟩ := hg π hπ.1 hπΩ hπne
  -- el espacio `Ω' = π ⊔ V`
  have hsub := sube_uno hπ.1 hV hVπ
  have hΩ' : Esp o (π ⊔ V) := ⟨hπ.1.trans le_sup_left, by rw [hsub.1, hπ.2]; ring⟩
  -- un tercer punto de la recta `OV`
  have hOV : O ≠ V := fun e => hVπ (e ▸ hOπ)
  obtain ⟨V', hV', hV'l, hV'O, hV'V⟩ := h3 O V hO hV (hOπ.trans hπΩ) hVΩ hOV
  exact desargues_plano hΩ' hπ le_sup_left hO hP hQ hR hP' hQ' hR' hOπ hPπ hQπ hRπ hP'π
    hQ'π hR'π hOP hOQ hOR hOP' hOQ' hOR' hPP hQQ hRR hPQ hRPQ hPQ' hRPQ' hPl hQl hRl l1 l2 l3 hV
    le_sup_right hVπ hV' hV'l hV'O hV'V

end HilbertIIIV
