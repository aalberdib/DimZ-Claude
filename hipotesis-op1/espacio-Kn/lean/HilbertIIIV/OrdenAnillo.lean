import HilbertIIIV.Anillo

/-!
# Orden del anillo de coordenadas (Hilbert II en coordenadas)

Si el plano cumple **AxO1** (separación en cada recta) y **AxO2** (las perspectividades conservan la
separación), el anillo de división de la recta `L = O ⊔ E` es **ordenado**: el cono de positivos es
el lado de `O` donde está `E` (los `r` tales que `O` y el punto impropio de `L` no separan `E` de
`r`). La razón geométrica: sumar y multiplicar por un elemento fijo, restringidos a `L`, son
composiciones de dos perspectividades (de `L` a la recta impropia y de vuelta), así que conservan
la separación. Todo es relativo al fondo `o`: vale en cualquier nivel, también negativo.
-/

namespace HilbertIIIV

open Resto Resto.Valuado Orden

/-! ## Los dos lados de un par en una recta con separación -/

namespace Lados

variable {P : Type*} {L : Set P} {S : P → P → P → P → Prop} (hs : Sep L S)
include hs

/-- Si `o, x` separan `e` de `a` y `e` de `b`, no separan `a` de `b`. -/
theorem dos_lados {o x e a b : P} (h1 : S o x e a) (h2 : S o x e b) : ¬ S o x a b := by
  intro h3
  obtain ⟨ho, -, he, ha⟩ := hs.mem h1
  obtain ⟨-, -, -, hb⟩ := hs.mem h2
  obtain ⟨-, d2, d3, -, -, d6⟩ := hs.dist h1
  obtain ⟨-, -, d7, -, -, d8⟩ := hs.dist h2
  obtain ⟨-, -, -, -, -, d9⟩ := hs.dist h3
  rcases hs.tot ho he ha hb d2 d3 d7 d6 d8 d9 with c | c | c
  · have eaox := hs.simC h1
    have eobx := hs.trans (hs.simA c) eaox
    have bexo := hs.simA (hs.simC (hs.simA h2))
    have eaxb := hs.trans eaox (hs.simA c)
    have bxea := hs.simA (hs.simC eaxb)
    have beoa := hs.trans bexo bxea
    have eoxa := hs.trans eobx (hs.simA beoa)
    exact hs.excl h1 (hs.simA eoxa)
  · have aeox := hs.simA (hs.simC h1)
    have aexb := hs.trans aeox (hs.simA c)
    have bxae := hs.simA (hs.simC aexb)
    have baxo := hs.simA (hs.simC (hs.simA h3))
    have bxeo := hs.trans bxae baxo
    have eoxa := hs.trans (hs.simC bxeo) (hs.simC c)
    exact hs.excl h1 (hs.simA eoxa)
  · have beox := hs.simA (hs.simC h2)
    have bexa := hs.trans beox (hs.simA c)
    have axbe := hs.simA (hs.simC bexa)
    have abxo := hs.simC (hs.simA h3)
    have axeo := hs.trans axbe abxo
    have eoxa := hs.simC (hs.simA axeo)
    exact hs.excl h1 (hs.simA eoxa)

/-- No estar separado de `e` es transitivo: dos puntos del lado de `e` no están separados. -/
theorem mismo_lado {o x e a b : P} (he : e ∈ L) (heo : e ≠ o) (hex : e ≠ x)
    (h1 : ¬ S o x e a) (h2 : ¬ S o x e b) : ¬ S o x a b := by
  intro h3
  by_cases hea : e = a
  · subst hea; exact h2 h3
  rcases hs.sep_parte h3 he heo hex hea with c | c
  · exact h1 (hs.simD c)
  · exact h2 c

/-- Si `u` está del otro lado de `e` y `v` del mismo, `u` y `v` están separados. -/
theorem cambia_lado {o x e u v : P} (h1 : S o x e u) (h2 : ¬ S o x e v) (hv : v ∈ L)
    (hvo : v ≠ o) (hvx : v ≠ x) : S o x u v := by
  by_cases hve : v = e
  · subst hve; exact hs.simD h1
  rcases hs.sep_parte h1 hv hvo hvx hve with c | c
  · exact absurd c h2
  · exact hs.simD c

/-- **Transitividad de «entre»** respecto de `x`: si `q` está entre `a` y `p`, y `p` entre `a` y
`r`, entonces `q` está entre `a` y `r`. -/
theorem entre_trans {a x q p r : P} (h1 : S a p q x) (h2 : S a r p x) : S a r q x := by
  obtain ⟨ha, hp, hq, hx⟩ := hs.mem h1
  obtain ⟨-, hr, -, -⟩ := hs.mem h2
  obtain ⟨-, d2, d3, -, -, d6⟩ := hs.dist h1
  obtain ⟨d7, -, -, -, d8, -⟩ := hs.dist h2
  by_cases hrq : r = q
  · subst hrq; exact absurd h2 (hs.excl h1)
  have pxra := hs.simC (hs.simA h2)
  rcases hs.tot ha hr hq hx d7 d2 d3 hrq d8 d6 with c | c | c
  · exact c
  · have qxpr := hs.trans (hs.simC h1) (hs.simC (hs.simA (hs.simC (hs.simA c))))
    have pxaq := hs.trans pxra (hs.simC (hs.simA qxpr))
    exact absurd (hs.simC pxaq) (hs.excl h1)
  · have xqap := hs.simA (hs.simC h1)
    have xaqr := hs.simC (hs.simA (hs.simC (hs.simA c)))
    have xqpr := hs.trans xqap xaqr
    have pxaq := hs.trans pxra (hs.simC xqpr)
    exact absurd (hs.simC pxaq) (hs.excl h1)

/-- **Con separación, una recta con tres puntos tiene infinitos**: hay conjuntos finitos de
puntos de cualquier tamaño. -/
theorem infinitos {x a c : P} (ha : a ∈ L) (hc : c ∈ L) (hx : x ∈ L) (hac : a ≠ c) (hax : a ≠ x)
    (hcx : c ≠ x) (n : ℕ) : ∃ F : Finset P, n ≤ F.card ∧ ∀ y ∈ F, y ∈ L := by
  classical
  suffices H : ∀ n : ℕ, ∃ F : Finset P, ∃ p, F.card = n + 1 ∧ p ∈ F ∧ p ∈ L ∧ p ≠ x ∧ a ≠ p ∧
      (∀ y ∈ F, y ∈ L) ∧ ∀ y ∈ F, y ≠ p → S a y p x by
    obtain ⟨F, -, hF, -, -, -, -, hL, -⟩ := H n
    exact ⟨F, by omega, hL⟩
  intro n
  induction n with
  | zero =>
    refine ⟨{c}, c, by simp, by simp, hc, hcx, hac, by simpa using hc, ?_⟩
    intro y hy hyc; simp at hy; exact absurd hy hyc
  | succ k ih =>
    obtain ⟨F, p, hcard, hpF, hpL, hpx, hap, hFL, hF⟩ := ih
    obtain ⟨q, hqL, hqx, hq⟩ := hs.existe_entre ha hpL hx hap hax hpx
    -- `hq : S a p q x`: `q` está entre `a` y `p`
    have hqy : ∀ y ∈ F, S a y q x := by
      intro y hy
      by_cases hyp : y = p
      · subst hyp; exact hq
      · exact entre_trans hs hq (hF y hy hyp)
    have hqF : q ∉ F := fun hqF => (hs.dist (hqy q hqF)).2.2.2.1 rfl
    refine ⟨insert q F, q, by rw [Finset.card_insert_of_notMem hqF, hcard], Finset.mem_insert_self _ _,
      hqL, hqx, (hs.dist hq).2.1, ?_, ?_⟩
    · intro y hy
      rcases Finset.mem_insert.1 hy with rfl | hy
      · exact hqL
      · exact hFL y hy
    · intro y hy hyq
      rcases Finset.mem_insert.1 hy with rfl | hy
      · exact absurd rfl hyq
      · exact hqy y hy

end Lados

variable {α : Type*} [Lattice α] [Valuado α]
variable {S : α → α → α → α → Prop} {o π h : α}

namespace Carta

/-! ## Perspectividades y aplicaciones afines de una recta -/

/-- Componer la perspectividad de `L` a `h` desde `Z` con la de `h` a `L` desde `Z'` conserva la
separación. -/
theorem persp2 (h2 : AxO2 S) (H : Carta o π h) {L Z Z' : α} (hL : Rec o L) (hLπ : L ≤ π)
    (hZ : Afin o π h Z) (hZ' : Afin o π h Z') (hZL : ¬ Z ≤ L) (hZ'L : ¬ Z' ≤ L) {a b c d : α}
    (hs : SepEn S o L a b c d) :
    SepEn S o L (L ⊓ (Z' ⊔ (Z ⊔ a) ⊓ h)) (L ⊓ (Z' ⊔ (Z ⊔ b) ⊓ h)) (L ⊓ (Z' ⊔ (Z ⊔ c) ⊓ h))
      (L ⊓ (Z' ⊔ (Z ⊔ d) ⊓ h)) := by
  have s1 := h2 o π L h Z H.pla hL H.rh hLπ H.hle hZ.1 hZ.2.1 hZL hZ.2.2 a b c d hs
  have s2 := h2 o π h L Z' H.pla H.rh hL H.hle hLπ hZ'.1 hZ'.2.1 hZ'.2.2 hZ'L _ _ _ _ s1
  have e : ∀ y, (Z' ⊔ y) ⊓ L = L ⊓ (Z' ⊔ y) := fun y => inf_comm _ _
  simpa only [e] using s2

/-- La recta por un punto afín `Z'` fuera de `L` y un punto `d` de `h` corta a `L` en un punto. -/
theorem corte_L (H : Carta o π h) {L Z' d : α} (hL : Rec o L) (hLπ : L ≤ π) (hZ' : Afin o π h Z')
    (hZ'L : ¬ Z' ≤ L) (hd : Pto o d) (hdh : d ≤ h) : Pto o (L ⊓ (Z' ⊔ d)) := by
  have p := H.por_dir hZ' hd hdh
  exact corte H.pla hL p.2.1 hLπ p.2.2.1 (fun e => hZ'L (e ▸ le_sup_left))

/-- El punto impropio `X` de `L` es fijo: `L ⊓ (Z' ⊔ (Z ⊔ X) ⊓ h) = X`. -/
theorem fijo_X (H : Carta o π h) {L Z Z' X : α} (hL : Rec o L) (hLπ : L ≤ π) (hZ : Afin o π h Z)
    (hZ' : Afin o π h Z') (hZ'L : ¬ Z' ≤ L) (hX : Pto o X) (hXL : X ≤ L) (hXh : X ≤ h) :
    L ⊓ (Z' ⊔ (Z ⊔ X) ⊓ h) = X := by
  have hZX : Z ≠ X := fun e => hZ.2.2 (e ▸ hXh)
  have rZX := (pto_inf hZ.1 hX hZX).2
  have hd : Pto o ((Z ⊔ X) ⊓ h) :=
    corte H.pla rZX H.rh (sup_le hZ.2.1 (hXh.trans H.hle)) H.hle
      (fun e => hZ.2.2 (e ▸ le_sup_left))
  have hXd : X ≤ (Z ⊔ X) ⊓ h := le_inf le_sup_right hXh
  have hp := H.corte_L hL hLπ hZ' hZ'L hd inf_le_right
  exact (pto_eq hX hp (le_inf hXL (hXd.trans le_sup_right))).symm

/-- En un punto `Y ≠ X` de `L`: `(Y ⊔ X) ⊓ M = L ⊓ M`; en `Y = X` ambos son `X` si `X ≤ M`. -/
theorem sup_X {L X Y M : α} (hL : Rec o L) (hX : Pto o X) (hXL : X ≤ L) (hY : Pto o Y)
    (hYL : Y ≤ L) (hYX : Y ≠ X) : (Y ⊔ X) ⊓ M = L ⊓ M := by
  rw [sup_eq_rec hL hY hX hYL hXL hYX]

variable {O E : α}

/-- **Sumar `c` en `L` es una composición de dos perspectividades.** -/
theorem suma_persp (H : Carta o π h) (C : Coord o π h O E) {c : α} (hc : EnL o π h O E c)
    (hcO : c ≠ O) : ∃ Z Z', Afin o π h Z ∧ Afin o π h Z' ∧ ¬ Z ≤ O ⊔ E ∧ ¬ Z' ≤ O ⊔ E ∧
      ∀ Y, Pto o Y → Y ≤ O ⊔ E → suma o π h O c Y = (O ⊔ E) ⊓ (Z' ⊔ (Z ⊔ Y) ⊓ h) := by
  have rL := C.recta H
  have eL : O ⊔ c = O ⊔ E := sup_eq_rec rL C.hO.1 hc.1.1 le_sup_left hc.2 (Ne.symm hcO)
  obtain ⟨hZ, hZl⟩ := H.aux_spec C.hO hc.1 (Ne.symm hcO)
  obtain ⟨Z, hZd⟩ : ∃ Z, Z = aux o π h O c := ⟨_, rfl⟩
  rw [← hZd] at hZ hZl
  have sp := H.tr_spec C.hO hc.1 hZ (Ne.symm hcO) hZl
  obtain ⟨Z', hZ'd⟩ : ∃ Z', Z' = tr h O c Z := ⟨_, rfl⟩
  rw [← hZ'd] at sp
  have hLπ : O ⊔ E ≤ π := sup_le C.hO.2.1 C.hE.2.1
  have hZ'L : ¬ Z' ≤ O ⊔ E := eL ▸ sp.2.2.2.2.2.1
  refine ⟨Z, Z', hZ, sp.1, eL ▸ hZl, hZ'L, fun Y hY hYL => ?_⟩
  rw [suma, T_sobre (Ne.symm hcO) (eL ▸ hYL), ← hZd, ← hZ'd]
  show (Y ⊔ (Z ⊔ Z') ⊓ h) ⊓ (Z' ⊔ (Z ⊔ Y) ⊓ h) = _
  rw [sp.2.2.2.2.2.2.1, eL]
  have hX := H.dir C.hO C.hE C.hOE
  by_cases hYX : Y = (O ⊔ E) ⊓ h
  · rw [hYX, sup_idem, H.fijo_X rL hLπ hZ sp.1 hZ'L hX inf_le_left inf_le_right]
    exact inf_eq_left.2 ((le_inf le_sup_right inf_le_right).trans le_sup_right)
  · exact sup_X rL hX inf_le_left hY hYL hYX

/-- **Multiplicar por `c ≠ O, E` en `L` es una composición de dos perspectividades.** -/
theorem mul_persp (H : Carta o π h) (C : Coord o π h O E) {c : α} (hc : EnL o π h O E c)
    (hcO : c ≠ O) (hcE : c ≠ E) : ∃ Z Z', Afin o π h Z ∧ Afin o π h Z' ∧ ¬ Z ≤ O ⊔ E ∧
      ¬ Z' ≤ O ⊔ E ∧ ∀ Y, Pto o Y → Y ≤ O ⊔ E →
        mul o π h O E c Y = (O ⊔ E) ⊓ (Z' ⊔ (Z ⊔ Y) ⊓ h) := by
  have rL := C.recta H
  obtain ⟨hZ, hZl⟩ := H.aux_spec C.hO C.hE C.hOE
  obtain ⟨Z, hZd⟩ : ∃ Z, Z = aux o π h O E := ⟨_, rfl⟩
  rw [← hZd] at hZ hZl
  have sp := H.hm_spec C.hO C.hE hc.1 hZ C.hOE (Ne.symm hcO) hc.2 hZl
  obtain ⟨Z', hZ'd⟩ : ∃ Z', Z' = hm h O E c Z := ⟨_, rfl⟩
  rw [← hZ'd] at sp
  have hLπ : O ⊔ E ≤ π := sup_le C.hO.2.1 C.hE.2.1
  refine ⟨Z, Z', hZ, sp.1, hZl, sp.2.2.2.2.1, fun Y hY hYL => ?_⟩
  rw [mul_de hcO, Hm_sobre (Ne.symm hcE) hYL, ← hZd, ← hZ'd]
  show (O ⊔ Y) ⊓ (Z' ⊔ (Z ⊔ Y) ⊓ h) = _
  by_cases hYO : Y = O
  · rw [hYO, sup_idem]
    have hOZ : O ≠ Z := fun e => hZl (e ▸ le_sup_left)
    have hd := H.dir C.hO hZ hOZ
    have rOZ := (recta_afin H.pla H.rh H.hle C.hO hZ hOZ).1
    have e1 : Z' ⊔ (O ⊔ Z) ⊓ h = O ⊔ Z :=
      rec_eq (H.por_dir sp.1 hd inf_le_right).2.1 rOZ (sup_le sp.2.1 inf_le_left)
    rw [sup_comm Z O, e1]
    have hp := H.corte_L rL hLπ sp.1 sp.2.2.2.2.1 hd inf_le_right
    rw [e1] at hp
    rw [inf_eq_left.2 le_sup_left]
    exact pto_eq C.hO.1 hp (le_inf le_sup_left le_sup_left)
  · rw [sup_eq_rec rL C.hO.1 hY le_sup_left hYL (Ne.symm hYO)]

theorem recta_le (C : Coord o π h O E) : O ⊔ E ≤ π := sup_le C.hO.2.1 C.hE.2.1

/-- **Sumar un elemento fijo conserva la separación en `L`.** -/
theorem sep_suma (h2 : AxO2 S) (H : Carta o π h) (C : Coord o π h O E) {c : α}
    (hc : EnL o π h O E c) {a b x y : α} (hs : SepEn S o (O ⊔ E) a b x y) :
    SepEn S o (O ⊔ E) (suma o π h O c a) (suma o π h O c b) (suma o π h O c x)
      (suma o π h O c y) := by
  by_cases hcO : c = O
  · rw [hcO]; simpa only [cero_suma] using hs
  obtain ⟨Z, Z', hZ, hZ', hZl, hZ'l, hf⟩ := H.suma_persp C hc hcO
  obtain ⟨-, ha, hb, hx, hy⟩ := id hs
  rw [hf a ha.1 ha.2, hf b hb.1 hb.2, hf x hx.1 hx.2, hf y hy.1 hy.2]
  exact H.persp2 h2 (C.recta H) (recta_le C) hZ hZ' hZl hZ'l hs

/-- **Multiplicar por un elemento no nulo conserva la separación en `L`.** -/
theorem sep_mul (h2 : AxO2 S) (H : Carta o π h) (C : Coord o π h O E) {c : α}
    (hc : EnL o π h O E c) (hcO : c ≠ O) {a b x y : α} (hs : SepEn S o (O ⊔ E) a b x y) :
    SepEn S o (O ⊔ E) (mul o π h O E c a) (mul o π h O E c b) (mul o π h O E c x)
      (mul o π h O E c y) := by
  by_cases hcE : c = E
  · rw [hcE]; simpa only [uno_mul C] using hs
  obtain ⟨Z, Z', hZ, hZ', hZl, hZ'l, hf⟩ := H.mul_persp C hc hcO hcE
  obtain ⟨-, ha, hb, hx, hy⟩ := id hs
  rw [hf a ha.1 ha.2, hf b hb.1 hb.2, hf x hx.1 hx.2, hf y hy.1 hy.2]
  exact H.persp2 h2 (C.recta H) (recta_le C) hZ hZ' hZl hZ'l hs

/-- Sumar fija el punto impropio de `L`. -/
theorem suma_X (H : Carta o π h) (C : Coord o π h O E) {c : α} (hc : EnL o π h O E c) :
    suma o π h O c ((O ⊔ E) ⊓ h) = (O ⊔ E) ⊓ h := by
  by_cases hcO : c = O
  · rw [hcO, cero_suma]
  obtain ⟨Z, Z', hZ, hZ', -, hZ'l, hf⟩ := H.suma_persp C hc hcO
  have hX := H.dir C.hO C.hE C.hOE
  rw [hf _ hX inf_le_left]
  exact H.fijo_X (C.recta H) (recta_le C) hZ hZ' hZ'l hX inf_le_left inf_le_right

/-- Multiplicar por `c ≠ O` fija el punto impropio de `L`. -/
theorem mul_X (H : Carta o π h) (C : Coord o π h O E) {c : α} (hc : EnL o π h O E c)
    (hcO : c ≠ O) : mul o π h O E c ((O ⊔ E) ⊓ h) = (O ⊔ E) ⊓ h := by
  by_cases hcE : c = E
  · rw [hcE, uno_mul C]
  obtain ⟨Z, Z', hZ, hZ', -, hZ'l, hf⟩ := H.mul_persp C hc hcO hcE
  have hX := H.dir C.hO C.hE C.hOE
  rw [hf _ hX inf_le_left]
  exact H.fijo_X (C.recta H) (recta_le C) hZ hZ' hZ'l hX inf_le_left inf_le_right

/-! ## El cono de positivos -/

/-- `r` es **positivo**: es distinto de `O` y está del lado de `O` donde está `E` (el par
`O`, punto impropio de `L`, no separa `E` de `r`). -/
def Pos (S : α → α → α → α → Prop) (o π h O E : α) (r : Lin o π h O E) : Prop :=
  r.1 ≠ O ∧ ¬ SepEn S o (O ⊔ E) O ((O ⊔ E) ⊓ h) E r.1

section Cono

variable (h1 : AxO1 S) (h2 : AxO2 S) (H : Carta o π h) (C : Coord o π h O E)
include h1 h2 H C

omit h1 h2 H C in
private theorem memL (r : Lin o π h O E) : r.1 ∈ Ptos o (O ⊔ E) := ⟨r.2.1.1, r.2.2⟩

omit h1 h2 H C in
private theorem neX (r : Lin o π h O E) : r.1 ≠ (O ⊔ E) ⊓ h :=
  fun e => r.2.1.2.2 (e ▸ inf_le_right)

/-- Herramientas comunes: separación en `L`, traslaciones y homotecias la conservan. -/
private theorem kit :
    letI := H.anillo C
    Sep (Ptos o (O ⊔ E)) (SepEn S o (O ⊔ E)) ∧ (O ⊔ E) ⊓ h ∈ Ptos o (O ⊔ E) ∧
    (∀ (r a b x : Lin o π h O E), SepEn S o (O ⊔ E) a.1 b.1 x.1 ((O ⊔ E) ⊓ h) →
      SepEn S o (O ⊔ E) (r + a).1 (r + b).1 (r + x).1 ((O ⊔ E) ⊓ h)) ∧
    (∀ (r a b x : Lin o π h O E), r ≠ 0 → SepEn S o (O ⊔ E) a.1 b.1 x.1 ((O ⊔ E) ⊓ h) →
      SepEn S o (O ⊔ E) (r * a).1 (r * b).1 (r * x).1 ((O ⊔ E) ⊓ h)) := by
  letI := H.anillo C
  refine ⟨h1 o _ (C.recta H), ⟨H.dir C.hO C.hE C.hOE, inf_le_left⟩, ?_, ?_⟩
  · intro r a b x hs
    have := H.sep_suma h2 C r.2 hs
    rw [H.suma_X C r.2] at this
    exact this
  · intro r a b x hr hs
    have hrO : r.1 ≠ O := fun e => hr (Subtype.ext e)
    have := H.sep_mul h2 C r.2 hrO hs
    rw [H.mul_X C r.2 hrO] at this
    exact this

/-- **Característica distinta de 2**: con separación, `1 + 1 ≠ 0`. -/
theorem uno_mas_uno : letI := H.anillo C; (1 : Lin o π h O E) + 1 ≠ 0 := by
  letI := H.anillo C
  obtain ⟨hs, hX, T, -⟩ := kit h1 h2 H C
  intro e2
  have hcc : ∀ c : Lin o π h O E, c + c = 0 := fun c => by
    have : c * (1 + 1) = c + c := by rw [mul_add, mul_one]
    rw [← this, e2, mul_zero]
  have mem := fun r => memL (o := o) (π := π) (h := h) (O := O) (E := E) r
  have nX := fun r => neX (o := o) (π := π) (h := h) (O := O) (E := E) r
  have hOE : (0 : Lin o π h O E).1 ≠ (1 : Lin o π h O E).1 := C.hOE
  obtain ⟨b, hb, hbX, hbe⟩ := hs.existe_entre (x := (O ⊔ E) ⊓ h) (mem 0) (mem 1) hX hOE
    (nX 0) (nX 1)
  have hbA : Afin o π h b := afin_de_recta H.pla H.rh H.hle C.hO C.hE C.hOE hb.1 hb.2 hbX
  set c : Lin o π h O E := ⟨b, hbA, hb.2⟩ with hcdef
  have hbe' : SepEn S o (O ⊔ E) (0 : Lin o π h O E).1 (1 : Lin o π h O E).1 c.1
      ((O ⊔ E) ⊓ h) := hbe
  obtain ⟨-, d2, -, d4, -, -⟩ := hs.dist hbe'
  have hc0 : c ≠ 0 := fun e => d2 (congrArg Subtype.val e).symm
  have hc1 : c ≠ 1 := fun e => d4 (congrArg Subtype.val e).symm
  set c' : Lin o π h O E := 1 + c with hc'
  have hc'0 : c' ≠ 0 := by
    intro e
    apply hc1
    calc c = c + (1 + 1) := by rw [e2, add_zero]
      _ = (1 + c) + 1 := by abel
      _ = 1 := by rw [← hc', e, zero_add]
  have hc'c : c' ≠ c := by
    intro e
    have : (1 : Lin o π h O E) = 0 := by
      have := e; rw [hc'] at this; exact (add_eq_right).1 this
    exact one_ne_zero this
  have ecc' : c + c' = 1 := by rw [hc', ← add_assoc, add_comm c 1, add_assoc, hcc, add_zero]
  have ec'c : c' + c = 1 := by rw [add_comm, ecc']
  -- `c'` también está entre `O` y `E`
  have hc'e : SepEn S o (O ⊔ E) (0 : Lin o π h O E).1 (1 : Lin o π h O E).1 c'.1
      ((O ⊔ E) ⊓ h) := by
    have := T 1 0 1 c hbe'
    rw [add_zero, e2] at this
    exact hs.simA this
  have v : ∀ {a b : Lin o π h O E}, a ≠ b → a.1 ≠ b.1 := fun hab e => hab (Subtype.ext e)
  obtain ⟨hor, -, -, -⟩ := hs.exactamente_uno (x := (O ⊔ E) ⊓ h) (mem 0) (mem c) (mem c') hX
    (v hc0.symm) (v hc'0.symm) (v hc'c.symm) (nX 0) (nX c) (nX c')
  rcases hor with hi | hi | hi
  · -- `c` entre `O` y `c'`
    have := T c 0 c' c hi
    rw [add_zero, ecc', hcc] at this
    exact hs.excl (hs.simA hbe') (hs.simA this)
  · -- `O` entre `c` y `c'`
    have hS : SepEn S o (O ⊔ E) (0 : Lin o π h O E).1 ((O ⊔ E) ⊓ h) c.1 c'.1 := hs.simC hi
    exact Lados.mismo_lado hs (mem 1) (v one_ne_zero) (nX 1) (hs.excl' hbe') (hs.excl' hc'e) hS
  · -- `c'` entre `O` y `c`
    have := T c' 0 c c' hi
    rw [add_zero, ec'c, hcc] at this
    exact hs.excl (hs.simA hc'e) (hs.simA this)

/-- `O` separa `r` de `-r` (con el punto impropio). -/
theorem sep_neg : letI := H.anillo C; ∀ r : Lin o π h O E, r ≠ 0 →
    SepEn S o (O ⊔ E) O ((O ⊔ E) ⊓ h) r.1 (-r).1 := by
  letI := H.anillo C
  obtain ⟨hs, hX, -, M⟩ := kit h1 h2 H C
  have c2 := uno_mas_uno h1 h2 H C
  intro r hr
  have mem := fun r => memL (o := o) (π := π) (h := h) (O := O) (E := E) r
  have nX := fun r => neX (o := o) (π := π) (h := h) (O := O) (E := E) r
  have v : ∀ {a b : Lin o π h O E}, a ≠ b → a.1 ≠ b.1 := fun hab e => hab (Subtype.ext e)
  have hrn : r ≠ -r := by
    intro e
    have : (1 + 1) * r = 0 := by rw [add_mul, one_mul]; nth_rewrite 2 [e]; exact add_neg_cancel r
    rcases mul_eq_zero.1 this with h | h
    · exact c2 h
    · exact hr h
  have hn0 : -r ≠ 0 := neg_ne_zero.2 hr
  have hm1 : (-1 : Lin o π h O E) ≠ 0 := neg_ne_zero.2 one_ne_zero
  have m0 : (-1 : Lin o π h O E) * 0 = 0 := mul_zero _
  have mr : (-1 : Lin o π h O E) * r = -r := by rw [neg_mul, one_mul]
  have mnr : (-1 : Lin o π h O E) * -r = r := by rw [neg_mul, one_mul, neg_neg]
  rcases hs.tot (mem 0) hX (mem r) (mem (-r)) (nX 0) (v hr.symm) (v hn0.symm) (nX r).symm
      (nX (-r)).symm (v hrn) with c | c | c
  · exact c
  · have c' := hs.simD c
    have := M (-1) 0 r (-r) hm1 c'
    rw [m0, mr, mnr] at this
    exact absurd this (hs.excl c')
  · have c' := hs.simD c
    have := M (-1) 0 (-r) r hm1 c'
    rw [m0, mr, mnr] at this
    exact absurd c' (hs.excl this)

/-- **Tricotomía**: un elemento no nulo es positivo si y solo si su opuesto no lo es. -/
theorem pos_tri : letI := H.anillo C; ∀ r : Lin o π h O E, r ≠ 0 →
    (Pos S o π h O E r ↔ ¬ Pos S o π h O E (-r)) := by
  letI := H.anillo C
  obtain ⟨hs, hX, -, -⟩ := kit h1 h2 H C
  intro r hr
  have mem := fun r => memL (o := o) (π := π) (h := h) (O := O) (E := E) r
  have nX := fun r => neX (o := o) (π := π) (h := h) (O := O) (E := E) r
  have hsep := sep_neg h1 h2 H C r hr
  have hE1 : (1 : Lin o π h O E).1 ≠ (0 : Lin o π h O E).1 := C.hOE.symm
  constructor
  · rintro ⟨-, h1r⟩ ⟨-, h2r⟩
    exact Lados.mismo_lado hs (mem 1) hE1 (nX 1) h1r h2r hsep
  · intro hn
    have hn0 : (-r).1 ≠ O := fun e => neg_ne_zero.2 hr (Subtype.ext e)
    have hS : SepEn S o (O ⊔ E) O ((O ⊔ E) ⊓ h) E (-r).1 := by
      by_contra hc; exact hn ⟨hn0, hc⟩
    refine ⟨fun e => hr (Subtype.ext e), fun h' => ?_⟩
    exact Lados.dos_lados hs h' hS hsep

/-- `1` es positivo. -/
theorem pos_uno : letI := H.anillo C; Pos S o π h O E 1 := by
  letI := H.anillo C
  obtain ⟨hs, -, -, -⟩ := kit h1 h2 H C
  refine ⟨C.hOE.symm, fun h' => ?_⟩
  exact (hs.dist h').2.2.2.2.2 rfl

/-- **La suma de positivos es positiva.** -/
theorem pos_add : letI := H.anillo C; ∀ a b : Lin o π h O E, Pos S o π h O E a →
    Pos S o π h O E b → Pos S o π h O E (a + b) := by
  letI := H.anillo C
  obtain ⟨hs, hX, T, -⟩ := kit h1 h2 H C
  intro a b ha hb
  have mem := fun r => memL (o := o) (π := π) (h := h) (O := O) (E := E) r
  have nX := fun r => neX (o := o) (π := π) (h := h) (O := O) (E := E) r
  have ha0 : a ≠ 0 := fun e => ha.1 (congrArg Subtype.val e)
  have hna : ¬ Pos S o π h O E (-a) := (pos_tri h1 h2 H C a ha0).1 ha
  have hna0 : (-a).1 ≠ O := fun e => neg_ne_zero.2 ha0 (Subtype.ext e)
  have hSa : SepEn S o (O ⊔ E) O ((O ⊔ E) ⊓ h) E (-a).1 := by
    by_contra hc; exact hna ⟨hna0, hc⟩
  have hab0 : a + b ≠ 0 := by
    intro e
    have : b = -a := eq_neg_of_add_eq_zero_right e
    exact hna (this ▸ hb)
  refine ⟨fun e => hab0 (Subtype.ext e), fun hE => ?_⟩
  -- `O` separa `a + b` de `a`
  have h3 := Lados.cambia_lado hs hE ha.2 (mem a) ha.1 (nX a)
  have h4 := T (-a) (a + b) a 0 (hs.simC h3)
  rw [neg_add_cancel_left, neg_add_cancel, add_zero] at h4
  -- `O` separa `-a` de `b`
  have h5 := Lados.cambia_lado hs hSa hb.2 (mem b) hb.1 (nX b)
  exact hs.excl' h5 (hs.simD (hs.simA h4))

/-- **El producto de positivos es positivo.** -/
theorem pos_mul : letI := H.anillo C; ∀ a b : Lin o π h O E, Pos S o π h O E a →
    Pos S o π h O E b → Pos S o π h O E (a * b) := by
  letI := H.anillo C
  obtain ⟨hs, hX, -, M⟩ := kit h1 h2 H C
  intro a b ha hb
  have mem := fun r => memL (o := o) (π := π) (h := h) (O := O) (E := E) r
  have nX := fun r => neX (o := o) (π := π) (h := h) (O := O) (E := E) r
  have ha0 : a ≠ 0 := fun e => ha.1 (congrArg Subtype.val e)
  have hb0 : b ≠ 0 := fun e => hb.1 (congrArg Subtype.val e)
  have hab0 : a * b ≠ 0 := mul_ne_zero ha0 hb0
  refine ⟨fun e => hab0 (Subtype.ext e), fun hE => ?_⟩
  have h3 := Lados.cambia_lado hs hE ha.2 (mem a) ha.1 (nX a)
  have h4 := M a⁻¹ (a * b) a 0 (inv_ne_zero ha0) (hs.simC h3)
  rw [inv_mul_cancel_left₀ ha0, inv_mul_cancel₀ ha0, mul_zero] at h4
  exact hb.2 (hs.simD (hs.simC h4))

/-- El cono de los elementos no negativos: `0` y los positivos. -/
def cono : letI := H.anillo C; Subsemiring (Lin o π h O E) :=
  letI := H.anillo C
  { carrier := {r | r = 0 ∨ Pos S o π h O E r}
    zero_mem' := Or.inl rfl
    one_mem' := Or.inr (pos_uno h1 h2 H C)
    add_mem' := by
      rintro a b (rfl | ha) (rfl | hb)
      · exact Or.inl (add_zero 0)
      · exact Or.inr (by rwa [zero_add])
      · exact Or.inr (by rwa [add_zero])
      · exact Or.inr (pos_add h1 h2 H C a b ha hb)
    mul_mem' := by
      rintro a b (rfl | ha) (rfl | hb)
      · exact Or.inl (mul_zero 0)
      · exact Or.inl (zero_mul b)
      · exact Or.inl (mul_zero a)
      · exact Or.inr (pos_mul h1 h2 H C a b ha hb) }

/-- **El anillo de coordenadas es ordenado** (Hilbert II en coordenadas). Con AxO1 y AxO2 hay un
orden lineal compatible con suma y producto cuyos positivos son los puntos del lado de `E`. -/
theorem anillo_ordenado : letI := H.anillo C; ∃ _ : LinearOrder (Lin o π h O E),
    IsStrictOrderedRing (Lin o π h O E) ∧ ∀ r : Lin o π h O E, 0 < r ↔ Pos S o π h O E r := by
  letI := H.anillo C
  have hP : (cono h1 h2 H C).IsPointed := by
    intro x hx hnx
    rcases hx with hx | hx
    · exact hx
    by_contra hx0
    rcases hnx with hn | hn
    · exact hx0 (neg_eq_zero.1 hn)
    · exact (pos_tri h1 h2 H C x hx0).1 hx hn
  have hSp : (cono h1 h2 H C).IsSpanning := by
    intro a
    by_cases ha : a = 0
    · exact Or.inl (Or.inl ha)
    by_cases hp : Pos S o π h O E a
    · exact Or.inl (Or.inr hp)
    · right; right
      by_contra hn
      exact hp ((pos_tri h1 h2 H C a ha).2 hn)
  classical
  letI lo : LinearOrder (Lin o π h O E) :=
    LinearOrder.ofAddSubmonoid (M := (cono h1 h2 H C).toAddSubmonoid) hP hSp
  haveI : IsOrderedRing (Lin o π h O E) := IsOrderedRing.ofSubsemiring hP
  refine ⟨lo, inferInstance, fun r => ?_⟩
  have hle : (0 : Lin o π h O E) ≤ r ↔ r - 0 ∈ cono h1 h2 H C := Iff.rfl
  rw [lt_iff_le_and_ne, hle, sub_zero]
  constructor
  · rintro ⟨h | h, hne⟩
    · exact absurd h.symm hne
    · exact h
  · intro hp
    exact ⟨Or.inr hp, fun e => hp.1 (congrArg Subtype.val e).symm⟩

end Cono

end Carta

/-! ## En ventanas: sin hipótesis sobre el número de puntos -/

/-- En una ventana generada con tres puntos por recta, AxO1 hace infinitas las rectas de cada
plano. -/
theorem infinitas_de_orden {Ω π : α} (hg : Generada o Ω) (h3 : TresPuntos o Ω) (hπΩ : π ≤ Ω)
    (h1 : AxO1 S) : Infinitas o π := by
  intro n ℓ hℓ hℓπ
  have hgℓ := generada_sub hg hℓ.1 (hℓπ.trans hπΩ)
  have hℓo : ℓ ≠ o := fun e => by have := hℓ.2; rw [e] at this; omega
  obtain ⟨a, ha, haℓ, hao⟩ := hgℓ o le_rfl hℓ.1 hℓo.symm
  have haℓ' : a ≠ ℓ := fun e => by have := hℓ.2; rw [← e, ha.2] at this; omega
  obtain ⟨b, hb, hbℓ, hba⟩ := hgℓ a ha.1 haℓ haℓ'
  have hab : a ≠ b := fun e => hba (e ▸ le_rfl)
  obtain ⟨c, hc, hcab, hca, hcb⟩ := h3 a b ha hb (haℓ.trans (hℓπ.trans hπΩ))
    (hbℓ.trans (hℓπ.trans hπΩ)) hab
  have hcℓ : c ≤ ℓ := hcab.trans (sup_le haℓ hbℓ)
  have hs := h1 o ℓ hℓ
  exact Lados.infinitos hs (x := b) ⟨ha, haℓ⟩ ⟨hc, hcℓ⟩ ⟨hb, hbℓ⟩ (Ne.symm hca) hab hcb n

/-- **Hilbert II en coordenadas, en todo nivel.** En una ventana generada de altura ≥ 4 con tres
puntos por recta, si valen AxO1 y AxO2, cada recta afín de un plano es un **anillo de división
ordenado**: el orden lo da la separación y sus positivos son los puntos del lado de `E`. No hace
falta pedir nada sobre el número de puntos: la separación ya hace infinitas las rectas. -/
theorem anillo_ordenado_en_ventana {Ω : α} (hg : Generada o Ω) (h3 : TresPuntos o Ω)
    (h4 : v o + 4 ≤ v Ω) (hπ : Pla o π) (hπΩ : π ≤ Ω) (hh : Rec o h) (hhπ : h ≤ π)
    (h1 : AxO1 S) (h2 : AxO2 S) {O E : α} (C : Carta.Coord o π h O E) :
    ∃ H : Carta o π h, letI := H.anillo C; ∃ _ : LinearOrder (Carta.Lin o π h O E),
      IsStrictOrderedRing (Carta.Lin o π h O E) ∧
        ∀ r : Carta.Lin o π h O E, 0 < r ↔ Carta.Pos S o π h O E r := by
  have H := Carta.de_puntos hπ hh hhπ (desPl_de_ventana hg h3 h4 hπ hπΩ) ⟨O, C.hO⟩
    (infinitas_de_orden hg h3 hπΩ h1 8)
  exact ⟨H, Carta.anillo_ordenado h1 h2 H C⟩

end HilbertIIIV
