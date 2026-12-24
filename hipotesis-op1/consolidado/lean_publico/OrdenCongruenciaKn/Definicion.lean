import CongruenciaIII.Dato

/-!
# El grupo III de Hilbert en el espacio

La definición de `CongruenciaIII/Definicion.lean` es para un plano. En el espacio solo cambia III.4
(transporte de ángulos): el ángulo se lleva **a un plano dado**, a un lado dado de una semirrecta dada, y es
único en ese plano. `Pl O A C X` dice que `X` está en el plano de `O, A, C`. Los demás axiomas
(III.1, III.2, III.3, III.5) comparan segmentos y ángulos de planos cualesquiera.

En esta primera parte se trabaja en un espacio vectorial `V` a izquierda sobre un anillo de división
ordenado `K`, de dimensión al menos 2 (también infinita). `restringe`: la congruencia del espacio da en cada
plano una congruencia del plano. Con eso se trasladan los teoremas del plano.
-/

set_option linter.unusedSectionVars false

namespace Congruencia

/-- **Grupo III en el espacio, sin III.1.** -/
structure SinTransporteE {P : Type*} (E : P → P → P → Prop) (Pl : P → P → P → P → Prop)
    (seg : P → P → P → P → Prop) (ang : P → P → P → P → P → P → Prop) : Prop where
  seg_sim : ∀ {A B C D}, seg A B C D → seg B A C D
  ang_sim : ∀ {A O B A' O' B'}, ang A O B A' O' B' → ang B O A A' O' B'
  ang_rayo : ∀ {A O B A' O' B' X}, O ≠ A → Rayo E O A X → ang A O B A' O' B' →
    ang X O B A' O' B'
  III2 : ∀ {A B C D X Y}, A ≠ B → C ≠ D → X ≠ Y → seg A B X Y → seg C D X Y → seg A B C D
  III3 : ∀ {A B C A' B' C'}, E A B C → E A' B' C' → seg A B A' B' → seg B C B' C' →
    seg A C A' C'
  III4r : ∀ {A O B}, O ≠ A → ¬ Col E O A B → ang A O B A O B
  III4t : ∀ {A O B A' O' B' X Q Y}, O ≠ A → ¬ Col E O A B → O' ≠ A' → ¬ Col E O' A' B' →
    Q ≠ X → ¬ Col E Q X Y → ang A O B X Q Y → ang A' O' B' X Q Y → ang A O B A' O' B'
  /-- Transporte de ángulos a un plano dado (el de `O', A', C'`), del lado de `C'`, con unicidad. -/
  III4 : ∀ {A O B A' O' C'}, O ≠ A → ¬ Col E O A B → O' ≠ A' → ¬ Col E O' A' C' →
    ∃ B', Pl O' A' C' B' ∧ ¬ Col E O' A' B' ∧ Lado E O' A' C' B' ∧ ang A O B A' O' B' ∧
      ∀ B'', Pl O' A' C' B'' → ¬ Col E O' A' B'' → Lado E O' A' C' B'' → ang A O B A' O' B'' →
        Rayo E O' B' B''
  III5 : ∀ {A B C A' B' C'}, A ≠ B → ¬ Col E A B C → A' ≠ B' → ¬ Col E A' B' C' →
    seg A B A' B' → seg A C A' C' → ang B A C B' A' C' → ang A B C A' B' C'

/-- **Grupo III de Hilbert en el espacio.** Es un dato `(seg, ang)`, no un axioma de la teoría. -/
structure HilbertIIIE {P : Type*} (E : P → P → P → Prop) (Pl : P → P → P → P → Prop)
    (seg : P → P → P → P → Prop) (ang : P → P → P → P → P → P → Prop) : Prop
    extends SinTransporteE E Pl seg ang where
  III1 : ∀ {A B A' C'}, A ≠ B → A' ≠ C' → ∃ B', Rayo E A' C' B' ∧ seg A B A' B'

/-- Hay una congruencia del espacio que cumple el grupo III. -/
def TieneIIIE {P : Type*} (E : P → P → P → Prop) (Pl : P → P → P → P → Prop) : Prop :=
  ∃ (seg : P → P → P → P → Prop) (ang : P → P → P → P → P → P → Prop), HilbertIIIE E Pl seg ang

variable {K : Type*} {V : Type*} [DivisionRing K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup V] [Module K V]

/-- `X` está en el plano de `O, A, C`. -/
def PlK (K : Type*) {V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V] (O A C X : V) : Prop :=
  ∃ x y : K, X = O + x • (A - O) + y • (C - O)

/-! ## Un plano del espacio, con parámetros en `K × K` -/

/-- La parte lineal de la parametrización del plano de vectores `u, w`. -/
def parL (u w : V) : K × K →ₗ[K] V :=
  (LinearMap.fst K K K).smulRight u + (LinearMap.snd K K K).smulRight w

theorem parL_ap (u w : V) (p : K × K) : parL (K := K) u w p = p.1 • u + p.2 • w := rfl

/-- El plano por `Q` de vectores `u, w`. -/
def par (Q u w : V) (p : K × K) : V := Q + parL (K := K) u w p

theorem plano2_KK : Plano2 K (K × K) := by
  refine ⟨⟨(1, 0), (0, 1), fun x y h => ?_⟩, fun u w h v => ?_⟩
  · simpa using h
  · have b : Module.Basis (Fin 2) K (K × K) := Module.Basis.finTwoProd K
    exact (plano2_de_base b).2 u w h v

section
variable {Q u w : V} (hi : Ind K u w)
include hi

theorem parL_inj {p q : K × K} (h : parL (K := K) u w p = parL (K := K) u w q) : p = q := by
  rw [parL_ap, parL_ap] at h
  exact Prod.ext_iff.2 (hi.comb h)

theorem par_inj {p q : K × K} : par Q u w p = par Q u w q ↔ p = q :=
  ⟨fun h => parL_inj hi (add_left_cancel h), fun h => h ▸ rfl⟩

theorem ind_par {p q : K × K} : Ind K (parL (K := K) u w p) (parL (K := K) u w q) ↔ Ind K p q := by
  unfold Ind
  refine forall₂_congr fun x y => ?_
  rw [← map_smul, ← map_smul, ← map_add]
  exact imp_congr_left ⟨fun h => parL_inj hi (h.trans (map_zero _).symm),
    fun h => by rw [h, map_zero]⟩

omit [LinearOrder K] [IsStrictOrderedRing K] hi in
theorem par_comb (A C : K × K) (t : K) :
    par Q u w (A + t • (C - A)) = par Q u w A + t • (par Q u w C - par Q u w A) := by
  unfold par; rw [map_add, map_smul, map_sub, add_sub_add_left_eq_sub, add_assoc]

omit [LinearOrder K] [IsStrictOrderedRing K] hi in
theorem par_add (A c : K × K) : par Q u w (A + c) = par Q u w A + parL (K := K) u w c := by
  unfold par; rw [map_add, add_assoc]

theorem ent_par {A B C : K × K} :
    Ent K (par Q u w A) (par Q u w B) (par Q u w C) ↔ Ent K A B C := by
  unfold Ent
  rw [Ne, par_inj hi]
  refine and_congr Iff.rfl (exists_congr fun t => and_congr_right fun _ => and_congr_right fun _ => ?_)
  rw [← par_comb, par_inj hi]

theorem col_par {A B C : K × K} :
    Col (Ent K) (par Q u w A) (par Q u w B) (par Q u w C) ↔ Col (Ent K) A B C := by
  unfold Col; simp only [par_inj hi, ent_par hi]

theorem rayo_par {A B C : K × K} :
    Rayo (Ent K) (par Q u w A) (par Q u w B) (par Q u w C) ↔ Rayo (Ent K) A B C := by
  unfold Rayo; simp only [par_inj hi, ent_par hi]

theorem lado_par {A B X Y : K × K} (hAB : A ≠ B) :
    Lado (Ent K) (par Q u w A) (par Q u w B) (par Q u w X) (par Q u w Y) ↔
      Lado (Ent K) A B X Y := by
  unfold Lado
  refine not_congr ⟨?_, ?_⟩
  · rintro ⟨Z, h1, h2⟩
    obtain ⟨k, rfl⟩ := (col_iff (fun e => hAB ((par_inj hi).1 e))).1 h1
    rw [← par_comb] at h1 h2
    exact ⟨_, (col_par hi).1 h1, (ent_par hi).1 h2⟩
  · rintro ⟨Z, h1, h2⟩
    exact ⟨_, (col_par hi).2 h1, (ent_par hi).2 h2⟩

omit hi in
theorem pl_par (A B C X : K × K) (h : PlK K A B C X) :
    PlK K (par Q u w A) (par Q u w B) (par Q u w C) (par Q u w X) := by
  obtain ⟨x, y, rfl⟩ := h
  refine ⟨x, y, ?_⟩
  unfold par; simp only [map_add, map_smul, map_sub, add_sub_add_left_eq_sub]; abel

omit [LinearOrder K] [IsStrictOrderedRing K] hi in
theorem pl_par' {A B C : K × K} {X : V}
    (h : PlK K (par Q u w A) (par Q u w B) (par Q u w C) X) : ∃ p : K × K, X = par Q u w p := by
  obtain ⟨x, y, rfl⟩ := h
  refine ⟨A + x • (B - A) + y • (C - A), ?_⟩
  unfold par; simp only [map_add, map_smul, map_sub, add_sub_add_left_eq_sub]; abel

variable {seg : V → V → V → V → Prop} {ang : V → V → V → V → V → V → Prop}

/-- **La congruencia del espacio da en cada plano una congruencia del plano.** -/
theorem restringe (Q : V) (M : HilbertIIIE (Ent K) (PlK K) seg ang) :
    HilbertIII (Ent K)
      (fun A B C D : K × K => seg (par Q u w A) (par Q u w B) (par Q u w C) (par Q u w D))
      (fun A O B A' O' B' : K × K => ang (par Q u w A) (par Q u w O) (par Q u w B)
        (par Q u w A') (par Q u w O') (par Q u w B')) := by
  have ne := fun {A B : K × K} (h : A ≠ B) (e : par Q u w A = par Q u w B) => h ((par_inj hi).1 e)
  have nc := fun {A B C : K × K} (h : ¬ Col (Ent K) A B C) =>
    fun e : Col (Ent K) (par Q u w A) (par Q u w B) (par Q u w C) => h ((col_par hi).1 e)
  refine ⟨⟨M.seg_sim, M.ang_sim, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro A O B A' O' B' X h1 h2 h3
    exact M.ang_rayo (ne h1) ((rayo_par hi).2 h2) h3
  · intro A B C D X Y h1 h2 h3 h4 h5; exact M.III2 (ne h1) (ne h2) (ne h3) h4 h5
  · intro A B C A' B' C' h1 h2 h3 h4
    exact M.III3 ((ent_par hi).2 h1) ((ent_par hi).2 h2) h3 h4
  · intro A O B h1 h2; exact M.III4r (ne h1) (nc h2)
  · intro A O B A' O' B' X Q' Y h1 h2 h3 h4 h5 h6 h7 h8
    exact M.III4t (ne h1) (nc h2) (ne h3) (nc h4) (ne h5) (nc h6) h7 h8
  · intro A O B A' O' C' h1 h2 h3 h4
    obtain ⟨B', b0, b1, b2, b3, b4⟩ := M.III4 (ne h1) (nc h2) (ne h3) (nc h4)
    obtain ⟨p, rfl⟩ := pl_par' b0
    refine ⟨p, fun h => b1 ((col_par hi).2 h), (lado_par hi h3).1 b2, b3, fun q q1 q2 q3 => ?_⟩
    refine (rayo_par hi).1 (b4 _ (pl_par _ _ _ _ ?_) (nc q1) ((lado_par hi h3).2 q2) q3)
    have hu : A' - O' ≠ 0 := sub_ne_zero.2 h3.symm
    have hin : Ind K (A' - O') (C' - O') := by
      rw [← nocol_iff (O := O') hu]; simpa using h4
    obtain ⟨x, y, e⟩ := plano2_KK.2 _ _ hin (q - O')
    exact ⟨x, y, by rw [add_assoc, ← e]; abel⟩
  · intro A B C A' B' C' h1 h2 h3 h4 h5 h6 h7
    exact M.III5 (ne h1) (nc h2) (ne h3) (nc h4) h5 h6 h7
  · intro A B A' C' h1 h2
    obtain ⟨B', b1, b2⟩ := M.III1 (ne h1) (ne h2)
    obtain ⟨k, hk, rfl⟩ := (rayo_iff (ne h2)).1 b1
    rw [← par_comb] at b1 b2
    exact ⟨_, (rayo_par hi).1 b1, b2⟩

end

end Congruencia
