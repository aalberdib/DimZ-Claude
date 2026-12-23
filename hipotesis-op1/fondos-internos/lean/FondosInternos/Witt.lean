import FondosInternos.Bloques
import FondosInternos.PropiedadHaz
import Dimz.Lineal

/-!
# Un modelo sin envolvente modular: la geometría de Witt de 22 puntos por `Lin ℚ`

`G`: los 22 puntos y los 77 hexadas del sistema de Steiner `S(3,6,22)` (derivado del código de
Golay). Tres puntos están en exactamente una hexada y dos hexadas comparten 0 o 2 puntos (se
comprueba por cálculo con `decide +kernel`, sin axiomas extra). Es una geometría de bloques
(`GeoBloques`), así que `G.Fl × Lin ℚ` cumple el sistema completo de la opción 1, con niveles en
todo `ℤ`.

En ese modelo la **propiedad del haz falla en todo nivel** (`witt_haz_falla`), y por eso **no hay
envolvente modular** (`witt_sin_envolvente`).
-/

set_option linter.style.show false
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace Dimz.SinEnvolvente.Witt

open Set

/-- Las 77 hexadas como máscaras de bits sobre los puntos `0, …, 21`. -/
def W : List Nat := [1319, 4536, 11289, 14470, 17348, 35041, 46400, 52738, 68148, 74506, 88136, 114961, 137985, 140960, 155715, 164440, 184356, 196749, 201746, 263370, 266325, 279081, 297228, 303154, 353284, 365184, 411792, 459104, 528994, 540702, 545921, 551200, 565765, 598224, 623656, 658500, 688514, 788240, 854019, 929800, 1049235, 1054220, 1066096, 1106056, 1117568, 1126433, 1146950, 1181738, 1188116, 1321536, 1331458, 1475585, 1573193, 1611792, 1786368, 1835172, 2099538, 2105452, 2126352, 2131092, 2134027, 2164289, 2179234, 2245896, 2336768, 2366496, 2367873, 2490886, 2624136, 2691332, 2752561, 2932800, 3164165, 3179296, 3281088, 3473432, 3679234]

def memB (m x : Nat) : Bool := m.testBit x

def chkTres : Bool := (List.range 22).all fun x => (List.range 22).all fun y =>
  (List.range 22).all fun z =>
    (x == y || x == z || y == z) || W.any (fun m => memB m x && memB m y && memB m z)

def chkDos : Bool := W.all fun m => W.all fun m' => m == m' || (List.range 22).all fun x =>
  !(memB m x && memB m' x) || (List.range 22).any fun y => y != x && memB m y && memB m' y

def chkUnico : Bool := W.all fun m => W.all fun m' => m == m' ||
  decide (((List.range 22).filter fun x => memB m x && memB m' x).length ≤ 2)

def chkGrande : Bool := W.all fun m => (List.range 22).any fun x => (List.range 22).any fun y =>
  (List.range 22).any fun z => x != y && x != z && y != z && memB m x && memB m y && memB m z

def chkPropio : Bool := W.all fun m => (List.range 22).any fun x => !memB m x

theorem hTres : chkTres = true := by decide +kernel
theorem hDos : chkDos = true := by decide +kernel
theorem hUnico : chkUnico = true := by decide +kernel
theorem hGrande : chkGrande = true := by decide +kernel
theorem hPropio : chkPropio = true := by decide +kernel

/-- La hexada de una máscara. -/
def bloque (m : Nat) : Set (Fin 22) := {x | memB m x.val = true}

instance (m : Nat) (x : Fin 22) : Decidable (x ∈ bloque m) :=
  inferInstanceAs (Decidable (memB m x.val = true))

def Bl : Set (Set (Fin 22)) := {S | ∃ m ∈ W, S = bloque m}

theorem tres_le_length {l : List ℕ} (hl : l.Nodup) {a b c : ℕ} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (ha : a ∈ l) (hb : b ∈ l) (hc : c ∈ l) : 3 ≤ l.length := by
  have hs : ({a, b, c} : Finset ℕ) ⊆ l.toFinset := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl <;> simpa
  have h1 := Finset.card_le_card hs
  rw [Finset.card_eq_three.2 ⟨a, b, c, hab, hac, hbc, rfl⟩, List.toFinset_card_of_nodup hl] at h1
  exact h1

/-- **La geometría de Witt de 22 puntos.** -/
def G : GeoBloques (Fin 22) where
  B := Bl
  tres x y z hxy hxz hyz := by
    have h := hTres
    simp only [chkTres, List.all_eq_true, List.mem_range] at h
    have := h x.val x.isLt y.val y.isLt z.val z.isLt
    simp only [Bool.or_eq_true, beq_iff_eq, Fin.val_ne_of_ne hxy, Fin.val_ne_of_ne hxz,
      Fin.val_ne_of_ne hyz, or_self, false_or, List.any_eq_true, Bool.and_eq_true] at this
    obtain ⟨m, hm, ⟨h1, h2⟩, h3⟩ := this
    exact ⟨bloque m, ⟨m, hm, rfl⟩, h1, h2, h3⟩
  unico b hb b' hb' x y z hxy hxz hyz hx hy hz hx' hy' hz' := by
    obtain ⟨m, hm, rfl⟩ := hb
    obtain ⟨m', hm', rfl⟩ := hb'
    have h := hUnico
    simp only [chkUnico, List.all_eq_true] at h
    have := h m hm m' hm'
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at this
    rcases this with e | hl
    · rw [e]
    · exfalso
      have hnd : (List.filter (fun x => memB m x && memB m' x) (List.range 22)).Nodup :=
        List.nodup_range.filter _
      have mem : ∀ w : Fin 22, w ∈ bloque m → w ∈ bloque m' →
          w.val ∈ List.filter (fun x => memB m x && memB m' x) (List.range 22) := by
        intro w h1 h2
        simp only [List.mem_filter, List.mem_range, Bool.and_eq_true]
        exact ⟨w.isLt, h1, h2⟩
      have := tres_le_length hnd (Fin.val_ne_of_ne hxy) (Fin.val_ne_of_ne hxz)
        (Fin.val_ne_of_ne hyz) (mem x hx hx') (mem y hy hy') (mem z hz hz')
      omega
  dos b hb b' hb' hne x hx hx' := by
    obtain ⟨m, hm, rfl⟩ := hb
    obtain ⟨m', hm', rfl⟩ := hb'
    have hmm : m ≠ m' := fun e => hne (by rw [e])
    have h := hDos
    simp only [chkDos, List.all_eq_true, List.mem_range] at h
    have := h m hm m' hm'
    simp only [Bool.or_eq_true, beq_iff_eq, hmm, false_or, List.all_eq_true,
      List.mem_range] at this
    have := this x.val x.isLt
    have hxx : (memB m x.val && memB m' x.val) = true := by
      simp only [Bool.and_eq_true]; exact ⟨hx, hx'⟩
    simp only [hxx, Bool.not_true, Bool.false_or, List.any_eq_true, List.mem_range,
      Bool.and_eq_true, bne_iff_ne, ne_eq] at this
    obtain ⟨yv, hyv, ⟨hyx, h1⟩, h2⟩ := this.resolve_left Bool.false_ne_true
    refine ⟨⟨yv, hyv⟩, fun e => hyx ?_, h1, h2⟩
    rw [← e]
  grande b hb := by
    obtain ⟨m, hm, rfl⟩ := hb
    have h := hGrande
    simp only [chkGrande, List.all_eq_true] at h
    have := h m hm
    simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, bne_iff_ne, ne_eq] at this
    obtain ⟨x, hx, y, hy, z, hz, ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩⟩ := this
    refine ⟨⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩, ?_, ?_, ?_, h4, h5, h6⟩ <;>
      simp only [ne_eq, Fin.mk.injEq] <;> assumption
  propio b hb := by
    obtain ⟨m, hm, rfl⟩ := hb
    have h := hPropio
    simp only [chkPropio, List.all_eq_true] at h
    have := h m hm
    simp only [List.any_eq_true, List.mem_range, Bool.not_eq_true'] at this
    obtain ⟨x, hx, h1⟩ := this
    refine ⟨⟨x, hx⟩, fun h2 => ?_⟩
    simp only [bloque, mem_setOf_eq] at h2
    rw [h1] at h2; exact Bool.false_ne_true h2
  hay := ⟨0, 1, 2, by decide, by decide, by decide⟩

end Dimz.SinEnvolvente.Witt

namespace Dimz.SinEnvolvente

open Conglomerado EstructuraConglomerado RedGraduada

section General

variable {P : Type*} [SemilatticeSup P] [RedAfin P]

/-- En un orden graduado afín, `A ⇧ B = A ⊔ B`. -/
theorem arriba_eq' (A B : P) : A ⇧ B = A ⊔ B := by
  obtain ⟨h1, h2, h3⟩ := arriba_specO A B
  have hle : A ⊔ B ≤ A ⇧ B := sup_le (u_iff.1 h2) (u_iff.1 h3)
  refine (eq_of_le_delta hle ?_).symm
  rw [← delta_eq (A ⇧ B), h1, MValO_eq]

/-- Alineables es que el supremo tenga nivel `≤ n + 2`. -/
theorem alin_iff_sup {n : ℤ} {A B : P} : Alineables n A B ↔ δr (A ⊔ B) ≤ n + 2 := by
  constructor
  · rintro ⟨L, hA, hB, hL⟩
    have := delta_le (sup_le (u_iff.1 hA) (u_iff.1 hB))
    rw [← delta_eq L] at this; omega
  · intro h
    exact ⟨A ⊔ B, u_iff.2 le_sup_left, u_iff.2 le_sup_right, h⟩

end General

theorem existe_nivel {Q : Type*} [Lattice Q] [RedModular Q] (n : ℤ) :
    ∃ e : Q, RedModular.δr e = n := by
  obtain ⟨A⟩ := (RedModular.no_vacio : Nonempty Q)
  have sube : ∀ k : ℕ, ∃ X : Q, RedModular.δr X = RedModular.δr A + k := by
    intro k
    induction k with
    | zero => exact ⟨A, by simp⟩
    | succ k ih =>
      obtain ⟨X, hX⟩ := ih
      obtain ⟨X', -, hX', -⟩ := RedModular.fuera X X le_rfl
      exact ⟨X', by push_cast; omega⟩
  rcases le_or_gt n (RedModular.δr A) with h | h
  · obtain ⟨C, -, hC⟩ := RedModular.abajo_todo A h
    exact ⟨C, hC⟩
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 h.le)
    obtain ⟨X, hX⟩ := sube k
    exact ⟨X, by omega⟩

namespace Witt

open GeoBloques

/-- El modelo: `G.Fl × Lin ℚ`. -/
abbrev M := G.Fl × Sato.Lin ℚ

/-- El sistema completo de la opción 1 vale en el modelo. -/
theorem M_sistema : Ax1 M ∧ Ax2O M ∧ Ax3O M ∧ ModularO M ∧ AxDireccion M :=
  producto_sistema

/-- Una recta de la geometría de Witt. -/
noncomputable def lin (x y : Fin 22) : G.Fl := G.pt x ⊔ G.pt y

theorem bl (m : Nat) (h : m ∈ W) : bloque m ∈ G.B := ⟨m, h, rfl⟩

theorem rk_lin {x y : Fin 22} (h : x ≠ y) : rk (lin x y).1 = 2 := rk_recta h

-- Las cuatro rectas: p = {0,1}, q = {2,5}, s = {3,21}, s' = {4,9}.
theorem pq : rk (lin 0 1 ⊔ lin 2 5).1 = 3 :=
  rk_rectas_tres (by decide) (by decide) (by decide) (bl 1319 (by decide))
    (by decide) (by decide) (by decide) (by decide)
theorem sp : rk (lin 3 21 ⊔ lin 0 1).1 = 3 :=
  rk_rectas_tres (by decide) (by decide) (by decide) (bl 2134027 (by decide))
    (by decide) (by decide) (by decide) (by decide)
theorem sq : rk (lin 3 21 ⊔ lin 2 5).1 = 3 :=
  rk_rectas_tres (by decide) (by decide) (by decide) (bl 2105452 (by decide))
    (by decide) (by decide) (by decide) (by decide)
theorem tp : rk (lin 4 9 ⊔ lin 0 1).1 = 3 :=
  rk_rectas_tres (by decide) (by decide) (by decide) (bl 1049235 (by decide))
    (by decide) (by decide) (by decide) (by decide)
theorem tq : rk (lin 4 9 ⊔ lin 2 5).1 = 3 :=
  rk_rectas_tres (by decide) (by decide) (by decide) (bl 68148 (by decide))
    (by decide) (by decide) (by decide) (by decide)
theorem st : rk (lin 3 21 ⊔ lin 4 9).1 = 4 :=
  rk_rectas_cuatro (by decide) (by decide) (by decide) (bl 3473432 (by decide))
    (by decide) (by decide) (by decide) (by decide)

/-- El plano `p ⊔ q` es la hexada `1319`, que no contiene a `3` ni a `4`. -/
theorem plano_pq : (lin 0 1 ⊔ lin 2 5).1 = bloque 1319 := by
  have e : lin 0 1 ⊔ lin 2 5 = (G.pt 0 ⊔ G.pt 1 ⊔ G.pt 2) ⊔ G.pt 5 := (sup_assoc _ _ _).symm
  have hp := G.plano_eq (x := 0) (y := 1) (z := 2) (by decide) (by decide) (by decide)
    (bl 1319 (by decide)) (by decide) (by decide) (by decide)
  rw [e, sup_pt_de_mem (hp ▸ (by decide : (5 : Fin 22) ∈ bloque 1319)), hp]

theorem fuera_pq_s : ¬ lin 3 21 ≤ lin 0 1 ⊔ lin 2 5 := fun h => by
  have := h (le_sup_left (a := G.pt 3) (b := G.pt 21) (pt_le.1 le_rfl))
  rw [plano_pq] at this
  exact absurd this (by decide)

theorem fuera_pq_t : ¬ lin 4 9 ≤ lin 0 1 ⊔ lin 2 5 := fun h => by
  have := h (le_sup_left (a := G.pt 4) (b := G.pt 9) (pt_le.1 le_rfl))
  rw [plano_pq] at this
  exact absurd this (by decide)

theorem lin_ne : lin 0 1 ≠ lin 2 5 := fun e => by
  have h : (0 : Fin 22) ∈ (lin 2 5).1 := e ▸ le_sup_left (a := G.pt 0) (b := G.pt 1)
    (pt_le.1 le_rfl)
  rw [lin, sup_pt_pt_val (by decide)] at h
  simp at h

/-- **La propiedad del haz falla en todo nivel.** -/
theorem witt_haz_falla (n : ℤ) : ∃ p q s s' : M,
    δ p = n + 1 ∧ δ q = n + 1 ∧ δ s = n + 1 ∧ δ s' = n + 1 ∧ ¬ p ≅ₜ q ∧
    Alineables n p q ∧ Alineables n s p ∧ Alineables n s q ∧ Alineables n s' p ∧
    Alineables n s' q ∧ ¬ s ≤ᵤ p ⇧ q ∧ ¬ s' ≤ᵤ p ⇧ q ∧ ¬ Alineables n s s' := by
  obtain ⟨e, he⟩ := existe_nivel (Q := Sato.Lin ℚ) (n - 1)
  have d : ∀ x y : Fin 22, x ≠ y → δ ((lin x y, e) : M) = n + 1 := fun x y h => by
    show rk (lin x y).1 + RedModular.δr e = n + 1
    rw [rk_lin h, he]; ring
  have s2 : ∀ a b : G.Fl, δr (((a, e) : M) ⊔ (b, e)) = rk (a ⊔ b).1 + (n - 1) := fun a b => by
    show rk (a ⊔ b).1 + RedModular.δr (e ⊔ e) = _
    rw [sup_idem, he]
  refine ⟨(lin 0 1, e), (lin 2 5, e), (lin 3 21, e), (lin 4 9, e), d _ _ (by decide),
    d _ _ (by decide), d _ _ (by decide), d _ _ (by decide), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [cong_iff]; intro h; exact lin_ne (congrArg Prod.fst h)
  · rw [alin_iff_sup, s2, pq]; omega
  · rw [alin_iff_sup, s2, sp]; omega
  · rw [alin_iff_sup, s2, sq]; omega
  · rw [alin_iff_sup, s2, tp]; omega
  · rw [alin_iff_sup, s2, tq]; omega
  · rw [u_iff, arriba_eq']; exact fun h => fuera_pq_s h.1
  · rw [u_iff, arriba_eq']; exact fun h => fuera_pq_t h.1
  · rw [alin_iff_sup, s2, st]; omega

theorem witt_no_haz : ¬ PropHaz M := by
  intro hH
  obtain ⟨p, q, s, s', dp, dq, ds, ds', hpq, apq, asp, asq, atp, atq, hs, ht, hst⟩ :=
    witt_haz_falla 0
  exact hst (hH 0 p q s s' dp dq ds ds' hpq apq asp asq atp atq hs ht)

/-- **El modelo no tiene envolvente modular.** -/
theorem witt_sin_envolvente {L : Type*} [Lattice L] (E : EnvolventeModular M L) : False :=
  witt_no_haz E.haz

/-- En el modelo hay pares sin cota inferior común (no es un modelo «sin paralelas»). -/
theorem witt_pares_ideales (e e' : Sato.Lin ℚ) : ¬ mExiste ((lin 0 1, e) : M) (lin 2 5, e') := by
  rw [mExiste_iff, cota_prod, sin_cota_iff]
  ext z
  rw [lin, lin, sup_pt_pt_val (by decide), sup_pt_pt_val (by decide)]
  simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro h1 h2
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1 h2
  rcases h1 with rfl | rfl <;> rcases h2 with h | h <;> exact absurd h (by decide)

end Witt

end Dimz.SinEnvolvente
