import OrdenCongruenciaKn.Metrica

/-!
# Toda congruencia del espacio es la de un producto escalar

`M : HilbertIIIE` en un espacio vectorial de dimensión al menos 2 (también infinita).

* `conmutativoE`, `pitagoricoE`: el anillo es conmutativo y pitagórico (del teorema del plano).
* `ladoE`: LAL, tercer lado, para triángulos de planos distintos.
* `representacionE`: hay un producto escalar `B`, con todo `B(v,v)` cuadrado, cuyos segmentos y
  ángulos iguales son los de `M`. La ley del paralelogramo, que vale en cada plano, da la
  bilinealidad en todo el espacio (Jordan–von Neumann).
-/

set_option linter.unusedSectionVars false

namespace Congruencia

section
variable {K : Type*} {V : Type*} [DivisionRing K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup V] [Module K V]
variable {seg : V → V → V → V → Prop} {ang : V → V → V → V → V → V → Prop}

/-- Dimensión al menos 2: fuera de cada recta hay un vector. -/
def Dim2 (K : Type*) (V : Type*) [DivisionRing K] [AddCommGroup V] [Module K V] : Prop :=
  (∃ v : V, v ≠ 0) ∧ ∀ u : V, u ≠ 0 → ∃ w : V, Ind K u w

/-- Dos vectores cualesquiera están en un plano. -/
theorem Dim2.plano (hV : Dim2 K V) (u w : V) :
    ∃ a b : V, Ind K a b ∧ (∃ p : K × K, u = parL a b p) ∧ ∃ q : K × K, w = parL a b q := by
  by_cases hu : u = 0
  · by_cases hw : w = 0
    · obtain ⟨v, hv⟩ := hV.1
      obtain ⟨c, hc⟩ := hV.2 v hv
      exact ⟨v, c, hc, ⟨0, by rw [hu, map_zero]⟩, ⟨0, by rw [hw, map_zero]⟩⟩
    · obtain ⟨c, hc⟩ := hV.2 w hw
      exact ⟨w, c, hc, ⟨0, by rw [hu, map_zero]⟩, ⟨(1, 0), by simp [parL_ap]⟩⟩
  · by_cases hi : Ind K u w
    · exact ⟨u, w, hi, ⟨(1, 0), by simp [parL_ap]⟩, ⟨(0, 1), by simp [parL_ap]⟩⟩
    · rw [ind_iff hu] at hi
      push Not at hi
      obtain ⟨k, rfl⟩ := hi
      obtain ⟨c, hc⟩ := hV.2 u hu
      exact ⟨u, c, hc, ⟨(1, 0), by simp [parL_ap]⟩, ⟨(k, 0), by simp [parL_ap]⟩⟩

namespace IIIE
variable (M : HilbertIIIE (Ent K) (PlK K) seg ang)
include M

theorem transporte {A B A' v : V} (hAB : A ≠ B) (hv : v ≠ 0) :
    ∃ k : K, 0 < k ∧ SS seg A B A' (A' + k • v) := by
  obtain ⟨B', hr, hs⟩ := M.III1 hAB (ne_add (A := A') hv)
  obtain ⟨k, hk, rfl⟩ := (rayo_iff (ne_add hv)).1 hr
  rw [add_sub_cancel_left] at hs
  exact ⟨k, hk, hAB, ne_add (smul_ne_zero hk.ne' hv), hs⟩

theorem srfl {A B : V} (h : A ≠ B) : SS seg A B A B := by
  obtain ⟨k, -, h1, h2, h3⟩ := transporte M (A' := A) h (sub_ne_zero.2 h.symm)
  exact ⟨h, h, M.III2 h h h2 h3 h3⟩

theorem ssymm {A B C D : V} (h : SS seg A B C D) : SS seg C D A B :=
  ⟨h.2.1, h.1, M.III2 h.2.1 h.1 h.2.1 (srfl M h.2.1).2.2 h.2.2⟩

theorem strans {A B C D X Y : V} (h : SS seg A B C D) (h' : SS seg C D X Y) :
    SS seg A B X Y :=
  ⟨h.1, h'.2.1, M.III2 h.1 h'.2.1 h.2.1 h.2.2 (ssymm M h').2.2⟩

theorem sflip {A B C D : V} (h : SS seg A B C D) : SS seg B A C D :=
  ⟨h.1.symm, h.2.1, M.seg_sim h.2.2⟩

theorem sflip' {A B C D : V} (h : SS seg A B C D) : SS seg A B D C :=
  ssymm M (sflip M (ssymm M h))

theorem grfl {O u w : V} (h : Ind K u w) : GG K ang O u w O u w :=
  ⟨h, h, M.III4r (ne_add h.ne_left) ((nocol_iff h.ne_left).2 h)⟩

theorem gtrans' {O u w P p q Q x y : V} (h : GG K ang O u w Q x y)
    (h' : GG K ang P p q Q x y) : GG K ang O u w P p q :=
  ⟨h.1, h'.1, M.III4t (ne_add h.1.ne_left) ((nocol_iff h.1.ne_left).2 h.1)
    (ne_add h'.1.ne_left) ((nocol_iff h'.1.ne_left).2 h'.1)
    (ne_add h.2.1.ne_left) ((nocol_iff h.2.1.ne_left).2 h.2.1) h.2.2 h'.2.2⟩

theorem gsymm {O u w P p q : V} (h : GG K ang O u w P p q) : GG K ang P p q O u w :=
  gtrans' M (grfl M h.2.1) h

theorem gtrans {O u w P p q Q x y : V} (h : GG K ang O u w Q x y)
    (h' : GG K ang Q x y P p q) : GG K ang O u w P p q := gtrans' M h (gsymm M h')

theorem gswap {O u w P p q : V} (h : GG K ang O u w P p q) : GG K ang O w u P p q :=
  ⟨h.1.symm, h.2.1, M.ang_sim h.2.2⟩

theorem r1 {O u w P p q : V} (h : GG K ang O u w P p q) {k : K} (hk : 0 < k) :
    GG K ang O (k • u) w P p q :=
  ⟨h.1.smul_left hk.ne', h.2.1, M.ang_rayo (ne_add h.1.ne_left)
    (rayo_vec h.1.ne_left hk) h.2.2⟩

theorem r3 {O u w P p q : V} (h : GG K ang O u w P p q) {k : K} (hk : 0 < k) :
    GG K ang O u w P (k • p) q := gsymm M (r1 M (gsymm M h) hk)

theorem r4 {O u w P p q : V} (h : GG K ang O u w P p q) {k : K} (hk : 0 < k) :
    GG K ang O u w P p (k • q) :=
  gsymm M (gswap M (r1 M (gswap M (gsymm M h)) hk))

/-- LAL, ángulos. -/
theorem sas_ang {O u w O' u' w' : V} (h : GG K ang O u w O' u' w')
    (h1 : SS seg O (O + u) O' (O' + u')) (h2 : SS seg O (O + w) O' (O' + w')) :
    GG K ang (O + u) (-u) (w - u) (O' + u') (-u') (w' - u') := by
  refine ⟨h.1.sub_right.neg_left, h.2.1.sub_right.neg_left, ?_⟩
  have := M.III5 (ne_add h.1.ne_left) ((nocol_iff h.1.ne_left).2 h.1)
    (ne_add h.2.1.ne_left) ((nocol_iff h.2.1.ne_left).2 h.2.1) h1.2.2 h2.2.2 h.2.2
  have e : ∀ O u w : V, O + u + (w - u) = O + w := by intro O u w; abel
  rw [e, e, add_neg_cancel_right, add_neg_cancel_right]; exact this

/-- Unicidad del ángulo a un lado: se lee en el plano del segundo ángulo. -/
theorem uniq {O u w O' u' w1 w2 : V} (h : GG K ang O u w O' u' w1)
    (h' : GG K ang O u w O' u' w2) (hl : MismoLado K u' w1 w2) :
    ∃ k : K, 0 < k ∧ w2 = k • w1 := by
  have g := gtrans M (gsymm M h) h'
  have i := g.1
  obtain ⟨k, x, hk, e⟩ := hl
  have M' := restringe i O' M
  have p0 : ∀ q : K × K, par O' u' w1 q = O' + parL u' w1 q := fun q => rfl
  have e1 : O' = par O' u' w1 (0 : K × K) := by rw [p0, map_zero, add_zero]
  have e2 : O' + u' = par O' u' w1 ((0 : K × K) + (1, 0)) := by rw [p0]; simp [parL_ap]
  have e3 : O' + w1 = par O' u' w1 ((0 : K × K) + (0, 1)) := by rw [p0]; simp [parL_ap]
  have e4 : O' + w2 = par O' u' w1 ((0 : K × K) + (x, k)) := by
    rw [p0, e]; simp [parL_ap, add_comm]
  have i1 : Ind K ((1 : K), (0 : K)) ((0 : K), (1 : K)) := fun a b h => by simpa using h
  have i2 : Ind K ((1 : K), (0 : K)) (x, k) := by
    rw [← ind_par i]
    have a1 : parL (K := K) u' w1 (1, 0) = u' := by simp [parL_ap]
    have a2 : parL (K := K) u' w1 (x, k) = w2 := by rw [e]; simp [parL_ap, add_comm]
    rw [a1, a2]; exact g.2.1
  have g1 : GG K (fun A O B A' O'' B' : K × K => ang (par O' u' w1 A) (par O' u' w1 O)
      (par O' u' w1 B) (par O' u' w1 A') (par O' u' w1 O'') (par O' u' w1 B')) 0 (1, 0) (0, 1)
      0 (1, 0) (x, k) := by
    refine ⟨i1, i2, ?_⟩
    have := g.2.2
    show ang _ _ _ _ _ _
    rw [← e1, ← e2, ← e3, ← e4]; exact this
  obtain ⟨m, hm, e5⟩ := Congruencia.uniq M' plano2_KK (GG.rfl' M' i1) g1 ⟨k, x, hk, by simp⟩
  have a := Prod.ext_iff.1 e5
  simp only [Prod.smul_mk, smul_eq_mul, mul_zero, mul_one] at a
  exact ⟨m, hm, by rw [e, a.1, a.2]; simp⟩

/-- **LAL, tercer lado, en el espacio** (los triángulos pueden estar en planos distintos). -/
theorem ladoE {O u w O' u' w' : V} (h : GG K ang O u w O' u' w')
    (h1 : SS seg O (O + u) O' (O' + u')) (h3 : SS seg O (O + w) O' (O' + w')) :
    SS seg (O + u) (O + w) (O' + u') (O' + w') := by
  have g1 := sas_ang M h h1 h3
  have hne : O + u ≠ O + w := fun e => h.1.ne (add_left_cancel e)
  obtain ⟨k, hk, s⟩ := transporte M (A' := O' + u') hne g1.2.1.ne_right
  have g2 := r4 M g1 hk
  have g3 := sas_ang M g2 (SS.cast (sflip M (sflip' M h1))) (SS.cast s)
  have g4 : GG K ang O u w O' u' (k • (w' - u') + u') := GG.cast g3
  obtain ⟨m, hm, e⟩ := uniq M h g4 ⟨k, 1 - k, hk, by
    simp only [smul_sub, sub_smul, one_smul]; abel⟩
  have := h.2.1.comb (x := 1 - k) (y := k) (x' := 0) (y' := m) (by
    rw [zero_smul, zero_add, ← e]; simp only [smul_sub, sub_smul, one_smul]; abel)
  have hk1 : k = 1 := (sub_eq_zero.1 this.1).symm
  subst hk1
  exact SS.cast s (e4 := by rw [one_smul]; abel)

variable (hV : Dim2 K V)
include hV

omit M in
theorem par_ss {Q a b : V} (hi : Ind K a b) {A B C D : K × K} :
    SS (fun A B C D : K × K => seg (par Q a b A) (par Q a b B) (par Q a b C) (par Q a b D))
      A B C D ↔ SS seg (par Q a b A) (par Q a b B) (par Q a b C) (par Q a b D) := by
  unfold SS; simp only [Ne, par_inj hi]

/-- Los segmentos iguales son invariantes por traslaciones del espacio. -/
theorem tras {u : V} (hu : u ≠ 0) (A B : V) : SS seg A (A + u) B (B + u) := by
  obtain ⟨a, b, hi, ⟨p, hp⟩, ⟨q, hq⟩⟩ := hV.plano u (B - A)
  have M' := restringe hi A M
  have hp0 : p ≠ 0 := by rintro rfl; exact hu (by rw [hp, map_zero])
  have := (par_ss hV hi).1 (seg_tras M' plano2_KK hp0 0 q)
  have e : ∀ r : K × K, par A a b r = A + parL a b r := fun r => rfl
  rw [e, e, e, e] at this
  simp only [map_add, map_zero, ← hp, ← hq] at this
  exact SS.cast this

theorem conmutativoE (s t : K) : s * t = t * s := by
  obtain ⟨v, hv⟩ := hV.1
  obtain ⟨w, hw⟩ := hV.2 v hv
  exact conmutativo (restringe hw 0 M) plano2_KK s t

theorem pitagoricoE : Pitagorico K := by
  obtain ⟨v, hv⟩ := hV.1
  obtain ⟨w, hw⟩ := hV.2 v hv
  exact pitagorico (restringe hw 0 M) plano2_KK

/-- Un segmento cualquiera se compara con el que sale del origen. -/
theorem al_origen {A B C D : V} (hAB : A ≠ B) (hCD : C ≠ D) :
    seg A B C D ↔ SS seg 0 (B - A) 0 (D - C) := by
  have s1 := SS.cast (tras M hV (sub_ne_zero.2 hAB.symm) A 0) (e2 := add_sub_cancel A B)
    (e4 := zero_add (B - A)) (e1 := rfl) (e3 := rfl)
  have s2 := SS.cast (tras M hV (sub_ne_zero.2 hCD.symm) C 0) (e2 := add_sub_cancel C D)
    (e4 := zero_add (D - C)) (e1 := rfl) (e3 := rfl)
  constructor
  · intro h; exact strans M (ssymm M s1) (strans M ⟨hAB, hCD, h⟩ s2)
  · intro h; exact (strans M s1 (strans M h (ssymm M s2))).2.2

end IIIE
end

/-! ## El producto escalar -/

section
variable {K : Type*} {V : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup V] [Module K V]
variable {seg : V → V → V → V → Prop} {ang : V → V → V → V → V → V → Prop}

/-- **Representación.** Toda congruencia del espacio con el grupo III es la de un producto escalar en el
que toda longitud existe en `K`. -/
theorem representacionE (M : HilbertIIIE (Ent K) (PlK K) seg ang) (hV : Dim2 K V) :
    ∃ B : LinearMap.BilinForm K V, Escalar B ∧ (∀ v, ∃ z, B v v = z * z) ∧
      (∀ {A B' C D : V}, A ≠ B' → C ≠ D → (seg A B' C D ↔ segB B A B' C D)) ∧
      ∀ {A O D A' O' D' : V}, O ≠ A → ¬ Col (Ent K) O A D → O' ≠ A' → ¬ Col (Ent K) O' A' D' →
        (ang A O D A' O' D' ↔ angB B A O D A' O' D') := by
  classical
  obtain ⟨e, he⟩ := hV.1
  -- longitud respecto de `e`
  have hlen : ∀ v : V, v ≠ 0 → ∃ k : K, 0 < k ∧ SS seg 0 v 0 (k • e) := fun v hv => by
    simpa using IIIE.transporte M (A := 0) (A' := 0) hv.symm he
  choose! len len0 lenS using hlen
  let N : V → K := fun v => if v = 0 then 0 else len v * len v
  have N0 : N 0 = 0 := by simp [N]
  have Nv : ∀ {v}, v ≠ 0 → N v = len v * len v := fun hv => by simp [N, hv]
  -- en cada plano por `0`, `N` es un múltiplo de la norma de un marco
  have plano : ∀ {a b : V}, Ind K a b → ∃ (X Y : K × K → K) (f g : K × K) (r : K),
      Coo f g X Y ∧ 0 < r ∧ (∀ p, N (parL a b p) = r * norma X Y p) ∧
      ∀ p q : K × K, p ≠ 0 → q ≠ 0 →
        (SS seg 0 (parL a b p) 0 (parL a b q) ↔ norma X Y p = norma X Y q) := by
    intro a b hi
    have M' := restringe hi 0 M
    obtain ⟨f, g, mk⟩ := existe_marco M' plano2_KK
    obtain ⟨X, Y, c⟩ := existe_coo plano2_KK mk.1.1
    have hrep := fun (A B C D : K × K) (h : A ≠ B) (h' : C ≠ D) =>
      (representacion M' plano2_KK mk c).1 h h'
    have h0 : ∀ p : K × K, par (0 : V) a b p = parL a b p := fun p => zero_add _
    have key : ∀ p q : K × K, p ≠ 0 → q ≠ 0 →
        (SS seg 0 (parL a b p) 0 (parL a b q) ↔ norma X Y p = norma X Y q) := by
      intro p q hp hq
      have h1 := hrep 0 p 0 q hp.symm hq.symm
      simp only [h0, map_zero] at h1
      unfold segN at h1
      rw [sub_zero, sub_zero] at h1
      rw [← h1]
      have nz : ∀ {p : K × K}, p ≠ 0 → (0 : V) ≠ parL a b p := fun hp e =>
        hp (parL_inj hi (e.symm.trans (map_zero _).symm))
      exact ⟨fun h => h.2.2, fun h => ⟨nz hp, nz hq, h⟩⟩
    have hf : f ≠ 0 := mk.1.1.ne_left
    have nz : ∀ {p : K × K}, p ≠ 0 → parL a b p ≠ 0 := fun hp e =>
      hp (parL_inj hi (e.trans (map_zero _).symm))
    have nf : norma X Y f = 1 := by
      have := c.eval 1 0
      rw [one_smul, zero_smul, add_zero] at this
      unfold norma; rw [this.1, this.2]; ring
    have hpit := IIIE.pitagoricoE M hV
    refine ⟨X, Y, f, g, N (parL a b f), c, ?_, fun p => ?_, key⟩
    · rw [Nv (nz hf)]; exact mul_pos (len0 _ (nz hf)) (len0 _ (nz hf))
    · by_cases hp : p = 0
      · subst hp
        have : norma X Y (0 : K × K) = 0 := by
          have := c.norma_smul 0 f; rwa [zero_smul, zero_mul, zero_mul] at this
        rw [map_zero, N0, this, mul_zero]
      obtain ⟨z, hz⟩ := hpit (X p) (Y p)
      have hz' : norma X Y p = |z| * |z| := by rw [abs_mul_abs_self]; exact hz
      have hz0 : 0 < |z| := abs_pos.2 (by
        rintro rfl
        have := c.norma_pos hp
        rw [hz', abs_zero, zero_mul] at this; exact lt_irrefl _ this)
      set k := |z|
      have hkf : k • f ≠ 0 := smul_ne_zero hz0.ne' hf
      have s1 : SS seg 0 (parL a b p) 0 (parL a b (k • f)) :=
        (key p (k • f) hp hkf).2 (by rw [c.norma_smul, nf, mul_one, hz'])
      -- la longitud de `k v` es `k` por la de `v`
      have s2 : SS seg 0 (parL a b (k • f)) 0 ((k * len (parL a b f)) • e) := by
        rw [map_smul, mul_smul]
        have hs := lenS _ (nz hf)
        obtain ⟨a', b', hi', ⟨p', hp'⟩, ⟨q', hq'⟩⟩ := hV.plano (parL a b f) (len (parL a b f) • e)
        have M'' := restringe hi' 0 M
        have hh0 : ∀ p : K × K, par (0 : V) a' b' p = parL a' b' p := fun p => zero_add _
        have hs' : LL (fun A B C D : K × K => seg (par 0 a' b' A) (par 0 a' b' B) (par 0 a' b' C)
            (par 0 a' b' D)) p' q' := by
          refine (IIIE.par_ss hV hi').2 ?_
          simp only [hh0, zero_add, map_zero, ← hp', ← hq']; exact hs
        have := (IIIE.par_ss hV hi').1 (LL.homot M'' plano2_KK hs' hz0.ne')
        simp only [hh0, zero_add, map_zero, map_smul, ← hp', ← hq'] at this
        exact this
      have s3 := IIIE.strans M (IIIE.strans M (IIIE.ssymm M (lenS _ (nz hp))) s1) s2
      have hl : len (parL a b p) = k * len (parL a b f) := by
        obtain ⟨w, hw⟩ := hV.2 e he
        have M'' := restringe hw 0 M
        have hh0 : ∀ p : K × K, par (0 : V) e w p = parL e w p := fun p => zero_add _
        have ek : ∀ t : K, t • e = parL (K := K) e w (t • ((1 : K), (0 : K))) := fun t => by
          simp [parL_ap]
        rw [ek, ek] at s3
        have h5 : LL (fun A B C D : K × K => seg (par 0 e w A) (par 0 e w B) (par 0 e w C)
            (par 0 e w D)) (len (parL a b p) • ((1 : K), (0 : K)))
            ((k * len (parL a b f)) • ((1 : K), (0 : K))) := by
          refine (IIIE.par_ss hV hw).2 ?_
          simp only [hh0, zero_add, map_zero]; exact s3
        have l0 := len0 _ (nz hp)
        have e5 : (k * len (parL a b f)) • ((1 : K), (0 : K)) =
            (k * len (parL a b f) * (len (parL a b p))⁻¹) • (len (parL a b p) • ((1 : K), (0 : K))) := by
          rw [smul_smul, mul_assoc, inv_mul_cancel₀ l0.ne', mul_one]
        rw [e5] at h5
        have := LL.unico M'' plano2_KK
          (mul_pos (mul_pos hz0 (len0 _ (nz hf))) (inv_pos.2 l0)) h5
        field_simp at this
        exact this.symm
      rw [Nv (nz hp), Nv (nz hf), hl, hz']; ring
  -- `N` compara longitudes
  have Niff : ∀ {u w : V}, u ≠ 0 → w ≠ 0 → (SS seg 0 u 0 w ↔ N u = N w) := by
    intro u w hu hw
    obtain ⟨a, b, hi, ⟨p, rfl⟩, ⟨q, rfl⟩⟩ := hV.plano u w
    obtain ⟨X, Y, f, g, r, c, hr, h1, h2⟩ := plano hi
    rw [h1, h1, h2 p q (by rintro rfl; exact hu (map_zero _)) (by rintro rfl; exact hw (map_zero _))]
    exact ⟨fun h => by rw [h], fun h => mul_left_cancel₀ hr.ne' h⟩
  have par0 : ∀ u w : V, N (u + w) + N (u - w) = 2 * N u + 2 * N w := by
    intro u w
    obtain ⟨a, b, hi, ⟨p, rfl⟩, ⟨q, rfl⟩⟩ := hV.plano u w
    obtain ⟨X, Y, f, g, r, c, -, h1, -⟩ := plano hi
    rw [← map_add, ← map_sub, h1, h1, h1, h1]
    have e1 := c.lin 1 1 p q
    have e2 := c.sub p q
    simp only [one_smul, one_mul] at e1
    unfold norma; rw [e1.1, e1.2, e2.1, e2.2]; ring
  have smul0 : ∀ (k : K) (u w : V), N (k • u + w) - N (k • u) - N w =
      k * (N (u + w) - N u - N w) := by
    intro k u w
    obtain ⟨a, b, hi, ⟨p, rfl⟩, ⟨q, rfl⟩⟩ := hV.plano u w
    obtain ⟨X, Y, f, g, r, c, -, h1, -⟩ := plano hi
    rw [← map_smul, ← map_add, ← map_add, h1, h1, h1, h1, h1]
    have e1 := c.lin 1 1 p q
    have e2 := c.lin k 1 p q
    have e3 := c.smul k p
    simp only [one_smul, one_mul] at e1 e2
    unfold norma; rw [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2]; ring
  have add0 : ∀ u u' w : V, N (u + u' + w) - N (u + u') - N w =
      (N (u + w) - N u - N w) + (N (u' + w) - N u' - N w) := by
    intro u u' w
    have h1 := par0 (u + w) u'
    have h2 := par0 (u' + w) u
    have h3 := par0 (u - u') w
    have h4 := par0 u u'
    have e1 : u + w + u' = u + u' + w := by abel
    have e2 : u' + w + u = u + u' + w := by abel
    have e3 : u + w - u' = u - u' + w := by abel
    have e4 : N (u' + w - u) = N (u - u' - w) := by
      have h5 := par0 0 (u - u' - w)
      rw [N0, zero_add, zero_sub] at h5
      have : u' + w - u = -(u - u' - w) := by abel
      rw [this]; linarith
    rw [e1, e3] at h1; rw [e2, e4] at h2
    linarith
  have comm0 : ∀ u w : V, N (u + w) - N u - N w = N (w + u) - N w - N u := fun u w => by
    rw [add_comm u w]; ring
  let B : LinearMap.BilinForm K V := LinearMap.mk₂ K (fun u w => (N (u + w) - N u - N w) / 2)
    (fun u u' w => by rw [add0]; ring) (fun k u w => by rw [smul0, smul_eq_mul]; ring)
    (fun u w w' => by rw [comm0, add0, comm0 w, comm0 w']; ring)
    (fun k u w => by rw [comm0, smul0, comm0 w, smul_eq_mul]; ring)
  have Bv : ∀ u w, B u w = (N (u + w) - N u - N w) / 2 := fun u w => rfl
  have BN : ∀ v, B v v = N v := by
    intro v
    have := par0 v v
    rw [sub_self, N0] at this
    rw [Bv]; linarith
  have hB : Escalar B := ⟨fun u w => by rw [Bv, Bv, comm0], fun v hv => by
    rw [BN, Nv hv]; exact mul_pos (len0 v hv) (len0 v hv)⟩
  have hq : ∀ v, ∃ z, B v v = z * z := fun v => by
    rw [BN]
    by_cases hv : v = 0
    · exact ⟨0, by rw [hv, N0, zero_mul]⟩
    · exact ⟨len v, Nv hv⟩
  have hseg : ∀ {A B' C D : V}, A ≠ B' → C ≠ D → (seg A B' C D ↔ segB B A B' C D) := by
    intro A B' C D h1 h2
    rw [IIIE.al_origen M hV h1 h2, Niff (sub_ne_zero.2 h1.symm) (sub_ne_zero.2 h2.symm)]
    unfold segB; rw [BN, BN]
  -- ángulos iguales, igual invariante
  have G : ∀ {O u w O' u' w' : V}, GG K ang O u w O' u' w' → cosB B u w = cosB B u' w' := by
    intro O u w O' u' w' g
    obtain ⟨k, hk, l1⟩ := IIIE.transporte M (A' := O') (ne_add (A := O) g.1.ne_left) g.2.1.ne_left
    obtain ⟨l, hl, l2⟩ := IIIE.transporte M (A' := O') (ne_add (A := O) g.1.ne_right) g.2.1.ne_right
    have g' := IIIE.r4 M (IIIE.r3 M g hk) hl
    have l3 := IIIE.ladoE M g' l1 l2
    have n1 := (hseg l1.1 l1.2.1).1 l1.2.2
    have n2 := (hseg l2.1 l2.2.1).1 l2.2.2
    have n3 := (hseg l3.1 l3.2.1).1 l3.2.2
    unfold segB at n1 n2 n3
    simp only [add_sub_cancel_left, add_sub_add_left_eq_sub] at n1 n2 n3
    rw [← hB.cos_smul hk u' w', ← hB.cos_smul' hl (k • u') w']
    refine (hB.cos_igual g.1.ne_left g.1.ne_right n1 n2).2 ?_
    rw [hB.resta, hB.resta (k • u'), n1, n2] at n3
    linarith
  refine ⟨B, hB, hq, hseg, ?_⟩
  intro A O D A' O' D' h1 h3 h1' h3'
  have i1 := iN h1 h3
  have i2 := iN h1' h3'
  have t : ang A O D A' O' D' ↔ GG K ang O (A - O) (D - O) O' (A' - O') (D' - O') := by
    unfold GG
    simp only [add_sub_cancel]
    exact ⟨fun h => ⟨i1, i2, h⟩, fun h => h.2.2⟩
  rw [t]
  constructor
  · intro g; exact G g
  · intro h
    obtain ⟨C', c0, c1, c2, c3, -⟩ := M.III4 h1 h3 h1' h3'
    obtain ⟨x, k, e0⟩ := c0
    have hk0 : k ≠ 0 := by
      rintro rfl
      exact c1 ((col_iff h1').2 ⟨x, by rw [e0]; simp⟩)
    have ec : C' = O' + (k • (D' - O') + x • (A' - O')) := by rw [e0]; abel
    have hk : 0 < k := by
      rw [← lado_comb (O := O') (x := x) i2 hk0, ← ec, add_sub_cancel, add_sub_cancel]; exact c2
    have i3 := iN h1' c1
    have g : GG K ang O (A - O) (D - O) O' (A' - O') (C' - O') := by
      refine ⟨i1, i3, ?_⟩
      simp only [add_sub_cancel]; exact c3
    have hl' : MismoLado K (A' - O') (C' - O') (D' - O') := by
      refine ⟨k⁻¹, -(k⁻¹ * x), inv_pos.2 hk, ?_⟩
      rw [ec, add_sub_cancel_left, smul_add, smul_smul, inv_mul_cancel₀ hk.ne', one_smul,
        smul_smul, neg_smul]; abel
    obtain ⟨m, hm, em⟩ := hB.cos_unico i3 hl' ((G g).symm.trans h)
    have := IIIE.r4 M g hm
    rwa [← em] at this

end

end Congruencia
