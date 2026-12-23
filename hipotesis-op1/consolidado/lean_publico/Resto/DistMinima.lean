import Resto.RomboNegativo

/-!
# Distributividad sin axioma: la condición mínima y sus consecuencias

Todo en un retículo con valuación entera `v` (cualquier signo de nivel), es decir, sobre cada
`Arriba L` de un modelo de la opción 1 (`Resto.Absorcion`).

1. **Tres objetos.** La condición mínima es `D a b c = 0`; equivale a cada ley distributiva y
   al teorema dimensional de tres objetos (`prop104`). Condiciones suficientes fáciles:
   dos de los tres comparables (`D_comparables`), o `c ⊓ (a ⊔ b) ≤ a` (`D_cero_de_corte`).
2. **Local, `n` objetos.** Si `D = 0` en todo un subretículo `L` (`DistribEn L`), entonces para
   toda familia finita en `L` valen el teorema dimensional `n`-ario (`ie_en`), la Prop. 107
   (`prop107_en`: las dos formas valen, luego la equivalencia) y la Prop. 108 (`prop108_en`).
   La condición es mínima: `DistribEn L` equivale a que el teorema dimensional de tres objetos
   valga dentro de `L` (`distribEn_iff_ie3`).
3. **Global.** El modelo es distributivo sii `D ≡ 0` (`distrib_iff_D`).
4. **No basta mirar los generadores** (`cuatro_puntos`): cuatro objetos con todas sus ternas
   en `D = 0` donde el teorema dimensional de los cuatro falla. En `Lin K` ocurre en todo
   nivel `n`, negativo incluido (`cuatro_puntos_lineal`).
5. **Dónde se cumple en `Lin K`**: los objetos coordenados (subespacios generados por una cola
   y vectores básicos) forman un subretículo distributivo con objetos de todo nivel entero
   (`coordenados_distrib`, `S_coordenado`).
-/

set_option linter.unusedSectionVars false

namespace Resto

open Valuado

section General

variable {α : Type*} [Lattice α] [Valuado α]

/-! ## 1. Tres objetos -/

/-- Si dos de los tres son comparables (`a ≤ b`), `D = 0`. -/
theorem D_comparables {a b : α} (c : α) (h : a ≤ b) : D a b c = 0 := by
  rw [← dist_inf_iff, inf_eq_left.2 h, inf_eq_left.2 (h.trans le_sup_left), sup_eq_left.2 inf_le_left]

/-- **Condición de corte**: si `c` corta a `a ⊔ b` solo dentro de `a`, entonces `D = 0`. -/
theorem D_cero_de_corte {a b c : α} (h : c ⊓ (a ⊔ b) ≤ a) : D a b c = 0 := by
  have e : c ⊓ (a ⊔ b) = (c ⊓ a) ⊔ (c ⊓ b) :=
    le_antisymm ((le_inf inf_le_left h).trans le_sup_left) (le_dist_inf c a b)
  have h1 := (dist_inf_iff c a b).1 e
  rw [← D_swap23, D_swap12 c a b]
  exact h1

/-! ## 3. Global -/

/-- **Global**: el retículo es distributivo sii `D ≡ 0`. -/
theorem distrib_iff_D :
    (∀ a b c : α, a ⊓ (b ⊔ c) = (a ⊓ b) ⊔ (a ⊓ c)) ↔ ∀ a b c : α, D a b c = 0 :=
  forall_congr' fun a => forall_congr' fun b => forall_congr' fun c => dist_inf_iff a b c

/-! ## 2. Local: un subretículo con `D = 0` -/

/-- `D = 0` en todo el subretículo `L`. -/
def DistribEn (L : Sublattice α) : Prop := ∀ a ∈ L, ∀ b ∈ L, ∀ c ∈ L, D a b c = 0

/-- **Minimalidad**: `D = 0` en `L` equivale al teorema dimensional de tres objetos en `L`. -/
theorem distribEn_iff_ie3 (L : Sublattice α) :
    DistribEn L ↔ ∀ a ∈ L, ∀ b ∈ L, ∀ c ∈ L, v (a ⊔ b ⊔ c) = IE3 a b c := by
  refine forall₂_congr fun a _ => forall₂_congr fun b _ => forall₂_congr fun c _ => ?_
  rw [← dist_inf_iff, prop104]

variable {L : Sublattice α} {ι : Type*}

theorem sup'_mem_L {s : Finset ι} (hs : s.Nonempty) {f : ι → α} (hf : ∀ i, f i ∈ L) :
    s.sup' hs f ∈ L :=
  Finset.sup'_mem (L : Set α) (fun _ hx _ hy => L.supClosed hx hy) s hs f (fun i _ => hf i)

theorem inf'_mem_L {s : Finset ι} (hs : s.Nonempty) {f : ι → α} (hf : ∀ i, f i ∈ L) :
    s.inf' hs f ∈ L :=
  Finset.inf'_mem (L : Set α) (fun _ hx _ hy => L.infClosed hx hy) s hs f (fun i _ => hf i)

/-- Ínfimo con un supremo finito, dentro de `L`. -/
theorem inf_sup'_en (hL : DistribEn L) {x : α} (hx : x ∈ L) {s : Finset ι} (hs : s.Nonempty)
    {f : ι → α} (hf : ∀ i, f i ∈ L) : x ⊓ s.sup' hs f = s.sup' hs (fun i => x ⊓ f i) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simp
  | cons a s ha hs ih =>
    rw [Finset.sup'_cons hs, Finset.sup'_cons hs, ← ih]
    exact (dist_inf_iff _ _ _).2 (hL _ hx _ (hf a) _ (sup'_mem_L hs hf))

/-- Supremo con un ínfimo finito, dentro de `L`. -/
theorem sup_inf'_en (hL : DistribEn L) {x : α} (hx : x ∈ L) {s : Finset ι} (hs : s.Nonempty)
    {f : ι → α} (hf : ∀ i, f i ∈ L) : x ⊔ s.inf' hs f = s.inf' hs (fun i => x ⊔ f i) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simp
  | cons a s ha hs ih =>
    rw [Finset.inf'_cons hs, Finset.inf'_cons hs, ← ih]
    exact ((dist_sup_iff _ _ _).2 (hL _ hx _ (hf a) _ (inf'_mem_L hs hf))).symm

/-- **Teorema dimensional `n`-ario local**: para toda familia finita en `L`. -/
theorem ie_en [DecidableEq ι] (hL : DistribEn L) (s : Finset ι) (hs : s.Nonempty) (f : ι → α)
    (hf : ∀ i, f i ∈ L) : v (s.sup' hs f) = IE f s := by
  induction s using Finset.induction_on generalizing f with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert a s ha ih =>
    rcases s.eq_empty_or_nonempty with rfl | hne
    · simp [IE_singleton]
    · have hg : ∀ i, f a ⊓ f i ∈ L := fun i => L.infClosed (hf a) (hf i)
      rw [Finset.sup'_insert (H := hne), IE_insert f ha, ← ih hne f hf,
        ← ih hne (fun i => f a ⊓ f i) hg, ← inf_sup'_en hL (hf a) hne hf]
      have := v_mod (f a) (s.sup' hne f)
      linarith

/-- **Prop. 107 local**: para una familia en `L` y un pivote en `L`, valen las dos formas
(la distributiva con supremos y el teorema dimensional de la familia con el pivote). -/
theorem prop107_en [DecidableEq ι] (hL : DistribEn L) (f : ι → α) (hf : ∀ i, f i ∈ L) (p : ι)
    (s : Finset ι) (hs : s.Nonempty) :
    DistSup f p s hs ∧ IEVale f (insert p s) (Finset.insert_nonempty _ _) :=
  ⟨sup_inf'_en hL (hf p) hs hf, ie_en hL _ _ f hf⟩

/-- **Prop. 108 local.** -/
theorem prop108_en (hL : DistribEn L) (f : ι → α) (hf : ∀ i, f i ∈ L) (p : ι) (s : Finset ι)
    (hs : s.Nonempty) : DistInf f p s hs :=
  inf_sup'_en hL (hf p) hs hf

/-! ## 4. Mirar las ternas de generadores no basta -/

/-- Dos átomos distintos sobre `A` se cortan en `A`. -/
theorem inf_atomos {A x y : α} (hx : A ≤ x) (hy : A ≤ y) (vx : v x = v A + 1)
    (vy : v y = v A + 1) (hxy : x ≠ y) : x ⊓ y = A := by
  have hlt : x ⊓ y < x := by
    refine lt_of_le_of_ne inf_le_left fun h => hxy (eq_of_le_v ?_ (by rw [vx, vy]))
    rw [← h]; exact inf_le_right
  have h1 := v_lt hlt
  have h2 := v_mono (le_inf hx hy)
  exact (eq_of_le_v (le_inf hx hy) (by omega)).symm

theorem v_sup_atomos {A x y : α} (hx : A ≤ x) (hy : A ≤ y) (vx : v x = v A + 1)
    (vy : v y = v A + 1) (hxy : x ≠ y) : v (x ⊔ y) = v A + 2 := by
  have := v_mod x y
  rw [inf_atomos hx hy vx vy hxy] at this
  omega

/-- Terna de átomos `x, y, z` sobre `A` con `z ≰ x ⊔ y` y todo bajo `T` de nivel `v A + 3`:
`D = 0` y su supremo es de nivel `v A + 3`. -/
theorem terna_atomos {A x y z T : α} (hx : A ≤ x) (hy : A ≤ y) (hz : A ≤ z)
    (vx : v x = v A + 1) (vy : v y = v A + 1) (vz : v z = v A + 1)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hzxy : ¬ z ≤ x ⊔ y)
    (hT : x ⊔ y ⊔ z ≤ T) (vT : v T = v A + 3) :
    v (x ⊔ y ⊔ z) = v A + 3 ∧ D x y z = 0 := by
  have h1 := v_sup_atomos hx hy vx vy hxy
  have h2 := v_sup_atomos hx hz vx vz hxz
  have h3 := v_sup_atomos hy hz vy vz hyz
  have hlt : x ⊔ y < x ⊔ y ⊔ z :=
    lt_of_le_of_ne le_sup_left fun h => hzxy (h ▸ le_sup_right)
  have h4 := v_lt hlt
  have h5 := v_mono hT
  have e : x ⊓ y ⊓ z = A := by
    rw [inf_atomos hx hy vx vy hxy]; exact inf_eq_left.2 hz
  refine ⟨by omega, ?_⟩
  unfold D
  rw [e]
  omega

open Classical in
/-- **Cuatro átomos**: sus cuatro ternas tienen `D = 0` (el teorema dimensional de tres vale
en cada una), pero el teorema dimensional de los cuatro falla: `IE = v A + 4` y
`v(a ⊔ b ⊔ c ⊔ d) = v A + 3`. -/
theorem cuatro_puntos {A a b c d T : α} (ha : A ≤ a) (hb : A ≤ b) (hc : A ≤ c) (hd : A ≤ d)
    (va : v a = v A + 1) (vb : v b = v A + 1) (vc : v c = v A + 1) (vd : v d = v A + 1)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (n1 : ¬ c ≤ a ⊔ b) (n2 : ¬ d ≤ a ⊔ b) (n3 : ¬ d ≤ a ⊔ c) (n4 : ¬ d ≤ b ⊔ c)
    (haT : a ≤ T) (hbT : b ≤ T) (hcT : c ≤ T) (hdT : d ≤ T) (vT : v T = v A + 3) :
    D a b c = 0 ∧ D a b d = 0 ∧ D a c d = 0 ∧ D b c d = 0 ∧
    v (a ⊔ b ⊔ c ⊔ d) = v A + 3 ∧
    IE id ({a, b, c, d} : Finset α) = v A + 4 := by
  obtain ⟨e1, d1⟩ := terna_atomos ha hb hc va vb vc hab hac hbc n1
    (sup_le (sup_le haT hbT) hcT) vT
  obtain ⟨-, d2⟩ := terna_atomos ha hb hd va vb vd hab had hbd n2
    (sup_le (sup_le haT hbT) hdT) vT
  obtain ⟨-, d3⟩ := terna_atomos ha hc hd va vc vd hac had hcd n3
    (sup_le (sup_le haT hcT) hdT) vT
  obtain ⟨-, d4⟩ := terna_atomos hb hc hd vb vc vd hbc hbd hcd n4
    (sup_le (sup_le hbT hcT) hdT) vT
  refine ⟨d1, d2, d3, d4, ?_, ?_⟩
  · have := v_mono (le_sup_left : a ⊔ b ⊔ c ≤ a ⊔ b ⊔ c ⊔ d)
    have := v_mono (sup_le (sup_le (sup_le haT hbT) hcT) hdT)
    omega
  · have hnot : a ∉ ({b, c, d} : Finset α) := by simp [hab, hac, had]
    rw [IE_insert id hnot, IE_tres id hbc hbd hcd, IE_congr (g := fun _ => A),
      IE_const A (by simp)]
    · have i1 := inf_atomos hb hc vb vc hbc
      have i2 := inf_atomos hb hd vb vd hbd
      have i3 := inf_atomos hc hd vc vd hcd
      have i5 : A ⊓ d = A := inf_eq_left.2 hd
      unfold IE3
      simp only [id, i1, i2, i3, i5]
      omega
    · intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl
      · exact inf_atomos ha hb va vb hab
      · exact inf_atomos ha hc va vc hac
      · exact inf_atomos ha hd va vd had

end General

/-! ## 4 bis y 5. En `Lin K` -/

section Lineal

open Dimz Dimz.Sato Finsupp

variable {K : Type*} [Field K]

/-- Coordenadas de un vector de `(S n + ⟨u⟩) + (S n + ⟨w⟩)` a partir del nivel `n`. -/
theorem coord2 {n : ℤ} {f u w : ℤ →₀ K} (hf : f ∈ (S K n ⊔ K ∙ u) ⊔ (S K n ⊔ K ∙ w)) :
    ∃ c₁ c₂ : K, ∀ i, n ≤ i → f i = c₁ * u i + c₂ * w i := by
  obtain ⟨g, hg, h, hh, rfl⟩ := Submodule.mem_sup.1 hf
  obtain ⟨s, hs, z, hz, rfl⟩ := Submodule.mem_sup.1 hg
  obtain ⟨s', hs', z', hz', rfl⟩ := Submodule.mem_sup.1 hh
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
  obtain ⟨c', rfl⟩ := Submodule.mem_span_singleton.1 hz'
  refine ⟨c, c', fun i hi => ?_⟩
  simp [apply_eq_zero_of_mem_S hs hi, apply_eq_zero_of_mem_S hs' hi]

theorem coord1 {n : ℤ} {f u : ℤ →₀ K} (hf : f ∈ S K n ⊔ K ∙ u) :
    ∃ c : K, ∀ i, n ≤ i → f i = c * u i := by
  obtain ⟨s, hs, z, hz, rfl⟩ := Submodule.mem_sup.1 hf
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
  exact ⟨c, fun i hi => by simp [apply_eq_zero_of_mem_S hs hi]⟩

/-- Ventana `[n, n+3)` de la cola `S n`. -/
def piso3 (n : ℤ) : Lin K := ⟨S K n, n, n + 3, by omega, le_rfl, S_mono (by omega)⟩
theorem vent3 (n : ℤ) : Ventana (piso3 (K := K) n).1 n (n + 3) := ⟨by omega, le_rfl, S_mono (by omega)⟩
def techo3 (n : ℤ) : Lin K := ⟨S K (n + 3), n, n + 3, by omega, S_mono (by omega), le_rfl⟩

/-- Los cuatro vectores: `e n`, `e (n+1)`, `e (n+2)` y su suma. -/
noncomputable def vec (n : ℤ) : Fin 4 → (ℤ →₀ K)
  | 0 => e n
  | 1 => e (n + 1)
  | 2 => e (n + 2)
  | 3 => e n + e (n + 1) + e (n + 2)

theorem vec_mem (n : ℤ) (k : Fin 4) : vec (K := K) n k ∈ Wd K n (n + 3) := by
  have h0 : e (K := K) n ∈ Wd K n (n + 3) := Finsupp.single_mem_supported K _ ⟨le_rfl, by omega⟩
  have h1 : e (K := K) (n + 1) ∈ Wd K n (n + 3) :=
    Finsupp.single_mem_supported K _ ⟨by omega, by omega⟩
  have h2 : e (K := K) (n + 2) ∈ Wd K n (n + 3) :=
    Finsupp.single_mem_supported K _ ⟨by omega, by omega⟩
  fin_cases k
  · exact h0
  · exact h1
  · exact h2
  · exact Submodule.add_mem _ (Submodule.add_mem _ h0 h1) h2

theorem vec_nm (n : ℤ) (k : Fin 4) : vec (K := K) n k ∉ (piso3 (K := K) n).1 := by
  intro h
  have h0 := apply_eq_zero_of_mem_S (i := n) h le_rfl
  have h2 := apply_eq_zero_of_mem_S (i := n + 2) h (by omega)
  have h1 := apply_eq_zero_of_mem_S (i := n + 1) h (by omega)
  fin_cases k <;> simp [vec] at h0 h1 h2

/-- El punto `k` (de nivel `n + 1`): `S n + ⟨vec k⟩`. -/
noncomputable def punto (n : ℤ) (k : Fin 4) : Lin K :=
  (piso3 n).mas (vent3 n) (vec_mem n k) (vec_nm n k)

theorem punto_val (n : ℤ) (k : Fin 4) : (punto (K := K) n k).1 = S K n ⊔ K ∙ vec n k := rfl

theorem vec_en_punto (n : ℤ) (k : Fin 4) : vec (K := K) n k ∈ (punto (K := K) n k).1 :=
  Lin.mem_mas _ _ _ _

/-- `vec k` no está en el supremo de los puntos `i` y `j` cuando alguna coordenada `≥ n` lo
separa. -/
theorem no_le2 {n : ℤ} {k i j : Fin 4} (t : ℤ) (ht : n ≤ t) (h1 : vec (K := K) n k t ≠ 0)
    (h2 : vec (K := K) n i t = 0) (h3 : vec (K := K) n j t = 0) :
    ¬ punto (K := K) n k ≤ punto n i ⊔ punto n j := by
  intro h
  obtain ⟨c₁, c₂, hc⟩ := coord2 (h (vec_en_punto n k))
  have := hc t ht
  rw [h2, h3] at this
  simp at this
  exact h1 this

theorem no_eq {n : ℤ} {k i : Fin 4} (t : ℤ) (ht : n ≤ t) (h1 : vec (K := K) n k t ≠ 0)
    (h2 : vec (K := K) n i t = 0) : punto (K := K) n i ≠ punto n k := by
  intro h
  have hm := vec_en_punto (K := K) n k
  rw [← h] at hm
  obtain ⟨c, hc⟩ := coord1 hm
  have := hc t ht
  rw [h2, mul_zero] at this
  exact h1 this

open Classical in
/-- **Cuatro puntos en `Lin K`, en cualquier nivel `n`** (negativo incluido): las cuatro ternas
tienen `D = 0`, pero el teorema dimensional de los cuatro falla (`IE = n + 4`, supremo de
nivel `n + 3`). -/
theorem cuatro_puntos_lineal (n : ℤ) :
    let a := punto (K := K) n 0; let b := punto (K := K) n 1
    let c := punto (K := K) n 2; let d := punto (K := K) n 3
    D a b c = 0 ∧ D a b d = 0 ∧ D a c d = 0 ∧ D b c d = 0 ∧
    v (a ⊔ b ⊔ c ⊔ d) = n + 3 ∧ IE id ({a, b, c, d} : Finset (Lin K)) = n + 4 := by
  intro a b c d
  have vA : v (piso3 (K := K) n) = n := dimRel_S n
  have vT : v (techo3 (K := K) n) = n + 3 := dimRel_S (n + 3)
  have vP : ∀ k, v (punto (K := K) n k) = v (piso3 (K := K) n) + 1 := fun k =>
    Lin.mas_dim _ _ _ _
  have hP : ∀ k, piso3 (K := K) n ≤ punto n k := fun k => Lin.le_mas _ _ _ _
  have hT : ∀ k, punto (K := K) n k ≤ techo3 n := fun k =>
    Lin.mas_le _ _ _ _ _ (show S K n ≤ S K (n + 3) from S_mono (by omega))
      (Wd_le_S n (n + 3) (vec_mem n k))
  have r := cuatro_puntos (hP 0) (hP 1) (hP 2) (hP 3) (vP 0) (vP 1) (vP 2) (vP 3)
    (no_eq (n + 1) (by omega) (by simp [vec]) (by simp [vec]))
    (no_eq (n + 2) (by omega) (by simp [vec]) (by simp [vec]))
    (no_eq (n + 1) (by omega) (by simp [vec]) (by simp [vec]))
    (no_eq (n + 2) (by omega) (by simp [vec]) (by simp [vec]))
    (no_eq n le_rfl (by simp [vec]) (by simp [vec]))
    (no_eq n le_rfl (by simp [vec]) (by simp [vec]))
    (no_le2 (n + 2) (by omega) (by simp [vec]) (by simp [vec]) (by simp [vec]))
    (no_le2 (n + 2) (by omega) (by simp [vec]) (by simp [vec]) (by simp [vec]))
    (no_le2 (n + 1) (by omega) (by simp [vec]) (by simp [vec]) (by simp [vec]))
    (no_le2 n le_rfl (by simp [vec]) (by simp [vec]) (by simp [vec]))
    (hT 0) (hT 1) (hT 2) (hT 3) (by rw [vT, vA])
  rw [vA] at r
  exact r

/-! ## 5. Objetos coordenados: un subretículo distributivo con todos los niveles -/

/-- Objetos coordenados: `supported T` para un conjunto `T ⊆ ℤ`. -/
def EsCoord (W : Lin K) : Prop := ∃ T : Set ℤ, W.1 = supported K K T

/-- Subretículo de los objetos coordenados. -/
def coordenados : Sublattice (Lin K) where
  carrier := {W | EsCoord W}
  supClosed' := by
    rintro W ⟨T, hT⟩ W' ⟨T', hT'⟩
    exact ⟨T ∪ T', by
      show W.1 ⊔ W'.1 = _
      rw [hT, hT', Finsupp.supported_union]⟩
  infClosed' := by
    rintro W ⟨T, hT⟩ W' ⟨T', hT'⟩
    exact ⟨T ∩ T', by
      show W.1 ⊓ W'.1 = _
      rw [hT, hT', Finsupp.supported_inter]⟩

/-- Las colas `S n` (nivel `n`, cualquier entero) son coordenadas. -/
theorem S_coordenado (n : ℤ) : pisoEn (K := K) n ∈ coordenados :=
  ⟨Set.Iio n, rfl⟩

/-- **Los objetos coordenados forman un subretículo distributivo** (en todos los niveles):
para ellos valen el teorema dimensional `n`-ario y las Props. 107–108 (`ie_en`, `prop107_en`,
`prop108_en`). -/
theorem coordenados_distrib : DistribEn (coordenados (K := K)) := by
  rintro a ⟨T, hT⟩ b ⟨T', hT'⟩ c ⟨T'', hT''⟩
  rw [← dist_inf_iff]
  apply Subtype.ext
  show a.1 ⊓ (b.1 ⊔ c.1) = (a.1 ⊓ b.1) ⊔ (a.1 ⊓ c.1)
  rw [hT, hT', hT'', ← Finsupp.supported_union, ← Finsupp.supported_inter,
    ← Finsupp.supported_inter, ← Finsupp.supported_inter, ← Finsupp.supported_union,
    Set.inter_union_distrib_left]

end Lineal

/-- **Modelo de exponentes `ℤ³`** (valuación suma, todos los niveles enteros): `D ≡ 0`, así que
el teorema dimensional `n`-ario y las Props. 107–108 valen para toda familia. -/
theorem distrib_Z3 (a b c : ℤ × ℤ × ℤ) : D a b c = 0 :=
  (dist_inf_iff a b c).1 (inf_sup_left a b c)

end Resto
