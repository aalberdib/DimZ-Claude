import FondosInternos.ProductoLocal

/-!
# Geometrías de bloques: puntos, rectas (pares), planos (bloques) y todo

Datos: un conjunto de puntos y una familia de bloques (planos) con
* (i) tres puntos distintos están en exactamente un bloque;
* (ii) dos bloques distintos que comparten un punto comparten otro (comparten 0 o 2 puntos);
* cada bloque tiene al menos tres puntos y no es todo; hay tres puntos distintos.

Los «planos» de la geometría (`Flat`) son: un punto, un par de puntos, un bloque o todo, con
rango 1, 2, 3, 4. Con la inclusión forman un semirretículo superior que **no** es retículo (dos
objetos disjuntos no tienen cota inferior común), y son una `RedLocal` (`instRedLocal`). Por
`ProductoLocal.producto`, su producto con `Lin ℚ` es modelo del sistema completo en todo nivel.
-/

set_option linter.style.show false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Dimz.SinEnvolvente

open Set

/-- Geometría de bloques. -/
structure GeoBloques (Pt : Type*) where
  B : Set (Set Pt)
  tres : ∀ x y z : Pt, x ≠ y → x ≠ z → y ≠ z → ∃ b ∈ B, x ∈ b ∧ y ∈ b ∧ z ∈ b
  unico : ∀ b ∈ B, ∀ b' ∈ B, ∀ x y z : Pt, x ≠ y → x ≠ z → y ≠ z →
    x ∈ b → y ∈ b → z ∈ b → x ∈ b' → y ∈ b' → z ∈ b' → b = b'
  dos : ∀ b ∈ B, ∀ b' ∈ B, b ≠ b' → ∀ x, x ∈ b → x ∈ b' → ∃ y, y ≠ x ∧ y ∈ b ∧ y ∈ b'
  grande : ∀ b ∈ B, ∃ x y z : Pt, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ x ∈ b ∧ y ∈ b ∧ z ∈ b
  propio : ∀ b ∈ B, ∃ x, x ∉ b
  hay : ∃ x y z : Pt, x ≠ y ∧ x ≠ z ∧ y ≠ z

variable {Pt : Type*}

/-- Al menos dos puntos distintos. -/
def Dos (S : Set Pt) : Prop := ∃ x y, x ≠ y ∧ x ∈ S ∧ y ∈ S

/-- Al menos tres puntos distintos. -/
def Tres (S : Set Pt) : Prop := ∃ x y z, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ x ∈ S ∧ y ∈ S ∧ z ∈ S

theorem dos_mono {S T : Set Pt} (h : S ⊆ T) : Dos S → Dos T := by
  rintro ⟨x, y, hxy, hx, hy⟩; exact ⟨x, y, hxy, h hx, h hy⟩

theorem tres_mono {S T : Set Pt} (h : S ⊆ T) : Tres S → Tres T := by
  rintro ⟨x, y, z, h1, h2, h3, hx, hy, hz⟩; exact ⟨x, y, z, h1, h2, h3, h hx, h hy, h hz⟩

theorem dos_de_tres {S : Set Pt} : Tres S → Dos S := by
  rintro ⟨x, y, z, h1, -, -, hx, hy, -⟩; exact ⟨x, y, h1, hx, hy⟩

/-- Si `S` tiene dos puntos y `T ⊇ S` no tiene tres, son iguales. -/
theorem eq_de_dos {S T : Set Pt} (h : S ⊆ T) (hT : ¬ Tres T) (hS : Dos S) : S = T := by
  obtain ⟨x, y, hxy, hx, hy⟩ := hS
  refine h.antisymm fun z hz => ?_
  by_contra hzS
  have hzx : z ≠ x := fun e => hzS (e ▸ hx)
  have hzy : z ≠ y := fun e => hzS (e ▸ hy)
  exact hT ⟨x, y, z, hxy, hzx.symm, hzy.symm, h hx, h hy, hz⟩

/-- Si `S` no es vacío y `T ⊇ S` no tiene dos puntos, son iguales. -/
theorem eq_de_uno {S T : Set Pt} (h : S ⊆ T) (hT : ¬ Dos T) (hS : S.Nonempty) : S = T := by
  obtain ⟨x, hx⟩ := hS
  refine h.antisymm fun z hz => ?_
  by_contra hzS
  have hzx : z ≠ x := fun e => hzS (e ▸ hx)
  exact hT ⟨x, z, hzx.symm, h hx, hz⟩

/-- El rango de un conjunto de puntos (para los planos: 1, 2, 3 o 4). -/
noncomputable def rk (S : Set Pt) : ℤ := by
  classical exact if S = univ then 4 else if Tres S then 3 else if Dos S then 2 else 1

theorem rk_univ : rk (univ : Set Pt) = 4 := by classical simp [rk]

theorem rk_tres {S : Set Pt} (hu : S ≠ univ) (h : Tres S) : rk S = 3 := by
  classical simp [rk, hu, h]

theorem rk_dos {S : Set Pt} (hu : S ≠ univ) (h3 : ¬ Tres S) (h : Dos S) : rk S = 2 := by
  classical simp [rk, hu, h3, h]

theorem rk_uno {S : Set Pt} (hu : S ≠ univ) (h3 : ¬ Tres S) (h : ¬ Dos S) : rk S = 1 := by
  classical simp [rk, hu, h3, h]

theorem rk_cases (S : Set Pt) : rk S = 1 ∨ rk S = 2 ∨ rk S = 3 ∨ rk S = 4 := by
  classical
  unfold rk
  split_ifs <;> simp

theorem rk_le_cuatro (S : Set Pt) : rk S ≤ 4 := by
  rcases rk_cases S with h | h | h | h <;> omega

theorem rk_mono {S T : Set Pt} (h : S ⊆ T) : rk S ≤ rk T := by
  classical
  by_cases hT : T = univ
  · rw [hT, rk_univ]; exact rk_le_cuatro S
  have hS : S ≠ univ := fun e => hT (eq_univ_of_univ_subset (e ▸ h))
  by_cases t3 : Tres T
  · rw [rk_tres hT t3]
    by_cases s3 : Tres S
    · rw [rk_tres hS s3]
    by_cases s2 : Dos S
    · rw [rk_dos hS s3 s2]; omega
    · rw [rk_uno hS s3 s2]; omega
  have s3 : ¬ Tres S := fun e => t3 (tres_mono h e)
  by_cases t2 : Dos T
  · rw [rk_dos hT t3 t2]
    by_cases s2 : Dos S
    · rw [rk_dos hS s3 s2]
    · rw [rk_uno hS s3 s2]; omega
  have s2 : ¬ Dos S := fun e => t2 (dos_mono h e)
  rw [rk_uno hT t3 t2, rk_uno hS s3 s2]

theorem rk_cuatro {S : Set Pt} (h : rk S = 4) : S = univ := by
  classical
  unfold rk at h; split_ifs at h with h1 <;> first | exact h1 | omega

theorem rk_tres_inv {S : Set Pt} (h : rk S = 3) : S ≠ univ ∧ Tres S := by
  classical
  unfold rk at h; split_ifs at h with h1 h2 <;> first | exact ⟨h1, h2⟩ | omega

theorem rk_dos_inv {S : Set Pt} (h : rk S = 2) : ¬ Tres S ∧ Dos S := by
  classical
  unfold rk at h; split_ifs at h with h1 h2 h3 <;> first | exact ⟨h2, h3⟩ | omega

theorem rk_uno_inv {S : Set Pt} (h : rk S = 1) : ¬ Dos S := by
  classical
  unfold rk at h; split_ifs at h with h1 h2 h3 <;> first | exact h3 | omega

theorem rk_pos (S : Set Pt) : 1 ≤ rk S := by rcases rk_cases S with h | h | h | h <;> omega

namespace GeoBloques

variable (g : GeoBloques Pt)

include g in
theorem tres_univ : Tres (univ : Set Pt) := by
  obtain ⟨x, y, z, h1, h2, h3⟩ := g.hay
  exact ⟨x, y, z, h1, h2, h3, trivial, trivial, trivial⟩

theorem B_ne_univ {b : Set Pt} (hb : b ∈ g.B) : b ≠ univ := by
  obtain ⟨x, hx⟩ := g.propio b hb
  intro e; exact hx (e ▸ trivial)

theorem tres_B {b : Set Pt} (hb : b ∈ g.B) : Tres b := by
  obtain ⟨x, y, z, h1, h2, h3, hx, hy, hz⟩ := g.grande b hb
  exact ⟨x, y, z, h1, h2, h3, hx, hy, hz⟩

/-- Dos bloques con tres puntos comunes son iguales. -/
theorem B_eq {b c : Set Pt} (hb : b ∈ g.B) (hc : c ∈ g.B) (h : Tres (b ∩ c)) : b = c := by
  obtain ⟨x, y, z, h1, h2, h3, hx, hy, hz⟩ := h
  exact g.unico b hb c hc x y z h1 h2 h3 hx.1 hy.1 hz.1 hx.2 hy.2 hz.2

theorem B_eq_de_sub {b c : Set Pt} (hb : b ∈ g.B) (hc : c ∈ g.B) (h : b ⊆ c) : b = c :=
  g.B_eq hb hc (by rw [inter_eq_left.2 h]; exact g.tres_B hb)

/-- Los planos de la geometría: no vacíos y, si tienen tres puntos, bloque o todo. -/
def Flat (S : Set Pt) : Prop := S.Nonempty ∧ (Tres S → S ∈ g.B ∨ S = univ)

theorem flat_chico {S : Set Pt} (hS : S.Nonempty) (h : ¬ Tres S) : g.Flat S :=
  ⟨hS, fun e => absurd e h⟩

theorem flat_B {b : Set Pt} (hb : b ∈ g.B) : g.Flat b := by
  obtain ⟨x, -, -, -, -, -, hx, -, -⟩ := g.grande b hb
  exact ⟨⟨x, hx⟩, fun _ => Or.inl hb⟩

theorem flat_univ : g.Flat (univ : Set Pt) := by
  obtain ⟨x, -⟩ := g.hay
  exact ⟨⟨x, trivial⟩, fun _ => Or.inr rfl⟩

/-- En un plano distinto de todo con tres puntos, es un bloque. -/
theorem B_de_flat {S : Set Pt} (hS : g.Flat S) (hu : S ≠ univ) (h : Tres S) : S ∈ g.B :=
  (hS.2 h).resolve_right hu

/-- El rango distingue a los planos: dos planos encajados del mismo rango son iguales. -/
theorem eq_de_rk {S T : Set Pt} (hS : g.Flat S) (hT : g.Flat T) (h : S ⊆ T)
    (hr : rk S = rk T) : S = T := by
  classical
  by_cases hTu : T = univ
  · by_cases hSu : S = univ
    · rw [hSu, hTu]
    · rw [hTu, rk_univ] at hr
      unfold rk at hr; simp [hSu] at hr; split_ifs at hr <;> omega
  have hSu : S ≠ univ := fun e => hTu (eq_univ_of_univ_subset (e ▸ h))
  by_cases t3 : Tres T
  · rw [rk_tres hTu t3] at hr
    have s3 : Tres S := by
      by_contra s3
      by_cases s2 : Dos S
      · rw [rk_dos hSu s3 s2] at hr; omega
      · rw [rk_uno hSu s3 s2] at hr; omega
    exact g.B_eq_de_sub (g.B_de_flat hS hSu s3) (g.B_de_flat hT hTu t3) h
  have s3 : ¬ Tres S := fun e => t3 (tres_mono h e)
  by_cases t2 : Dos T
  · rw [rk_dos hTu t3 t2] at hr
    have s2 : Dos S := by
      by_contra s2; rw [rk_uno hSu s3 s2] at hr; omega
    exact eq_de_dos h t3 s2
  · exact eq_de_uno h t2 hS.1

/-! ## La clausura -/

/-- La clausura: el menor plano que contiene a `U` (si `U` no es vacío). -/
noncomputable def cl (U : Set Pt) : Set Pt := by
  classical exact if Tres U then (if h : ∃ b ∈ g.B, U ⊆ b then h.choose else univ) else U

theorem cl_chico {U : Set Pt} (h : ¬ Tres U) : g.cl U = U := by
  classical simp [cl, h]

theorem cl_B {U : Set Pt} (h3 : Tres U) (h : ∃ b ∈ g.B, U ⊆ b) :
    g.cl U ∈ g.B ∧ U ⊆ g.cl U := by
  classical
  simp only [cl, h3, if_true, dif_pos h]
  exact h.choose_spec

theorem cl_univ {U : Set Pt} (h3 : Tres U) (h : ¬ ∃ b ∈ g.B, U ⊆ b) : g.cl U = univ := by
  classical simp only [cl, h3, if_true, dif_neg h]

theorem sub_cl (U : Set Pt) : U ⊆ g.cl U := by
  classical
  by_cases h3 : Tres U
  · by_cases h : ∃ b ∈ g.B, U ⊆ b
    · exact (g.cl_B h3 h).2
    · rw [g.cl_univ h3 h]; exact subset_univ U
  · rw [g.cl_chico h3]

theorem cl_flat {U : Set Pt} (hU : U.Nonempty) : g.Flat (g.cl U) := by
  classical
  by_cases h3 : Tres U
  · by_cases h : ∃ b ∈ g.B, U ⊆ b
    · exact g.flat_B (g.cl_B h3 h).1
    · rw [g.cl_univ h3 h]; exact g.flat_univ
  · rw [g.cl_chico h3]; exact g.flat_chico hU h3

theorem cl_min {U T : Set Pt} (hUT : U ⊆ T) (hT : g.Flat T) : g.cl U ⊆ T := by
  classical
  by_cases h3 : Tres U
  · rcases hT.2 (tres_mono hUT h3) with hTB | hTu
    · have h : ∃ b ∈ g.B, U ⊆ b := ⟨T, hTB, hUT⟩
      obtain ⟨hcB, hUc⟩ := g.cl_B h3 h
      have : g.cl U = T := g.B_eq hcB hTB (tres_mono (subset_inter hUc hUT) h3)
      rw [this]
    · rw [hTu]; exact subset_univ _
  · rw [g.cl_chico h3]; exact hUT

/-! ## El semirretículo de los planos -/

/-- Los planos de la geometría. -/
def Fl := {S : Set Pt // g.Flat S}

instance : PartialOrder g.Fl := Subtype.partialOrder _

noncomputable instance : SemilatticeSup g.Fl where
  sup a b := ⟨g.cl (a.1 ∪ b.1), g.cl_flat (a.2.1.mono subset_union_left)⟩
  le_sup_left a b := subset_union_left.trans (g.sub_cl _)
  le_sup_right a b := subset_union_right.trans (g.sub_cl _)
  sup_le a b c h1 h2 := g.cl_min (union_subset h1 h2) c.2

variable {g}

theorem le_iff {a b : g.Fl} : a ≤ b ↔ a.1 ⊆ b.1 := Iff.rfl

theorem sup_val (a b : g.Fl) : (a ⊔ b).1 = g.cl (a.1 ∪ b.1) := rfl

theorem ext_iff' {a b : g.Fl} : a = b ↔ a.1 = b.1 := Subtype.ext_iff

/-- El plano de un punto. -/
def pt (g : GeoBloques Pt) (x : Pt) : g.Fl :=
  ⟨{x}, g.flat_chico (singleton_nonempty x) fun ⟨a, b, c, h1, h2, _, ha, hb, hc⟩ => by
    simp only [mem_singleton_iff] at ha hb hc; exact h1 (ha.trans hb.symm)⟩

theorem pt_le {x : Pt} {a : g.Fl} : g.pt x ≤ a ↔ x ∈ a.1 := by
  rw [le_iff]; exact singleton_subset_iff

theorem mem_sup_pt (a : g.Fl) (x : Pt) : x ∈ (a ⊔ g.pt x).1 := pt_le.1 le_sup_right

theorem sup_pt_de_mem {a : g.Fl} {x : Pt} (h : x ∈ a.1) : a ⊔ g.pt x = a :=
  le_antisymm (sup_le le_rfl (pt_le.2 h)) le_sup_left

theorem rk_lt {a b : g.Fl} (h : a < b) : rk a.1 < rk b.1 := by
  have h1 : a.1 ⊆ b.1 := h.le
  have h2 := rk_mono h1
  rcases h2.lt_or_eq with h2 | h2
  · exact h2
  · exact absurd (Subtype.ext (g.eq_de_rk a.2 b.2 h1 h2)) h.ne

theorem eq_de_rk' {a b : g.Fl} (h : a ≤ b) (hr : rk a.1 = rk b.1) : a = b :=
  Subtype.ext (g.eq_de_rk a.2 b.2 h hr)

theorem existe_fuera {a b : g.Fl} (h : a ≤ b) (hne : a ≠ b) : ∃ x, x ∈ b.1 ∧ x ∉ a.1 := by
  by_contra hc
  push Not at hc
  exact hne (le_antisymm h hc)

/-- **Agregar un punto de afuera sube el rango en uno.** -/
theorem rk_sup_pt {a : g.Fl} {x : Pt} (hx : x ∉ a.1) : rk (a ⊔ g.pt x).1 = rk a.1 + 1 := by
  classical
  have hau : a.1 ≠ univ := fun e => hx (e ▸ trivial)
  show rk (g.cl (a.1 ∪ ({x} : Set Pt))) = rk a.1 + 1
  set U := a.1 ∪ ({x} : Set Pt) with hU
  have haU : a.1 ⊆ U := subset_union_left
  have hxU : x ∈ U := Or.inr rfl
  by_cases a3 : Tres a.1
  · have haB := g.B_de_flat a.2 hau a3
    have hn : ¬ ∃ b ∈ g.B, U ⊆ b := by
      rintro ⟨b, hb, hUb⟩
      have := g.B_eq_de_sub haB hb (haU.trans hUb)
      exact hx (this ▸ hUb hxU)
    rw [g.cl_univ (tres_mono haU a3) hn, rk_univ, rk_tres hau a3]; norm_num
  by_cases a2 : Dos a.1
  · obtain ⟨y, z, hyz, hy, hz⟩ := a2
    have hxy : x ≠ y := fun e => hx (e ▸ hy)
    have hxz : x ≠ z := fun e => hx (e ▸ hz)
    obtain ⟨b, hb, hyb, hzb, hxb⟩ := g.tres y z x hyz hxy.symm hxz.symm
    have hUb : U ⊆ b := by
      rintro w (hw | hw)
      · by_cases hwy : w = y
        · exact hwy ▸ hyb
        by_cases hwz : w = z
        · exact hwz ▸ hzb
        exact absurd ⟨y, z, w, hyz, Ne.symm hwy, Ne.symm hwz, hy, hz, hw⟩ a3
      · rw [mem_singleton_iff.1 hw]; exact hxb
    have U3 : Tres U := ⟨y, z, x, hyz, hxy.symm, hxz.symm, haU hy, haU hz, hxU⟩
    obtain ⟨hcB, -⟩ := g.cl_B U3 ⟨b, hb, hUb⟩
    rw [rk_tres (g.B_ne_univ hcB) (g.tres_B hcB), rk_dos hau a3 ⟨y, z, hyz, hy, hz⟩]; norm_num
  · obtain ⟨w, hw⟩ := a.2.1
    have hwx : w ≠ x := fun e => hx (e ▸ hw)
    have U3 : ¬ Tres U := by
      rintro ⟨p, q, s, h1, h2, h3, hp, hq, hs⟩
      have hmem : ∀ v ∈ U, v ≠ x → v ∈ a.1 := fun v hv hvx =>
        hv.resolve_right fun e => hvx (mem_singleton_iff.1 e)
      by_cases hpx : p = x
      · exact a2 ⟨q, s, h3, hmem q hq (hpx ▸ h1.symm), hmem s hs (hpx ▸ h2.symm)⟩
      by_cases hqx : q = x
      · exact a2 ⟨p, s, h2, hmem p hp hpx, hmem s hs (hqx ▸ h3.symm)⟩
      exact a2 ⟨p, q, h1, hmem p hp hpx, hmem q hq hqx⟩
    rw [g.cl_chico U3, rk_uno hau a3 a2]
    have hUu : U ≠ univ := fun e => U3 (e ▸ g.tres_univ)
    rw [rk_dos hUu U3 ⟨w, x, hwx, haU hw, hxU⟩]; norm_num

theorem rk_sup_pt_le (a : g.Fl) (x : Pt) : rk (a ⊔ g.pt x).1 ≤ rk a.1 + 1 := by
  by_cases hx : x ∈ a.1
  · rw [sup_pt_de_mem hx]; omega
  · rw [rk_sup_pt hx]

/-- Con un plano de rango 3, cualquier objeto que no esté debajo da todo. -/
theorem rk_sup_plano {a b : g.Fl} (ha : rk a.1 = 3) (hb : ¬ b ≤ a) : rk (a ⊔ b).1 = 4 := by
  obtain ⟨x, hxb, hxa⟩ : ∃ x, x ∈ b.1 ∧ x ∉ a.1 := by
    by_contra hc; push Not at hc; exact hb hc
  have h1 := rk_sup_pt hxa
  have h2 := rk_mono (show (a ⊔ g.pt x).1 ⊆ (a ⊔ b).1 from
    sup_le le_sup_left (pt_le.2 (le_sup_right (a := a) (b := b) hxb)))
  have h3 := rk_le_cuatro (a ⊔ b).1
  omega

/-! ## Intersecciones -/

theorem inter_flat {a b : g.Fl} (h : (a.1 ∩ b.1).Nonempty) : g.Flat (a.1 ∩ b.1) := by
  refine ⟨h, fun h3 => ?_⟩
  rcases a.2.2 (tres_mono inter_subset_left h3) with haB | hau
  · rcases b.2.2 (tres_mono inter_subset_right h3) with hbB | hbu
    · have := g.B_eq haB hbB h3
      left; rw [this, inter_self]; rw [← this]; exact haB
    · rw [hbu, inter_univ]; left; exact haB
  · rw [hau, univ_inter]; exact b.2.2 (tres_mono inter_subset_right h3)

theorem sin_cota_iff {a b : g.Fl} : (¬ ∃ e : g.Fl, e ≤ a ∧ e ≤ b) ↔ a.1 ∩ b.1 = ∅ := by
  constructor
  · intro h
    by_contra hne
    obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.2 hne
    exact h ⟨g.pt x, pt_le.2 hx.1, pt_le.2 hx.2⟩
  · rintro h ⟨e, hea, heb⟩
    obtain ⟨x, hx⟩ := e.2.1
    have : x ∈ a.1 ∩ b.1 := ⟨hea hx, heb hx⟩
    rw [h] at this; exact this

/-- Un punto de `b` fuera de `a`, si `b` no está debajo de `a`. -/
theorem punto_fuera {a b : g.Fl} (h : ¬ b ≤ a) : ∃ y, y ∈ b.1 ∧ y ∉ a.1 := by
  by_contra hc; push Not at hc; exact h hc

/-- **Ley modular cuando hay punto común.** -/
theorem modular_inter {a b : g.Fl} (h : (a.1 ∩ b.1).Nonempty) :
    rk (a ⊔ b).1 + rk (a.1 ∩ b.1) = rk a.1 + rk b.1 := by
  set i : g.Fl := ⟨a.1 ∩ b.1, inter_flat h⟩ with hi
  have hri : rk i.1 = rk (a.1 ∩ b.1) := rfl
  rw [← hri]
  by_cases hab : a ≤ b
  · rw [sup_eq_right.2 hab]
    have : i.1 = a.1 := inter_eq_left.2 hab
    rw [this, add_comm]
  by_cases hba : b ≤ a
  · rw [sup_eq_left.2 hba]
    have : i.1 = b.1 := inter_eq_right.2 hba
    rw [this]
  have hia : i < a := lt_of_le_of_ne (show i.1 ⊆ a.1 from inter_subset_left)
    (fun e => hab (show a.1 ⊆ b.1 from (congrArg Subtype.val e) ▸ inter_subset_right))
  have hib : i < b := lt_of_le_of_ne (show i.1 ⊆ b.1 from inter_subset_right)
    (fun e => hba (show b.1 ⊆ a.1 from (congrArg Subtype.val e) ▸ inter_subset_left))
  have r1 := rk_lt hia
  have r2 := rk_lt hib
  have hau : a.1 ≠ univ := fun e => hba (show b.1 ⊆ a.1 from e ▸ subset_univ _)
  have hbu : b.1 ≠ univ := fun e => hab (show a.1 ⊆ b.1 from e ▸ subset_univ _)
  have ha4 : rk a.1 ≠ 4 := fun e => hau (rk_cuatro e)
  have hb4 : rk b.1 ≠ 4 := fun e => hbu (rk_cuatro e)
  have hi1 := rk_pos i.1
  have hab4 := rk_le_cuatro (a ⊔ b).1
  rcases rk_cases a.1 with ha | ha | ha | ha <;> rcases rk_cases b.1 with hb | hb | hb | hb <;>
    try omega
  · -- dos rectas que se cortan
    obtain ⟨y, hyb, hya⟩ := punto_fuera hba
    obtain ⟨x0, hx0⟩ := h
    have hb3 := (rk_dos_inv hb).1
    have heq : a ⊔ b = a ⊔ g.pt y := by
      refine le_antisymm (sup_le le_sup_left fun z hz => ?_)
        (sup_le le_sup_left (pt_le.2 (le_sup_right (a := a) (b := b) hyb)))
      by_cases hzy : z = y
      · rw [hzy]; exact mem_sup_pt a y
      by_cases hzx : z = x0
      · rw [hzx]; exact le_sup_left (a := a) (b := g.pt y) hx0.1
      have hx0y : x0 ≠ y := fun e => hya (e ▸ hx0.1)
      exact absurd ⟨x0, y, z, hx0y, Ne.symm hzx, Ne.symm hzy, hx0.2, hyb, hz⟩ hb3
    rw [heq, rk_sup_pt hya]; omega
  · -- recta y plano que se cortan
    have := rk_sup_plano (a := b) (b := a) hb hab
    rw [sup_comm] at this; omega
  · -- plano y recta
    have := rk_sup_plano (a := a) (b := b) ha hba; omega
  · -- dos planos que se cortan
    have h4 := rk_sup_plano (a := a) (b := b) ha hba
    have haB := g.B_de_flat a.2 (rk_tres_inv ha).1 (rk_tres_inv ha).2
    have hbB := g.B_de_flat b.2 (rk_tres_inv hb).1 (rk_tres_inv hb).2
    have hne : a.1 ≠ b.1 := fun e => hab (show a.1 ⊆ b.1 from e ▸ subset_refl _)
    obtain ⟨x0, hx0⟩ := h
    obtain ⟨y, hyx, hya, hyb⟩ := g.dos a.1 haB b.1 hbB hne x0 hx0.1 hx0.2
    have hd : Dos i.1 := ⟨x0, y, Ne.symm hyx, hx0, ⟨hya, hyb⟩⟩
    have : rk i.1 ≠ 1 := fun e => rk_uno_inv e hd
    omega

/-- Un paso: agregar un punto a `c` no baja `μ(c, d)`. -/
theorem mu_paso (c d : g.Fl) (x : Pt) :
    rk c.1 + rk d.1 - rk (c ⊔ d).1 ≤
      rk (c ⊔ g.pt x).1 + rk d.1 - rk ((c ⊔ g.pt x) ⊔ d).1 := by
  have e : (c ⊔ g.pt x) ⊔ d = (c ⊔ d) ⊔ g.pt x := sup_right_comm c (g.pt x) d
  rw [e]
  have h2 := rk_sup_pt_le (c ⊔ d) x
  by_cases hx : x ∈ c.1
  · rw [sup_pt_de_mem hx, sup_pt_de_mem (le_sup_left (a := c) (b := d) hx)]
  · rw [rk_sup_pt hx]; omega

theorem mu_mono_izq_aux (d : g.Fl) : ∀ n : ℕ, ∀ c a : g.Fl, c ≤ a → rk a.1 - rk c.1 = n →
    rk c.1 + rk d.1 - rk (c ⊔ d).1 ≤ rk a.1 + rk d.1 - rk (a ⊔ d).1 := by
  intro n
  induction n with
  | zero =>
    intro c a hca hn
    rw [eq_de_rk' hca (by push_cast at hn; omega)]
  | succ n ih =>
    intro c a hca hn
    have hne : c ≠ a := fun e => by rw [e] at hn; push_cast at hn; omega
    obtain ⟨x, hxa, hxc⟩ := existe_fuera hca hne
    have h1 := rk_sup_pt hxc
    have h2 := ih (c ⊔ g.pt x) a (sup_le hca (pt_le.2 hxa)) (by push_cast at hn; omega)
    have h3 := mu_paso c d x
    omega

theorem mu_mono_izq {c a : g.Fl} (d : g.Fl) (h : c ≤ a) :
    rk c.1 + rk d.1 - rk (c ⊔ d).1 ≤ rk a.1 + rk d.1 - rk (a ⊔ d).1 := by
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 (rk_mono h))
  exact mu_mono_izq_aux d n c a h hn

theorem mu_mono' {a b c d : g.Fl} (hca : c ≤ a) (hdb : d ≤ b) :
    rk c.1 + rk d.1 - rk (c ⊔ d).1 ≤ rk a.1 + rk b.1 - rk (a ⊔ b).1 := by
  have h1 := mu_mono_izq d hca
  have h2 := mu_mono_izq a hdb
  rw [sup_comm d a, sup_comm b a] at h2
  omega

theorem mu_estricto' {a b c d : g.Fl} (hca : c ≤ a) (hdb : d ≤ b)
    (hab : ∃ e : g.Fl, e ≤ a ∧ e ≤ b) (hcd : ¬ ∃ e : g.Fl, e ≤ c ∧ e ≤ d) :
    rk c.1 + rk d.1 - rk (c ⊔ d).1 < rk a.1 + rk b.1 - rk (a ⊔ b).1 := by
  have hcd' := sin_cota_iff.1 hcd
  obtain ⟨e, hea, heb⟩ := hab
  obtain ⟨x, hx⟩ := e.2.1
  have hxa : x ∈ a.1 := hea hx
  have hxb : x ∈ b.1 := heb hx
  have nboth : ¬ (x ∈ c.1 ∧ x ∈ d.1) := fun h => by
    have : x ∈ c.1 ∩ d.1 := h
    rw [hcd'] at this; exact this
  by_cases hxc : x ∈ c.1
  · have hxd : x ∉ d.1 := fun h => nboth ⟨hxc, h⟩
    have h1 := mu_mono' hca (sup_le hdb (pt_le.2 hxb) : d ⊔ g.pt x ≤ b)
    have e1 : c ⊔ (d ⊔ g.pt x) = c ⊔ d := by
      rw [← sup_assoc, sup_pt_de_mem (le_sup_left (a := c) (b := d) hxc)]
    rw [e1, rk_sup_pt hxd] at h1
    omega
  by_cases hxd : x ∈ d.1
  · have h1 := mu_mono' (sup_le hca (pt_le.2 hxa) : c ⊔ g.pt x ≤ a) hdb
    have e1 : (c ⊔ g.pt x) ⊔ d = c ⊔ d := by
      rw [sup_right_comm, sup_pt_de_mem (le_sup_right (a := c) (b := d) hxd)]
    rw [e1, rk_sup_pt hxc] at h1
    omega
  · have h1 := mu_mono' (sup_le hca (pt_le.2 hxa) : c ⊔ g.pt x ≤ a)
      (sup_le hdb (pt_le.2 hxb) : d ⊔ g.pt x ≤ b)
    have e1 : (c ⊔ g.pt x) ⊔ (d ⊔ g.pt x) = (c ⊔ d) ⊔ g.pt x := by
      rw [sup_sup_sup_comm, sup_idem]
    rw [e1, rk_sup_pt hxc, rk_sup_pt hxd] at h1
    have h2 := rk_sup_pt_le (c ⊔ d) x
    omega

/-- Dos puntos distintos. -/
theorem rk_pt (x : Pt) : rk (g.pt x).1 = 1 := by
  have h3 : ¬ Tres (g.pt x).1 := fun h => by
    obtain ⟨p, q, -, hpq, -, -, hp, hq, -⟩ := h
    exact hpq ((mem_singleton_iff.1 hp).trans (mem_singleton_iff.1 hq).symm)
  have h2 : ¬ Dos (g.pt x).1 := fun h => by
    obtain ⟨p, q, hpq, hp, hq⟩ := h
    exact hpq ((mem_singleton_iff.1 hp).trans (mem_singleton_iff.1 hq).symm)
  exact rk_uno (fun e => h3 (e ▸ g.tres_univ)) h3 h2

theorem pt_sin_cota {x y : Pt} (h : x ≠ y) : ¬ ∃ e : g.Fl, e ≤ g.pt x ∧ e ≤ g.pt y := by
  rw [sin_cota_iff]
  ext z; simp only [mem_inter_iff, mem_empty_iff_false, iff_false]
  rintro ⟨h1, h2⟩
  exact h ((mem_singleton_iff.1 h1).symm.trans (mem_singleton_iff.1 h2))

/-- El par paralelo de puntos, cuando `μ = 0`. -/
theorem par_puntos {a b : g.Fl} (hd : a.1 ∩ b.1 = ∅)
    (h0 : rk a.1 + rk b.1 - rk (a ⊔ b).1 = 0) : ∃ c d : g.Fl, c ≤ a ∧ d ≤ b ∧
      rk c.1 = rk a.1 + rk b.1 - rk (a ⊔ b).1 + 1 ∧ rk d.1 = rk a.1 + rk b.1 - rk (a ⊔ b).1 + 1 ∧
      ¬ (∃ e : g.Fl, e ≤ c ∧ e ≤ d) ∧ rk (c ⊔ d).1 = rk a.1 + rk b.1 - rk (a ⊔ b).1 + 2 := by
  obtain ⟨x, hx⟩ := a.2.1
  obtain ⟨y, hy⟩ := b.2.1
  have hxy : x ≠ y := fun e => by
    have : x ∈ a.1 ∩ b.1 := ⟨hx, e ▸ hy⟩
    rw [hd] at this; exact this
  have hyx : y ∉ (g.pt x).1 := fun h => hxy (mem_singleton_iff.1 h).symm
  refine ⟨g.pt x, g.pt y, pt_le.2 hx, pt_le.2 hy, ?_, ?_, pt_sin_cota hxy, ?_⟩
  · rw [rk_pt, h0]; norm_num
  · rw [rk_pt, h0]; norm_num
  · rw [rk_sup_pt hyx, rk_pt, h0]; norm_num

/-- En un plano `a` disjunto de una recta `b`, hay una recta paralela a `b`. -/
theorem par_plano_recta {a b : g.Fl} (ha : rk a.1 = 3) (hb : rk b.1 = 2) (hd : a.1 ∩ b.1 = ∅) :
    ∃ c : g.Fl, c ≤ a ∧ rk c.1 = 2 ∧ c.1 ∩ b.1 = ∅ ∧ rk (c ⊔ b).1 = 3 := by
  have nin : ∀ z, z ∈ a.1 → z ∈ b.1 → False := fun z h1 h2 => by
    have : z ∈ a.1 ∩ b.1 := ⟨h1, h2⟩
    rw [hd] at this; exact this
  obtain ⟨x, hx⟩ := a.2.1
  have hxb : x ∉ b.1 := nin x hx
  set P := b ⊔ g.pt x with hP
  have hPr : rk P.1 = 3 := by rw [rk_sup_pt hxb, hb]; norm_num
  have haB := g.B_de_flat a.2 (rk_tres_inv ha).1 (rk_tres_inv ha).2
  have hPB := g.B_de_flat P.2 (rk_tres_inv hPr).1 (rk_tres_inv hPr).2
  obtain ⟨w, hw⟩ := b.2.1
  have hne : a.1 ≠ P.1 := fun e => nin w (e ▸ (le_sup_left (a := b) (b := g.pt x) hw)) hw
  obtain ⟨y, hyx, hya, hyP⟩ := g.dos a.1 haB P.1 hPB hne x hx (mem_sup_pt b x)
  have hyx' : y ∉ (g.pt x).1 := fun h => hyx (mem_singleton_iff.1 h)
  refine ⟨g.pt x ⊔ g.pt y, sup_le (pt_le.2 hx) (pt_le.2 hya), ?_, ?_, ?_⟩
  · rw [rk_sup_pt hyx', rk_pt]; norm_num
  · ext z
    simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
    intro hz hzb
    exact nin z ((sup_le (pt_le.2 hx) (pt_le.2 hya) : g.pt x ⊔ g.pt y ≤ a) hz) hzb
  · have e : (g.pt x ⊔ g.pt y) ⊔ b = P := le_antisymm
      (sup_le (sup_le (pt_le.2 (mem_sup_pt b x)) (pt_le.2 hyP)) le_sup_left)
      (sup_le le_sup_right (le_sup_left.trans le_sup_left))
    rw [e, hPr]

theorem mu_punto {a b : g.Fl} (ha : rk a.1 = 1) (hd : a.1 ∩ b.1 = ∅) :
    rk (a ⊔ b).1 = rk b.1 + 1 := by
  obtain ⟨x, hx⟩ := a.2.1
  have e : g.pt x = a := eq_de_rk' (pt_le.2 hx) (by rw [rk_pt, ha])
  have hxb : x ∉ b.1 := fun h => by
    have : x ∈ a.1 ∩ b.1 := ⟨hx, h⟩
    rw [hd] at this; exact this
  rw [← e, sup_comm, rk_sup_pt hxb]

/-- **Pares paralelos** para dos planos sin punto común. -/
theorem mu_par' {a b : g.Fl} (hab : ¬ ∃ e : g.Fl, e ≤ a ∧ e ≤ b) : ∃ c d : g.Fl, c ≤ a ∧ d ≤ b ∧
    rk c.1 = rk a.1 + rk b.1 - rk (a ⊔ b).1 + 1 ∧ rk d.1 = rk a.1 + rk b.1 - rk (a ⊔ b).1 + 1 ∧
    ¬ (∃ e : g.Fl, e ≤ c ∧ e ≤ d) ∧ rk (c ⊔ d).1 = rk a.1 + rk b.1 - rk (a ⊔ b).1 + 2 := by
  have hd := sin_cota_iff.1 hab
  have hba : ¬ b ≤ a := fun h => by
    obtain ⟨y, hy⟩ := b.2.1
    have : y ∈ a.1 ∩ b.1 := ⟨h hy, hy⟩
    rw [hd] at this; exact this
  have hab' : ¬ a ≤ b := fun h => by
    obtain ⟨y, hy⟩ := a.2.1
    have : y ∈ a.1 ∩ b.1 := ⟨hy, h hy⟩
    rw [hd] at this; exact this
  have hlt : a < a ⊔ b := lt_of_le_of_ne le_sup_left (fun e => hba (e ▸ le_sup_right))
  have hlt' : b < a ⊔ b := lt_of_le_of_ne le_sup_right (fun e => hab' (e ▸ le_sup_left))
  have r1 := rk_lt hlt
  have r2 := rk_lt hlt'
  have r4 := rk_le_cuatro (a ⊔ b).1
  by_cases h0 : rk a.1 + rk b.1 - rk (a ⊔ b).1 = 0
  · exact par_puntos hd h0
  have hA1 : rk a.1 ≠ 1 := fun e => h0 (by rw [mu_punto e hd, e]; ring)
  have hB1 : rk b.1 ≠ 1 := fun e => h0 (by
    have := mu_punto (a := b) (b := a) e (by rw [inter_comm]; exact hd)
    rw [sup_comm] at this; rw [this, e]; ring)
  rcases rk_cases a.1 with ha | ha | ha | ha <;> rcases rk_cases b.1 with hb | hb | hb | hb <;>
    try omega
  · -- dos rectas coplanares
    have h0' : rk (a ⊔ b).1 ≠ 4 := fun e => h0 (by rw [ha, hb, e]; norm_num)
    have hc3 : rk (a ⊔ b).1 = 3 := by omega
    refine ⟨a, b, le_rfl, le_rfl, by omega, by omega, hab, by omega⟩
  · -- recta y plano
    have h4 : rk (a ⊔ b).1 = 4 := by
      have := rk_sup_plano (a := b) (b := a) hb hab'; rwa [sup_comm] at this
    obtain ⟨d, hdb, hd2, hdd, hds⟩ := par_plano_recta (a := b) (b := a) hb ha
      (by rw [inter_comm]; exact hd)
    refine ⟨a, d, le_rfl, hdb, by omega, by omega, ?_, ?_⟩
    · rw [sin_cota_iff, inter_comm]; exact hdd
    · rw [sup_comm]; omega
  · -- plano y recta
    have h4 : rk (a ⊔ b).1 = 4 := rk_sup_plano ha hba
    obtain ⟨c, hca, hc2, hcd, hcs⟩ := par_plano_recta ha hb hd
    refine ⟨c, b, hca, le_rfl, by omega, by omega, sin_cota_iff.2 hcd, by omega⟩
  · -- dos planos
    have h4 : rk (a ⊔ b).1 = 4 := rk_sup_plano ha hba
    refine ⟨a, b, le_rfl, le_rfl, by omega, by omega, hab, by omega⟩

/-- **Los planos de una geometría de bloques forman una `RedLocal`.** -/
noncomputable instance instRedLocal : RedLocal g.Fl where
  r a := rk a.1
  no_vacio := by
    obtain ⟨x, -⟩ := g.hay
    exact ⟨g.pt x⟩
  mono a b h := rk_lt h
  intermedio a b hab hlt := by
    obtain ⟨x, hxb, hxa⟩ := existe_fuera hab (fun e => by rw [e] at hlt; omega)
    exact ⟨a ⊔ g.pt x, le_sup_left, sup_le hab (pt_le.2 hxb), rk_sup_pt hxa⟩
  cubre b' b c' hb hr hc := by
    obtain ⟨x, hxb, hxb'⟩ := existe_fuera hb (fun e => by rw [e] at hr; omega)
    refine ⟨c' ⊔ g.pt x, le_sup_left, sup_le (hc.trans hb) (pt_le.2 hxb),
      rk_sup_pt (fun h => hxb' (hc h)), fun h => hxb' (h (mem_sup_pt c' x))⟩
  inf_cond a b d hda hdb := by
    obtain ⟨x, hx⟩ := d.2.1
    have hne : (a.1 ∩ b.1).Nonempty := ⟨x, hda hx, hdb hx⟩
    exact ⟨⟨a.1 ∩ b.1, inter_flat hne⟩, inter_subset_left, inter_subset_right,
      fun X hXa hXb => subset_inter hXa hXb⟩
  modular a b i hia hib hi := by
    have hne : (a.1 ∩ b.1).Nonempty := by
      obtain ⟨x, hx⟩ := i.2.1; exact ⟨x, hia hx, hib hx⟩
    have e : i.1 = a.1 ∩ b.1 := (subset_inter hia hib).antisymm
      (hi ⟨a.1 ∩ b.1, inter_flat hne⟩ inter_subset_left inter_subset_right)
    show rk (a ⊔ b).1 + rk i.1 = rk a.1 + rk b.1
    rw [e]; exact modular_inter hne
  mu_mono a b c d hca hdb := mu_mono' hca hdb
  mu_estricto a b c d hca hdb hab hcd := mu_estricto' hca hdb hab hcd
  mu_par a b hab := mu_par' hab

/-! ## Rectas y planos concretos -/

theorem sup_pt_pt_val {x y : Pt} (h : x ≠ y) : (g.pt x ⊔ g.pt y).1 = {x, y} := by
  rw [sup_val]
  have : ¬ Tres ((g.pt x).1 ∪ (g.pt y).1) := by
    rintro ⟨a, b, c, h1, h2, h3, ha, hb, hc⟩
    simp only [pt, mem_union, mem_singleton_iff] at ha hb hc
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
      simp_all
  rw [g.cl_chico this]
  ext z; simp [pt, or_comm]

/-- El plano de tres puntos distintos es el bloque que los contiene. -/
theorem plano_eq {x y z : Pt} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) {b : Set Pt}
    (hb : b ∈ g.B) (hx : x ∈ b) (hy : y ∈ b) (hz : z ∈ b) :
    (g.pt x ⊔ g.pt y ⊔ g.pt z).1 = b := by
  have hzl : z ∉ (g.pt x ⊔ g.pt y).1 := by
    rw [sup_pt_pt_val hxy]; simp [hxz.symm, hyz.symm]
  have hyx : y ∉ (g.pt x).1 := fun h => hxy (mem_singleton_iff.1 h).symm
  have r3 : rk (g.pt x ⊔ g.pt y ⊔ g.pt z).1 = 3 := by
    rw [rk_sup_pt hzl, rk_sup_pt hyx, rk_pt]; norm_num
  have hle : g.pt x ⊔ g.pt y ⊔ g.pt z ≤ ⟨b, g.flat_B hb⟩ :=
    sup_le (sup_le (pt_le.2 hx) (pt_le.2 hy)) (pt_le.2 hz)
  have := eq_de_rk' hle (by rw [r3]; exact (rk_tres (g.B_ne_univ hb) (g.tres_B hb)).symm)
  rw [this]

/-- Dos rectas `x₁x₂` y `x₃x₄`: coplanares (rango 3) si `x₄` está en el bloque de `x₁, x₂, x₃`. -/
theorem rk_rectas_tres {x₁ x₂ x₃ x₄ : Pt} (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃)
    {b : Set Pt} (hb : b ∈ g.B) (h1 : x₁ ∈ b) (h2 : x₂ ∈ b) (h3 : x₃ ∈ b) (h4 : x₄ ∈ b) :
    rk ((g.pt x₁ ⊔ g.pt x₂) ⊔ (g.pt x₃ ⊔ g.pt x₄)).1 = 3 := by
  have e : (g.pt x₁ ⊔ g.pt x₂) ⊔ (g.pt x₃ ⊔ g.pt x₄) = (g.pt x₁ ⊔ g.pt x₂ ⊔ g.pt x₃) ⊔ g.pt x₄ :=
    (sup_assoc _ _ _).symm
  have hp := g.plano_eq h12 h13 h23 hb h1 h2 h3
  rw [e, sup_pt_de_mem (hp ▸ h4), hp, rk_tres (g.B_ne_univ hb) (g.tres_B hb)]

/-- … y no coplanares (rango 4) si `x₄` no está en ese bloque. -/
theorem rk_rectas_cuatro {x₁ x₂ x₃ x₄ : Pt} (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃)
    {b : Set Pt} (hb : b ∈ g.B) (h1 : x₁ ∈ b) (h2 : x₂ ∈ b) (h3 : x₃ ∈ b) (h4 : x₄ ∉ b) :
    rk ((g.pt x₁ ⊔ g.pt x₂) ⊔ (g.pt x₃ ⊔ g.pt x₄)).1 = 4 := by
  have e : (g.pt x₁ ⊔ g.pt x₂) ⊔ (g.pt x₃ ⊔ g.pt x₄) = (g.pt x₁ ⊔ g.pt x₂ ⊔ g.pt x₃) ⊔ g.pt x₄ :=
    (sup_assoc _ _ _).symm
  have hp := g.plano_eq h12 h13 h23 hb h1 h2 h3
  rw [e, rk_sup_pt (hp ▸ h4), hp, rk_tres (g.B_ne_univ hb) (g.tres_B hb)]; norm_num

theorem rk_recta {x y : Pt} (h : x ≠ y) : rk (g.pt x ⊔ g.pt y).1 = 2 := by
  rw [rk_sup_pt (fun e => h (mem_singleton_iff.1 e).symm), rk_pt]; norm_num

end GeoBloques

end Dimz.SinEnvolvente
