import Resto.DistMinima

/-!
# Recíproco de Dedekind en el marco de la opción 1

Todo en un retículo con valuación entera `v` (Ax4), sin ninguna restricción de signo sobre los
niveles. En la opción 1 esto es cada `Arriba L` (familias con cota inferior común) de cualquier
sistema, con o sin paralelas (`Resto.Absorcion`).

* `Diamante d x y z e`: un rombo `M3` (no necesariamente de altura 2): tres objetos cuyos
  ínfimos dos a dos son `d`, cuyos supremos dos a dos son `e`, y `d ≠ e`.
  En él, `D x y z = v x − v d > 0` y `v e = v d + 2·D x y z` (`Diamante.D_eq`).
* **Construcción de Dedekind** (`rombo_de_defecto`): si `D a b c ≠ 0`, los cinco objetos
  `dd = (a⊓b)⊔(b⊓c)⊔(c⊓a)`, `pr a b c`, `pr b c a`, `pr c a b`, `ee = (a⊔b)⊓(b⊔c)⊓(c⊔a)`
  forman un rombo, construido con `⊔` y `⊓` a partir de `a, b, c` (vive en el subretículo que
  generan). Además `v(pr a b c) = v dd + D` y `v ee = v dd + 2D` (`v_pr`, `v_ee`): el rombo
  tiene altura exactamente `2·D`.
* **Recíproco de Dedekind** (`distribEn_iff_sin_rombo`): un subretículo `L` cumple `D = 0`
  (la condición mínima de distributividad) si y solo si no contiene ningún rombo. Versión global:
  `distrib_iff_sin_rombo`.
-/

set_option linter.unusedSectionVars false

namespace Resto

open Valuado

variable {α : Type*} [Lattice α] [Valuado α]

/-! ## Rombos -/

/-- Un **rombo** (`M3`): ínfimos dos a dos `d`, supremos dos a dos `e`, `d ≠ e`. -/
structure Diamante (d x y z e : α) : Prop where
  inf_xy : x ⊓ y = d
  inf_xz : x ⊓ z = d
  inf_yz : y ⊓ z = d
  sup_xy : x ⊔ y = e
  sup_xz : x ⊔ z = e
  sup_yz : y ⊔ z = e
  ne : d ≠ e

namespace Diamante

variable {d x y z e : α}

theorem d_le_x (h : Diamante d x y z e) : d ≤ x := h.inf_xy ▸ inf_le_left
theorem d_le_y (h : Diamante d x y z e) : d ≤ y := h.inf_xy ▸ inf_le_right
theorem d_le_z (h : Diamante d x y z e) : d ≤ z := h.inf_xz ▸ inf_le_right
theorem x_le_e (h : Diamante d x y z e) : x ≤ e := h.sup_xy ▸ le_sup_left
theorem y_le_e (h : Diamante d x y z e) : y ≤ e := h.sup_xy ▸ le_sup_right
theorem z_le_e (h : Diamante d x y z e) : z ≤ e := h.sup_xz ▸ le_sup_right

theorem sup3 (h : Diamante d x y z e) : x ⊔ y ⊔ z = e := by
  rw [h.sup_xy]; exact sup_eq_left.2 h.z_le_e

theorem inf3 (h : Diamante d x y z e) : x ⊓ y ⊓ z = d := by
  rw [h.inf_xy]; exact inf_eq_left.2 h.d_le_z

/-- En un rombo los tres objetos están al mismo nivel, a media altura. -/
theorem niveles (h : Diamante d x y z e) :
    v x = v y ∧ v y = v z ∧ 2 * v x = v d + v e := by
  have h1 := v_mod x y
  have h2 := v_mod x z
  have h3 := v_mod y z
  rw [h.sup_xy, h.inf_xy] at h1
  rw [h.sup_xz, h.inf_xz] at h2
  rw [h.sup_yz, h.inf_yz] at h3
  refine ⟨by linarith, by linarith, by linarith⟩

/-- **Defecto en un rombo**: `D x y z = v x − v d` y `v e = v d + 2·D`. -/
theorem D_eq (h : Diamante d x y z e) :
    D x y z = v x - v d ∧ v e = v d + 2 * D x y z := by
  obtain ⟨n1, n2, n3⟩ := h.niveles
  have e1 : D x y z = v e + v e + v e - v x - v y - v z - v e + v d := by
    unfold D; rw [h.sup3, h.inf3, h.sup_xy, h.sup_xz, h.sup_yz]
  constructor <;> linarith

/-- **En un rombo el defecto es positivo**: la terna no es distributiva. -/
theorem D_pos (h : Diamante d x y z e) : 0 < D x y z := by
  have hlt : v d < v e := v_lt (lt_of_le_of_ne (h.d_le_x.trans h.x_le_e) h.ne)
  have := h.D_eq.2
  linarith

theorem no_distrib (h : Diamante d x y z e) : x ⊓ (y ⊔ z) ≠ (x ⊓ y) ⊔ (x ⊓ z) := fun hd =>
  (h.D_pos).ne' ((dist_inf_iff x y z).1 hd)

/-- Los cinco objetos de un rombo son distintos. -/
theorem distintos (h : Diamante d x y z e) :
    x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ d ≠ x ∧ d ≠ y ∧ d ≠ z ∧ x ≠ e ∧ y ≠ e ∧ z ≠ e := by
  obtain ⟨n1, n2, n3⟩ := h.niveles
  have hlt : v d < v e := v_lt (lt_of_le_of_ne (h.d_le_x.trans h.x_le_e) h.ne)
  have hxy : x ≠ y := fun hxy => h.ne (by rw [← h.inf_xy, ← h.sup_xy, hxy, inf_idem, sup_idem])
  have hxz : x ≠ z := fun hxz => h.ne (by rw [← h.inf_xz, ← h.sup_xz, hxz, inf_idem, sup_idem])
  have hyz : y ≠ z := fun hyz => h.ne (by rw [← h.inf_yz, ← h.sup_yz, hyz, inf_idem, sup_idem])
  refine ⟨hxy, hxz, hyz, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro hh <;> subst hh <;> omega

/-- Un rombo graduado de altura 2 (`Resto.Rombo`) es un rombo. -/
theorem of_rombo {A X Y Z B : α} (h : Rombo A X Y Z B) : Diamante A X Y Z B :=
  ⟨h.inf_XY, h.inf_XZ, h.inf_YZ, h.sup_XY, h.sup_XZ, h.sup_YZ, h.ne_AB⟩

end Diamante

/-! ## La construcción de Dedekind -/

/-- `(a⊓b)⊔(b⊓c)⊔(c⊓a)`. -/
def dd (a b c : α) : α := a ⊓ b ⊔ b ⊓ c ⊔ c ⊓ a

/-- `(a⊔b)⊓(b⊔c)⊓(c⊔a)`. -/
def ee (a b c : α) : α := (a ⊔ b) ⊓ (b ⊔ c) ⊓ (c ⊔ a)

/-- Proyección de `a` sobre el intervalo `[dd, ee]`. -/
def pr (a b c : α) : α := a ⊓ ee a b c ⊔ dd a b c

theorem dd_cyc (a b c : α) : dd b c a = dd a b c := by
  simp only [dd]; rw [sup_comm, ← sup_assoc]

theorem ee_cyc (a b c : α) : ee b c a = ee a b c := by
  simp only [ee]; rw [inf_comm, ← inf_assoc]

theorem D_cyc (a b c : α) : D b c a = D a b c := by
  rw [D_swap23 b a c, D_swap12]

theorem dd_le_ee (a b c : α) : dd a b c ≤ ee a b c := by
  simp only [dd, ee]
  refine sup_le (sup_le ?_ ?_) ?_ <;> refine le_inf (le_inf ?_ ?_) ?_ <;>
    first
    | exact inf_le_left.trans le_sup_left
    | exact inf_le_left.trans le_sup_right
    | exact inf_le_right.trans le_sup_left

theorem inf_ee (a b c : α) : a ⊓ ee a b c = a ⊓ (b ⊔ c) := by
  simp only [ee]
  exact le_antisymm (le_inf inf_le_left (inf_le_right.trans (inf_le_left.trans inf_le_right)))
    (le_inf inf_le_left (le_inf (le_inf (inf_le_left.trans le_sup_left) inf_le_right)
      (inf_le_left.trans le_sup_right)))

theorem sup_dd (a b c : α) : a ⊔ dd a b c = a ⊔ b ⊓ c := by
  simp only [dd]
  exact le_antisymm
    (sup_le le_sup_left (sup_le (sup_le (inf_le_left.trans le_sup_left) le_sup_right)
      (inf_le_right.trans le_sup_left)))
    (sup_le le_sup_left (((le_sup_right : b ⊓ c ≤ a ⊓ b ⊔ b ⊓ c).trans le_sup_left).trans
      le_sup_right))

theorem dd_inf (a b c : α) : dd a b c ⊓ a = a ⊓ b ⊔ c ⊓ a := by
  have hX : a ⊓ b ⊔ c ⊓ a ≤ a := sup_le inf_le_left inf_le_right
  have e : dd a b c = a ⊓ b ⊔ c ⊓ a ⊔ b ⊓ c := by simp only [dd]; exact sup_right_comm _ _ _
  rw [e, modular (b ⊓ c) hX]
  exact sup_eq_left.2 ((le_inf inf_le_right (inf_le_left.trans inf_le_left)).trans le_sup_left)

theorem sup_ee (a b c : α) : a ⊔ ee a b c = (a ⊔ b) ⊓ (a ⊔ c) := by
  have hY : a ≤ (a ⊔ b) ⊓ (c ⊔ a) := le_inf le_sup_left le_sup_right
  have e : ee a b c = (b ⊔ c) ⊓ ((a ⊔ b) ⊓ (c ⊔ a)) := by
    simp only [ee]; rw [inf_right_comm, inf_comm]
  rw [e, ← modular (b ⊔ c) hY, sup_comm c a]
  exact inf_eq_right.2 (inf_le_left.trans (sup_le_sup_left le_sup_left a))

/-- `v(pr a b c) = v dd + D`. -/
theorem v_pr (a b c : α) : v (pr a b c) = v (dd a b c) + D a b c := by
  have h1 := v_mod (a ⊓ ee a b c) (dd a b c)
  have e : a ⊓ ee a b c ⊓ dd a b c = a ⊓ b ⊔ a ⊓ c := by
    rw [inf_assoc, inf_eq_right.2 (dd_le_ee a b c), inf_comm, dd_inf, inf_comm c a]
  rw [e] at h1
  rw [inf_ee] at h1
  have h2 := v_dist_inf a b c
  unfold pr
  rw [inf_ee]
  linarith

/-- `v(pr a b c) = v ee − D`. -/
theorem v_pr' (a b c : α) : v (pr a b c) = v (ee a b c) - D a b c := by
  have e : pr a b c = (a ⊔ dd a b c) ⊓ ee a b c := by
    rw [pr, sup_comm a, modular a (dd_le_ee a b c)]; exact sup_comm _ _
  have h1 := v_mod (a ⊔ dd a b c) (ee a b c)
  rw [sup_assoc, sup_eq_right.2 (dd_le_ee a b c), sup_dd, sup_ee] at h1
  have h2 := v_dist_sup a b c
  rw [e, sup_dd]
  linarith

/-- **Altura del rombo de Dedekind**: `v ee = v dd + 2·D`. -/
theorem v_ee (a b c : α) : v (ee a b c) = v (dd a b c) + 2 * D a b c := by
  have := v_pr a b c
  have := v_pr' a b c
  linarith

theorem dd_eq_ee_iff (a b c : α) : dd a b c = ee a b c ↔ D a b c = 0 := by
  constructor
  · intro h; have := v_ee a b c; rw [h] at this; linarith
  · intro h; exact eq_of_le_v (dd_le_ee a b c) (by rw [v_ee, h]; ring)

theorem pr_cyc (a b c : α) : pr b c a = b ⊓ ee a b c ⊔ dd a b c := by
  rw [pr, ee_cyc a b c, dd_cyc a b c]

theorem inf_aux (a b c : α) : pr a b c ⊓ pr b c a = dd a b c := by
  rw [pr_cyc a b c]
  have h1 : a ⊓ ee a b c ⊓ (b ⊓ ee a b c ⊔ dd a b c) ≤ dd a b c := by
    have hb : b ⊓ ee a b c ⊔ dd a b c ≤ c ⊓ a ⊔ b :=
      calc _ ≤ b ⊔ dd b c a := by
            rw [dd_cyc a b c]; exact sup_le_sup_right (inf_le_left : b ⊓ ee a b c ≤ b) _
        _ = b ⊔ c ⊓ a := sup_dd b c a
        _ = c ⊓ a ⊔ b := sup_comm _ _
    calc _ ≤ (c ⊓ a ⊔ b) ⊓ a := le_inf (inf_le_right.trans hb) (inf_le_left.trans inf_le_left)
      _ = c ⊓ a ⊔ b ⊓ a := modular b inf_le_right
      _ ≤ dd a b c := by
          simp only [dd]
          exact sup_le le_sup_right
            ((le_of_eq (inf_comm b a)).trans (le_sup_left.trans le_sup_left))
  unfold pr
  rw [sup_comm (a ⊓ ee a b c), modular _ (le_sup_right : dd a b c ≤ b ⊓ ee a b c ⊔ dd a b c)]
  exact sup_eq_left.2 h1

theorem pr_le_ee (a b c : α) : pr a b c ≤ ee a b c := sup_le inf_le_right (dd_le_ee a b c)

theorem dd_le_pr (a b c : α) : dd a b c ≤ pr a b c := le_sup_right

theorem sup_aux (a b c : α) : pr a b c ⊔ pr b c a = ee a b c := by
  have hle : pr a b c ⊔ pr b c a ≤ ee a b c :=
    sup_le (pr_le_ee a b c) ((pr_le_ee b c a).trans (ee_cyc a b c).le)
  refine eq_of_le_v hle ?_
  have h1 := v_mod (pr a b c) (pr b c a)
  rw [inf_aux] at h1
  have h2 := v_pr a b c
  have h3 := v_pr b c a
  rw [dd_cyc, D_cyc] at h3
  have h4 := v_ee a b c
  linarith

/-- **Construcción de Dedekind**: si `D a b c ≠ 0`, hay un rombo de altura `2·D` construido
con `⊔` y `⊓` a partir de `a, b, c`. -/
theorem rombo_de_defecto (a b c : α) (h : D a b c ≠ 0) :
    Diamante (dd a b c) (pr a b c) (pr b c a) (pr c a b) (ee a b c) where
  inf_xy := inf_aux a b c
  inf_xz := by rw [inf_comm, inf_aux c a b, dd_cyc c a b]
  inf_yz := by rw [inf_aux b c a, dd_cyc a b c]
  sup_xy := sup_aux a b c
  sup_xz := by rw [sup_comm, sup_aux c a b, ee_cyc c a b]
  sup_yz := by rw [sup_aux b c a, ee_cyc a b c]
  ne := fun e => h ((dd_eq_ee_iff a b c).1 e)

/-! ## El recíproco de Dedekind -/

theorem dd_mem {L : Sublattice α} {a b c : α} (ha : a ∈ L) (hb : b ∈ L) (hc : c ∈ L) :
    dd a b c ∈ L :=
  L.supClosed (L.supClosed (L.infClosed ha hb) (L.infClosed hb hc)) (L.infClosed hc ha)

theorem ee_mem {L : Sublattice α} {a b c : α} (ha : a ∈ L) (hb : b ∈ L) (hc : c ∈ L) :
    ee a b c ∈ L :=
  L.infClosed (L.infClosed (L.supClosed ha hb) (L.supClosed hb hc)) (L.supClosed hc ha)

theorem pr_mem {L : Sublattice α} {a b c : α} (ha : a ∈ L) (hb : b ∈ L) (hc : c ∈ L) :
    pr a b c ∈ L :=
  L.supClosed (L.infClosed ha (ee_mem ha hb hc)) (dd_mem ha hb hc)

/-- Hay un rombo dentro de `L`. -/
def TieneRombo (L : Sublattice α) : Prop :=
  ∃ d ∈ L, ∃ x ∈ L, ∃ y ∈ L, ∃ z ∈ L, ∃ e ∈ L, Diamante d x y z e

/-- **Recíproco de Dedekind (local)**: la condición mínima de distributividad (`D = 0` en el
subretículo) equivale a que el subretículo no contenga ningún rombo. -/
theorem distribEn_iff_sin_rombo (L : Sublattice α) : DistribEn L ↔ ¬ TieneRombo L := by
  constructor
  · rintro hL ⟨d, -, x, hx, y, hy, z, hz, e, -, h⟩
    exact h.D_pos.ne' (hL x hx y hy z hz)
  · intro hn a ha b hb c hc
    by_contra h
    exact hn ⟨_, dd_mem ha hb hc, _, pr_mem ha hb hc, _, pr_mem hb hc ha, _, pr_mem hc ha hb,
      _, ee_mem ha hb hc, rombo_de_defecto a b c h⟩

/-- **Recíproco de Dedekind (global)**: el retículo es distributivo si y solo si no tiene
rombos. -/
theorem distrib_iff_sin_rombo :
    (∀ a b c : α, a ⊓ (b ⊔ c) = (a ⊓ b) ⊔ (a ⊓ c)) ↔ ∀ d x y z e : α, ¬ Diamante d x y z e := by
  rw [distrib_iff_D]
  constructor
  · intro h d x y z e hd
    exact hd.D_pos.ne' (h x y z)
  · intro h a b c
    by_contra hc
    exact h _ _ _ _ _ (rombo_de_defecto a b c hc)

/-- Subretículo generado por un conjunto. -/
def generado (s : Set α) : Sublattice α := sInf {L | s ⊆ L}

theorem subset_generado (s : Set α) : s ⊆ generado s := fun _ hx =>
  Sublattice.mem_sInf.2 fun _ hL => hL hx

/-- **El rombo vive en el subretículo generado por la terna.** -/
theorem rombo_en_generado (a b c : α) (h : D a b c ≠ 0) : TieneRombo (generado {a, b, c}) := by
  have ha : a ∈ generado {a, b, c} := subset_generado _ (by simp)
  have hb : b ∈ generado {a, b, c} := subset_generado _ (by simp)
  have hc : c ∈ generado {a, b, c} := subset_generado _ (by simp)
  exact ⟨_, dd_mem ha hb hc, _, pr_mem ha hb hc, _, pr_mem hb hc ha, _, pr_mem hc ha hb,
    _, ee_mem ha hb hc, rombo_de_defecto a b c h⟩

/-- **Condición mínima en forma estructural**: para una familia `s`, el teorema dimensional
`n`-ario y las Props. 107–108 valen en el subretículo generado por `s` en cuanto este no
contiene rombos. -/
theorem condicion_minima_estructural (s : Set α) :
    DistribEn (generado s) ↔ ¬ TieneRombo (generado s) :=
  distribEn_iff_sin_rombo _

end Resto
