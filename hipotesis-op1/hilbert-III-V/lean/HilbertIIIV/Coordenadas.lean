import Orden.Pasch

/-!
# Coordenadas de las ventanas: los pasos de la teoría

Marco de `Orden.Pasch` (retículo valuado de la opción 1: `v` estrictamente monótona y modular, es
decir Ax2–Ax4 leídos sobre un fondo). **Todo vale sobre un fondo `o` de cualquier nivel `v o ∈ ℤ`,
también negativo.** No se agrega ningún axioma.

El teorema clásico de Veblen–Young dice: un espacio proyectivo de dimensión ≥ 3 cuyas rectas tienen
al menos tres puntos es el espacio de subespacios de `Dⁿ` para un anillo de división `D`. Sus
hipótesis son incidencias. Aquí se prueban, dentro de la teoría, las que la ventana debe cumplir:

* `plano_recta_punto`: una recta y un punto fuera de ella generan un plano.
* `veblen`: **axioma de Veblen–Pasch** (si las rectas `ab` y `cd` se cortan, también `ac` y `bd`).
* `desargues_espacial`: **Desargues** para triángulos en planos distintos de un espacio.
* `generada_cociente`, `existe_complemento`, `punto_en`, `generada_sub`: toda subventana
  `[x, y]` de una ventana generada es generada (relativamente complementada). Por eso todas las
  ventanas dentro de una ventana generada comparten el mismo anillo de coordenadas.
-/

set_option linter.unusedSectionVars false

namespace HilbertIIIV

open Resto Resto.Valuado Orden

variable {α : Type*} [Lattice α] [Valuado α]

/-! ## Rectas, puntos y planos -/

/-- Una recta y un punto fuera de ella generan un plano. -/
theorem plano_recta_punto {o ℓ b : α} (hℓ : Rec o ℓ) (hb : Pto o b) (hbℓ : ¬ b ≤ ℓ) :
    Pla o (ℓ ⊔ b) := by
  have hle : o ≤ ℓ ⊓ b := le_inf hℓ.1 hb.1
  have hne : ℓ ⊓ b ≠ b := fun e => hbℓ (e ▸ inf_le_left)
  have h1 := v_lt_of_lt_of_le inf_le_right hne
  have h2 := v_mono hle
  have hm := Valuado.v_mod ℓ b
  rw [hb.2] at h1
  rw [hℓ.2, hb.2] at hm
  exact ⟨hℓ.1.trans le_sup_left, by omega⟩

/-- Dos rectas distintas que se cortan en un punto generan un plano. -/
theorem plano_dos_rectas {o ℓ m : α} (hℓ : Rec o ℓ) (hm : Rec o m) (hc : Pto o (ℓ ⊓ m)) :
    Pla o (ℓ ⊔ m) := by
  have := Valuado.v_mod ℓ m
  rw [hℓ.2, hm.2, hc.2] at this
  exact ⟨hℓ.1.trans le_sup_left, by omega⟩

/-- **Axioma de Veblen–Pasch.** Si las rectas `a ⊔ b` y `c ⊔ d` son distintas y se cortan en un
punto, las rectas `a ⊔ c` y `b ⊔ d` también se cortan en un punto. -/
theorem veblen {o a b c d : α} (ha : Pto o a) (hb : Pto o b) (hc : Pto o c) (hd : Pto o d)
    (hab : a ≠ b) (hcd : c ≠ d) (hac : a ≠ c) (hbd : b ≠ d) (hne : a ⊔ b ≠ c ⊔ d)
    (hcorte : Pto o ((a ⊔ b) ⊓ (c ⊔ d))) : Pto o ((a ⊔ c) ⊓ (b ⊔ d)) := by
  have rab := (pto_inf ha hb hab).2
  have rcd := (pto_inf hc hd hcd).2
  have rac := (pto_inf ha hc hac).2
  have rbd := (pto_inf hb hd hbd).2
  have hπ : Pla o ((a ⊔ b) ⊔ (c ⊔ d)) := plano_dos_rectas rab rcd hcorte
  have hacπ : a ⊔ c ≤ (a ⊔ b) ⊔ (c ⊔ d) :=
    sup_le (le_sup_left.trans le_sup_left) (le_sup_left.trans le_sup_right)
  have hbdπ : b ⊔ d ≤ (a ⊔ b) ⊔ (c ⊔ d) :=
    sup_le (le_sup_right.trans le_sup_left) (le_sup_right.trans le_sup_right)
  have hdist : a ⊔ c ≠ b ⊔ d := by
    intro e
    have h1 : a ⊔ b ≤ a ⊔ c := sup_le le_sup_left (e ▸ le_sup_left)
    have h2 : c ⊔ d ≤ a ⊔ c := sup_le le_sup_right (e ▸ le_sup_right)
    exact hne ((rec_eq rab rac h1).trans (rec_eq rcd rac h2).symm)
  exact corte hπ rac rbd hacπ hbdπ hdist

/-- El corte de dos lados correspondientes de triángulos en perspectiva desde `p`. -/
theorem corte_lados {o p a b a' b' : α} (hp : Pto o p) (ha : Pto o a) (hb : Pto o b)
    (ha' : Pto o a') (hb' : Pto o b') (hpa : p ≠ a) (hbpa : ¬ b ≤ p ⊔ a)
    (haa : a' ≤ p ⊔ a) (hbb : b' ≤ p ⊔ b) (hab : a ≠ b) (hab' : a' ≠ b')
    (hlados : a ⊔ b ≠ a' ⊔ b') : Pto o ((a ⊔ b) ⊓ (a' ⊔ b')) := by
  have rpa := (pto_inf hp ha hpa).2
  have hσ : Pla o ((p ⊔ a) ⊔ b) := plano_recta_punto rpa hb hbpa
  have rab := (pto_inf ha hb hab).2
  have rab' := (pto_inf ha' hb' hab').2
  have h1 : a ⊔ b ≤ (p ⊔ a) ⊔ b := sup_le (le_sup_right.trans le_sup_left) le_sup_right
  have hpb : p ⊔ b ≤ (p ⊔ a) ⊔ b := sup_le (le_sup_left.trans le_sup_left) le_sup_right
  have h2 : a' ⊔ b' ≤ (p ⊔ a) ⊔ b := sup_le (haa.trans le_sup_left) (hbb.trans hpb)
  exact corte hσ rab rab' h1 h2 hlados

/-- Espacio (de dimensión 3) sobre el fondo `o`. -/
def Esp (o X : α) : Prop := o ≤ X ∧ v X = v o + 4

/-- **Desargues espacial.** Dos triángulos `abc`, `a'b'c'` en perspectiva desde `p`, contenidos en
planos distintos `π`, `π'` de un espacio `Ω`: los tres cortes de lados correspondientes son puntos
de una misma recta, `π ⊓ π'`. -/
theorem desargues_espacial {o Ω p a b c a' b' c' : α} (hΩ : Esp o Ω) (hp : Pto o p)
    (ha : Pto o a) (hb : Pto o b) (hc : Pto o c) (ha' : Pto o a') (hb' : Pto o b')
    (hc' : Pto o c')
    (hπ : Pla o (a ⊔ b ⊔ c)) (hπ' : Pla o (a' ⊔ b' ⊔ c')) (hππ : a ⊔ b ⊔ c ≠ a' ⊔ b' ⊔ c')
    (hπΩ : a ⊔ b ⊔ c ≤ Ω) (hπΩ' : a' ⊔ b' ⊔ c' ≤ Ω)
    (hpa : p ≠ a) (hpb : p ≠ b)
    (hbpa : ¬ b ≤ p ⊔ a) (hcpa : ¬ c ≤ p ⊔ a) (hcpb : ¬ c ≤ p ⊔ b)
    (haa : a' ≤ p ⊔ a) (hbb : b' ≤ p ⊔ b) (hcc : c' ≤ p ⊔ c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hab' : a' ≠ b') (hac' : a' ≠ c') (hbc' : b' ≠ c')
    (lab : a ⊔ b ≠ a' ⊔ b') (lac : a ⊔ c ≠ a' ⊔ c') (lbc : b ⊔ c ≠ b' ⊔ c') :
    Rec o ((a ⊔ b ⊔ c) ⊓ (a' ⊔ b' ⊔ c')) ∧
      Pto o ((a ⊔ b) ⊓ (a' ⊔ b')) ∧ Pto o ((a ⊔ c) ⊓ (a' ⊔ c')) ∧
      Pto o ((b ⊔ c) ⊓ (b' ⊔ c')) ∧
      (a ⊔ b) ⊓ (a' ⊔ b') ≤ (a ⊔ b ⊔ c) ⊓ (a' ⊔ b' ⊔ c') ∧
      (a ⊔ c) ⊓ (a' ⊔ c') ≤ (a ⊔ b ⊔ c) ⊓ (a' ⊔ b' ⊔ c') ∧
      (b ⊔ c) ⊓ (b' ⊔ c') ≤ (a ⊔ b ⊔ c) ⊓ (a' ⊔ b' ⊔ c') := by
  set π := a ⊔ b ⊔ c
  set π' := a' ⊔ b' ⊔ c'
  -- la recta común
  have hrec : Rec o (π ⊓ π') := by
    have hne : π ⊔ π' ≠ π := fun e => hππ (pla_eq hπ' hπ (e ▸ le_sup_right)).symm
    have h1 := v_lt_of_lt_of_le le_sup_left hne.symm
    have h2 := v_mono (sup_le hπΩ hπΩ')
    have hm := Valuado.v_mod π π'
    rw [hπ.2, hπ'.2] at hm
    rw [hπ.2] at h1
    rw [hΩ.2] at h2
    exact ⟨le_inf hπ.1 hπ'.1, by omega⟩
  have Xab := corte_lados hp ha hb ha' hb' hpa hbpa haa hbb hab hab' lab
  have Xac := corte_lados hp ha hc ha' hc' hpa hcpa haa hcc hac hac' lac
  have Xbc := corte_lados hp hb hc hb' hc' hpb hcpb hbb hcc hbc hbc' lbc
  have sab : a ⊔ b ≤ π := le_sup_left
  have sac : a ⊔ c ≤ π := sup_le (le_sup_left.trans le_sup_left) le_sup_right
  have sbc : b ⊔ c ≤ π := sup_le (le_sup_right.trans le_sup_left) le_sup_right
  have sab' : a' ⊔ b' ≤ π' := le_sup_left
  have sac' : a' ⊔ c' ≤ π' := sup_le (le_sup_left.trans le_sup_left) le_sup_right
  have sbc' : b' ⊔ c' ≤ π' := sup_le (le_sup_right.trans le_sup_left) le_sup_right
  exact ⟨hrec, Xab, Xac, Xbc,
    le_inf (inf_le_left.trans sab) (inf_le_right.trans sab'),
    le_inf (inf_le_left.trans sac) (inf_le_right.trans sac'),
    le_inf (inf_le_left.trans sbc) (inf_le_right.trans sbc')⟩
where
  pla_eq {o X Y : α} (hX : Pla o X) (hY : Pla o Y) (h : X ≤ Y) : X = Y :=
    eq_of_le_v h (by rw [hX.2, hY.2])

/-! ## Ventanas generadas: todas sus subventanas lo son -/

/-- La ventana `[o, Ω]` es generada por sus puntos. -/
def Generada (o Ω : α) : Prop :=
  ∀ y, o ≤ y → y ≤ Ω → y ≠ Ω → ∃ q, Pto o q ∧ q ≤ Ω ∧ ¬ q ≤ y

/-- Si `q` es un punto sobre `o` que no está debajo de `x ≥ o`, `x ⊔ q` sube un nivel. -/
theorem sube_uno {o x q : α} (hox : o ≤ x) (hq : Pto o q) (hqx : ¬ q ≤ x) :
    v (x ⊔ q) = v x + 1 ∧ v (x ⊓ q) = v o := by
  have hle : o ≤ x ⊓ q := le_inf hox hq.1
  have hne : x ⊓ q ≠ q := fun e => hqx (e ▸ inf_le_left)
  have h1 := v_lt_of_lt_of_le inf_le_right hne
  have h2 := v_mono hle
  have hm := Valuado.v_mod x q
  rw [hq.2] at h1 hm
  constructor <;> omega

/-- **Cocientes.** Si `[o, Ω]` es generada y `o ≤ x ≤ Ω`, la ventana `[x, Ω]` es generada. -/
theorem generada_cociente {o Ω x : α} (hg : Generada o Ω) (hox : o ≤ x) :
    Generada x Ω := by
  intro y hxy hyΩ hne
  obtain ⟨q, hq, hqΩ, hqy⟩ := hg y (hox.trans hxy) hyΩ hne
  have hqx : ¬ q ≤ x := fun h => hqy (h.trans hxy)
  refine ⟨x ⊔ q, ⟨le_sup_left, (sube_uno hox hq hqx).1⟩, sup_le (hxy.trans hyΩ) hqΩ, ?_⟩
  exact fun h => hqy (le_sup_right.trans h)

/-- **Complemento relativo.** En una ventana generada, todo `x` tiene un `c` con
`x ⊔ c = Ω` y `x ⊓ c` en el nivel del fondo (es decir `x ⊓ c = o`). -/
theorem existe_complemento {o Ω x : α} (hg : Generada o Ω) (hox : o ≤ x) (hxΩ : x ≤ Ω) :
    ∃ c, o ≤ c ∧ c ≤ Ω ∧ x ⊔ c = Ω ∧ v (x ⊓ c) = v o := by
  -- inducción sobre la distancia que falta para llegar a `Ω`
  suffices H : ∀ n : ℕ, ∀ c, o ≤ c → c ≤ Ω → v (x ⊓ c) = v o → v Ω - v (x ⊔ c) = n →
      ∃ c', o ≤ c' ∧ c' ≤ Ω ∧ x ⊔ c' = Ω ∧ v (x ⊓ c') = v o by
    refine H (Int.toNat (v Ω - v (x ⊔ o))) o le_rfl (hox.trans hxΩ) ?_ ?_
    · rw [inf_eq_right.mpr hox]
    · have := v_mono (sup_le hxΩ (hox.trans hxΩ)); omega
  intro n
  induction n with
  | zero =>
    intro c hoc hcΩ hv hn
    exact ⟨c, hoc, hcΩ, eq_of_le_v (sup_le hxΩ hcΩ) (by omega), hv⟩
  | succ k ih =>
    intro c hoc hcΩ hv hn
    have hne : x ⊔ c ≠ Ω := fun e => by rw [e] at hn; omega
    obtain ⟨q, hq, hqΩ, hqxc⟩ := hg (x ⊔ c) (hox.trans le_sup_left) (sup_le hxΩ hcΩ) hne
    have hqc : ¬ q ≤ c := fun h => hqxc (h.trans le_sup_right)
    have e1 := (sube_uno (hox.trans le_sup_left) hq hqxc).1
    have e2 := (sube_uno hoc hq hqc).1
    have hassoc : x ⊔ (c ⊔ q) = x ⊔ c ⊔ q := (sup_assoc x c q).symm
    have hm1 := Valuado.v_mod x (c ⊔ q)
    have hm0 := Valuado.v_mod x c
    have hlow : v o ≤ v (x ⊓ (c ⊔ q)) := v_mono (le_inf hox (hoc.trans le_sup_left))
    refine ih (c ⊔ q) (hoc.trans le_sup_left) (sup_le hcΩ hqΩ) ?_ ?_
    · rw [hassoc] at hm1; omega
    · rw [hassoc]; omega

/-- En una ventana generada, todo objeto por encima del fondo contiene un punto. -/
theorem punto_en {o Ω x : α} (hg : Generada o Ω) (hox : o ≤ x) (hxΩ : x ≤ Ω) (hne : x ≠ o) :
    ∃ q, Pto o q ∧ q ≤ x := by
  obtain ⟨c, hoc, hcΩ, hxc, hv⟩ := existe_complemento hg hox hxΩ
  have hcne : c ≠ Ω := by
    intro e
    have hx' : x ⊓ c = x := inf_eq_left.mpr (e ▸ hxΩ)
    rw [hx'] at hv
    exact hne (eq_of_le_v hox hv.symm).symm
  obtain ⟨q, hq, hqΩ, hqc⟩ := hg c hoc hcΩ hcne
  -- `(c ⊔ q) ⊓ x` es un punto
  obtain ⟨e1, -⟩ := sube_uno hoc hq hqc
  have hcqx : x ⊔ (c ⊔ q) = Ω :=
    le_antisymm (sup_le hxΩ (sup_le hcΩ hqΩ)) (hxc ▸ sup_le le_sup_left (le_sup_left.trans le_sup_right))
  have hm := Valuado.v_mod x (c ⊔ q)
  have hm0 := Valuado.v_mod x c
  rw [hcqx] at hm
  rw [hxc] at hm0
  refine ⟨x ⊓ (c ⊔ q), ⟨le_inf hox (hoc.trans le_sup_left), by omega⟩, inf_le_left⟩

/-- **Subventanas.** Si `[o, Ω]` es generada y `o ≤ x ≤ Ω`, la ventana `[o, x]` es generada. -/
theorem generada_sub {o Ω x : α} (hg : Generada o Ω) (hox : o ≤ x) (hxΩ : x ≤ Ω) :
    Generada o x := by
  intro y hoy hyx hne
  obtain ⟨c, hoc, hcΩ, hyc, hv⟩ := existe_complemento hg hoy (hyx.trans hxΩ)
  -- `x ⊓ c` está por encima del fondo y no es el fondo
  have hxc : x ⊔ c = Ω :=
    le_antisymm (sup_le hxΩ hcΩ) (hyc ▸ sup_le (hyx.trans le_sup_left) le_sup_right)
  have hm := Valuado.v_mod x c
  have hm0 := Valuado.v_mod y c
  rw [hxc] at hm
  rw [hyc] at hm0
  have hlt := v_lt_of_lt_of_le hyx hne
  have hxcne : x ⊓ c ≠ o := fun e => by rw [e] at hm; omega
  obtain ⟨q, hq, hqxc⟩ := punto_en hg (le_inf hox hoc) (inf_le_left.trans hxΩ) hxcne
  refine ⟨q, hq, hqxc.trans inf_le_left, fun hqy => ?_⟩
  -- `q ≤ y ⊓ c`, que está en el nivel del fondo
  have hqyc : q ≤ y ⊓ c := le_inf hqy (hqxc.trans inf_le_right)
  have := v_mono hqyc
  rw [hq.2] at this
  omega

/-- **Toda subventana `[x, y]` de una ventana generada es generada.** -/
theorem generada_intervalo {o Ω x y : α} (hg : Generada o Ω) (hox : o ≤ x) (hxy : x ≤ y)
    (hyΩ : y ≤ Ω) : Generada x y :=
  generada_cociente (generada_sub hg (hox.trans hxy) hyΩ) hox

end HilbertIIIV
