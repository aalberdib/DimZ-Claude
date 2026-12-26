import OrdenFondos.Residuo
import OrdenFondos.Restriccion
import OrdenFondos.Giro

/-!
# El modelo tiene una separación compatible

Sobre cada fondo `o = (g, q)` se elige un punto `x ∈ g` y se trae la separación de `Lin ℚ` por la
inmersión `inm x`. Como (O1) y (O2) son condiciones de un solo fondo, estas elecciones se pegan sin
ninguna condición (`compatible_porFondoS`).
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace OrdenFondos.SinCoh

open Orden OrdenFinal Resto Resto.Valuado Dimz Dimz.Conglomerado Dimz.EstructuraConglomerado
  Hilbert.Puente Dimz.SinEnvolvente Dimz.SinEnvolvente.GeoBloques Dimz.RedGraduada

set_option warn.classDefReducibility false in
attribute [local instance] EstructuraConglomerado.congSetoid

attribute [-instance] Quotient.instLE_mathlib Quotient.instPreorder

variable {Pt : Type*} {L : Local Pt} {hh : ∃ x y z : Pt, x ≠ y ∧ x ≠ z ∧ y ≠ z}

/-- El nivel de `(h, q)`. -/
noncomputable def niv (X : Mod (L.geo hh)) : ℤ := rk X.1.1 + v X.2

theorem niv_eq (X : Mod (L.geo hh)) : δ X = niv X := rfl

theorem niv_mono {X Y : Mod (L.geo hh)} (h : X ≤ Y) : niv X ≤ niv Y :=
  add_le_add (rk_mono h.1) (v_mono h.2)

theorem niv_eq_de {X Y : Mod (L.geo hh)} (h : X ≤ Y) (e : niv X = niv Y) : X = Y := by
  have h1 := rk_mono (show X.1.1 ⊆ Y.1.1 from h.1)
  have h2 := v_mono h.2
  unfold niv at e
  exact Prod.ext (eq_de_rk' h.1 (by omega)) (eq_of_le_v h.2 (by omega))

/-- Subir un nivel en el modelo sube un nivel en `Lin ℚ`. -/
theorem inm_uno {x : Pt} {X Y : Mod (L.geo hh)} (hx : x ∈ X.1.1) (h : X ≤ Y)
    (e : niv Y = niv X + 1) : Pto (inm x X) (inm x Y) := by
  obtain ⟨g, q⟩ := X
  obtain ⟨g', q'⟩ := Y
  have h1 := rk_mono (show g.1 ⊆ g'.1 from h.1)
  have h2 := v_mono (show q ≤ q' from h.2)
  have e' : rk g'.1 + v q' = rk g.1 + v q + 1 := e
  by_cases hr : rk g.1 = rk g'.1
  · have hg : g = g' := eq_de_rk' h.1 hr
    subst hg
    exact pto_lin hx ⟨h.2, by omega⟩
  · have hq : q = q' := eq_of_le_v h.2 (by omega)
    subst hq
    obtain ⟨y, hy, hyg⟩ := existe_fuera (show g ≤ g' from h.1) fun e => hr (by rw [e])
    have : g ⊔ (L.geo hh).pt y = g' := by
      refine eq_de_rk' (sup_le h.1 (pt_le.2 hy)) ?_
      rw [rk_sup_pt hyg]; omega
    rw [← this]
    exact pto_geo hx hyg q

theorem niv_entre {X Y : Mod (L.geo hh)} (h : X ≤ Y) (hlt : niv X < niv Y) :
    ∃ Z, X ≤ Z ∧ Z ≤ Y ∧ niv Z = niv X + 1 := RedGraduada.intermedio X Y h hlt

theorem inm_niv {x : Pt} (n : ℕ) : ∀ {X Y : Mod (L.geo hh)}, x ∈ X.1.1 → X ≤ Y →
    niv Y = niv X + n → v (inm x Y) = v (inm x X) + n := by
  induction n with
  | zero =>
    intro X Y _ h e
    rw [niv_eq_de h (by simpa using e.symm)]; simp
  | succ n ih =>
    intro X Y hx h e
    push_cast at e ⊢
    obtain ⟨Z, h1, h2, h3⟩ := niv_entre h (by omega)
    have := (inm_uno hx h1 h3).2
    rw [ih (h1.1 hx) h2 (by omega), this]; ring

/-- **Toda recta sobre `(g, q)` con tres puntos va a dar a la recta completa de `Lin ℚ`.** -/
theorem inm_llena {x : Pt} {o ℓ : Mod (L.geo hh)} (hx : x ∈ o.1.1) (hℓ : o ≤ ℓ)
    (e : niv ℓ = niv o + 2) {a b c : Mod (L.geo hh)}
    (ha : o ≤ a ∧ a ≤ ℓ ∧ niv a = niv o + 1) (hb : o ≤ b ∧ b ≤ ℓ ∧ niv b = niv o + 1)
    (hc : o ≤ c ∧ c ≤ ℓ ∧ niv c = niv o + 1) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {Y : Sato.Lin ℚ} (hY : Pto (inm x o) Y) (hYℓ : Y ≤ inm x ℓ) :
    ∃ X, o ≤ X ∧ X ≤ ℓ ∧ niv X = niv o + 1 ∧ inm x X = Y := by
  have hxℓ : x ∈ ℓ.1.1 := hℓ.1 hx
  obtain ⟨w, hw, hwo⟩ := OK.rep_exists hY
  obtain ⟨hw1, hw2⟩ := mem_inm.1 (hYℓ hw)
  have r1 := rk_mono (show o.1.1 ⊆ ℓ.1.1 from hℓ.1)
  have r2 := v_mono hℓ.2
  have e' : rk ℓ.1.1 + v ℓ.2 = rk o.1.1 + v o.2 + 2 := e
  have fin : ∀ X : Mod (L.geo hh), o ≤ X → X ≤ ℓ → niv X = niv o + 1 → w ∈ (inm x X).1 →
      ∃ X, o ≤ X ∧ X ≤ ℓ ∧ niv X = niv o + 1 ∧ inm x X = Y := fun X h1 h2 h3 h4 =>
    ⟨X, h1, h2, h3, pto_unico (inm_uno hx h1 h3) hY h4 hw hwo⟩
  by_cases h0 : rk ℓ.1.1 = rk o.1.1
  · -- la recta sube en `Lin ℚ`
    have hg : o.1 = ℓ.1 := eq_de_rk' hℓ.1 h0.symm
    have hw1' : p1 w ∈ L.W x o.1.1 := by rw [hg]; exact hw1
    have hz : p2 w ∉ o.2.1 := fun h => hwo (mem_inm.2 ⟨hw1', h⟩)
    obtain ⟨q', hq', hq'ℓ, hzq⟩ := OK.pto_of_vec hℓ.2 hw2 hz
    refine fin (o.1, q') ⟨le_rfl, hq'.1⟩ ⟨hℓ.1, hq'ℓ⟩ ?_ (mem_inm.2 ⟨hw1', hzq⟩)
    show rk o.1.1 + v q' = rk o.1.1 + v o.2 + 1
    rw [hq'.2]; ring
  by_cases h2 : rk ℓ.1.1 = rk o.1.1 + 2
  · -- la recta sube en la geometría
    have hq : o.2 = ℓ.2 := eq_of_le_v hℓ.2 (by omega)
    have hw2' : p2 w ∈ o.2.1 := by rw [hq]; exact hw2
    have hz : p1 w ∉ L.W x o.1.1 := fun h => hwo (mem_inm.2 ⟨h, hw2'⟩)
    have hz0 : p1 w ≠ 0 := fun h => hz (h ▸ Submodule.zero_mem _)
    obtain ⟨u, hxu, c, hc0, hu⟩ := L.denso x _ hz0
    have huℓ : u ∈ ℓ.1.1 := Local.W_ex ℓ.1 hxℓ hxu (by rw [hu]; exact Submodule.smul_mem _ c hw1)
    have e1 : p1 w = c⁻¹ • L.f x u := by rw [hu, smul_smul, inv_mul_cancel₀ hc0, one_smul]
    have huo : u ∉ o.1.1 := fun h => hz (by
      rw [e1]; exact Submodule.smul_mem _ _ (Local.mem_W h hxu))
    refine fin (o.1 ⊔ (L.geo hh).pt u, o.2) ⟨le_sup_left, le_rfl⟩
      ⟨sup_le hℓ.1 (pt_le.2 huℓ), hℓ.2⟩ ?_ (mem_inm.2 ⟨?_, hw2'⟩)
    · show rk (o.1 ⊔ (L.geo hh).pt u).1 + v o.2 = rk o.1.1 + v o.2 + 1
      rw [rk_sup_pt huo]; ring
    · rw [e1]; exact Submodule.smul_mem _ _ (Local.mem_W (mem_sup_pt o.1 u) hxu)
  · -- recta mixta: solo tiene dos puntos
    exfalso
    have dosp : ∀ X : Mod (L.geo hh), o ≤ X ∧ X ≤ ℓ ∧ niv X = niv o + 1 →
        X = (o.1, ℓ.2) ∨ X = (ℓ.1, o.2) := by
      rintro X ⟨k1, k2, k3⟩
      have k3' : rk X.1.1 + v X.2 = rk o.1.1 + v o.2 + 1 := k3
      have s1 := rk_mono (show o.1.1 ⊆ X.1.1 from k1.1)
      have s2 := rk_mono (show X.1.1 ⊆ ℓ.1.1 from k2.1)
      have s3 := v_mono k1.2
      have s4 := v_mono k2.2
      by_cases hr : rk o.1.1 = rk X.1.1
      · left
        exact Prod.ext (eq_de_rk' k1.1 hr).symm (eq_of_le_v k2.2 (show v X.2 = v ℓ.2 by omega))
      · right
        exact Prod.ext (eq_de_rk' k2.1 (show rk X.1.1 = rk ℓ.1.1 by omega)) (eq_of_le_v k1.2 (by omega)).symm
    rcases dosp a ha with ea | ea <;> rcases dosp b hb with eb | eb <;>
      rcases dosp c hc with ec | ec
    · exact hab (ea.trans eb.symm)
    · exact hab (ea.trans eb.symm)
    · exact hac (ea.trans ec.symm)
    · exact hbc (eb.trans ec.symm)
    · exact hbc (eb.trans ec.symm)
    · exact hac (ea.trans ec.symm)
    · exact hab (ea.trans eb.symm)
    · exact hab (ea.trans eb.symm)

/-! ## Del modelo a su cociente -/

theorem out_eq (X : ClaseO (Mod (L.geo hh))) : (⟦X.out⟧ : ClaseO _) = X := Quotient.out_eq X

theorem mk_le' {A B : Mod (L.geo hh)} : (⟦A⟧ : ClaseO (Mod (L.geo hh))) ≤ ⟦B⟧ ↔ A ≤ B := by
  show A ≤ᵤ B ↔ _
  exact u_iff

theorem out_le {X Y : ClaseO (Mod (L.geo hh))} : X.out ≤ Y.out ↔ X ≤ Y := by
  rw [← mk_le', out_eq, out_eq]

theorem out_niv (X : ClaseO (Mod (L.geo hh))) : niv X.out = Hilbert.EstructuraO.δ X := by
  conv_rhs => rw [← out_eq X]
  rfl

theorem out_mk (A : Mod (L.geo hh)) : (⟦A⟧ : ClaseO (Mod (L.geo hh))).out = A :=
  le_antisymm (mk_le'.1 (out_eq _).le) (mk_le'.1 (out_eq _).ge)

/-- Un punto de la primera componente del fondo. -/
noncomputable def base (o : ClaseO (Mod (L.geo hh))) : Pt := o.out.1.2.1.some

theorem base_mem (o : ClaseO (Mod (L.geo hh))) : base o ∈ o.out.1.1 := o.out.1.2.1.some_mem

theorem out_inj {X Y : ClaseO (Mod (L.geo hh))} (e : X.out = Y.out) : X = Y := by
  rw [← out_eq X, e, out_eq]

/-- Un objeto del modelo, sobre la cota `C`. -/
noncomputable def arr {C : ClaseO (Mod (L.geo hh))} (X : Mod (L.geo hh)) (h : C ≤ ⟦X⟧) : Arriba C := ⟨⟦X⟧, h⟩

theorem arr_out {C : ClaseO (Mod (L.geo hh))} (X : Mod (L.geo hh)) (h : C ≤ ⟦X⟧) :
    (arr X h).1.out = X := out_mk X

theorem v_arr {C : ClaseO (Mod (L.geo hh))} (X : Arriba C) : v X = niv X.1.out := (out_niv X.1).symm

/-- **Sobre cada fondo, el modelo entra en `Lin ℚ`.** -/
theorem es_inm {C : ClaseO (Mod (L.geo hh))} (o : Arriba C) :
    Inm o (fun X : Arriba C => inm (base o.1) X.1.out) := by
  have mem : ∀ X : Arriba C, o ≤ X → base o.1 ∈ X.1.out.1.1 := fun X h =>
    (out_le.2 h).1 (base_mem o.1)
  refine ⟨fun X Y hX hY => ?_, fun X hX => ?_, ?_⟩
  · rw [inm_le (mem Y hY), out_le]; rfl
  · have h := out_le.2 (show o.1 ≤ X.1 from hX)
    have hm := niv_mono h
    have := inm_niv (niv X.1.out - niv o.1.out).toNat (base_mem o.1) h (by omega)
    rw [this, v_arr, v_arr]; omega
  · intro ℓ hℓ a ha b hb c hc hab hac hbc Y hY hYℓ
    have tr : ∀ {X : Arriba C}, X ∈ Ptos o ℓ → o.1.out ≤ X.1.out ∧ X.1.out ≤ ℓ.1.out ∧
        niv X.1.out = niv o.1.out + 1 := fun {X} hX =>
      ⟨out_le.2 hX.1.1, out_le.2 hX.2, by rw [← v_arr, ← v_arr]; exact hX.1.2⟩
    have ne : ∀ {X Y : Arriba C}, X ≠ Y → X.1.out ≠ Y.1.out := fun h e =>
      h (Subtype.ext (out_inj e))
    obtain ⟨X, h1, h2, h3, h4⟩ := inm_llena (base_mem o.1) (out_le.2 hℓ.1)
      (by rw [← v_arr, ← v_arr]; exact hℓ.2) (tr ha) (tr hb) (tr hc) (ne hab) (ne hac) (ne hbc)
      hY hYℓ
    have hoX : o.1 ≤ ⟦X⟧ := by rw [← out_le, out_mk]; exact h1
    have hXℓ : ⟦X⟧ ≤ ℓ.1 := by rw [← out_le, out_mk]; exact h2
    refine ⟨arr X (o.2.trans hoX), ⟨⟨hoX, ?_⟩, hXℓ⟩, ?_⟩
    · rw [v_arr, v_arr, arr_out]; exact h3
    · show inm _ (arr X (o.2.trans hoX)).1.out = _
      rw [arr_out]; exact h4

/-- **El modelo tiene una separación que cumple (O1) y (O2).** -/
theorem hay_compatible : ∃ S : ClaseO (Mod (L.geo hh)) → ClaseO (Mod (L.geo hh)) →
    ClaseO (Mod (L.geo hh)) → ClaseO (Mod (L.geo hh)) → Prop, AxO1S S ∧ AxO2S S :=
  ⟨_, compatible_porFondoS (T := fun o a b c d => OK.linSep (K := ℚ) (inm (base o) a.out)
      (inm (base o) b.out) (inm (base o) c.out) (inm (base o) d.out))
    (fun _ o => (es_inm o).O1 OK.lin_AxO1) (fun _ o => (es_inm o).O2 OK.lin_AxO2)⟩

end OrdenFondos.SinCoh
