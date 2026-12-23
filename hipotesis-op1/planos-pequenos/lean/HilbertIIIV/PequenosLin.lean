import HilbertIIIV.Pequenos
import Dimz.Lineal

/-!
# `Lin K` con `K` cualquier cuerpo, también de 2, 3, 4 o 5 elementos, en todo nivel

`Lin K` (subespacios conmensurables de `ℤ →₀ K`) es un retículo valuado con la dimensión relativa.
Aquí se prueba que **toda** ventana `[o, Ω]` de `Lin K` es generada y tiene tres puntos por recta,
sin condición sobre `K` ni sobre el nivel de `o`. Luego el anillo de coordenadas existe en todo
plano de toda ventana de altura ≥ 4, en niveles positivos y negativos.
-/

namespace HilbertIIIV

open Dimz Dimz.Sato Orden Resto

variable {K : Type*} [Field K]

noncomputable instance valLin : Valuado (Sato.Lin K) where
  v := RedModular.δr
  v_lt := fun {A B} h => RedModular.mono A B h
  v_mod := RedModular.modular

theorem v_lin (A : Sato.Lin K) : Valuado.v A = dimRel A.1 := rfl

/-- Toda ventana de `Lin K` es generada. -/
theorem lin_generada (o Ω : Sato.Lin K) : Generada o Ω := by
  intro y hoy hyΩ hne
  obtain ⟨a, b, -, hvo, hvy, hvΩ⟩ := ventana3 o.2 y.2 Ω.2
  have hn : ¬ Ω.1 ≤ y.1 := fun h => hne (Subtype.ext (le_antisymm hyΩ h))
  obtain ⟨x, hxΩ, hx, hxy⟩ := elige hvy hvΩ hn
  have hxo : x ∉ o.1 := fun h => hxy (hoy h)
  exact ⟨o.mas hvo hx hxo, ⟨o.le_mas hvo hx hxo, o.mas_dim hvo hx hxo⟩,
    o.mas_le Ω hvo hx hxo (hoy.trans hyΩ) hxΩ, fun h => hxy (h (o.mem_mas hvo hx hxo))⟩

/-- Toda recta de `Lin K` tiene tres puntos: con `⟨x⟩` y `⟨y⟩` está `⟨x + y⟩`. -/
theorem lin_tresPuntos (o Ω : Sato.Lin K) : TresPuntos o Ω := by
  intro A B hA hB _ _ hAB
  obtain ⟨a, b, -, hvo, hvA, hvB⟩ := ventana3 o.2 A.2 B.2
  have n1 : ¬ A.1 ≤ B.1 := fun h => hAB (pto_eq hA hB h)
  have n2 : ¬ B.1 ≤ A.1 := fun h => hAB (pto_eq hB hA h).symm
  obtain ⟨x, hxA, hx, hxB⟩ := elige hvB hvA n1
  obtain ⟨y, hyB, hy, hyA⟩ := elige hvA hvB n2
  have hs : x + y ∈ Wd K a b := Submodule.add_mem _ hx hy
  have sA : x + y ∉ A.1 := fun h => hyA ((Submodule.add_mem_iff_right _ hxA).1 h)
  have sB : x + y ∉ B.1 := fun h => hxB ((Submodule.add_mem_iff_left _ hyB).1 h)
  have so : x + y ∉ o.1 := fun h => sA (hA.1 h)
  have hm := o.mem_mas hvo hs so
  refine ⟨o.mas hvo hs so, ⟨o.le_mas hvo hs so, o.mas_dim hvo hs so⟩, ?_, fun e => sA (e ▸ hm),
    fun e => sB (e ▸ hm)⟩
  exact o.mas_le (A ⊔ B) hvo hs so (hA.1.trans le_sup_left)
    (Submodule.add_mem _ ((le_sup_left : A ≤ A ⊔ B) hxA) ((le_sup_right : B ≤ A ⊔ B) hyB))

/-- **Todo `Lin K`, todo nivel, todo plano**: cada recta afín de un plano `π` sobre un fondo `o`
es un anillo de división. Sin hipótesis sobre `K`: vale con 2, 3, 4 o 5 elementos. -/
theorem lin_anillo {o π h O E : Sato.Lin K} (hπ : Pla o π) (hh : Rec o h) (hhπ : h ≤ π)
    (C : Carta.Coord o π h O E) : EsAnillo o π h O E := by
  -- un espacio sobre `π`: siempre se puede subir un nivel
  obtain ⟨Ω, hπΩ, hΩ, -⟩ := RedModular.fuera π π le_rfl
  refine anillo_en_ventana_tres (lin_generada o Ω) (lin_tresPuntos o Ω) ?_ hπ hπΩ hh hhπ C
  have h1 : Valuado.v Ω = Valuado.v π + 1 := hΩ
  have h2 := hπ.2
  omega

/-! ## El orden del plano es `|K|` -/

/-- Un punto sobre `o` es `o + ⟨x⟩` para cualquier vector suyo fuera de `o`. -/
theorem pto_val {o a : Sato.Lin K} (ha : Pto o a) {x : ℤ →₀ K} (hx : x ∈ a.1) (hxo : x ∉ o.1) :
    a.1 = o.1 ⊔ K ∙ x := by
  obtain ⟨p, q, -, hvo, hva⟩ := ventana2 o.2 a.2
  have hle : o.1 ⊔ K ∙ x ≤ a.1 := sup_le ha.1 ((Submodule.span_singleton_le_iff_mem _ _).2 hx)
  -- por el grado no cabe otro vector
  by_contra hne
  have hn : ¬ a.1 ≤ o.1 ⊔ K ∙ x := fun h => hne (le_antisymm h hle)
  obtain ⟨y, hy, hyW, hyo⟩ := elige hvo hva (fun h => hxo (h hx))
  let b : Sato.Lin K := o.mas hvo hyW hyo
  have hb : Pto o b := ⟨o.le_mas hvo hyW hyo, o.mas_dim hvo hyW hyo⟩
  have hab : b = a := pto_eq hb ha (o.mas_le a hvo hyW hyo ha.1 hy)
  have hval : a.1 = o.1 ⊔ K ∙ y := by rw [← hab]; rfl
  have hx' : x ∈ o.1 ⊔ K ∙ y := hval ▸ hx
  obtain ⟨s, hs, z, hz, hsz⟩ := Submodule.mem_sup.1 hx'
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
  have hc : c ≠ 0 := by
    rintro rfl
    apply hxo; rw [← hsz, zero_smul, add_zero]; exact hs
  apply hn
  rw [hval]
  refine sup_le le_sup_left ((Submodule.span_singleton_le_iff_mem _ _).2 ?_)
  have e : y = c⁻¹ • (x - s) := by
    rw [← hsz, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hc, one_smul]
  rw [e]
  exact Submodule.smul_mem _ _ (Submodule.sub_mem _
    (Submodule.mem_sup_right (Submodule.mem_span_singleton_self x)) (Submodule.mem_sup_left hs))

theorem pto_vector {o a : Sato.Lin K} (ha : Pto o a) : ∃ x ∈ a.1, x ∉ o.1 := by
  by_contra hc
  push Not at hc
  have : a ≤ o := fun x hx => hc x hx
  have h1 := Valuado.v_mono this
  have h2 := ha.2
  omega

/-- El punto `o + ⟨x⟩`, para `x` en un objeto `Ω ≥ o` y fuera de `o`. -/
theorem pto_de {o Ω : Sato.Lin K} (hoΩ : o ≤ Ω) {x : ℤ →₀ K} (hx : x ∈ Ω.1) (hxo : x ∉ o.1) :
    ∃ a : Sato.Lin K, Pto o a ∧ a ≤ Ω ∧ x ∈ a.1 := by
  obtain ⟨p, q, -, hvo, hvΩ⟩ := ventana2 o.2 Ω.2
  -- `x = s + w` con `s` en la cola y `w` en la ventana
  have hx' := hx
  rw [← decomp hvΩ] at hx'
  obtain ⟨s, hs, w, hw, hsw⟩ := Submodule.mem_sup.1 hx'
  have hso : s ∈ o.1 := hvo.2.1 hs
  have hwo : w ∉ o.1 := fun h => hxo (hsw ▸ Submodule.add_mem _ hso h)
  refine ⟨o.mas hvo hw.2 hwo, ⟨o.le_mas hvo hw.2 hwo, o.mas_dim hvo hw.2 hwo⟩,
    o.mas_le Ω hvo hw.2 hwo hoΩ hw.1, ?_⟩
  rw [← hsw]
  exact Submodule.add_mem _ (o.le_mas hvo hw.2 hwo hso) (o.mem_mas hvo hw.2 hwo)

/-- **El orden del plano es `|K|`**: cada recta afín de `Lin K` tiene tantos puntos afines como
elementos tiene `K`, en todo nivel. Con `|K| = 2, 3, 4, 5` son los planos pequeños. -/
theorem lin_card {o π h O E : Sato.Lin K} (hπ : Pla o π) (hh : Rec o h) (hhπ : h ≤ π)
    (C : Carta.Coord o π h O E) : Nat.card (Carta.Lin o π h O E) = Nat.card K := by
  obtain ⟨rL, hLπ, hLh, hd, -, -⟩ := recta_afin hπ hh hhπ C.hO C.hE C.hOE
  set d := (O ⊔ E) ⊓ h with hddef
  have hdh : d ≤ h := inf_le_right
  have hOd : O ≠ d := fun e => C.hO.2.2 (e ▸ hdh)
  have eL : O ⊔ d = O ⊔ E := sup_eq_rec rL C.hO.1 hd le_sup_left inf_le_left hOd
  obtain ⟨x, hx, hxo⟩ := pto_vector C.hO.1
  obtain ⟨z, hz, hzo⟩ := pto_vector hd
  have hxd : x ∉ d.1 := fun hh' => hOd (pto_eq C.hO.1 hd (by
    show O.1 ≤ d.1
    rw [pto_val C.hO.1 hx hxo]
    exact sup_le hd.1 ((Submodule.span_singleton_le_iff_mem _ _).2 hh')))
  have hxL : x ∈ (O ⊔ E).1 := (le_sup_left : O ≤ O ⊔ E) hx
  have hzL : z ∈ (O ⊔ E).1 := (inf_le_left : d ≤ O ⊔ E) hz
  have nd (k : K) : x + k • z ∉ d.1 := fun h' =>
    hxd ((Submodule.add_mem_iff_left _ (Submodule.smul_mem _ k hz)).1 h')
  have hmem (k : K) : x + k • z ∈ (O ⊔ E).1 :=
    Submodule.add_mem _ hxL (Submodule.smul_mem _ k hzL)
  have ex (k : K) := pto_de rL.1 (hmem k) (fun h' => nd k (hd.1 h'))
  choose f hf hfL hfx using ex
  have hfh (k : K) : ¬ f k ≤ h := by
    intro h'
    have : f k = d := pto_eq (hf k) hd (le_inf (hfL k) h')
    exact nd k (this ▸ hfx k)
  let F : K → Carta.Lin o π h O E := fun k => ⟨f k, ⟨hf k, (hfL k).trans hLπ, hfh k⟩, hfL k⟩
  refine (Nat.card_congr (Equiv.ofBijective F ⟨?_, ?_⟩)).symm
  · intro k k' e
    have e' : f k = f k' := congrArg Subtype.val e
    by_contra hk
    have h1 : (k - k') • z ∈ (f k).1 := by
      have := Submodule.sub_mem _ (hfx k) (e' ▸ hfx k')
      rwa [add_sub_add_left_eq_sub, ← sub_smul] at this
    have h2 : z ∈ (f k).1 := by
      have := Submodule.smul_mem _ (k - k')⁻¹ h1
      rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.2 hk), one_smul] at this
    have h3 : d ≤ f k := by
      show d.1 ≤ (f k).1
      rw [pto_val hd hz hzo]
      exact sup_le (hf k).1 ((Submodule.span_singleton_le_iff_mem _ _).2 h2)
    exact nd k ((pto_eq hd (hf k) h3) ▸ hfx k)
  · rintro ⟨a, ha, haL⟩
    obtain ⟨w, hw, hwo⟩ := pto_vector ha.1
    have hwL : w ∈ (O ⊔ d).1 := by rw [eL]; exact haL hw
    obtain ⟨u, hu, y, hy, huy⟩ := Submodule.mem_sup.1 (show w ∈ O.1 ⊔ d.1 from hwL)
    rw [pto_val C.hO.1 hx hxo] at hu
    obtain ⟨s, hs, t, ht, rfl⟩ := Submodule.mem_sup.1 hu
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 ht
    rw [pto_val hd hz hzo] at hy
    obtain ⟨s', hs', t', ht', rfl⟩ := Submodule.mem_sup.1 hy
    obtain ⟨c', rfl⟩ := Submodule.mem_span_singleton.1 ht'
    have hc : c ≠ 0 := by
      rintro rfl
      have hwd : w ∈ d.1 := by
        rw [← huy, zero_smul, add_zero]
        exact Submodule.add_mem _ (hd.1 hs)
          (Submodule.add_mem _ (hd.1 hs') (Submodule.smul_mem _ _ hz))
      have : a ≤ d := by
        show a.1 ≤ d.1
        rw [pto_val ha.1 hw hwo]
        exact sup_le hd.1 ((Submodule.span_singleton_le_iff_mem _ _).2 hwd)
      exact ha.2.2 (this.trans hdh)
    refine ⟨c⁻¹ * c', Subtype.ext ?_⟩
    show f (c⁻¹ * c') = a
    refine pto_eq (hf _) ha.1 ?_
    show (f (c⁻¹ * c')).1 ≤ a.1
    rw [pto_val (hf _) (hfx _) (fun h' => nd _ (hd.1 h'))]
    refine sup_le ha.1.1 ((Submodule.span_singleton_le_iff_mem _ _).2 ?_)
    have e : x + (c⁻¹ * c') • z = c⁻¹ • (w - (s + s')) := by
      have : w - (s + s') = c • x + c' • z := by rw [← huy]; abel
      rw [this, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hc, one_smul]
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _ hw (ha.1.1 (Submodule.add_mem _ hs hs')))

/-- **Hay planos de cada orden pequeño en cada nivel.** Para todo cuerpo `K` y todo `n : ℤ` hay
en `Lin K` un fondo `o` de nivel `n`, un plano `π`, una recta impropia `h` y una recta afín `OE`
con exactamente `|K|` puntos afines, que es un anillo de división. -/
theorem planos_en_todo_nivel (K : Type*) [Field K] (n : ℤ) :
    ∃ o π h O E : Sato.Lin K, Valuado.v o = n ∧ Pla o π ∧ Rec o h ∧ h ≤ π ∧
      Carta.Coord o π h O E ∧ Nat.card (Carta.Lin o π h O E) = Nat.card K ∧
      EsAnillo o π h O E := by
  -- fondo de nivel `n` y plano encima
  have sube (A : Sato.Lin K) : ∃ B, A ≤ B ∧ Valuado.v B = Valuado.v A + 1 := by
    obtain ⟨B, h1, h2, -⟩ := RedModular.fuera A A le_rfl
    exact ⟨B, h1, h2⟩
  have niv : ∃ o : Sato.Lin K, Valuado.v o = n := by
    have up : ∀ m : ℕ, ∀ A : Sato.Lin K, ∃ B : Sato.Lin K, Valuado.v B = Valuado.v A + m := by
      intro m A
      induction m with
      | zero => exact ⟨A, by simp⟩
      | succ m ih =>
        obtain ⟨B, hB⟩ := ih
        obtain ⟨D, -, hD⟩ := sube B
        exact ⟨D, by rw [hD, hB]; push_cast; ring⟩
    have dn : ∀ m : ℕ, ∀ A : Sato.Lin K, ∃ B : Sato.Lin K, Valuado.v B = Valuado.v A - m := by
      intro m A
      induction m with
      | zero => exact ⟨A, by simp⟩
      | succ m ih =>
        obtain ⟨B, hB⟩ := ih
        obtain ⟨D, -, hD⟩ := RedModular.abajo B
        exact ⟨D, by
          have hD' : Valuado.v D = Valuado.v B - 1 := hD
          rw [hD', hB]; push_cast; ring⟩
    obtain ⟨A⟩ := RedModular.no_vacio (P := Sato.Lin K)
    rcases le_total (Valuado.v A) n with hle | hle
    · obtain ⟨B, hB⟩ := up (n - Valuado.v A).toNat A
      exact ⟨B, by omega⟩
    · obtain ⟨B, hB⟩ := dn (Valuado.v A - n).toNat A
      exact ⟨B, by omega⟩
  obtain ⟨o, ho⟩ := niv
  obtain ⟨p, op, hp⟩ := sube o
  obtain ⟨h, ph, hh⟩ := sube p
  obtain ⟨π, hπ, hπv⟩ := sube h
  have oh : o ≤ h := op.trans ph
  have Pπ : Pla o π := ⟨oh.trans hπ, by omega⟩
  have Rh : Rec o h := ⟨oh, by omega⟩
  -- `O` fuera de `h`; `E` el tercer punto de la recta `O ⊔ p`
  obtain ⟨O, hO, hOπ, hOh⟩ := lin_generada o π h oh hπ (fun e => by rw [e] at hπv; omega)
  have hP : Pto o p := ⟨op, hp⟩
  have hOp : O ≠ p := fun e => hOh (e ▸ ph)
  obtain ⟨E, hE, hEl, hEO, hEp⟩ := lin_tresPuntos o π O p hO hP hOπ (ph.trans hπ) hOp
  have hOa : Afin o π h O := ⟨hO, hOπ, hOh⟩
  have hEh : ¬ E ≤ h := by
    intro hh'
    have r := (pto_inf hO hP hOp).2
    have e : E ⊔ p = O ⊔ p := sup_eq_rec r hE hP hEl le_sup_right hEp
    exact hOh ((le_sup_left.trans e.ge).trans (sup_le hh' ph))
  have C : Carta.Coord o π h O E :=
    ⟨hOa, ⟨hE, hEl.trans (sup_le hOπ (ph.trans hπ)), hEh⟩, Ne.symm hEO⟩
  exact ⟨o, π, h, O, E, ho, Pπ, Rh, hπ, C, lin_card Pπ Rh hπ C, lin_anillo Pπ Rh hπ C⟩

end HilbertIIIV
