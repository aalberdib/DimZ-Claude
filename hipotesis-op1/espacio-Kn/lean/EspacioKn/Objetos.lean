import EspacioKn.Modulo

/-!
# Los objetos de la ventana son los subespacios afines

`S : EspAf o Ω I` y `C : Coord o Ω I O E`; `K = Kc S C`, `V = Vc S C`. Todo sobre un fondo de
**cualquier nivel**.

* `subesp y`: los puntos afines de `y`, un subespacio afín de `V`.
* `isoAfin`: `y ↦ subesp y` es un isomorfismo de orden entre los objetos de la ventana que no
  están en `I` y los subespacios afines no vacíos.
* `dim_subesp`: la dimensión de `subesp y` es `v y − v o − 1`; en particular `dim V = v Ω − v o − 1`.
* `isoDirec`: los objetos de `[o, I]` son los subespacios vectoriales (las direcciones).
* `isoTotal`: la ventana completa `[o, Ω]` es el retículo de subespacios de `K × V`.

No se agrega ningún axioma.
-/

set_option linter.unusedSectionVars false

namespace HilbertIIIV

open Resto Resto.Valuado Orden

variable {α : Type*} [Lattice α] [Valuado α]

namespace EspAf

variable {o Ω I O E : α}

/-! ## Un objeto que no está en `I` está generado por sus puntos afines -/

theorem hay_afin (S : EspAf o Ω I) {y : α} (hoy : o ≤ y) (hy : y ≤ Ω) (hyI : ¬ y ≤ I) :
    ∃ P, Afin o Ω I P ∧ P ≤ y := by
  obtain ⟨q, hq, hqy, hn⟩ := generada_sub S.gen hoy hy (y ⊓ I) (le_inf hoy S.oI) inf_le_left
    (fun e => hyI (inf_eq_left.1 e))
  exact ⟨q, ⟨hq, hqy.trans hy, fun h => hn (le_inf hqy h)⟩, hqy⟩

/-- Tercer punto afín: en la recta de un punto afín `P` y uno impropio `q`. -/
theorem tercero (S : EspAf o Ω I) {P q : α} (hP : Afin o Ω I P) (hq : Pto o q) (hqI : q ≤ I) :
    ∃ B, Afin o Ω I B ∧ B ≤ P ⊔ q ∧ B ≠ P ∧ P ⊔ B = P ⊔ q := by
  have hPq : P ≠ q := fun e => hP.2.2 (e ▸ hqI)
  have r := (pto_inf hP.1 hq hPq).2
  obtain ⟨c, hc, hcl, hcP, hcq⟩ := S.tres P q hP.1 hq hP.2.1 (hqI.trans S.hI) hPq
  refine ⟨c, ⟨hc, hcl.trans (sup_le hP.2.1 (hqI.trans S.hI)), fun h => ?_⟩, hcl, hcP,
    sup_eq_rec r hP.1 hc le_sup_left hcl (Ne.symm hcP)⟩
  exact hP.2.2 (le_sup_left.trans ((sup_eq_rec r hc hq hcl le_sup_right hcq).ge.trans
    (sup_le h hqI)))

theorem genera (S : EspAf o Ω I) {y z : α} (hoy : o ≤ y) (hy : y ≤ Ω) (hyI : ¬ y ≤ I)
    (h : ∀ P, Afin o Ω I P → P ≤ y → P ≤ z) : y ≤ z := by
  obtain ⟨P, hP, hPy⟩ := S.hay_afin hoy hy hyI
  have hPz := h P hP hPy
  by_contra hn
  obtain ⟨q, hq, hqy, hqn⟩ := generada_sub S.gen hoy hy (y ⊓ z)
    (hP.1.1.trans (le_inf hPy hPz)) inf_le_left (fun e => hn (inf_eq_left.1 e))
  have hqz : ¬ q ≤ z := fun h => hqn (le_inf hqy h)
  by_cases hqI : q ≤ I
  · obtain ⟨B, hB, hBl, -, e⟩ := S.tercero hP hq hqI
    have hBz := h B hB (hBl.trans (sup_le hPy hqy))
    exact hqz ((le_sup_right.trans e.ge).trans (sup_le hPz hBz))
  · exact hqz (h q ⟨hq, hqy.trans hy, hqI⟩ hqy)

/-! ## El subespacio afín de un objeto -/

variable (S : EspAf o Ω I) (C : Carta.Coord o Ω I O E)

/-- Los puntos afines de `y`, como subespacio afín de `V`. -/
def subesp (y : α) : AffineSubspace (Kc S C) (Vc S C) where
  carrier := {P | P.1 ≤ y}
  smul_vsub_vadd_mem' c p₁ p₂ p₃ h₁ h₂ h₃ := by
    show (c • (p₁ - p₂) + p₃).1 ≤ y
    by_cases h : p₂ = p₁
    · subst h; rw [sub_self, smul_zero, zero_add]; exact h₃
    have hZ : (p₂ + c • (p₁ - p₂)).1 ≤ y :=
      ((rectasE h).2 ⟨c, rfl⟩).trans (sup_le h₂ h₁)
    have := traslado (S := S) (C := C) h₂ hZ h₃
    rwa [add_sub_cancel_left] at this

variable {S C}

theorem mem_subesp {y : α} {P : Vc S C} : P ∈ S.subesp C y ↔ P.1 ≤ y := Iff.rfl

theorem subesp_le {y z : α} (hoy : o ≤ y) (hy : y ≤ Ω) (hyI : ¬ y ≤ I) :
    S.subesp C y ≤ S.subesp C z ↔ y ≤ z := by
  constructor
  · intro h
    exact S.genera hoy hy hyI fun P hP hPy => h (show (⟨P, hP⟩ : Vc S C) ∈ S.subesp C y from hPy)
  · intro h P hP; exact le_trans hP h

/-- Si `Q − Z` y `B − A` tienen la misma dirección, son proporcionales. -/
theorem proporcional {A B Q Z : Vc S C} (hAB : A ≠ B) (hQZ : Q ≠ Z)
    (h : (Q.1 ⊔ Z.1) ⊓ I = (A.1 ⊔ B.1) ⊓ I) : ∃ a : Kc S C, a • (B - A) = Z - Q := by
  obtain ⟨n1, d1⟩ := dir_resta hAB
  obtain ⟨n2, d2⟩ := dir_resta hQZ
  rw [h, ← d1] at d2
  exact (linea_OE (fun e => hAB (sub_eq_zero.1 e).symm)).1
    ((S.en_dir C.hO (Z - Q).2 n2 d2).trans (S.linea_dir C.hO (B - A).2 n1).le)

/-- Los puntos afines de `y ⊔ Q` están en todo subespacio afín que contenga a `y` y a `Q`. -/
theorem une {y : α} {Q Z : Vc S C} (hoy : o ≤ y) (hy : y ≤ Ω) (hyI : ¬ y ≤ I) (hQ : ¬ Q.1 ≤ y)
    (hZ : Z.1 ≤ y ⊔ Q.1) {W : AffineSubspace (Kc S C) (Vc S C)} (hW : S.subesp C y ≤ W)
    (hQW : Q ∈ W) : Z ∈ W := by
  by_cases hZQ : Q = Z
  · exact hZQ ▸ hQW
  by_cases hZy : Z.1 ≤ y
  · exact hW hZy
  have hQZ : Q.1 ≠ Z.1 := fun e => hZQ (Subtype.ext e)
  have r := (pto_inf Q.2.1 Z.2.1 hQZ).2
  -- la recta `QZ` corta a `y` en un punto `M`
  have hM : Pto o ((Q.1 ⊔ Z.1) ⊓ y) := by
    have h1 := (sube_uno hoy Q.2.1 hQ).1
    have h2 := Valuado.v_mod (Q.1 ⊔ Z.1) y
    have h3 : Q.1 ⊔ Z.1 ⊔ y = y ⊔ Q.1 :=
      le_antisymm (sup_le (sup_le le_sup_right hZ) le_sup_left)
        (sup_le le_sup_right (le_sup_left.trans le_sup_left))
    have h4 := r.2
    rw [h3] at h2
    exact ⟨le_inf r.1 hoy, by omega⟩
  set M := (Q.1 ⊔ Z.1) ⊓ y with hMd
  have hMl : M ≤ Q.1 ⊔ Z.1 := inf_le_left
  have hMy : M ≤ y := inf_le_right
  by_cases hMI : M ≤ I
  · obtain ⟨A, hA, hAy⟩ := S.hay_afin hoy hy hyI
    obtain ⟨B, hB, hBl, hBA, e⟩ := S.tercero hA hM hMI
    let A' : Vc S C := ⟨A, hA⟩
    let B' : Vc S C := ⟨B, hB⟩
    have hAB : A' ≠ B' := fun h => hBA (congrArg Subtype.val h).symm
    have d1 : M = (A ⊔ B) ⊓ I :=
      pto_eq hM (S.dir hA hB (Ne.symm hBA)) (le_inf (le_sup_right.trans e.ge) hMI)
    have d2 : M = (Q.1 ⊔ Z.1) ⊓ I := pto_eq hM (S.dir Q.2 Z.2 hQZ) (le_inf hMl hMI)
    obtain ⟨a, ha⟩ := proporcional (S := S) (C := C) hAB hZQ (d2.symm.trans d1)
    have h1 := W.smul_vsub_vadd_mem a (hW (show B' ∈ S.subesp C y from
      hBl.trans (sup_le hAy hMy))) (hW (show A' ∈ S.subesp C y from hAy)) hQW
    have h2 : a • (B' - A') + Q = Z := by rw [ha, sub_add_cancel]
    exact h2 ▸ h1
  · let M' : Vc S C := ⟨M, hM, hMy.trans hy, hMI⟩
    have hQM : Q ≠ M' := fun h => hQ ((congrArg Subtype.val h).le.trans hMy)
    have hQM' : Q.1 ≠ M := fun h => hQ (h.le.trans hMy)
    have e : Q.1 ⊔ M = Q.1 ⊔ Z.1 := sup_eq_rec r Q.2.1 hM le_sup_left hMl hQM'
    obtain ⟨a, ha⟩ := (rectasE (S := S) (C := C) (Z := Z) hQM).1 (le_sup_right.trans e.ge)
    have h1 := W.smul_vsub_vadd_mem a (hW (show M' ∈ S.subesp C y from hMy)) hQW hQW
    have h2 : a • (M' - Q) + Q = Z := by rw [ha, add_comm]
    exact h2 ▸ h1

theorem subesp_sup {y : α} {Q : Vc S C} (hoy : o ≤ y) (hy : y ≤ Ω) (hyI : ¬ y ≤ I)
    (hQ : ¬ Q.1 ≤ y) :
    S.subesp C (y ⊔ Q.1) = affineSpan (Kc S C) (insert Q (S.subesp C y : Set (Vc S C))) := by
  apply le_antisymm
  · intro Z hZ
    exact une hoy hy hyI hQ hZ
      (fun P hP => subset_affineSpan _ _ (Set.mem_insert_of_mem _ hP))
      (subset_affineSpan _ _ (Set.mem_insert _ _))
  · rw [affineSpan_le]
    intro P hP
    rcases hP with rfl | hP
    · exact (le_sup_right : P.1 ≤ y ⊔ P.1)
    · exact le_trans (show P.1 ≤ y from hP) le_sup_left

/-- **Todo subespacio afín no vacío es el de un objeto.** -/
theorem subesp_sobre {W : AffineSubspace (Kc S C) (Vc S C)} (hW : (W : Set (Vc S C)).Nonempty) :
    ∃ y, o ≤ y ∧ y ≤ Ω ∧ ¬ y ≤ I ∧ S.subesp C y = W := by
  suffices H : ∀ (n : ℕ) (y : α), o ≤ y → y ≤ Ω → ¬ y ≤ I → S.subesp C y ≤ W →
      v Ω - v y = n → ∃ y, o ≤ y ∧ y ≤ Ω ∧ ¬ y ≤ I ∧ S.subesp C y = W by
    obtain ⟨P, hP⟩ := hW
    refine H (v Ω - v P.1).toNat P.1 P.2.1.1 P.2.2.1 P.2.2.2 ?_ ?_
    · intro Z hZ
      have : Z = P := Subtype.ext (pto_eq Z.2.1 P.2.1 hZ)
      exact this ▸ hP
    · have := v_mono P.2.2.1; omega
  intro n
  induction n with
  | zero =>
    intro y hoy hy hyI hle hn
    have e : y = Ω := eq_of_le_v hy (by omega)
    exact ⟨y, hoy, hy, hyI, le_antisymm hle fun P _ => by rw [mem_subesp, e]; exact P.2.2.1⟩
  | succ n ih =>
    intro y hoy hy hyI hle hn
    by_cases heq : W ≤ S.subesp C y
    · exact ⟨y, hoy, hy, hyI, le_antisymm hle heq⟩
    obtain ⟨Q, hQW, hQ⟩ := not_le_iff_exists_mem_notMem.1 heq
    have hQ' : ¬ Q.1 ≤ y := hQ
    have := (sube_uno hoy Q.2.1 hQ').1
    push_cast at hn
    exact ih (y ⊔ Q.1) (hoy.trans le_sup_left) (sup_le hy Q.2.2.1)
      (fun h => hyI (le_sup_left.trans h)) (fun Z hZ => une hoy hy hyI hQ' hZ hle hQW) (by omega)

/-! ## El isomorfismo de orden -/

variable (o Ω I) in
/-- Los objetos de la ventana `[o, Ω]` que no están en el hiperplano impropio `I`. -/
def Obj : Type _ := {y : α // o ≤ y ∧ y ≤ Ω ∧ ¬ y ≤ I}

instance : PartialOrder (Obj o Ω I) := inferInstanceAs (PartialOrder {y : α // o ≤ y ∧ y ≤ Ω ∧ ¬ y ≤ I})

variable (S C) in
/-- **Los objetos de la ventana fuera de `I` son los subespacios afines no vacíos de `V`.** -/
noncomputable def isoAfin :
    Obj o Ω I ≃o {W : AffineSubspace (Kc S C) (Vc S C) // (W : Set (Vc S C)).Nonempty} :=
  RelIso.ofSurjective
    (OrderEmbedding.ofMapLEIff
      (fun y => ⟨S.subesp C y.1, by
        obtain ⟨P, hP, hPy⟩ := S.hay_afin y.2.1 y.2.2.1 y.2.2.2
        exact ⟨⟨P, hP⟩, hPy⟩⟩)
      (fun y z => subesp_le y.2.1 y.2.2.1 y.2.2.2))
    (fun W => by
      obtain ⟨y, h1, h2, h3, h4⟩ := subesp_sobre W.2
      exact ⟨⟨y, h1, h2, h3⟩, Subtype.ext h4⟩)

theorem mem_isoAfin (y : Obj o Ω I) (P : Vc S C) : P ∈ (S.isoAfin C y).1 ↔ P.1 ≤ y.1 := Iff.rfl

/-! ## Dimensión -/

theorem crece_gen {Ω : α} (hg : Generada o Ω) {z : ℤ} (hz : z ≤ v Ω) :
    ∀ (n : ℕ) (y : α), o ≤ y → y ≤ Ω → v y + n = z → ∃ w, y ≤ w ∧ w ≤ Ω ∧ v w = z := by
  intro n
  induction n with
  | zero => intro w _ hy h; exact ⟨w, le_rfl, hy, by simpa using h⟩
  | succ n ih =>
    intro y hoy hy h
    push_cast at h
    have hne : y ≠ Ω := fun e => by rw [e] at h; omega
    obtain ⟨q, hq, hqΩ, hqy⟩ := hg y hoy hy hne
    have := (sube_uno hoy hq hqy).1
    obtain ⟨w, h1, h2, h3⟩ := ih (y ⊔ q) (hoy.trans le_sup_left) (sup_le hy hqΩ) (by omega)
    exact ⟨w, le_sup_left.trans h1, h2, h3⟩

open Module in
/-- **Dimensión y nivel**: `dim (subesp y) = v y − v o − 1`. -/
theorem dim_subesp : ∀ (n : ℕ) {y : α}, o ≤ y → y ≤ Ω → ¬ y ≤ I → v y = v o + 1 + n →
    FiniteDimensional (Kc S C) (S.subesp C y).direction ∧
      finrank (Kc S C) (S.subesp C y).direction = n := by
  intro n
  induction n with
  | zero =>
    intro y hoy hy hyI hn
    have hyp : Pto o y := ⟨hoy, by simpa using hn⟩
    have e : (S.subesp C y).direction = ⊥ := by
      rw [eq_bot_iff]
      intro w hw
      let P : Vc S C := ⟨y, hyp, hy, hyI⟩
      have hP : P ∈ S.subesp C y := le_refl y
      obtain ⟨Q, hQ, rfl⟩ := (AffineSubspace.mem_direction_iff_eq_vsub_right hP w).1 hw
      have : Q = P := Subtype.ext (pto_eq Q.2.1 hyp hQ)
      rw [this, vsub_self]; exact Submodule.zero_mem _
    rw [e]
    exact ⟨inferInstance, finrank_bot _ _⟩
  | succ n ih =>
    intro y hoy hy hyI hn
    push_cast at hn
    obtain ⟨P, hP, hPy⟩ := S.hay_afin hoy hy hyI
    have hP2 := hP.1.2
    obtain ⟨z, hPz, hzy, hvz⟩ := crece_gen (generada_sub S.gen hoy hy) (z := v o + 1 + n)
      (by omega) n P hP.1.1 hPy (by omega)
    have hzI : ¬ z ≤ I := fun h => hP.2.2 (hPz.trans h)
    have hoz := hP.1.1.trans hPz
    have hyz : ¬ y ≤ z := fun h => by have := v_mono h; omega
    obtain ⟨Q, hQ, hQy, hQz⟩ : ∃ Q, Afin o Ω I Q ∧ Q ≤ y ∧ ¬ Q ≤ z := by
      by_contra hno
      push Not at hno
      exact hyz (S.genera hoy hy hyI hno)
    have e : z ⊔ Q = y :=
      eq_of_le_v (sup_le hzy hQy) (by rw [(sube_uno hoz hQ.1 hQz).1]; omega)
    let P' : Vc S C := ⟨P, hP⟩
    let Q' : Vc S C := ⟨Q, hQ⟩
    have hP'z : P' ∈ S.subesp C z := hPz
    obtain ⟨hf, hd⟩ := ih hoz (hzy.trans hy) hzI hvz
    have hs : S.subesp C y = affineSpan (Kc S C) (insert Q' (S.subesp C z : Set (Vc S C))) := by
      rw [← e]; exact subesp_sup (Q := Q') hoz (hzy.trans hy) hzI hQz
    rw [hs, AffineSubspace.direction_affineSpan_insert hP'z]
    have hne : Q' -ᵥ P' ≠ 0 := by
      intro h
      have h' : Q' = P' := vsub_eq_zero_iff_eq.1 h
      exact hQz ((congrArg Subtype.val h').le.trans hPz)
    have hnd : Q' -ᵥ P' ∉ (S.subesp C z).direction := fun h =>
      hQz ((AffineSubspace.vsub_right_mem_direction_iff_mem hP'z Q').1 h)
    have hinf : Submodule.span (Kc S C) {Q' -ᵥ P'} ⊓ (S.subesp C z).direction = ⊥ := by
      rw [← disjoint_iff, disjoint_comm]
      exact (Submodule.disjoint_span_singleton' hne).2 hnd
    refine ⟨inferInstance, ?_⟩
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span (Kc S C) {Q' -ᵥ P'})
      (S.subesp C z).direction
    rw [hinf, finrank_bot, finrank_span_singleton hne, hd] at h1
    omega

theorem subesp_top : S.subesp C Ω = ⊤ := by
  ext P; exact ⟨fun _ => trivial, fun _ => P.2.2.1⟩

open Module in
/-- **La dimensión del espacio es la altura de la ventana menos uno.** -/
theorem dim_total {n : ℕ} (hn : v Ω = v o + 1 + n) :
    FiniteDimensional (Kc S C) (Vc S C) ∧ finrank (Kc S C) (Vc S C) = n := by
  have hΩI : ¬ Ω ≤ I := fun h => by have := v_mono h; have := S.vI; omega
  obtain ⟨hf, hd⟩ := dim_subesp (S := S) (C := C) n (S.oI.trans S.hI) le_rfl hΩI hn
  rw [subesp_top, AffineSubspace.direction_top] at hf hd
  exact ⟨Module.Finite.equiv (Submodule.topEquiv (R := Kc S C) (M := Vc S C)),
    by rw [← hd, finrank_top]⟩

end EspAf

end HilbertIIIV
