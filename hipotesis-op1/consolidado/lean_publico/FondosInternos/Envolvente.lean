import FondosInternos.Estrella
import Dimz.Lineal
import Dimz.ModeloLibreP

/-!
# La propiedad del triángulo vale en todo modelo con envolvente modular

Una **envolvente modular** de un modelo `𝒞` es un retículo `L` con una valuación `v : L → ℤ`
estrictamente monótona y modular (`v(a ⊔ b) + v(a ⊓ b) = v a + v b`) y una función `φ : 𝒞 → L`
que lee la relación `u`, el nivel y el supremo `⇧`. No es un axioma: es una propiedad que un
modelo puede tener o no.

* `estrellaL` (en cualquier retículo con valuación modular estrictamente monótona): la estrella de
  la sección anterior, sin álgebra lineal.
* `trianguloCerrado_de_envolvente`: **todo modelo con envolvente modular tiene la propiedad del
  triángulo**. Solo usa Ax2 (para `⇧`); no usa Ax4 ni Ax5.
* Envolventes de los modelos: `LinΩ` (dentro de `Lin K`, `envolventeOmega`) y `LibreP`
  (dentro de `ℕ →₀ ℤ`, `envolventeLibreP`). Por eso los dos tienen la propiedad del triángulo
  (`trianguloCerrado_omega'`, `trianguloCerrado_libreP`).
-/

set_option linter.style.show false
set_option linter.deprecated false
set_option linter.style.longLine false
set_option linter.unusedSectionVars false

namespace Dimz

/-! ## Retículos con valuación modular -/

namespace ValMod

variable {L : Type*} [Lattice L] {v : L → ℤ}

/-- Una valuación estrictamente monótona es monótona. -/
theorem le_of_le (hlt : ∀ {a b : L}, a < b → v a < v b) {a b : L} (h : a ≤ b) : v a ≤ v b := by
  rcases h.lt_or_eq with h | h
  · exact (hlt h).le
  · rw [h]

theorem eq_of_le (hlt : ∀ {a b : L}, a < b → v a < v b) {a b : L} (h : a ≤ b) (hd : v b ≤ v a) :
    a = b := by
  by_contra hne
  have := hlt (lt_of_le_of_ne h hne)
  omega

theorem inf_le_n (hlt : ∀ {a b : L}, a < b → v a < v b) {n : ℤ} {p q : L} (dp : v p = n + 1)
    (dq : v q = n + 1) (hpq : p ≠ q) : v (p ⊓ q) ≤ n := by
  have h : p ⊓ q < p := lt_of_le_of_ne inf_le_left fun h =>
    hpq (eq_of_le hlt (inf_eq_left.1 h) (by omega))
  have := hlt h
  omega

/-- **Dicotomía** en un retículo con valuación modular estrictamente monótona. -/
theorem dicotomiaL (hlt : ∀ {a b : L}, a < b → v a < v b)
    (hmod : ∀ a b : L, v (a ⊔ b) + v (a ⊓ b) = v a + v b) {n : ℤ} {p q s : L}
    (dp : v p = n + 1) (dq : v q = n + 1) (ds : v s = n + 1) (hpq : p ≠ q)
    (hsp : n ≤ v (s ⊓ p)) (hsq : n ≤ v (s ⊓ q)) (hpq' : n ≤ v (p ⊓ q)) :
    p ⊓ q ≤ s ∨ s ≤ p ⊔ q := by
  by_cases hS : p ⊓ q ≤ s
  · exact Or.inl hS
  right
  have hSn : v (p ⊓ q) = n := by have := inf_le_n hlt dp dq hpq; omega
  have hTp : s ⊓ p < p := lt_of_le_of_ne inf_le_right fun h =>
    hS (inf_le_left.trans (inf_eq_right.1 h))
  have hTn : v (s ⊓ p) = n := by have := hlt hTp; omega
  have hST : ¬ p ⊓ q ≤ s ⊓ p := fun h => hS (h.trans inf_le_left)
  have hlt' : s ⊓ p < s ⊓ p ⊔ p ⊓ q := lt_of_le_of_ne le_sup_left fun h =>
    hST (h ▸ le_sup_right)
  have hd := hlt hlt'
  have hTS : s ⊓ p ⊔ p ⊓ q = p := eq_of_le hlt (sup_le inf_le_right inf_le_left) (by omega)
  have hp : p ≤ s ⊔ q := by
    rw [← hTS]
    exact sup_le (inf_le_left.trans le_sup_left) (inf_le_right.trans le_sup_right)
  have m1 := hmod p q
  have m2 := hmod s q
  have hpqs : p ⊔ q = s ⊔ q := eq_of_le hlt (sup_le hp le_sup_right) (by omega)
  rw [hpqs]
  exact le_sup_left

/-- **Estrella** en un retículo con valuación modular estrictamente monótona. -/
theorem estrellaL (hlt : ∀ {a b : L}, a < b → v a < v b)
    (hmod : ∀ a b : L, v (a ⊔ b) + v (a ⊓ b) = v a + v b) {n : ℤ} {p q r s : L}
    (dp : v p = n + 1) (dq : v q = n + 1) (dr : v r = n + 1) (ds : v s = n + 1) (hpq : p ≠ q)
    (hnc : ¬ r ≤ p ⊔ q) (hpq' : n ≤ v (p ⊓ q)) (hrp : n ≤ v (r ⊓ p)) (hrq : n ≤ v (r ⊓ q))
    (hsp : n ≤ v (s ⊓ p)) (hsq : n ≤ v (s ⊓ q)) (hsr : n ≤ v (s ⊓ r)) : p ⊓ q ≤ s := by
  have hSr : p ⊓ q ≤ r := (dicotomiaL hlt hmod dp dq dr hpq hrp hrq hpq').resolve_right hnc
  have hpr : p ≠ r := fun h => hnc (h ▸ le_sup_left)
  have hpr' : n ≤ v (p ⊓ r) := by rw [inf_comm]; exact hrp
  rcases dicotomiaL hlt hmod dp dq ds hpq hsp hsq hpq' with h | h
  · exact h
  rcases dicotomiaL hlt hmod dp dr ds hpr hsp hsr hpr' with h' | h'
  · exact (le_inf inf_le_left hSr).trans h'
  have hprn : v (p ⊓ r) = n := by have := inf_le_n hlt dp dr hpr; omega
  have m1 := hmod p q
  have m2 := hmod p r
  have hSn : v (p ⊓ q) = n := by have := inf_le_n hlt dp dq hpq; omega
  have hlt' : (p ⊔ q) ⊓ (p ⊔ r) < p ⊔ q := lt_of_le_of_ne inf_le_left fun he => by
    have hle : p ⊔ q ≤ p ⊔ r := inf_eq_left.1 he
    have := eq_of_le hlt hle (by omega)
    exact hnc (this ▸ le_sup_right)
  have d1 := hlt hlt'
  have hP : p = (p ⊔ q) ⊓ (p ⊔ r) :=
    eq_of_le hlt (le_inf le_sup_left le_sup_left) (by omega)
  have hsP : s ≤ p := hP ▸ le_inf h h'
  have : s = p := eq_of_le hlt hsP (by omega)
  rw [this]
  exact inf_le_left

end ValMod

open Conglomerado EstructuraConglomerado

namespace EstructuraConglomerado

variable {𝒞 : Type*} [EstructuraConglomerado 𝒞] [Ax2O 𝒞]

/-- **Envolvente modular** de un modelo: un retículo `L` con valuación modular estrictamente
monótona y una función que lee `u`, el nivel y el supremo. -/
structure EnvolventeModular (𝒞 : Type*) [EstructuraConglomerado 𝒞] [Ax2O 𝒞] (L : Type*)
    [Lattice L] where
  /-- La valuación. -/
  v : L → ℤ
  v_lt : ∀ {a b : L}, a < b → v a < v b
  v_mod : ∀ a b : L, v (a ⊔ b) + v (a ⊓ b) = v a + v b
  /-- El encaje. -/
  φ : 𝒞 → L
  u_iff : ∀ {A B : 𝒞}, A ≤ᵤ B ↔ φ A ≤ φ B
  v_φ : ∀ A : 𝒞, v (φ A) = δ A
  φ_sup : ∀ A B : 𝒞, φ (A ⇧ B) = φ A ⊔ φ B

namespace EnvolventeModular

variable {L : Type*} [Lattice L] (E : EnvolventeModular 𝒞 L)

/-- En la envolvente, ser alineables es que el ínfimo tenga valuación `≥ n`. -/
theorem alin_iff {n : ℤ} {x y : 𝒞} (hx : δ x = n + 1) (hy : δ y = n + 1) :
    Alineables n x y ↔ n ≤ E.v (E.φ x ⊓ E.φ y) := by
  have hm := E.v_mod (E.φ x) (E.φ y)
  rw [E.v_φ, E.v_φ] at hm
  constructor
  · rintro ⟨M, hxM, hyM, hM⟩
    have hle : E.φ x ⊔ E.φ y ≤ E.φ M := sup_le (E.u_iff.1 hxM) (E.u_iff.1 hyM)
    have := ValMod.le_of_le E.v_lt hle
    rw [E.v_φ] at this
    omega
  · intro h
    obtain ⟨-, hxS, hyS⟩ := arriba_specO x y
    refine ⟨x ⇧ y, hxS, hyS, ?_⟩
    rw [← E.v_φ, E.φ_sup]
    omega

theorem φ_ne {p q : 𝒞} (hδ : δ p = δ q) (hpq : ¬ p ≅ₜ q) : E.φ p ≠ E.φ q := fun h =>
  hpq (cong_de_u_nivel (E.u_iff.2 h.le) hδ)

/-- **Todo modelo con envolvente modular tiene la propiedad del triángulo.** -/
theorem trianguloCerrado (E : EnvolventeModular 𝒞 L) : TrianguloCerrado 𝒞 := by
  intro n p q r dp dq dr hpq hnc apq apr aqr s hs s' hs'
  obtain ⟨ds, asp, asq, asr⟩ := hs
  obtain ⟨ds', asp', asq', asr'⟩ := hs'
  have vp : E.v (E.φ p) = n + 1 := by rw [E.v_φ, dp]
  have vq : E.v (E.φ q) = n + 1 := by rw [E.v_φ, dq]
  have vr : E.v (E.φ r) = n + 1 := by rw [E.v_φ, dr]
  have hne := E.φ_ne (by rw [dp, dq]) hpq
  have hnc' : ¬ E.φ r ≤ E.φ p ⊔ E.φ q := fun h => hnc (E.u_iff.2 (by rw [E.φ_sup]; exact h))
  have key : ∀ t : 𝒞, δ t = n + 1 → Alineables n t p → Alineables n t q → Alineables n t r →
      E.φ p ⊓ E.φ q ≤ E.φ t := by
    intro t dt atp atq atr
    have vt : E.v (E.φ t) = n + 1 := by rw [E.v_φ, dt]
    exact ValMod.estrellaL E.v_lt E.v_mod vp vq vr vt hne hnc' ((E.alin_iff dp dq).1 apq)
      ((E.alin_iff dr dp).1 (alineables_symm apr)) ((E.alin_iff dr dq).1 (alineables_symm aqr))
      ((E.alin_iff dt dp).1 atp) ((E.alin_iff dt dq).1 atq) ((E.alin_iff dt dr).1 atr)
  have h1 := key s ds asp asq asr
  have h2 := key s' ds' asp' asq' asr'
  refine (E.alin_iff ds ds').2 ?_
  exact ((E.alin_iff dp dq).1 apq).trans (ValMod.le_of_le E.v_lt (le_inf h1 h2))

end EnvolventeModular

end EstructuraConglomerado

/-! ## Las envolventes de los modelos -/

namespace Sato

variable {K : Type*} [Field K] {Ω : Set (ℤ →₀ K)} [Fact Ω.Nonempty]

/-- `LinΩ` vive dentro de `Lin K`, con la dimensión relativa. -/
noncomputable def envolventeOmega : EnvolventeModular (LinOmega K Ω) (Lin K) where
  v := fun W => dimRel W.1
  v_lt := fun {a b} h => dlt a.2 b.2 (Lin.lt_iff.1 h)
  v_mod := fun a b => dmod a.2 b.2
  φ := fun X => ⟨X.1, X.2.1⟩
  u_iff := u_lin
  v_φ := fun _ => rfl
  φ_sup := fun A B => Subtype.ext (arriba_lin A B)

/-- La propiedad del triángulo en `LinΩ`, ahora como caso de la envolvente. -/
theorem trianguloCerrado_omega' : TrianguloCerrado (LinOmega K Ω) :=
  envolventeOmega.trianguloCerrado

end Sato

namespace LibreP

/-- `LibreP` vive dentro de `ℕ →₀ ℤ`, con el grado. -/
noncomputable def envolventeLibreP : EnvolventeModular LibreP (ℕ →₀ ℤ) where
  v := degP
  v_lt := fun h => degP_lt h.le h.ne
  v_mod := degP_sup_add_inf
  φ := LibreP.v
  u_iff := u_iff _ _
  v_φ := fun _ => rfl
  φ_sup := arriba_eq

/-- **LibreP tiene la propiedad del triángulo.** -/
theorem trianguloCerrado_libreP : TrianguloCerrado LibreP := envolventeLibreP.trianguloCerrado

end LibreP

end Dimz
