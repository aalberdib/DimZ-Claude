import FondosInternos.TrianguloReal

/-!
# La propiedad del haz (cuatro objetos) y la propiedad del triángulo

Forma de «teorema del haz» de la propiedad del triángulo: de cuatro objetos `p, q, s, s'` de nivel
`n + 1`, si cinco de los seis pares son alineables (todos salvo `s, s'`), `p ≇ q` y ni `s` ni `s'`
están en la recta `p ⇧ q`, entonces `s, s'` también son alineables.

* `haz_triangulo`: la propiedad del haz implica la del triángulo (todo modelo).
* `haz_real`: la propiedad del haz vale cuando `p, q` tienen cota inferior común (todo modelo).
* `EnvolventeModular.haz`: vale en todo modelo con envolvente modular; por eso en todo modelo
  sin paralelas, en `LinΩ` y en LibreP.
-/

set_option linter.style.show false
set_option linter.deprecated false
set_option linter.style.longLine false
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false

namespace Dimz

open Conglomerado EstructuraConglomerado

namespace EstructuraConglomerado

variable {𝒞 : Type*} [EstructuraConglomerado 𝒞]

/-- **Propiedad del haz**: cinco pares alineables de cuatro objetos, con `s, s'` fuera de la recta
`p ⇧ q`, obligan al sexto par. -/
def PropHaz (𝒞 : Type*) [EstructuraConglomerado 𝒞] [Ax2O 𝒞] : Prop :=
  ∀ (n : ℤ) (p q s s' : 𝒞), δ p = n + 1 → δ q = n + 1 → δ s = n + 1 → δ s' = n + 1 →
    ¬ p ≅ₜ q → Alineables n p q → Alineables n s p → Alineables n s q →
      Alineables n s' p → Alineables n s' q → ¬ s ≤ᵤ p ⇧ q → ¬ s' ≤ᵤ p ⇧ q →
        Alineables n s s'

variable [Ax2O 𝒞] [ModularO 𝒞] [AxDireccion 𝒞]

/-- Un objeto de nivel `n + 1` en dos rectas distintas de un vértice `x` es congruente con `x`. -/
theorem en_dos_rectas {n : ℤ} {x y z s : 𝒞} (dx : δ x = n + 1) (dy : δ y = n + 1)
    (dz : δ z = n + 1) (ds : δ s = n + 1) (hxy : ¬ x ≅ₜ y) (hnc : ¬ z ≤ᵤ x ⇧ y)
    (axy : Alineables n x y) (axz : Alineables n x z) (h1 : s ≤ᵤ x ⇧ y) (h2 : s ≤ᵤ x ⇧ z) :
    s ≅ₜ x := by
  obtain ⟨hxz, -⟩ := no_alineado_perm dx dy dz hxy hnc axy axz
  have hne : ¬ x ⇧ y ≅ₜ x ⇧ z := fun h => hnc (prop14b (arriba_specO x z).2.2 h.symm)
  have hsx : s ≤ᵤ x := bajo_de_dos_rectas (delta_sup_alin dx dy axy hxy)
    (delta_sup_alin dx dz axz hxz) hne dx (arriba_specO x y).2.1 (arriba_specO x z).2.1
    (plano_le dx dz axy axz) h1 h2
  exact cong_de_u_nivel hsx (by rw [ds, dx])

/-- Recta simétrica: `y ⇧ x ≅ x ⇧ y`. -/
theorem sobre_simetrica {x y s : 𝒞} (h : s ≤ᵤ y ⇧ x) : s ≤ᵤ x ⇧ y := prop14b h (prop29dO y x)

/-- **La propiedad del haz implica la del triángulo.** -/
theorem haz_triangulo (hH : PropHaz 𝒞) : TrianguloCerrado 𝒞 := by
  intro n p q r dp dq dr hpq hnc apq apr aqr s hs s' hs'
  obtain ⟨ds, asp, asq, asr⟩ := hs
  obtain ⟨ds', asp', asq', asr'⟩ := hs'
  -- si `s` o `s'` es un vértice, ya está
  by_cases v1 : s ≅ₜ p
  · exact vertice_alineable v1 asp'
  by_cases v2 : s ≅ₜ q
  · exact vertice_alineable v2 asq'
  by_cases v3 : s ≅ₜ r
  · exact vertice_alineable v3 asr'
  by_cases w1 : s' ≅ₜ p
  · exact alineables_symm (vertice_alineable w1 asp)
  by_cases w2 : s' ≅ₜ q
  · exact alineables_symm (vertice_alineable w2 asq)
  by_cases w3 : s' ≅ₜ r
  · exact alineables_symm (vertice_alineable w3 asr)
  obtain ⟨hpr, hnc2⟩ := no_alineado_perm dp dq dr hpq hnc apq apr
  have hqp : ¬ q ≅ₜ p := fun h => hpq h.symm
  have hnc' : ¬ r ≤ᵤ q ⇧ p := fun h => hnc (sobre_simetrica h)
  obtain ⟨hqr, hnc3⟩ := no_alineado_perm dq dp dr hqp hnc' (alineables_symm apq) aqr
  have hrp : ¬ r ≅ₜ p := fun h => hpr h.symm
  have hnc4 : ¬ q ≤ᵤ r ⇧ p := fun h => hnc2 (sobre_simetrica h)
  -- un no vértice está en a lo sumo una de las tres rectas
  have dos : ∀ t : 𝒞, δ t = n + 1 → ¬ t ≅ₜ p → ¬ t ≅ₜ q → ¬ t ≅ₜ r →
      (t ≤ᵤ p ⇧ q → t ≤ᵤ p ⇧ r → False) ∧ (t ≤ᵤ p ⇧ q → t ≤ᵤ q ⇧ r → False) ∧
      (t ≤ᵤ p ⇧ r → t ≤ᵤ q ⇧ r → False) := by
    intro t dt t1 t2 t3
    refine ⟨fun h1 h2 => t1 (en_dos_rectas dp dq dr dt hpq hnc apq apr h1 h2),
      fun h1 h2 => t2 (en_dos_rectas dq dp dr dt hqp hnc' (alineables_symm apq) aqr
        (sobre_simetrica h1) h2),
      fun h1 h2 => t3 (en_dos_rectas dr dp dq dt hrp hnc4 (alineables_symm apr)
        (alineables_symm aqr) (sobre_simetrica h1) (sobre_simetrica h2))⟩
  obtain ⟨s12, s13, s23⟩ := dos s ds v1 v2 v3
  obtain ⟨t12, t13, t23⟩ := dos s' ds' w1 w2 w3
  by_cases a1 : s ≤ᵤ p ⇧ q
  · -- `s` está en `pq`: no está en `pr` ni en `qr`
    by_cases b2 : s' ≤ᵤ p ⇧ r
    · exact hH n q r s s' dq dr ds ds' hqr aqr asq asr asq' asr' (fun h => s13 a1 h)
        (fun h => t23 b2 h)
    · exact hH n p r s s' dp dr ds ds' hpr apr asp asr asp' asr' (fun h => s12 a1 h) b2
  · by_cases b1 : s' ≤ᵤ p ⇧ q
    · by_cases a2 : s ≤ᵤ p ⇧ r
      · exact hH n q r s s' dq dr ds ds' hqr aqr asq asr asq' asr' (fun h => s23 a2 h)
          (fun h => t13 b1 h)
      · exact hH n p r s s' dp dr ds ds' hpr apr asp asr asp' asr' a2 (fun h => t12 b1 h)
    · exact hH n p q s s' dp dq ds ds' hpq apq asp asq asp' asq' a1 b1

/-- **La propiedad del haz vale cuando `p, q` tienen cota inferior común.** -/
theorem haz_real {n : ℤ} {p q s s' : 𝒞} (dp : δ p = n + 1) (dq : δ q = n + 1)
    (ds : δ s = n + 1) (ds' : δ s' = n + 1) (hpq : ¬ p ≅ₜ q) (hm : mExiste p q)
    (apq : Alineables n p q) (asp : Alineables n s p) (asq : Alineables n s q)
    (asp' : Alineables n s' p) (asq' : Alineables n s' q) (hs : ¬ s ≤ᵤ p ⇧ q)
    (hs' : ¬ s' ≤ᵤ p ⇧ q) : Alineables n s s' := by
  obtain ⟨-, hIp, hIq⟩ := abajo_specO hm
  have bajo : ∀ t : 𝒞, δ t = n + 1 → Alineables n t p → Alineables n t q → ¬ t ≤ᵤ p ⇧ q →
      p ⇩ q ≤ᵤ t := by
    intro t dt atp atq ht
    have t1 : ¬ t ≅ₜ p := fun h => ht (cong_no_sobre h (arriba_specO p q).2.1)
    have t2 : ¬ t ≅ₜ q := fun h => ht (cong_no_sobre h (arriba_specO p q).2.2)
    refine bajo_aux dp dq dt hIp hIq t1 t2 atp atq fun h => ht ?_
    exact prop14b (arriba_specO t p).2.1 (colineal dp dq dt hpq apq atp t1 h).symm
  exact alin_de_comun (delta_inf_vertices dp dq hpq hm apq) ds ds' (bajo s ds asp asq hs)
    (bajo s' ds' asp' asq' hs')

end EstructuraConglomerado

/-! ## Con envolvente modular -/

namespace EstructuraConglomerado

namespace EnvolventeModular

variable {𝒞 : Type*} [EstructuraConglomerado 𝒞] [Ax2O 𝒞] {L : Type*} [Lattice L]

/-- **Todo modelo con envolvente modular tiene la propiedad del haz.** -/
theorem haz (E : EnvolventeModular 𝒞 L) : PropHaz 𝒞 := by
  intro n p q s s' dp dq ds ds' hpq apq asp asq asp' asq' hs hs'
  have vp : E.v (E.φ p) = n + 1 := by rw [E.v_φ, dp]
  have vq : E.v (E.φ q) = n + 1 := by rw [E.v_φ, dq]
  have hne := E.φ_ne (by rw [dp, dq]) hpq
  have key : ∀ t : 𝒞, δ t = n + 1 → Alineables n t p → Alineables n t q → ¬ t ≤ᵤ p ⇧ q →
      E.φ p ⊓ E.φ q ≤ E.φ t := by
    intro t dt atp atq ht
    have vt : E.v (E.φ t) = n + 1 := by rw [E.v_φ, dt]
    rcases ValMod.dicotomiaL E.v_lt E.v_mod vp vq vt hne ((E.alin_iff dt dp).1 atp)
        ((E.alin_iff dt dq).1 atq) ((E.alin_iff dp dq).1 apq) with h | h
    · exact h
    · exact absurd (E.u_iff.2 (by rw [E.φ_sup]; exact h)) ht
  refine (E.alin_iff ds ds').2 ?_
  exact ((E.alin_iff dp dq).1 apq).trans
    (ValMod.le_of_le E.v_lt (le_inf (key s ds asp asq hs) (key s' ds' asp' asq' hs')))

end EnvolventeModular

end EstructuraConglomerado

namespace EstructuraConglomerado.SinParalelas

variable {𝒞 : Type*} [EstructuraConglomerado 𝒞] [Ax2O 𝒞] [ModularO 𝒞]

/-- Todo modelo sin paralelas tiene la propiedad del haz. -/
theorem haz_sin_paralelas (hm : ∀ A B : 𝒞, mExiste A B) : PropHaz 𝒞 :=
  letI := lat hm
  (envolvente hm).haz

end EstructuraConglomerado.SinParalelas

/-- `LinΩ` tiene la propiedad del haz. -/
theorem Sato.haz_omega {K : Type*} [Field K] {Ω : Set (ℤ →₀ K)} [Fact Ω.Nonempty] :
    EstructuraConglomerado.PropHaz (Sato.LinOmega K Ω) :=
  Sato.envolventeOmega.haz

/-- LibreP tiene la propiedad del haz. -/
theorem LibreP.haz_libreP : EstructuraConglomerado.PropHaz LibreP :=
  LibreP.envolventeLibreP.haz

end Dimz
