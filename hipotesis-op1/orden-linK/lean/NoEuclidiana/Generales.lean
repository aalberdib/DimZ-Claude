import Transitividad.PorDireccion

/-!
# Geometrías no euclidianas: tres teoremas generales del sistema mínimo

Todo vale en cualquier modelo y en cualquier nivel de `ℤ` (también negativo).

1. **Sobre un fondo que es objeto, el plano es elíptico (proyectivo)**
   (`rectas_coplanares_se_cortan`): dos rectas distintas de un mismo plano, sobre un fondo `o`
   que es un objeto del modelo, siempre se cortan en un punto sobre `o`. Solo usa Ax2 y Ax4.

2. **La existencia de Playfair falla sobre todo fondo que es objeto**
   (`playfair_existencia_falla_sobre_fondo`): si `o` está debajo de `P` y de `ℓ`, toda recta por
   `P` paralela (por dirección) a `ℓ` hace que `P` esté en `ℓ`. Las geometrías con paralelas
   (afín, hiperbólica) solo aparecen sobre un **fondo ideal**, que no es objeto del modelo.

3. **Firma hiperbólica** (`dos_no_secantes_ninguna_paralela`): si por un mismo objeto `P`
   pasan dos objetos distintos no secantes con `D`, ninguno de los dos es paralelo (por dirección)
   a `D`. Así, en una geometría de tipo hiperbólico (varias no secantes por un punto) no hay
   paralelas por dirección distintas: la paralela por dirección es una noción euclídea.
-/

set_option linter.style.show false
set_option linter.deprecated false
set_option linter.style.longLine false

namespace Dimz

open Conglomerado EstructuraConglomerado

namespace EstructuraConglomerado

variable {𝒞 : Type*} [EstructuraConglomerado 𝒞]

/-- Dos objetos comparables del mismo nivel son congruentes. -/
theorem cong_de_u_nivel {A B : 𝒞} (h : A ≤ᵤ B) (hδ : δ A = δ B) : A ≅ₜ B :=
  prop13c.1 ⟨hδ, h⟩

/-- **Sobre un fondo que es objeto, dos rectas coplanares distintas se cortan.**
`o` es el fondo (nivel `d` cualquiera), `ℓ, ℓ'` rectas (nivel `d + 2`), `π` un plano (`d + 3`).
El corte es un punto sobre `o` (nivel `d + 1`) que yace en las dos rectas. -/
theorem rectas_coplanares_se_cortan [Ax2O 𝒞] [ModularO 𝒞] {o ℓ ℓ' π : 𝒞}
    (hℓ : o ≤ᵤ ℓ) (hℓ' : o ≤ᵤ ℓ') (dℓ : δ ℓ = δ o + 2) (dℓ' : δ ℓ' = δ o + 2)
    (hπ : ℓ ≤ᵤ π) (hπ' : ℓ' ≤ᵤ π) (dπ : δ π = δ o + 3) (hne : ¬ ℓ ≅ₜ ℓ') :
    ∃ p : 𝒞, o ≤ᵤ p ∧ δ p = δ o + 1 ∧ p ≤ᵤ ℓ ∧ p ≤ᵤ ℓ' := by
  have hm : mExiste ℓ ℓ' := prop22cO hℓ hℓ'
  have hMle : MValO ℓ ℓ' ≤ δ π := MValO_le hπ hπ'
  have hMge := obs4_4O hm
  have hMgt : δ ℓ < MValO ℓ ℓ' := by
    rcases lt_or_eq_of_le hMge.2.2.1 with h | h
    · exact h
    · exfalso
      obtain ⟨E, hE, h1, h2⟩ := prop22bO ℓ ℓ'
      have c1 := cong_de_u_nivel h1 (by rw [hE, h])
      have c2 := cong_de_u_nivel h2 (by rw [hE, ← h, dℓ, dℓ'])
      exact hne (c1.trans c2.symm)
  have hM : MValO ℓ ℓ' = δ o + 3 := by omega
  have hmod := ModularO.modular ℓ ℓ' hm
  have hmv : mVal ℓ ℓ' = δ o + 1 := by omega
  obtain ⟨D, hD, hDℓ, hDℓ', hinc⟩ := ax2a_cotaO hm
  have ho : o ∈ uInf2 ℓ ℓ' (δ o) := mem_uInf2.2 ⟨rfl, hℓ, hℓ'⟩
  have hoD : o ≤ᵤ D := (hinc (δ o) (by omega) ho).2
  exact ⟨D, hoD, by omega, hDℓ, hDℓ'⟩

/-- **La existencia de Playfair falla sobre todo fondo que es objeto.** Si `o` está debajo de
`P` y de `ℓ`, y `ℓ'` pasa por `P` y es paralela por dirección a `ℓ`, entonces `P` está en `ℓ`.
Por lo tanto, sobre un fondo que es objeto, por un punto exterior a una recta no pasa ninguna
paralela (por dirección) a ella, en ningún modelo. -/
theorem playfair_existencia_falla_sobre_fondo [AxDireccion 𝒞] {o P ℓ ℓ' : 𝒞}
    (hoP : o ≤ᵤ P) (hoℓ : o ≤ᵤ ℓ) (hPℓ' : P ≤ᵤ ℓ') (hpar : ParaleloDir ℓ' ℓ) : P ≤ᵤ ℓ := by
  have hm : mExiste ℓ' ℓ := prop22cO (prop15c hoP hPℓ') hoℓ
  have hc : ℓ' ≅ₜ ℓ := paraleloO_con_m (paraleloO_de_dir hpar) hm
  exact prop14b hPℓ' hc

/-- **Firma hiperbólica.** Si por `P` pasan dos objetos `C, C'` no congruentes, los dos no
secantes con `D`, entonces ninguno es paralelo por dirección a `D`. -/
theorem dos_no_secantes_ninguna_paralela [AxDireccion 𝒞] {P C C' D : 𝒞}
    (hC : P ≤ᵤ C) (hC' : P ≤ᵤ C') (h1 : ParaleloO C D) (h2 : ParaleloO C' D)
    (hne : ¬ C ≅ₜ C') : ¬ ParaleloDir C D := by
  intro hd
  have e2 := paraleloO_iff_ax5.1 h2
  have e1 := paraleloO_iff_ax5.1 h1
  -- d(C, C') = d(D, C') = d(C', D) = δ C'
  have hdc : dComun C C' = δ C := by
    rw [hd.2 C', dComun_comm, e2.2, e2.1, ← e1.1]
  have hp : ParaleloO C C' := paraleloO_iff_ax5.2 ⟨e1.1.trans e2.1.symm, hdc⟩
  exact hne (paraleloO_con_m hp (prop22cO hC hC'))

/-- **Corolario (Playfair hiperbólico).** Si por `P` pasan dos objetos no congruentes no secantes
con `D`, entonces ningún objeto que pase por `P` es paralelo por dirección a `D`: falla la
existencia de Playfair, aunque haya varias no secantes. -/
theorem ninguna_paralela_por_P [AxDireccion 𝒞] {P C C' D E : 𝒞}
    (hC : P ≤ᵤ C) (hC' : P ≤ᵤ C') (h1 : ParaleloO C D) (h2 : ParaleloO C' D)
    (hne : ¬ C ≅ₜ C') (hE : P ≤ᵤ E) : ¬ ParaleloDir E D := by
  intro hd
  have hEo : ParaleloO E D := paraleloO_de_dir hd
  by_cases hEC : E ≅ₜ C
  · have hEC' : ¬ E ≅ₜ C' := fun h => hne (hEC.symm.trans h)
    exact dos_no_secantes_ninguna_paralela hE hC' hEo h2 hEC' hd
  · exact dos_no_secantes_ninguna_paralela hE hC hEo h1 hEC hd

end EstructuraConglomerado

end Dimz
