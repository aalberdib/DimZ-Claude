import OrdenLinK.Teorema

/-!
# Resumen de `OrdenLinK` y registro de axiomas

Todo lo de esta biblioteca usa solo los axiomas estándar de Lean (`propext`,
`Classical.choice`, `Quot.sound`) y no tiene `sorry`.
-/

open Orden Resto Resto.Valuado Dimz Dimz.Sato OrdenLinK

namespace OrdenFinal

/-- Ejemplo en nivel negativo: sobre el fondo `S (-5)` una separación compatible ya ordena `K`. -/
example {K : Type*} [Field K] (S : Lin K → Lin K → Lin K → Lin K → Prop)
    (h1 : Sep (Ptos (pisoN (-5)) (techoN (-5))) (SepEn S (pisoN (-5)) (techoN (-5))))
    (h2 : AxO2 S) : ∃ lo : LinearOrder K, @IsStrictOrderedRing K _ lo.toPartialOrder :=
  ordenable_de_sep (-5) S h1 h2

#print axioms OrdenLinK.DatosRecta.car_ne_dos
#print axioms OrdenLinK.DatosRecta.armonico
#print axioms OrdenLinK.DatosRecta.pos_neg
#print axioms OrdenLinK.DatosRecta.pos_mul
#print axioms OrdenLinK.DatosRecta.pos_add
#print axioms OrdenLinK.DatosRecta.ordenable
#print axioms OrdenFinal.trasl_X
#print axioms OrdenFinal.trasl_Q
#print axioms OrdenFinal.datosLin
#print axioms OrdenFinal.ordenable_de_sep
#print axioms OrdenFinal.linK_orden_iff
#print axioms OrdenFinal.linK_orden_iff_nivel
#print axioms OrdenFinal.no_ordenable_si_i
#print axioms OrdenFinal.sin_orden_si_i
#print axioms OrdenFinal.formalmente_real_de_sep
end OrdenFinal
