import OrdenCongruenciaKn.Lados
import OrdenCongruenciaKn.Modelos
import OrdenCongruenciaKn.FondosUnica

/-! Axiomas de Lean que usan los resultados principales. -/

open HilbertIIIV Congruencia

-- orden
#print axioms EspAf.orden_espacio
#print axioms EspAf.coordenada_lado
#print axioms EspAf.dos_lados_objeto
#print axioms EspAf.separacion_unica
#print axioms EspAf.puntosDe
#print axioms EspAf.exists_separacion
-- congruencia en un espacio vectorial
#print axioms Escalar.cos_unico
#print axioms Escalar.metrica_III
#print axioms IIIE.conmutativoE
#print axioms IIIE.pitagoricoE
#print axioms representacionE
#print axioms Escalar.base_ortonormal
#print axioms Escalar.pitagorico_de_III4
#print axioms III4_iff
#print axioms III4_base_iff
#print axioms congruencia_de_base
#print axioms tieneIIIE_iff
#print axioms no_unicaE
#print axioms orto_lineal
#print axioms orto_determina
-- congruencia en el espacio de una ventana
#print axioms EspAf.plP_iff
#print axioms EspAf.espacio_III
#print axioms EspAf.espacio_III_plano
#print axioms EspAf.espacio_III_arq
#print axioms EspAf.espacio_III_completa
#print axioms EspAf.congruencia_en_coordenadas
#print axioms EspAf.III4_en_espacio
#print axioms EspAf.espacio_no_unica
-- el dato
#print axioms Ortocompl.nivel
#print axioms Ortocompl.sube
#print axioms Ortocompl.baja
#print axioms EspAf.ortocomplemento_de_III
#print axioms EspAf.ortocomplemento_determina
-- planos, objetos y fondos
#print axioms EspAf.restringe_objeto
#print axioms EspAf.restringe_plano
#print axioms EspAf.entre_fondo
#print axioms EspAf.congruencia_fondo
-- modelo lineal
#print axioms lin_congruencia
#print axioms lin_real
#print axioms lin_racional
#print axioms lin_real_todo_nivel
#print axioms HilbertIIIV.EspAf.congruencia_fondo_unica
#print axioms HilbertIIIV.EspAf.determina_fondo
