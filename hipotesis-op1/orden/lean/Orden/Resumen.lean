import Orden.LinNivel
import Orden.Pasch
import Orden.Niveles
import Orden.Independencia

/-! # Resumen: axiomas usados por los resultados principales de la revisión de la Parte II -/

open Orden

-- Orden.Pivotes
#print axioms Orden.v_fondo
#print axioms Orden.mem_pivDer_iff
#print axioms Orden.pivDer_eq_puntos
#print axioms Orden.pivDer_eq_of_inf_eq
#print axioms Orden.not_le_of_parPivotal
#print axioms Orden.triang_de_pivote
#print axioms Orden.admite_con_distintos
#print axioms Orden.admite_literal_falla
#print axioms Orden.equiv_ternas

-- Orden.Rayos
#print axioms Orden.EsRayo.mem_self
#print axioms Orden.EsRayo.mem_iff
#print axioms Orden.EsRayo.total
#print axioms Orden.EsRayo.eq_preorden
#print axioms Orden.rayo_de_preorden
#print axioms Orden.existe_rayo
#print axioms Orden.rayo_constante
#print axioms Orden.menor_irrefl
#print axioms Orden.constante_sin_menor
#print axioms Orden.constante_sin_entre
#print axioms Orden.ax4a_constante
#print axioms Orden.ax4b_constante
#print axioms Orden.ax4a_falla_dos
#print axioms Orden.ax4b_falla_dos
#print axioms Orden.rayoArriba_es
#print axioms Orden.menor_arriba_iff
#print axioms Orden.ax4_sin_minimo

-- Orden.Axiomas
#print axioms Orden.v_sup_lados
#print axioms Orden.pasch_debil
#print axioms Orden.menor_de_ne
#print axioms Orden.entre_datos
#print axioms Orden.pasch_siempre
#print axioms Orden.constante_lineal
#print axioms Orden.constante_no_entre
#print axioms Orden.constante_orden
#print axioms Orden.constante_pasch
#print axioms Orden.constante_no_II2
#print axioms Orden.inf_pivote
#print axioms Orden.pivote_distrib
#print axioms Orden.rayo_trivial_dos
#print axioms Orden.distrib_sin_entre
#print axioms Orden.dos_rayos_opuestos

-- Orden.Contraejemplos
#print axioms Orden.distrib_Z3
#print axioms Orden.no_vacuidad_falla
#print axioms Orden.existe_triang_falla
#print axioms Orden.pivote_dos_puntos
#print axioms Orden.pivote_dos_rayo_trivial
#print axioms Orden.II3_sin_pivote_comun
#print axioms Orden.II3_falla
#print axioms Orden.II2_paso_falla
#print axioms Orden.constante_no_II2_Z3
#print axioms Orden.canedo_sin_entre

-- Orden.Lineal
#print axioms Orden.existe_rayo_estricto
#print axioms Orden.lin_parPivotal
#print axioms Orden.lin_fondo
#print axioms Orden.lin_pivote_infinito
#print axioms Orden.lin_orden_fuerte

-- Orden.Niveles
#print axioms Orden.tr_le_iff
#print axioms Orden.tr_sup
#print axioms Orden.tr_inf
#print axioms Orden.v_tr
#print axioms Orden.parPivotal_tr
#print axioms Orden.mem_pivDer_tr
#print axioms Orden.pivDer_tr
#print axioms Orden.acotada1_tr
#print axioms Orden.no_vacuidad_todo_nivel
#print axioms Orden.pivote_dos_todo_nivel
#print axioms Orden.II3_todo_nivel
#print axioms Orden.II3_falla_todo_nivel
#print axioms Orden.II2_paso_todo_nivel
#print axioms Orden.constante_no_II2_todo_nivel
#print axioms Orden.ax4_con_minimo

-- Orden.LinNivel
#print axioms Orden.linN_parPivotal
#print axioms Orden.linN_fondo
#print axioms Orden.linN_pivote_infinito
#print axioms Orden.linN_orden_fuerte

-- Orden.Separacion
#print axioms Orden.Sep.sep_parte
#print axioms Orden.Sep.entre_simetrico
#print axioms Orden.Sep.existe_mas_alla
#print axioms Orden.Sep.existe_entre
#print axioms Orden.Sep.exactamente_uno
#print axioms Orden.sepQ_sep

-- Orden.Pasch
#print axioms Orden.pto_inf
#print axioms Orden.sup_eq_rec
#print axioms Orden.corte
#print axioms Orden.corte_eq
#print axioms Orden.proy_fija
#print axioms Orden.proy_recta
#print axioms Orden.hilbert_II1
#print axioms Orden.hilbert_II2
#print axioms Orden.hilbert_densidad
#print axioms Orden.hilbert_II3
#print axioms Orden.hilbert_II4
#print axioms Orden.D_tres_puntos
#print axioms Orden.dos_puntos_si_D0
#print axioms Orden.orden_vacio_si_D0

-- Orden.SepVec
#print axioms Orden.plucker
#print axioms Orden.Qsep_excl
#print axioms Orden.sepVec_sep

-- Orden.ModeloLin
#print axioms Orden.coord_unique
#print axioms Orden.pto_span
#print axioms Orden.prop_rep
#print axioms Orden.spanL_pto
#print axioms Orden.pto_of_vec
#print axioms Orden.indep_of_ne
#print axioms Orden.base_exists
#print axioms Orden.kap_inj
#print axioms Orden.kap_surj
#print axioms Orden.sepK_sep
#print axioms Orden.sepEn_iff
#print axioms Orden.lin_AxO1
#print axioms Orden.rec_sup_pto
#print axioms Orden.lin_AxO2
#print axioms Orden.lin_hilbert_II4

-- Orden.Independencia
#print axioms Orden.sep_cuatro
#print axioms Orden.F3_cuatro_puntos
#print axioms Orden.AxO1_no_se_deduce
#print axioms Orden.lin_entre_no_vacio
