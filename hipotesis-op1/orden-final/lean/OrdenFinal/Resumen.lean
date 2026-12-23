import OrdenFinal.Transferencia

/-! # Resumen: axiomas usados por los resultados de la biblioteca `OrdenFinal` -/

open OrdenFinal

-- Finitud: separación en una sola recta
#print axioms OrdenFinal.Sep'.entre_trans
#print axioms OrdenFinal.Sep'.opuestos
#print axioms OrdenFinal.Sep'.lado
#print axioms OrdenFinal.sep_finito
#print axioms OrdenFinal.Sep.comap
#print axioms OrdenFinal.sepO_sep
#print axioms OrdenFinal.sep_infinito

-- Rectas: AxO1 recta por recta, caracterización, cartas, distributividad
#print axioms OrdenFinal.recta_unica
#print axioms OrdenFinal.AxO1_pegar
#print axioms OrdenFinal.existe_AxO1_iff
#print axioms OrdenFinal.carta_dos_afines
#print axioms OrdenFinal.carta_un_afin
#print axioms OrdenFinal.distrib_orden_trivial
#print axioms OrdenFinal.sistema_distrib_orden_trivial

-- Proyectividades y cuadrados
#print axioms OrdenFinal.proy_pto
#print axioms OrdenFinal.proy_vuelta
#print axioms OrdenFinal.persp_iff
#print axioms OrdenFinal.proyectividad_iff
#print axioms OrdenFinal.cuadrado

-- Lin K sobre el fondo S n (todo nivel)
#print axioms OrdenFinal.punto_de_recta
#print axioms OrdenFinal.proy1
#print axioms OrdenFinal.proy2
#print axioms OrdenFinal.mult_X
#print axioms OrdenFinal.mult_Q
#print axioms OrdenFinal.cuadrados_mismo_lado
#print axioms OrdenFinal.sin_orden_si_cuadrados
#print axioms OrdenFinal.linC_sin_orden

-- Lin K ordenado
#print axioms OrdenFinal.OK.sepVec_sep
#print axioms OrdenFinal.OK.lin_AxO1
#print axioms OrdenFinal.OK.lin_AxO2
#print axioms OrdenFinal.OK.lin_hilbert_II4

-- Modelos e independencia
#print axioms OrdenFinal.base_K
#print axioms OrdenFinal.rec_infinita
#print axioms OrdenFinal.linK_AxO1
#print axioms OrdenFinal.linK_finito_sin_AxO1
#print axioms OrdenFinal.linK_finito_sin_AxO1'
#print axioms OrdenFinal.AxO2_vacia
#print axioms OrdenFinal.vacia_no_AxO1
#print axioms OrdenFinal.AxO1_no_se_deduce_de_AxO2
#print axioms OrdenFinal.AxO2_no_se_deduce
#print axioms OrdenFinal.linOrd_AxO1_AxO2
#print axioms OrdenFinal.linR_AxO1_AxO2
#print axioms OrdenFinal.libreP_orden_trivial
#print axioms OrdenFinal.D_E
#print axioms OrdenFinal.exponentes_orden_trivial

-- Transferencia
#print axioms OrdenFinal.AxO1_iso
#print axioms OrdenFinal.AxO2_iso
#print axioms OrdenFinal.afin_arriba
#print axioms OrdenFinal.afin_inf
#print axioms OrdenFinal.dosH_arriba
#print axioms OrdenFinal.dosH_inf
