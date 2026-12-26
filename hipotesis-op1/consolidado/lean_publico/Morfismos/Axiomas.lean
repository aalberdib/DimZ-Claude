import Morfismos.Basico
import Morfismos.Rigidez
import Morfismos.Heredada
import Morfismos.Transporte
import Morfismos.Limites
import Morfismos.CFuncion
import Morfismos.Dual
import Morfismos.Reticulo
import Morfismos.Modelos
import Morfismos.HilbertOrden
import Morfismos.Paralelas
import Morfismos.Lineal
import Morfismos.DualLin
import Morfismos.ParalelasModelo
import Morfismos.Metrica
import Morfismos.Otros
import Morfismos.Rombo
import Morfismos.Coatomos
import Morfismos.Defecto
import Morfismos.Automorfismos

/-! Axiomas de Lean que usa cada resultado principal. -/

open Dimz.Morfismos

-- Basico
#print axioms Dimz.Morfismos.EsT.comp
#print axioms Dimz.Morfismos.EsC.comp
#print axioms Dimz.Morfismos.CIny.comp
#print axioms Dimz.Morfismos.Traslada.comp
#print axioms Dimz.Morfismos.CSobre.comp
#print axioms Dimz.Morfismos.id_todo
#print axioms Dimz.Morfismos.EsT.nivel
#print axioms Dimz.Morfismos.EsT.nivel_al_reves_falla
#print axioms Dimz.Morfismos.EsT.nivel_cong
#print axioms Dimz.Morfismos.EsT.nivel_u
#print axioms Dimz.Morfismos.EsT.traslada
#print axioms Dimz.Morfismos.tdim_de_T
#print axioms Dimz.Morfismos.EsT.u_estricta
#print axioms Dimz.Morfismos.EsT.mono_iff
#print axioms Dimz.Morfismos.EsT.mono
#print axioms Dimz.Morfismos.Mono.esC
#print axioms Dimz.Morfismos.Refleja.cIny
#print axioms Dimz.Morfismos.t_de_mono
#print axioms Dimz.Morfismos.desigualdades
-- Rigidez
#print axioms Dimz.Morfismos.sup_un_paso
#print axioms Dimz.Morfismos.sup_avanza
#print axioms Dimz.Morfismos.salto
#print axioms Dimz.Morfismos.refleja_de_iny
#print axioms Dimz.Morfismos.sup_de_refleja
#print axioms Dimz.Morfismos.refleja_de_M
#print axioms Dimz.Morfismos.M_de_sup
#print axioms Dimz.Morfismos.rigidez
#print axioms Dimz.Morfismos.Incrustacion.conserva
#print axioms Dimz.Morfismos.Incrustacion.t_iff
#print axioms Dimz.Morfismos.Incrustacion.mu
#print axioms Dimz.Morfismos.Incrustacion.realiza
#print axioms Dimz.Morfismos.Incrustacion.fuerte
#print axioms Dimz.Morfismos.Incrustacion.no_secantes
-- Heredada
#print axioms Dimz.Morfismos.existe_t_iff
#print axioms Dimz.Morfismos.heredada_D0_D1
#print axioms Dimz.Morfismos.heredada_D2_iff
#print axioms Dimz.Morfismos.colapso_sin_estructura
-- Transporte
#print axioms Dimz.Morfismos.Encaje.cong_iff
#print axioms Dimz.Morfismos.Encaje.sup_refleja
#print axioms Dimz.Morfismos.Encaje.inf_refleja
#print axioms Dimz.Morfismos.Encaje.mExiste_imagen
#print axioms Dimz.Morfismos.Encaje.ax2O
#print axioms Dimz.Morfismos.Encaje.sup_conserva
#print axioms Dimz.Morfismos.Encaje.inf_conserva
#print axioms Dimz.Morfismos.Encaje.modularO
#print axioms Dimz.Morfismos.Encaje.ax5i_iff
#print axioms Dimz.Morfismos.Encaje.ax3aPred_iff
#print axioms Dimz.Morfismos.Encaje.ax3bSuc_iff
#print axioms Dimz.Morfismos.Encaje.ax1
#print axioms Dimz.Morfismos.Encaje.subconglomerado_iff
#print axioms Dimz.Morfismos.Encaje.inverso
#print axioms Dimz.Morfismos.iso_refleja
#print axioms Dimz.Morfismos.iso_axiomas
#print axioms Dimz.Morfismos.ax1_iff
#print axioms Dimz.Morfismos.iso_de_T_biyectiva
#print axioms Dimz.Morfismos.sin_cocientes
-- Limites
#print axioms Dimz.Morfismos.sum_ap
#print axioms Dimz.Morfismos.vecQ_lt
#print axioms Dimz.Morfismos.vecQ_ge
#print axioms Dimz.Morfismos.deg_vecQ
#print axioms Dimz.Morfismos.vecQ_le_iff
#print axioms Dimz.Morfismos.enQ_nivel
#print axioms Dimz.Morfismos.enQ_u
#print axioms Dimz.Morfismos.enQ_mono
#print axioms Dimz.Morfismos.enQ_encaje
#print axioms Dimz.Morfismos.enQ_cIny
#print axioms Dimz.Morfismos.enQ_T
#print axioms Dimz.Morfismos.hexC_nivel
#print axioms Dimz.Morfismos.hexC_iff
#print axioms Dimz.Morfismos.hexD_nivel
#print axioms Dimz.Morfismos.hexD_mono
#print axioms Dimz.Morfismos.hexD_iny
#print axioms Dimz.Morfismos.hex_encaja
#print axioms Dimz.Morfismos.hex_no_refleja
#print axioms Dimz.Morfismos.ganC_nivel
#print axioms Dimz.Morfismos.ganC_iff
#print axioms Dimz.Morfismos.ganD_nivel
#print axioms Dimz.Morfismos.ganD_mono
#print axioms Dimz.Morfismos.ganD_iny
#print axioms Dimz.Morfismos.gancho_encaja
#print axioms Dimz.Morfismos.gancho_no_refleja
#print axioms Dimz.Morfismos.Suelto.mono'
#print axioms Dimz.Morfismos.Suelto.inter'
#print axioms Dimz.Morfismos.Suelto.sin_cota
#print axioms Dimz.Morfismos.suelto_no_ax2
#print axioms Dimz.Morfismos.sueC_nivel
#print axioms Dimz.Morfismos.sueC_iff
#print axioms Dimz.Morfismos.sueD_nivel
#print axioms Dimz.Morfismos.sueD_mono
#print axioms Dimz.Morfismos.sueD_iny
#print axioms Dimz.Morfismos.suelto_encaja
#print axioms Dimz.Morfismos.suelto_no_refleja
#print axioms Dimz.Morfismos.Rejilla.mono'
#print axioms Dimz.Morfismos.Rejilla.inter'
#print axioms Dimz.Morfismos.Rejilla.supQ
#print axioms Dimz.Morfismos.Rejilla.infQ
#print axioms Dimz.Morfismos.Rejilla.modQ
#print axioms Dimz.Morfismos.Rejilla.fondo
#print axioms Dimz.Morfismos.rejilla_modelo
#print axioms Dimz.Morfismos.rejCor_mono'
#print axioms Dimz.Morfismos.rejilla_corbata
#print axioms Dimz.Morfismos.SinCinco.mono'
#print axioms Dimz.Morfismos.SinCinco.inter'
#print axioms Dimz.Morfismos.SinCinco.supQ
#print axioms Dimz.Morfismos.SinCinco.infQ
#print axioms Dimz.Morfismos.cincoC_nivel
#print axioms Dimz.Morfismos.cincoC_iff
#print axioms Dimz.Morfismos.cincoC_sup
#print axioms Dimz.Morfismos.sin_cinco
#print axioms Dimz.Morfismos.deg_LL
#print axioms Dimz.Morfismos.caja_encaja
#print axioms Dimz.Morfismos.caja_no_refleja_ax3
#print axioms Dimz.Morfismos.duplicado_ax1
#print axioms Dimz.Morfismos.Uve.mono'
#print axioms Dimz.Morfismos.Uve.inter'
#print axioms Dimz.Morfismos.Uve.supQ
#print axioms Dimz.Morfismos.Uve.infQ
#print axioms Dimz.Morfismos.Uve.modQ
#print axioms Dimz.Morfismos.Uve.parQ
#print axioms Dimz.Morfismos.uve_ax5
#print axioms Dimz.Morfismos.uveC_nivel
#print axioms Dimz.Morfismos.uveC_iff
#print axioms Dimz.Morfismos.uveD_nivel
#print axioms Dimz.Morfismos.uveD_mono
#print axioms Dimz.Morfismos.uveD_inf
#print axioms Dimz.Morfismos.uve_encaja
#print axioms Dimz.Morfismos.uve_infimos
-- CFuncion
#print axioms Dimz.Morfismos.cfun_seleccion
#print axioms Dimz.Morfismos.cfun_saturada
#print axioms Dimz.Morfismos.saturada_sobre
#print axioms Dimz.Morfismos.invertible_iff
#print axioms Dimz.Morfismos.sobre_literal_falla
#print axioms Dimz.Morfismos.pdim_biyectiva
#print axioms Dimz.Morfismos.inf_de_iny
#print axioms Dimz.Morfismos.deg_par
#print axioms Dimz.Morfismos.par_iny
#print axioms Dimz.Morfismos.inf_Q
#print axioms Dimz.Morfismos.inf_Qpos
#print axioms Dimz.Morfismos.inf_caja
#print axioms Dimz.Morfismos.c_biyectiva
#print axioms Dimz.Morfismos.cong_Qpos
#print axioms Dimz.Morfismos.biy_de
#print axioms Dimz.Morfismos.ningun_axioma
#print axioms Dimz.Morfismos.T_no_c
-- Dual
#print axioms Dimz.Morfismos.Op.delta_op
#print axioms Dimz.Morfismos.Op.t_op
#print axioms Dimz.Morfismos.Op.cong_de_sucesores
#print axioms Dimz.Morfismos.Op.semicong_op
#print axioms Dimz.Morfismos.Op.cong_op
#print axioms Dimz.Morfismos.u_ind
#print axioms Dimz.Morfismos.Op.u_op
#print axioms Dimz.Morfismos.Op.sup_op
#print axioms Dimz.Morfismos.Op.inf_op
#print axioms Dimz.Morfismos.Op.mExiste_op
#print axioms Dimz.Morfismos.Op.dual_modelo
#print axioms Dimz.Morfismos.uve_u_de_sucesores
#print axioms Dimz.Morfismos.uve_sin_dual
#print axioms Dimz.Morfismos.ax3_Qpos
#print axioms Dimz.Morfismos.trasl_iso
#print axioms Dimz.Morfismos.inv_iso
#print axioms Dimz.Morfismos.pot_reticular
-- Reticulo
#print axioms Dimz.Morfismos.Reticular.mono
#print axioms Dimz.Morfismos.Reticular.esC
#print axioms Dimz.Morfismos.Reticular.comp
#print axioms Dimz.Morfismos.Reticular.conserva
#print axioms Dimz.Morfismos.compara
#print axioms Dimz.Morfismos.sup_mono
#print axioms Dimz.Morfismos.inf_mono
#print axioms Dimz.Morfismos.inf_unico
#print axioms Dimz.Morfismos.sup_unico
#print axioms Dimz.Morfismos.imagen_reticular
#print axioms Dimz.Morfismos.sup_Qpos
#print axioms Dimz.Morfismos.inf_Qpos'
#print axioms Dimz.Morfismos.proyeccion_no_ax3
-- Modelos
#print axioms Dimz.Morfismos.afin_en_lin
#print axioms Dimz.Morfismos.existe_beta
#print axioms Dimz.Morfismos.β_signo
#print axioms Dimz.Morfismos.Tv_cero
#print axioms Dimz.Morfismos.Tv_finito
#print axioms Dimz.Morfismos.Tv_ventana
#print axioms Dimz.Morfismos.Tv_mas
#print axioms Dimz.Morfismos.Tv_inj
#print axioms Dimz.Morfismos.Qpos_en_lin
-- HilbertOrden
#print axioms Dimz.Morfismos.Incl.punto
#print axioms Dimz.Morfismos.Incl.recta
#print axioms Dimz.Morfismos.Incl.plano
#print axioms Dimz.Morfismos.Incl.espacio
#print axioms Dimz.Morfismos.Incl.inj
#print axioms Dimz.Morfismos.Incl.col
#print axioms Dimz.Morfismos.Incl.separa
#print axioms Dimz.Morfismos.Incrustacion.incl
#print axioms Dimz.Morfismos.InclR.inj
#print axioms Dimz.Morfismos.InclR.pto
#print axioms Dimz.Morfismos.InclR.recta
#print axioms Dimz.Morfismos.InclR.pla
#print axioms Dimz.Morfismos.InclR.ptos
#print axioms Dimz.Morfismos.retro_def
#print axioms Dimz.Morfismos.InclR.sepEn
#print axioms Dimz.Morfismos.InclR.AxO2_retro
#print axioms Dimz.Morfismos.InclR.AxO1_retro
#print axioms Dimz.Morfismos.tres_puntos_no_AxO1

-- Paralelas
#print axioms Dimz.Morfismos.mEx_symm
#print axioms Dimz.Morfismos.mEx_mono
#print axioms Dimz.Morfismos.d_con
#print axioms Dimz.Morfismos.d_sin
#print axioms Dimz.Morfismos.semimod
#print axioms Dimz.Morfismos.arriba_comm
#print axioms Dimz.Morfismos.cubre
#print axioms Dimz.Morfismos.d_le_de_sin_testigo
#print axioms Dimz.Morfismos.paraleloDir_iff_testigo
#print axioms Dimz.Morfismos.testigo_bajo
#print axioms Dimz.Morfismos.paraleloDir_iff_testigo_bajo
#print axioms Dimz.Morfismos.testigo_imagen
#print axioms Dimz.Morfismos.conserva_iff
#print axioms Dimz.Morfismos.conserva_de_densa
#print axioms Dimz.Morfismos.conserva_de_meta
#print axioms Dimz.Morfismos.refleja_paralelas

-- Lineal
#print axioms Dimz.Morfismos.paso_libre
#print axioms Dimz.Morfismos.lin_t_iff
#print axioms Dimz.Morfismos.lin_incrusta
#print axioms Dimz.Morfismos.conm_map
#print axioms Dimz.Morfismos.lineal_encaja
#print axioms Dimz.Morfismos.corr_S
#print axioms Dimz.Morfismos.corr_inj
#print axioms Dimz.Morfismos.corr_conm
#print axioms Dimz.Morfismos.corrimiento

-- DualLin
#print axioms Dimz.Morfismos.forma_single
#print axioms Dimz.Morfismos.forma_sim
#print axioms Dimz.Morfismos.mem_perpS
#print axioms Dimz.Morfismos.perpS_anti
#print axioms Dimz.Morfismos.perpS_S
#print axioms Dimz.Morfismos.conm_perp
#print axioms Dimz.Morfismos.perp_perp
#print axioms Dimz.Morfismos.perp_inv
#print axioms Dimz.Morfismos.perp_le
#print axioms Dimz.Morfismos.lin_t_cubre
#print axioms Dimz.Morfismos.perp_t
#print axioms Dimz.Morfismos.dualidad_lin

-- ParalelasModelo
#print axioms Dimz.Morfismos.rho_ne
#print axioms Dimz.Morfismos.rho_Zv
#print axioms Dimz.Morfismos.eq_rho
#print axioms Dimz.Morfismos.mem_ob
#print axioms Dimz.Morfismos.P1_ap
#print axioms Dimz.Morfismos.P2_ap
#print axioms Dimz.Morfismos.P3_ap
#print axioms Dimz.Morfismos.ob_dosH
#print axioms Dimz.Morfismos.psi0
#print axioms Dimz.Morfismos.psi1
#print axioms Dimz.Morfismos.psi2
#print axioms Dimz.Morfismos.uve_casos
#print axioms Dimz.Morfismos.psi_forma
#print axioms Dimz.Morfismos.Tv_mono
#print axioms Dimz.Morfismos.Zv_mono
#print axioms Dimz.Morfismos.uve_t
#print axioms Dimz.Morfismos.dosH_t
#print axioms Dimz.Morfismos.psi_T
#print axioms Dimz.Morfismos.vec_ap
#print axioms Dimz.Morfismos.vec_ob
#print axioms Dimz.Morfismos.mem_L
#print axioms Dimz.Morfismos.psi_iny
#print axioms Dimz.Morfismos.psi_fuerte
#print axioms Dimz.Morfismos.uveA
#print axioms Dimz.Morfismos.uveB
#print axioms Dimz.Morfismos.uveD'
#print axioms Dimz.Morfismos.uveE
#print axioms Dimz.Morfismos.noSecantes_de_t
#print axioms Dimz.Morfismos.paralelas_de_t
#print axioms Dimz.Morfismos.uve_paralelas
#print axioms Dimz.Morfismos.dosH_u_arriba
#print axioms Dimz.Morfismos.ob3_le
#print axioms Dimz.Morfismos.psi_testigo
#print axioms Dimz.Morfismos.paralelas_no_pasan

-- Metrica
#print axioms Dimz.Morfismos.metrica_atras
#print axioms Dimz.Morfismos.inc_iny
#print axioms Dimz.Morfismos.inc_entre
#print axioms Dimz.Morfismos.III1_se_pierde
#print axioms Dimz.Morfismos.metrica_no_baja

-- Otros
#print axioms Dimz.Morfismos.criterio_ax3
#print axioms Dimz.Morfismos.proyJ_ap
#print axioms Dimz.Morfismos.proyJ_reticular
#print axioms Dimz.Morfismos.Qpos_sin_rombo
#print axioms Dimz.Morfismos.lin_no_en_Qpos
#print axioms Dimz.Morfismos.producto_incluye
#print axioms Dimz.Morfismos.producto_proyecta
#print axioms Dimz.Morfismos.iotaL_ap
#print axioms Dimz.Morfismos.extS_mono
#print axioms Dimz.Morfismos.mem_extS
#print axioms Dimz.Morfismos.extS_baja
#print axioms Dimz.Morfismos.extS_S
#print axioms Dimz.Morfismos.extS_mas
#print axioms Dimz.Morfismos.ext_encaja
#print axioms Dimz.Morfismos.mas_recta

-- Rombo
#print axioms Dimz.Morfismos.Rombo.mono'
#print axioms Dimz.Morfismos.Rombo.inter'
#print axioms Dimz.Morfismos.Rombo.supQ
#print axioms Dimz.Morfismos.Rombo.infQ
#print axioms Dimz.Morfismos.Rombo.modQ
#print axioms Dimz.Morfismos.Rombo.parQ
#print axioms Dimz.Morfismos.rombo_ax5
#print axioms Dimz.Morfismos.Nq_cero
#print axioms Dimz.Morfismos.mem_rS
#print axioms Dimz.Morfismos.rombo_casos
#print axioms Dimz.Morfismos.rombo_pasos
#print axioms Dimz.Morfismos.rombo_ne
#print axioms Dimz.Morfismos.Nq_iff
#print axioms Dimz.Morfismos.rombo_t
#print axioms Dimz.Morfismos.lin_t_de
#print axioms Dimz.Morfismos.paso_rombo
#print axioms Dimz.Morfismos.rho3_T
#print axioms Dimz.Morfismos.v01_mem
#print axioms Dimz.Morfismos.rho3_iny
#print axioms Dimz.Morfismos.rho3_encaja
#print axioms Dimz.Morfismos.rombo_med
#print axioms Dimz.Morfismos.rombo_alto
#print axioms Dimz.Morfismos.rombo_tres_puntos

-- Coatomos
#print axioms Dimz.Morfismos.S_suma
#print axioms Dimz.Morfismos.no_S
#print axioms Dimz.Morfismos.e_Se
#print axioms Dimz.Morfismos.Se_le
#print axioms Dimz.Morfismos.Se_dim
#print axioms Dimz.Morfismos.Se_conm
#print axioms Dimz.Morfismos.S_conm
#print axioms Dimz.Morfismos.Se_cero
#print axioms Dimz.Morfismos.e2_Om
#print axioms Dimz.Morfismos.omega_m
#print axioms Dimz.Morfismos.eq_de_dim
#print axioms Dimz.Morfismos.en_uno
#print axioms Dimz.Morfismos.e23_Om
#print axioms Dimz.Morfismos.CinfD
#print axioms Dimz.Morfismos.CsupD
#print axioms Dimz.Morfismos.co_no_secantes
#print axioms Dimz.Morfismos.co_coatomos
#print axioms Dimz.Morfismos.co_no_paralelas

-- Defecto
#print axioms Dimz.Morfismos.arriba_cong
#print axioms Dimz.Morfismos.abajo_cong
#print axioms Dimz.Morfismos.defecto_conserva

-- Automorfismos
#print axioms Dimz.Morfismos.lineal_iso
#print axioms Dimz.Morfismos.hN_e
#print axioms Dimz.Morfismos.gN_e
#print axioms Dimz.Morfismos.ico_suma
#print axioms Dimz.Morfismos.gh
#print axioms Dimz.Morfismos.hg
#print axioms Dimz.Morfismos.S_gen
#print axioms Dimz.Morfismos.no_basta_uno
