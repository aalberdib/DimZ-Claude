import NoEuclidiana.KleinFondo
import NoEuclidiana.AfinPlayfair
import NoEuclidiana.Asintoticas
import NoEuclidiana.AsintOrden
import NoEuclidiana.DosHiperplanos
import NoEuclidiana.Trazas
import NoEuclidiana.Coinciden

open Dimz Dimz.Sato Dimz.EstructuraConglomerado

#print axioms rectas_coplanares_se_cortan
#print axioms playfair_existencia_falla_sobre_fondo
#print axioms dos_no_secantes_ninguna_paralela
#print axioms ninguna_paralela_por_P
#print axioms sistema_omega
#print axioms omega_todo_nivel
#print axioms sistema_klein
#print axioms fondo_ideal
#print axioms klein_plano_hiperbolico
#print axioms klein_niveles_negativos
#print axioms Fondo.sube_uno
#print axioms Fondo.GI1
#print axioms Fondo.GI2
#print axioms Fondo.GI3
#print axioms Fondo.GI4
#print axioms Fondo.GI5
#print axioms Fondo.GI6
#print axioms Fondo.GI7_recta
#print axioms Fondo.GI7_plano
#print axioms Fondo.GI8
#print axioms Fondo.real_sin_paralelas
#print axioms abierto_klein
#print axioms fondoKlein_ideal
#print axioms fondoKlein_generado
#print axioms espacio_klein
#print axioms klein_hilbert_fondo_ideal
#print axioms klein_hilbert_negativo
#print axioms klein_no_playfair
#print axioms Afin.afin_playfair_existencia
#print axioms Fondo.no_ambas
#print axioms concurre_iff
#print axioms exterior_existe
#print axioms polar_e2
#print axioms borde_c
#print axioms klein_asintoticas_ultraparalelas
#print axioms klein_asintoticas_negativo
#print axioms kSep_de
#print axioms secante_dir
#print axioms secante_t
#print axioms asintotica_borde
#print axioms ultraparalela_interior
#print axioms klein_asintoticas_orden
#print axioms klein_asintoticas_orden_negativo

section DosHiperplanos
open Dimz.Sato
#print axioms dos_hiperplanos_plano
#print axioms dos_hiperplanos_no_playfair
#print axioms omegaK_no_playfair
#print axioms dosH_no_playfair_negativo
#print axioms lin_sin_paralelas
#print axioms fondoOmega
end DosHiperplanos

section Trazas
open Dimz Dimz.Sato
#print axioms LinOmega.paraleloDir_iff_trazas
#print axioms LinOmega.trazas_comunes
#print axioms LinOmega.paraleloDir_de_trazas
#print axioms LinOmega.dComun_traza
#print axioms paraleloDir_iff_trazas_K
#print axioms omegaK_eq
#print axioms dimRel_Hi
end Trazas

section Coinciden
open Dimz Dimz.Sato Dimz.EstructuraConglomerado

#print axioms iso_perp
#print axioms iso_temporal
#print axioms proy_perp
#print axioms exterior_gen
#print axioms ultra_gen
#print axioms asint_gen
#print axioms pencil_dir
#print axioms secante_iff
#print axioms line_of
#print axioms kSep_gen
#print axioms interior_gen
#print axioms borde_gen
#print axioms klein_coinciden
#print axioms klein_clasifica
end Coinciden
