import FondosInternos.KleinAfin
import FondosInternos.SinParalelas

/-! `#print axioms` de los resultados de `FondosInternos`. -/

open Dimz Dimz.Sato Dimz.EstructuraConglomerado

-- Todo modelo, todo nivel
#print axioms Dimz.EstructuraConglomerado.alineables_iff_mu
#print axioms Dimz.EstructuraConglomerado.infimoIdeal_mono2
#print axioms Dimz.EstructuraConglomerado.FamiliaPuntos.fondo
#print axioms Dimz.EstructuraConglomerado.FamiliaPuntos.puntos_del_fondo
#print axioms Dimz.EstructuraConglomerado.FamiliaPuntos.ideal_iff
#print axioms Dimz.EstructuraConglomerado.Fondo.fondo_de_sus_puntos
#print axioms Dimz.EstructuraConglomerado.Fondo.fondo_iff
#print axioms Dimz.EstructuraConglomerado.Fondo.ideal_iff_puntos
#print axioms Dimz.EstructuraConglomerado.Fondo.degenerado_de_recta
#print axioms Dimz.EstructuraConglomerado.Fondo.maximo
#print axioms Dimz.EstructuraConglomerado.Fondo.sub_tri
#print axioms Dimz.EstructuraConglomerado.Fondo.tri_unico
#print axioms Dimz.EstructuraConglomerado.punto_entre
#print axioms Dimz.EstructuraConglomerado.mem_fondoDe
#print axioms Dimz.EstructuraConglomerado.fondoDe_real
-- LinΩ (todo cuerpo, toda región, todo nivel)
#print axioms Dimz.Sato.dicotomia
#print axioms Dimz.Sato.estrella
#print axioms Dimz.Sato.estrella_fondo
#print axioms Dimz.Sato.oculto_unico
#print axioms Dimz.Sato.ideal_iff_oculto
#print axioms Dimz.Sato.fondoOculto
#print axioms Dimz.Sato.fondo_sub_oculto
#print axioms Dimz.Sato.trianguloCerrado_omega
#print axioms Dimz.Sato.triangulo_eq_oculto
-- Lin K
#print axioms Dimz.Sato.linK_no_degenerado_real
#print axioms Dimz.Sato.haz_ideal
#print axioms Dimz.Sato.haz_sin_oculto
#print axioms Dimz.Sato.haz_degenerado
#print axioms Dimz.Sato.linK_fondo_ideal_degenerado
-- Klein y afín
#print axioms Dimz.Sato.fondoKlein_noDegenerado
#print axioms Dimz.Sato.klein_oculto
#print axioms Dimz.Sato.klein_triangulo
#print axioms Dimz.Sato.klein_maximo
#print axioms Dimz.Sato.klein_triangulo_negativo
#print axioms Dimz.Sato.afin_ideal_iff
-- Envolvente modular y propiedad del triángulo
#print axioms Dimz.ValMod.dicotomiaL
#print axioms Dimz.ValMod.estrellaL
#print axioms Dimz.EstructuraConglomerado.EnvolventeModular.alin_iff
#print axioms Dimz.EstructuraConglomerado.EnvolventeModular.trianguloCerrado
#print axioms Dimz.Sato.envolventeOmega
#print axioms Dimz.Sato.trianguloCerrado_omega'
#print axioms Dimz.LibreP.envolventeLibreP
#print axioms Dimz.LibreP.trianguloCerrado_libreP
#print axioms Dimz.EstructuraConglomerado.SinParalelas.lat
#print axioms Dimz.EstructuraConglomerado.SinParalelas.envolvente
#print axioms Dimz.EstructuraConglomerado.SinParalelas.trianguloCerrado_sin_paralelas
