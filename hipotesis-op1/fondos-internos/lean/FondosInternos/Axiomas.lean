import FondosInternos.KleinAfin
import FondosInternos.SinParalelas
import FondosInternos.TrianguloReal
import FondosInternos.PropiedadHaz
import FondosInternos.TrianguloFalla
import FondosInternos.Diez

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
-- Triángulos reales y fondos ideales (sistema mínimo, todo modelo)
#print axioms Dimz.EstructuraConglomerado.delta_sup_alin
#print axioms Dimz.EstructuraConglomerado.plano_le
#print axioms Dimz.EstructuraConglomerado.bajo_de_dos_rectas
#print axioms Dimz.EstructuraConglomerado.estrella_real
#print axioms Dimz.EstructuraConglomerado.trianguloCerrado_real
#print axioms Dimz.EstructuraConglomerado.ptsTri_real
#print axioms Dimz.EstructuraConglomerado.maximo_real
#print axioms Dimz.EstructuraConglomerado.Fondo.real_maximo
#print axioms Dimz.EstructuraConglomerado.falla_en_un_plano
#print axioms Dimz.EstructuraConglomerado.Fondo.ideal_iff_sin_cota
#print axioms Dimz.EstructuraConglomerado.Fondo.real_de_sin_paralelas
#print axioms Dimz.EstructuraConglomerado.sin_cota_con_vertice
#print axioms Dimz.EstructuraConglomerado.ideal_sin_cota
#print axioms Dimz.EstructuraConglomerado.vertice_alineable

-- Propiedad del haz (vuelta 4)
#print axioms Dimz.EstructuraConglomerado.en_dos_rectas
#print axioms Dimz.EstructuraConglomerado.haz_triangulo
#print axioms Dimz.EstructuraConglomerado.haz_real
#print axioms Dimz.EstructuraConglomerado.EnvolventeModular.haz
#print axioms Dimz.EstructuraConglomerado.SinParalelas.haz_sin_paralelas
#print axioms Dimz.Sato.haz_omega
#print axioms Dimz.LibreP.haz_libreP

-- Sin envolvente modular (vuelta 5)
#print axioms Dimz.SinEnvolvente.producto
#print axioms Dimz.SinEnvolvente.producto_sistema
#print axioms Dimz.SinEnvolvente.GeoBloques.instRedLocal
#print axioms Dimz.SinEnvolvente.GeoBloques.modular_inter
#print axioms Dimz.SinEnvolvente.GeoBloques.mu_par'
#print axioms Dimz.SinEnvolvente.Witt.G
#print axioms Dimz.SinEnvolvente.Witt.M_sistema
#print axioms Dimz.SinEnvolvente.Witt.witt_haz_falla
#print axioms Dimz.SinEnvolvente.Witt.witt_no_haz
#print axioms Dimz.SinEnvolvente.Witt.witt_sin_envolvente
#print axioms Dimz.SinEnvolvente.Witt.witt_pares_ideales
#print axioms Dimz.SinEnvolvente.triangulo_falla_nivel
#print axioms Dimz.SinEnvolvente.triangulo_falla

-- Completación libre y triángulo sin condiciones (vuelta 6)
#print axioms Dimz.SinEnvolvente.Libre.inv_paso
#print axioms Dimz.SinEnvolvente.Libre.geo
#print axioms Dimz.SinEnvolvente.Libre.cuatro_ini
#print axioms Dimz.SinEnvolvente.Libre.completacion
#print axioms Dimz.SinEnvolvente.Diez.hip
#print axioms Dimz.SinEnvolvente.Diez.triangulo_no_sale
