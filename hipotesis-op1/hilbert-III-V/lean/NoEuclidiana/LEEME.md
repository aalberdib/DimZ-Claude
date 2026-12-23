# DosHiperplanos.lean

Archivo nuevo; no modifica ningún archivo de `no-euclidiana/lean`. Se compila dentro de ese
proyecto (con `Dimz` y `Transitividad` de `consolidado/lean_publico`, como dice su LEEME):
copiar `DosHiperplanos.lean` y `AxiomasDH.lean` a `NoEuclidiana/`, compilar antes
`NoEuclidiana.KleinFondo` y `NoEuclidiana.AfinPlayfair`, y luego
`lake env lean NoEuclidiana/DosHiperplanos.lean`.

Sin `sorry`. Axiomas: propext, Classical.choice, Quot.sound (`axiomas.log`).

Resultados: `ns_omega`, `punto_de_omega`, `fondoOmega` (fondo de la cola en todo `LinΩ ℚ Ω` cuya
cola no tiene vectores de `Ω`), `dos_hiperplanos_plano`, `dos_hiperplanos_no_playfair`,
`OmegaK`, `zK`, `omegaK_no_playfair`, `dosH_no_playfair_negativo`, `lin_sin_paralelas`.

# PlanoNoDesargues.lean (22 dic)

Archivo nuevo; solo importa `Dimz.Lineal`. Se compila igual que el anterior:
`lake env lean NoEuclidiana/PlanoNoDesargues.lean`. Sin `sorry`. Axiomas: propext,
Classical.choice, Quot.sound (`axiomas-nodesargues.log`, generado con `AxiomasND.lean`).

Resultados: `RedAcotada`, `instProducto` (producto con un modelo graduado modular es modelo),
`producto_sistema`, `existe_nivel`, `ι` y transporte (`desargues_ι`, `generada_ι`),
`PlanoProy`, `Sub` (retículo de subespacios de un plano proyectivo, `instRedAcotada`),
`generada_plano`, `DesarguesInc`, `desargues_inc_de_ventana`, `ventana_plano_sin_desargues`,
`ventana_plano_sin_desargues_lin`.

# Trazas.lean (22 dic)

Archivo nuevo; importa `NoEuclidiana.DosHiperplanos`. Compilar después de ese:
`lake env lean NoEuclidiana/Trazas.lean`. Sin `sorry`. Axiomas: propext, Classical.choice,
Quot.sound (`axiomas-trazas.log`, generado con `AxiomasTrazas.lean`).

Resultados: `Hi`, `OmegaI`, `testigo`, `factOmegaI`, `dimRel_Hi`, `sup_span_inf`,
`LinOmega.dComun_omega`, `LinOmega.dComun_traza`, `LinOmega.paraleloDir_de_trazas`,
`LinOmega.trazas_comunes`, `LinOmega.paraleloDir_iff_trazas`, `omegaK_eq`,
`paraleloDir_iff_trazas_K` (conjetura de las trazas probada para todo `k ≥ 1`).
