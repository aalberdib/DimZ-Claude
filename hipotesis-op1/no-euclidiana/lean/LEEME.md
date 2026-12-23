# Lean: modelos no euclidianos

Archivos nuevos (todos sin `sorry`; axiomas: propext, Classical.choice, Quot.sound, ver `axiomas.log`):

- `NoEuclidiana/Generales.lean`: teoremas del sistema mínimo, en todo nivel.
  `rectas_coplanares_se_cortan`, `playfair_existencia_falla_sobre_fondo`,
  `dos_no_secantes_ninguna_paralela`, `ninguna_paralela_por_P`.
- `NoEuclidiana/Omega.lean`: la familia `LinOmega K Ω` (subespacios conmensurables que contienen
  un vector de `Ω`), `sistema_omega` (cumple el sistema completo para todo cuerpo y todo `Ω ≠ ∅`),
  `omega_todo_nivel`.
- `NoEuclidiana/Klein.lean`: `Klein = LinOmega ℚ {q < 0}`, `sistema_klein`, `fondo_ideal`,
  `klein_plano_hiperbolico` (todo `a ≤ 0`), `klein_niveles_negativos` (`a = −4`).
- `NoEuclidiana/Fondo.lean`: definición de **fondo** (real o ideal) sin axiomas nuevos y GI1–GI8
  sobre todo fondo (GI6–GI8 en espacios generados); `PlayfairExiste`, `real_sin_paralelas`.
- `NoEuclidiana/KleinFondo.lean`: fondo ideal `F_a` de Klein (`fondoKlein`, `fondoKlein_ideal`,
  `fondoKlein_generado`, `espacio_klein`), `klein_hilbert_fondo_ideal`, `klein_hilbert_negativo`
  (niveles −4 a −1), `abierto_klein`, `klein_no_playfair`.
- `NoEuclidiana/AfinPlayfair.lean`: `afin_playfair_existencia` (Playfair en el modelo afín sobre
  el fondo ideal `S a`, todo `a ≤ 0`).
- `NoEuclidiana/Asintoticas.lean`: asintóticas y ultraparalelas solo con incidencia. Definiciones
  abstractas `Corta`, `Concurre`, `UltraEn`, `NoSecantesEn`, `Exterior`, `Ultraparalelas`,
  `Asintoticas`, `no_ambas`; en Klein: `concurre_iff` (vista desde cualquier punto exterior, una
  recta concurre con `ℓ, m` si y solo si contiene a `ℓ ∩ m`), `exterior_existe`, `polar_e2`,
  `borde_c`, `klein_asintoticas_ultraparalelas` (todo `a ≤ 0`), `klein_asintoticas_negativo`
  (`a = −4`: rectas en −2, plano en −1).
- `NoEuclidiana/AsintOrden.lean`: asintóticas y orden. `HazNoSec`, `HazSec`, `InteriorNS`,
  `BordeNS`; `kSep` (la separación `linSep` de `Lin ℚ` en los objetos de Klein), `kSep_de`,
  `secante_dir`, `secante_t`, `asintotica_borde`, `ultraparalela_interior`,
  `klein_asintoticas_orden` (todo `a ≤ 0`) y `klein_asintoticas_orden_negativo` (`a = −4`).
  Importa `Orden.ModeloLin` del consolidado (`lean_publico/Orden`, `Resto`, `Hilbert`).
- `NoEuclidiana/Axiomas.lean`: `#print axioms` (43 resultados).
- `NoEuclidiana/Coinciden.lean` (problema abierto 4): incidencia y orden coinciden en todo Klein.
  `iso_perp`, `iso_temporal` (vectores isótropos), `exterior_gen`, `concurre_gen`, `ultra_gen`,
  `asint_gen`, `interior_gen`, `borde_gen`, `klein_clasifica` y el teorema principal
  `klein_coinciden`: para todo `a ≤ 0`, todo plano, toda recta, todo punto fuera de ella y toda no
  secante `m` por ese punto, `Asintoticas ↔ BordeNS`, `Ultraparalelas ↔ InteriorNS` y siempre una de
  las dos. Importa `NoEuclidiana.AsintOrden`.
- `NoEuclidiana/AxiomasCoinciden.lean`: `#print axioms` de 14 resultados de `Coinciden.lean`
  (registro en `axiomas-coinciden.log`: solo propext, Classical.choice, Quot.sound).

Las bibliotecas `Dimz` y `Transitividad` son las de `consolidado/lean_publico`, sin cambios
(sin `Transitividad/Minimo.lean`, que importa `Consolidado`). Para compilar: copiar esas dos
carpetas aquí, `lake exe cache get`, `lake build Transitividad.PorDireccion` y luego
`lake env lean NoEuclidiana/<archivo>.lean` en el orden Generales, Omega, Klein, Fondo, KleinFondo, AfinPlayfair, Asintoticas, AsintOrden, Coinciden (antes compilar las dependencias de `Orden.ModeloLin`).
