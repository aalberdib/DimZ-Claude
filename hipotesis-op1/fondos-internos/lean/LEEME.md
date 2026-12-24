# Lean: fondos descritos sin modelo ambiente

Biblioteca `FondosInternos` (sin `sorry`; 35 resultados con solo `propext`, `Classical.choice`,
`Quot.sound`, ver `axiomas.log`). Usa `Dimz`, `Transitividad` y `NoEuclidiana` de
`consolidado/lean_publico` sin cambios.

- `Puntos.lean` (todo modelo del sistema mínimo, todo nivel): `Alineables`, `alineables_iff_mu`,
  `FamiliaPuntos`, `FamiliaPuntos.fondo`, `puntos_del_fondo`, `ideal_iff`, `Fondo.puntos`,
  `fondo_de_sus_puntos`, `fondo_iff`, `ideal_iff_puntos`, `NoDegenerado`, `degenerado_de_recta`,
  `ptsTri`, `TrianguloCerrado`, `familiaTri`, `Fondo.maximo`, `sub_tri`, `tri_unico`,
  `punto_entre`, `fondoDe`, `mem_fondoDe`, `fondoDe_real`.
- `Estrella.lean` (LinΩ, todo cuerpo, toda región, todo nivel): `dicotomia`, `estrella`,
  `estrella_fondo`, `oculto_unico`, `ideal_iff_oculto`, `fondoOculto`, `fondo_sub_oculto`,
  `triangulo`, `trianguloCerrado_omega`, `triangulo_eq_oculto`.
- `Haz.lean` (Lin K = LinΩ con Ω todo el espacio): `linK_no_degenerado_real`, `haz`, `fondoHaz`,
  `haz_ideal`, `haz_sin_oculto`, `haz_degenerado`, `linK_fondo_ideal_degenerado`.
- `KleinAfin.lean`: `fondoKlein_noDegenerado`, `klein_oculto`, `klein_triangulo`, `klein_maximo`,
  `klein_triangulo_negativo`, `OmegaA`, `afin_ideal_iff`.
- `Axiomas.lean`: `#print axioms`.

Compilación: copiar aquí `Dimz`, `Transitividad` y `NoEuclidiana` de `consolidado/lean_publico`,
`lake exe cache get` y compilar archivo por archivo con
`lake env lean -DmaxSynthPendingDepth=3 Archivo.lean -o ...` (lake build se queda sin memoria),
en el orden Puntos, Estrella, Haz, KleinAfin, Axiomas.

## Vuelta 4 y 5 (2026-12-22): haz, modelo sin envolvente y falla del triángulo

- `PropiedadHaz.lean`: propiedad del haz (cuatro objetos); haz ⇒ triángulo; vale con cota común
  y con envolvente modular.
- `ProductoLocal.lean`: `RedLocal` (geometría local graduada, puede no ser retículo) y el producto
  `G × Q` con `Q` graduado modular (p. ej. `Lin ℚ`) es `RedAfin`: sistema completo, todo nivel.
- `Bloques.lean`: geometrías de bloques ((i) tres puntos en un único bloque, (ii) dos bloques comparten
  0 o 2 puntos); sus planos forman una `RedLocal`.
- `Witt.lean`: la geometría de Witt `S(3,6,22)` (comprobada con `decide +kernel`, sin axiomas extra);
  en `W22 × Lin ℚ` falla el haz en todo nivel y no hay envolvente modular.
- `TrianguloFalla.lean`: con la configuración de cinco rectas, la propiedad del triángulo falla en todo
  nivel.
- `Completacion.lean`: completación libre de una configuración de puntos y bloques (dos bloques comparten
  a lo sumo dos puntos): `Libre.etapa`, `Libre.inv_paso`, `Libre.geo`, `Libre.cuatro_ini`,
  `Libre.completacion`.
- `Diez.lean`: la configuración de diez puntos cumple las hipótesis (`Diez.hip`, por `decide +kernel`) y
  `Diez.triangulo_no_sale`: hay una geometría de bloques cuyo producto con `Lin ℚ` cumple el sistema y en
  la que fallan la propiedad del triángulo y la del haz, en todo nivel, sin envolvente modular.
- `axiomas.log`: 86 resultados, 85 con `propext`, `Classical.choice`, `Quot.sound` y uno con `propext`,
  `Quot.sound`; sin `sorry`. Revisado e integrado en el consolidado el 2026-12-23.
