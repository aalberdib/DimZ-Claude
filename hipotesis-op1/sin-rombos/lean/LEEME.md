# Dimensiones en ℤ, opción 1: formalización en Lean 4

Acompaña al documento «Dimensiones en ℤ. Opción 1: M definido por el orden. Compendio de
axiomas, teoremas y modelos». Cada resultado del documento cita al pie el teorema de este proyecto.

Bibliotecas:
- `Dimz`: estructura, axiomas Ax1–Ax5, operadores ↑ y ↓, modelos e independencia.
- `Hilbert`: grupo I de Hilbert sobre un fondo de nivel arbitrario.
- `Consolidado`: sistema mínimo, equivalencias y resumen.
- `Canedo`: conglomerado monoidal y familia de ortantes.
- `IndepD`, `BaseMin`: preestructuras, normalización de `t`, Axioma D y base mínima (D0 como forma
  normal, D1 y D2 como teoremas).
- `Congruencia`: propiedad fundamental de la congruencia; familias finitas, fórmulas de cadena y
  teorema de incidencia.
- `Resto`: retículo sobre una cota, defecto de distributividad, regularidad pivotal.
- `DistribMin`: rombos y recíproco de Dedekind; distributividad en LibreP.
- `Secciones`: versión conjuntista, clases, subestructuras, cardinalidad, espectro, linealizables.
- `Abiertos`: lema de corte, clases (A)_C y cardinalidad de t_*(A) en todo modelo.
- `Orden`: separación compatible y grupo II de Hilbert; modelo Lin ℚ.
- `Transitividad`: paralelas por dirección, Playfair y el modelo DosH.
- `SinRombos`: puntos independientes, subretículos coordenados y caracterización de los
  subretículos sin rombos; aplicación a `Lin K`, `Afin K` y `DosH K` en todo nivel.

Compilación: toolchain en `lean-toolchain`, Mathlib según `lake-manifest.json`
(`lake exe cache get`). Con poca memoria, compilar archivo por archivo con
`lake env lean -DmaxSynthPendingDepth=3 Archivo.lean -o ...`.

Verificación: ningún `sorry`. Los archivos `Axiomas*.lean`, `CanedoAxiomas.lean`,
`DistribMinAxiomas.lean`, `SinRombosAxiomas.lean`, `BaseMin/Axiomas.lean`, `IndepD/Tabla.lean` y los `Resumen.lean` imprimen `#print axioms` de los
resultados principales; la salida está en `axiomas.log` (solo `propext`, `Classical.choice` y
`Quot.sound`).
