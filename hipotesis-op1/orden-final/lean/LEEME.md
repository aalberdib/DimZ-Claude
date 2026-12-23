# Dimensiones en ℤ, opción 1: formalización en Lean 4

Acompaña al documento «Dimensiones en ℤ. Opción 1: M definido por el orden. Compendio de
axiomas, teoremas y modelos». Cada resultado del documento cita al pie el teorema de este proyecto.

Bibliotecas:
- `Dimz`: estructura, axiomas Ax1–Ax5, operadores ↑ y ↓, modelos e independencia.
- `Hilbert`: grupo I de Hilbert sobre un fondo de nivel arbitrario.
- `Consolidado`: sistema mínimo, equivalencias y resumen.
- `Canedo`: conglomerado monoidal y familia de ortantes.
- `IndepD`: independencia de D0, D1 y D2.
- `Resto`: retículo sobre una cota, defecto de distributividad, regularidad pivotal.
- `DistribMin`: rombos y recíproco de Dedekind; distributividad en LibreP.
- `Secciones`: versión conjuntista, clases, subestructuras, cardinalidad, espectro, linealizables.
- `Orden`: separación compatible y grupo II de Hilbert; modelo Lin ℚ.
- `Transitividad`: paralelas por dirección, Playfair y el modelo DosH.

Compilación: toolchain en `lean-toolchain`, Mathlib según `lake-manifest.json`
(`lake exe cache get`). Con poca memoria, compilar archivo por archivo con
`lake env lean -DmaxSynthPendingDepth=3 Archivo.lean -o ...`.

Verificación: ningún `sorry`. Los archivos `Axiomas*.lean`, `CanedoAxiomas.lean`,
`DistribMinAxiomas.lean`, `IndepD/Tabla.lean` y los `Resumen.lean` imprimen `#print axioms` de los
resultados principales; la salida está en `axiomas.log` (solo `propext`, `Classical.choice` y
`Quot.sound`).
- `OrdenFinal`: existencia e independencia del orden (AxO1, AxO2): rectas finitas e infinitas,
  caracterización de AxO1, la multiplicación como proyectividad, `Lin ℂ` sin orden en todo nivel,
  `Lin K` con `K` ordenado, modelos con `D ≡ 0`, transporte a `Af K` y `DosH K`.
  `OrdenFinal/Resumen.lean` imprime los axiomas de 51 resultados (`axiomas_ordenfinal.log`).
