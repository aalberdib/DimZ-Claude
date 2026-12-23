# Ax1 con orden (abierto del Apéndice C) — resuelto

Fecha: 2026-12-20.

## Lectura
El orden del sistema se lee en el cociente C/≅ (así lo define el texto en sec.hilbert y sec.orden;
en Lean AxO1S/AxO2S viven en la EstructuraO del cociente, Hilbert.Puente, que no usa Ax1; ↑ y ↓ son
únicos salvo ≅, así que (O2) solo es función en el cociente). La lectura en el conglomerado
contradice el texto: en Q^× la recta 1/5 sobre el fondo 1/30 tendría 4 objetos (±1/15, ±1/10) y
Q^× perdería la separación vacía que le da OF.T distrib, aunque cumple Ax1.

## Resultado
Ax1 sigue siendo independiente con el orden. Para todo n ∈ ℤ, el duplicado de S_n en Lin ℝ
(copia a0' con los mismos predecesores que S_n y un solo sucesor) falla Ax1, cumple D0–D2 y
Ax2–Ax5, y su cociente es Lin ℝ con el nivel; la separación por razón doble pasa: (O1) y (O2),
no vacía en todo nivel. En general: duplicar cualquier objeto de un modelo con ≅ = igualdad no
cambia el cociente ni el orden (dup_orden). Ax1 es el único axioma que mira dentro de las clases
de congruencia; ninguna condición sobre el cociente lo implica.

## Entregables
- lean/Ax1Orden/Duplicado.lean, Resumen.lean: sin sorry; axiomas.log solo estándar.
  Compilado sobre una copia de consolidado/lean_publico + lib Ax1Orden (lakefile: [[lean_lib]] Ax1Orden).
- latex/seccion-ax1-orden.tex: subsección «Ax1 y el orden» (rótulos AO.*), va en sec.ordenfinal
  después de la Observación OF.O sistema y antes de «El orden en cada modelo».
- latex/apendice-lean-filas.tex: filas para la tabla del Apéndice B.
- latex/cambios-en-el-consolidado.md: los 6 cambios (incluye quitar el ítem 4 del Apéndice C).
- latex/prueba-consolidado-con-seccion.pdf: consolidado vigente (20-12, ~23:55 UTC) con los cambios,
  pdflatex 3 pasadas, 90 p., sin errores ni referencias indefinidas. inserta-en-copia.py aplica los
  cambios a una copia.
