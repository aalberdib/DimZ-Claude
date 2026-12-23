# Cambios para el consolidado (vuelta 4: propiedad del haz)

Probado en una copia de consolidado/latex/partes del 2026-12-22: principal.tex compila con 0 errores,
0 referencias indefinidas, 0 cajas desbordadas, 114 páginas (prueba-insertada-haz.pdf).

1. partes/04c-noeuclidiana.tex: insertar seccion-haz.tex completa justo antes de
   `\subsection{Resumen}\label{NE.S resumen}` (después del párrafo que sigue a FI.T falla).
   Etiquetas nuevas: FI.D haz, FI.T haz, FI.O haz.
2. partes/11-abiertos.tex: reemplazar el ítem «Fondos ideales: envolvente modular y triángulos
   totalmente ideales» por abiertos-item-haz.tex.
3. partes/10-lean.tex: agregar la fila de apendice-lean-filas-haz.tex después de la fila de
   Teorema~\ref{FI.T falla}.
4. Lean: fondos-internos/lean/FondosInternos/PropiedadHaz.lean (sin sorry); axiomas en axiomas.log
   (67 resultados, todos solo propext, Classical.choice, Quot.sound).

Lean probado: Definición FI.D haz y Teorema FI.T haz a), b), c).
Citado, no formalizado: Observación FI.O haz (Kahn 1980, Kantor 1974) y el párrafo final sobre
posibles contraejemplos.
