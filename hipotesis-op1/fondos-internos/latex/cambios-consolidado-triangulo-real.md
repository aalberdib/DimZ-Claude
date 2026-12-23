# Cambios propuestos al consolidado: triángulos reales y dónde puede fallar la propiedad del triángulo

Problema abierto 3 del Apéndice C («Fondos ideales: envolvente modular»). No se editó el consolidado.
Probado en una copia de `consolidado/latex/partes/` del 22-12 00:33 (`prueba-insertada-triangulo-real.pdf`,
110 p.; la versión actual compila en 108 p.), sin errores, sin referencias indefinidas ni overfull.

1. **`partes/04c-noeuclidiana.tex`**: insertar `seccion-triangulo-real.tex` justo antes de
   `\subsection{Resumen}\label{NE.S resumen}` (después del párrafo que cierra «La propiedad del
   triángulo y las envolventes modulares»). Trae Definición FI.D real, Teorema FI.T real, Corolario FI.C real
   y Teorema FI.T falla.
2. **`partes/11-abiertos.tex`**: reemplazar el ítem `\item \textit{Fondos ideales: envolvente modular.} …`
   (hasta antes de `\item \textit{Asintóticas…`) por el contenido de `abiertos-item-envolvente.tex`.
3. **`partes/10-lean.tex`**: agregar las filas de `apendice-lean-filas-triangulo-real.tex` después de la
   fila `Corolario~\ref{FI.C triangulo} & …`.
4. **Lean**: copiar a `lean_publico/FondosInternos/` el archivo nuevo `TrianguloReal.lean` y el
   `Axiomas.lean` actualizado. La biblioteca queda con 60 resultados registrados, solo `propext`,
   `Classical.choice`, `Quot.sound` (`axiomas.log`), sin `sorry`.

Qué es Lean y qué es papel:
- Lean: todo lo de FI.D real, FI.T real, FI.C real y FI.T falla.
- Papel / conjetura: que la propiedad del triángulo valga para triángulos totalmente ideales; que todo
  modelo tenga envolvente modular. No hay contraejemplo.
