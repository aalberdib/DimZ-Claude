# Cambios propuestos al consolidado: propiedad del triángulo y envolventes modulares

La sección «Fondos descritos por sus puntos» (FI) ya está en el consolidado. Estos cambios la
completan. No se editó el consolidado. Probado en una copia del consolidado actual
(`prueba-insertada-triangulo.pdf`, 95 p., sin errores, sin referencias indefinidas ni overfull).

1. **Reemplazar** la Observación `FI.O otros` («Otros modelos», el bloque `\begin{obs}[Otros modelos] … \end{obs}`
   justo antes de `\subsection{Resumen}` en sec.noeuclid) por el contenido de `seccion-triangulo.tex`
   (Definición FI.D envolvente, Teorema FI.T envolvente, Corolario FI.C triangulo y un párrafo final).
2. **Párrafo después de la Definición FI.D triangulo**: cambiar
   «el Teorema~\ref{FI.T estrella} la demuestra en toda la familia $\LinO$, y no se sabe si se deduce del
   sistema mínimo (Apéndice~\ref{ap.abiertos}).»
   por
   «el Teorema~\ref{FI.T estrella} la demuestra en toda la familia $\LinO$, el Corolario~\ref{FI.C triangulo}
   en todo modelo sin paralelas y en LibreP, y no se sabe si se deduce del sistema mínimo
   (Apéndice~\ref{ap.abiertos}).»
3. **Apéndice C**: reemplazar el ítem «Fondos ideales: la propiedad del triángulo. …» por:
   ```
   \item \textit{Fondos ideales: envolvente modular.} Los fondos se describen sin modelo ambiente por
   sus puntos (Teorema~\ref{FI.T puntos}), y todo modelo con envolvente modular tiene la propiedad del
   triángulo (Teorema~\ref{FI.T envolvente}), en particular todo modelo sin paralelas, toda la familia
   $\LinO$ y LibreP (Corolario~\ref{FI.C triangulo}); un fondo degenerado puede ser ideal sin subespacio
   oculto (Ejemplo~\ref{FI.E haz}). Falta saber si todo modelo del sistema mínimo tiene una envolvente
   modular, o al menos la propiedad del triángulo; un modelo donde esta falle no puede tener envolvente
   modular. No se propone como axioma.
   ```
4. **Apéndice B**: agregar las filas de `apendice-lean-filas-triangulo.tex` después de la fila
   `Corolario~\ref{FI.C modelos}, Ejemplo~\ref{FI.E haz} & …`.
5. **Lean**: copiar a `lean_publico/FondosInternos/` los archivos nuevos `Envolvente.lean` y
   `SinParalelas.lean` (y `Axiomas.lean` actualizado). Total de la biblioteca: 46 resultados con solo
   `propext`, `Classical.choice`, `Quot.sound` (`axiomas.log`), sin `sorry`.
