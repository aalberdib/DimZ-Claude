# Cambios propuestos al consolidado (fondos descritos por sus puntos)

No se editó el consolidado. Probado en una copia (`prueba-insertada.pdf`, 94 p., sin errores, sin
referencias indefinidas ni overfull). Prefijo de rótulos: FI.

1. **Insertar** `seccion-fondos-internos.tex` dentro de la Sección «Fondos ideales y geometrías no
   euclidianas» (sec.noeuclid), inmediatamente antes de `\subsection{Resumen}` (queda como 13.7).
2. **Tabla de la familia LinΩ** (subsección «La familia LinΩ»), fila de `Lin K`:
   - antes: `$V$ & $\Lin\K$ & no hay fondos ideales: proyectiva (elíptica) \\`
   - después: `$V$ & $\Lin\K$ & proyectiva; fondos ideales degenerados \\`
   Motivo: el Ejemplo FI.E haz es un fondo ideal (degenerado) de Lin K en todo nivel; los no
   degenerados son reales (Corolario FI.C modelos.a).
3. **Apéndice C (problemas abiertos)**: reemplazar el ítem «Fondos ideales. Caracterizarlos sin
   mencionar un modelo ambiente…» por:
   ```
   \item \textit{Fondos ideales: la propiedad del triángulo.} Los fondos se describen sin modelo ambiente
   por sus puntos (Teorema~\ref{FI.T puntos}), y en $\LinO$ todo fondo no degenerado tiene un subespacio
   oculto y un fondo máximo descrito por tres de sus puntos (Teorema~\ref{FI.T estrella}); un fondo
   degenerado puede ser ideal sin subespacio oculto (Ejemplo~\ref{FI.E haz}). Falta saber si la propiedad
   del triángulo (Definición~\ref{FI.D triangulo}) se deduce del sistema mínimo; si vale, todo fondo no
   degenerado de todo modelo está en un único fondo máximo (Teorema~\ref{FI.T maximo}).
   ```
4. **Apéndice B (correspondencia con Lean)**: agregar las filas de `apendice-lean-filas.tex` después
   de la fila `Teorema~\ref{NE.T afin} & \lean{afin\_playfair\_existencia}`, y en el párrafo de
   bibliotecas, después de `\texttt{NoEuclidiana} (...)`, agregar
   `\texttt{FondosInternos} (fondos descritos por sus puntos, subespacio oculto), `.
5. **Lean**: copiar `fondos-internos/lean/FondosInternos/` a `lean_publico/` y agregar la biblioteca
   `FondosInternos` al lakefile (35 resultados, axiomas estándar, ver `axiomas.log`).
