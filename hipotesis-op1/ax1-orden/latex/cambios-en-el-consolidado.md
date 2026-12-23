# Cambios para integrar «Ax1 y el orden» en el consolidado

Cambios propuestos; el .tex no se edita aquí.

1. **Subsección nueva.** Insertar `seccion-ax1-orden.tex` dentro de la Sección «Orden: existencia,
   independencia y modelos» (`sec.ordenfinal`), justo después de la Observación `OF.O sistema` y
   antes de `\subsection{El orden en cada modelo}`. Rótulos propios: `AO.*`.

2. **Observación `OF.O sistema`.** Reemplazar desde «Para Ax1 la respuesta depende de dónde se lea
   el orden.» hasta «sin teorema Lean propio.» por:

   > Para Ax1 la independencia también se mantiene, con el orden leído en el cociente, como en todo
   > el texto (Observación~\ref{AO.O lectura} y Teorema~\ref{AO.T independencia}).

3. **Apéndice C (Problemas abiertos).** Quitar el ítem «Ax1 con orden» (queda resuelto).

4. **Tabla de independencia (Teorema `6.T independencia`).** Agregar después de la tabla:

   > Con una separación compatible la independencia de Ax1 se mantiene: el duplicado de $S_n$ en
   > $\Lin\R$, para cualquier $n\in\Z$, falla Ax1 y tiene un orden no vacío en todo nivel
   > (Teorema~\ref{AO.T independencia}).

5. **Apéndice B (Lean).** Agregar las filas de `apendice-lean-filas.tex` a la tabla, y
   `\texttt{Ax1Orden} (Ax1 con orden)` a la lista de bibliotecas.

6. **Lean.** Copiar `ax1-orden/lean/Ax1Orden/` al proyecto `lean_publico`, agregar al `lakefile.toml`:

   ```
   [[lean_lib]]
   name = "Ax1Orden"
   globs = ["Ax1Orden.+"]
   ```

   y `"Ax1Orden"` a `defaultTargets`. `Ax1Orden/Resumen.lean` imprime `#print axioms`
   (salida en `ax1-orden/lean/axiomas.log`: solo `propext`, `Classical.choice`, `Quot.sound`).
