# Cambios para el consolidado: anillos bajo un mismo techo

Cierra el tercer problema del Apéndice C. Los nombres entre comentarios marcan bloques listos para copiar.
`vista-previa-mismo-techo.pdf` tiene la sección, el modelo y el Apéndice C; se compiló aplicando estos cambios a una copia del consolidado de 145 páginas.

1. **03-hilbert.tex.** Insertar `seccion-mismo-techo.tex` antes de la Observación `H.O resumen anillos`. Etiquetas nuevas:
   `H.L sucesor m`, `H.T mismo techo`, `H.T excepcion techo`, `H.P techo enlazado`. Cita `H.P mismo techo`, `H.P solape`,
   `H.L enlace`, `H.T vy completo`, `H.T solape chico`, `H.T mismo fondo` y `A.T receta`. La Proposición `H.P mismo techo` se queda
   como está: es el primer paso de la prueba.

2. **03-hilbert.tex**, tabla de la Observación `H.O resumen anillos`: reemplazar la fila
   «El techo y un hiperplano, con $m(o_1,o_2)$» por estas dos:

<!-- resumen -->
```latex
El techo y un hiperplano & $D_1\cong D_2$, salvo la fila siguiente \\ \hline
El techo y un hiperplano, dos planos con fondos \nsnombre\ sin $m$ & solo el mismo cardinal \\ \hline
```

3. **09-modelos.tex.** Insertar `modelo-mismo-techo.tex` (Modelo `M.pegatecho`) después de `M.pegado`, y esta fila en la tabla,
   después de la de «Pegados»:

<!-- tabla -->
```latex
Planos pegados por arriba $\times\,\Zfin$ & sí & sí & no & -- & mismo techo, dos anillos \\ \hline
```

4. **11-abiertos.tex.** Quitar el ítem «Anillos bajo un mismo techo». No deja ningún caso abierto.

5. **10-lean.tex.** Después de la fila del Teorema `H.T solape chico`:

<!-- lean -->
```latex
Lema~\ref{H.L sucesor m}, Teorema~\ref{H.T mismo techo} & \lean{sucesor\_con\_m}, \lean{mismo\_techo\_alto}, \lean{mismo\_techo\_tres}, \lean{mismo\_techo\_total}, \lean{mismo\_techo\_finito}, \lean{mismo\_techo\_minimo} \\ \hline
Teorema~\ref{H.T excepcion techo} & \lean{PegaT.sup\_ex}, \lean{PegaT.inf\_ex}, \lean{PegaT.par\_ex}, \lean{modelo\_de\_pega}, \lean{techo\_modelo}, \lean{ejemplo\_techo} \\ \hline
Proposición~\ref{H.P techo enlazado} & \lean{haz}, \lean{baja\_a\_haz}, \lean{techo\_enlazados} \\ \hline
```

6. **lean_publico.** Copiar los 4 archivos de `lean/AnillosFondos/` a la carpeta `AnillosFondos` que ya está ahí. La entrada
   `AnillosFondos.+` del `lakefile.toml` ya los incluye. No cambian ningún archivo existente. Enuncian el sistema como
   `SistemaMinimo` (con el Ax3$^+$), equivalente al vigente.
