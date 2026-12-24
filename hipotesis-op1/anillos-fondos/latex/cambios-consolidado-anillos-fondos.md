# Cambios para el consolidado: anillos de fondos y alturas distintos

Los nombres entre comentarios marcan bloques listos para copiar. La vista previa
`vista-previa-anillos-fondos.pdf` tiene la sección, los dos modelos y el Apéndice C, y se compiló
aplicando estos cambios a una copia del consolidado del 24 de diciembre.

1. **03-hilbert.tex.** Insertar `seccion-anillos-fondos.tex` después de «El espacio es $K^n$»
   (`H.S espacio Kn`) y antes de «La congruencia en coordenadas» (`H.S congruencia`). Etiquetas nuevas:
   `H.S anillos fondos`, `H.D coordenada`, `H.T anillo orden`, `H.P solape`, `H.D enlace`, `H.L enlace`,
   `H.T mismo fondo`, `H.C criterio`, `H.P mismo techo`, `H.D grueso`, `H.T un anillo`,
   `H.C un anillo modelos`, `H.T dos anillos`, `H.T ventana arbitraria`, `H.T solape chico`,
   `H.O resumen anillos`. Cita `H.T vy completo` y `A.T receta`.

2. **09-modelos.tex.** Insertar `modelos-dos-anillos.tex` (Modelos `M.dosanillos` y `M.pegado`) después de
   `M.witt`, y estas filas en la tabla, antes de «Bloques»:

<!-- tabla -->
```latex
$\Lin\K_1\times\Lin\K_2$ & sí & no & no & -- & dos anillos sobre un fondo \\ \hline
Pegados $\times\,\Zfin$ & sí & no & no & -- & solapes de altura $1$ y $2$ \\ \hline
```

3. **11-abiertos.tex.** El ítem «Anillos de fondos distintos» queda resuelto. En su lugar va solo el caso que
   falta:

<!-- abierto -->
```latex
\item \textit{Anillos bajo un mismo techo.} En un modelo grueso todas las ventanas tienen el mismo anillo, y sin
esa propiedad puede haber varios (Subsección~\ref{H.S anillos fondos}). Dos ventanas con el mismo techo y un
hiperplano común tienen el mismo anillo si sus fondos tienen cota inferior común
(Proposición~\ref{H.P mismo techo}). Falta decidir si pasa lo mismo cuando los fondos no tienen cota inferior
común, el modelo no es grueso y la parte común de las ventanas tiene altura $1$ o $2$.
```

4. **10-lean.tex.** Agregar la biblioteca a la lista del primer párrafo, antes de `CongruenciaIII`:

<!-- biblioteca -->
```latex
\texttt{AnillosFondos} (comparación de los anillos de ventanas sobre fondos y con alturas distintos),
```

   y estas filas antes de la del Teorema `H.T congruencia`:

<!-- lean -->
```latex
Teorema~\ref{H.T anillo orden}, Proposición~\ref{H.P solape} & \lean{anillo\_de\_orden}, \lean{Coord.unico}, \lean{Coord.sub}, \lean{Coord.altura}, \lean{solape}, \lean{Coord.traslado} \\ \hline
Lema~\ref{H.L enlace}, Teorema~\ref{H.T mismo fondo} & \lean{Enl.trans}, \lean{union}, \lean{mismo\_fondo}, \lean{mismo\_fondo\_distintos} \\ \hline
Corolario~\ref{H.C criterio}, Proposición~\ref{H.P mismo techo} & \lean{criterio\_general}, \lean{mismo\_techo}, \lean{mismo\_techo\_general} \\ \hline
Teorema~\ref{H.T un anillo} & \lean{Tiene.sube}, \lean{anillos\_iguales}, \lean{anillo\_del\_modelo}, \lean{anillo\_del\_modelo\_minimo} \\ \hline
Corolario~\ref{H.C un anillo modelos} & \lean{lin\_coord}, \lean{afin\_coord}, \lean{dosH\_coord}, \lean{grueso\_clase\_lin}, \lean{grueso\_clase\_afin}, \lean{grueso\_clase\_dosH} \\ \hline
Teorema~\ref{H.T dos anillos} & \lean{dosAnillos\_minimo}, \lean{dos\_anillos}, \lean{dos\_anillos\_distintos}, \lean{no\_grueso}, \lean{ejemplo\_real\_complex} \\ \hline
Teorema~\ref{H.T ventana arbitraria} & \lean{modelo\_de\_orden}, \lean{ventana\_arbitraria} \\ \hline
Teorema~\ref{H.T solape chico} & \lean{Pega.pareja}, \lean{solape\_modelo}, \lean{solape\_uno}, \lean{solape\_dos}, \lean{solape\_dos\_cardinal}, \lean{solape\_dos\_finito}, \lean{ejemplo\_solape\_dos} \\ \hline
```

5. **01-presentacion.tex**, Parte II, después de «...y en $\Lin\K$ el anillo es $\K$ (en $\R^n$, $\R$)»: agregar
   «; si toda recta tiene tres puntos hay un solo anillo para todos los fondos y niveles, y sin esa propiedad
   puede haber varios, aun sobre el mismo fondo».

6. **lean_publico.** Agregar la carpeta `AnillosFondos` (9 archivos), su entrada en `lakefile.toml`
   (`name = "AnillosFondos"`, `globs = ["AnillosFondos.+"]`), en `defaultTargets` y en `LEEME.md`. Se
   compila sobre `lean_publico` sin tocar nada más. Importa `EspacioKn.Total`, `EspacioKn.Modelos`,
   `Resto.Absorcion`, `Resto.Rombo`, `Consolidado.Sistema`, `SinRombos.Modelos`,
   `HilbertIIIV.PequenosLin`, `Hilbert.PlanoNoDesargues` y `Dimz.Indep.Producto`. Enuncia el sistema con el
   Ax3$^+$ (`SistemaMinimo`), que es equivalente al vigente. Los `#print axioms` están en
   `AnillosFondos/Axiomas.lean`.
