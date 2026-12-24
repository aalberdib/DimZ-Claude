# Cambios para el consolidado: morfismos

Los nombres entre comentarios marcan bloques listos para copiar. La vista previa
`vista-previa-morfismos.pdf` tiene la sección completa y se compiló aplicando estos cambios a una copia
del consolidado del 24 de diciembre (145 páginas).

1. **07-conjuntista.tex.** Insertar `seccion-morfismos.tex` (Sección `sec.morfismos`) después de la
   Sección `sec.sub` y antes de «Cardinalidad módulo congruencia» (`sec.ccard`). Etiquetas nuevas:
   `MO.D condiciones`, `MO.D morfismos`, `MO.P composicion`, `MO.O sobre`, `MO.T pdim`, `MO.P heredada`,
   `MO.E colapso`, `MO.P tdim`, `MO.T relT`, `MO.E noC`, `MO.T rigidez`, `MO.T conserva`,
   `MO.E necesarias`, `MO.E infimos`, `MO.C cocientes`, `MO.T encajes`, `MO.E encajes`, `MO.T iso`,
   `MO.T reticular`, `MO.E proyeccion`, `MO.C ax3`, `MO.E potencias`, `MO.E proyectar`,
   `MO.P traslaciones`, `MO.D dual`, `MO.T dual`, `MO.E dual`, `MO.P modelos`, `MO.C distrib`,
   `MO.T hilbert`, `MO.T orden`, `MO.E orden`, `MO.E paralelas`, `MO.O metrica`, `MO.O oficial`.

2. **07-conjuntista.tex, Sección `sec.sub`.** Tres retoques en «Relaciones que preservan o transforman la
   dimensión» y «Funciones de conglomerado»:

   Después de la prueba de la Proposición `S.P iso`:

<!-- isoT -->
```latex
\noindent Entre modelos del sistema mínimo basta suponer que $\varphi$ es una relación-T y una c-función
inyectiva y sobreyectiva módulo $\cong$: la equivalencia $AtB\Leftrightarrow\varphi(A)\,t'\,\varphi(B)$ es
entonces un teorema (Teoremas~\ref{MO.T rigidez} y~\ref{MO.T conserva}).
```

   «La congruencia componente a componente entre relaciones $r,s\subseteq\C_1\times\dots\times\C_n$ es de
   equivalencia» pasa a:

<!-- tuplas -->
```latex
La congruencia componente a componente entre $n$-tuplas de $\C_1\times\dots\times\C_n$ es de equivalencia.
```

   Al final de la subsección:

<!-- remite -->
```latex
Qué conserva cada una de estas nociones, y qué morfismos conservan cada axioma, está en la
Sección~\ref{sec.morfismos}.
```

3. **01-presentacion.tex**, Parte III: donde dice «subestructuras, cardinalidad, lema de corte», poner
   «subestructuras, morfismos (qué conserva cada uno, el teorema de rigidez de las incrustaciones, qué
   axiomas se reflejan o pasan a la imagen y dualidad), cardinalidad, lema de corte».

4. **10-lean.tex.** Agregar la biblioteca a la lista del primer párrafo, antes de `Congruencia`:

<!-- biblioteca -->
```latex
\texttt{Morfismos} (alcance de p-dim, relaciones-T y c-funciones, incrustaciones, encajes, morfismos reticulares y dualidad),
```

   y estas filas después de la de las Secciones `sec.conjuntista`--`sec.lineal`:

<!-- lean -->
```latex
Teorema~\ref{MO.T pdim}, Proposiciones~\ref{MO.P heredada}, \ref{MO.P tdim} & \lean{pdim\_biyectiva}, \lean{ningun\_axioma}, \lean{existe\_t\_iff}, \lean{heredada\_D2\_iff}, \lean{colapso\_sin\_estructura}, \lean{EsT.traslada}, \lean{tdim\_de\_T} \\ \hline
Teorema~\ref{MO.T relT}, Ejemplo~\ref{MO.E noC} & \lean{EsT.mono}, \lean{Mono.esC}, \lean{t\_de\_mono}, \lean{desigualdades}, \lean{T\_no\_c} \\ \hline
Teoremas~\ref{MO.T rigidez}, \ref{MO.T conserva}, Ejemplo~\ref{MO.E necesarias} & \lean{rigidez}, \lean{Incrustacion.conserva}, \lean{Incrustacion.mu}, \lean{Incrustacion.fuerte}, \lean{hex\_no\_refleja}, \lean{gancho\_no\_refleja}, \lean{suelto\_no\_refleja}, \lean{rejilla\_corbata} \\ \hline
Corolario~\ref{MO.C cocientes}, Teorema~\ref{MO.T encajes}, Ejemplo~\ref{MO.E encajes} & \lean{sin\_cocientes}, \lean{subconglomerado\_iff}, \lean{Encaje.ax2O}, \lean{Encaje.modularO}, \lean{sin\_cinco}, \lean{caja\_no\_refleja\_ax3}, \lean{duplicado\_ax1} \\ \hline
Teoremas~\ref{MO.T iso}, \ref{MO.T reticular} & \lean{Encaje.inverso}, \lean{iso\_axiomas}, \lean{ax1\_iff}, \lean{iso\_de\_T\_biyectiva}, \lean{imagen\_reticular}, \lean{proyeccion\_no\_ax3} \\ \hline
Proposición~\ref{MO.P traslaciones}.a, Teorema~\ref{MO.T dual} & \lean{trasl\_iso}, \lean{cong\_op}, \lean{u\_op}, \lean{dual\_modelo}, \lean{inv\_iso}, \lean{pot\_reticular} \\ \hline
Proposición~\ref{MO.P modelos}.a--c & \lean{sobre\_literal\_falla}, \lean{uve\_encaja}, \lean{afin\_en\_lin}, \lean{Qpos\_en\_lin} \\ \hline
Teoremas~\ref{MO.T hilbert}, \ref{MO.T orden} & \lean{Incrustacion.incl}, \lean{Incl.separa}, \lean{InclR.AxO1\_retro}, \lean{InclR.AxO2\_retro}, \lean{tres\_puntos\_no\_AxO1} \\ \hline
```

5. **11-abiertos.tex.** Un ítem nuevo al final de la lista:

<!-- abierto -->
```latex
\item \textit{Paralelismo e incrustaciones.} Una incrustación fuerte conserva la dirección común y refleja el
paralelismo, y no siempre lo conserva (Ejemplo~\ref{MO.E paralelas}). Falta una condición sobre la imagen, más
simple que la definición, que equivalga a conservarlo.
```

6. **lean_publico.** Agregar la carpeta `Morfismos` (11 archivos), su entrada en `lakefile.toml`
   (`name = "Morfismos"`, `globs = ["Morfismos.+"]`), en `defaultTargets` y en `LEEME.md`. Se compila sobre
   `lean_publico` sin tocar nada más. Los `#print axioms` están en `Morfismos/Axiomas.lean`.
