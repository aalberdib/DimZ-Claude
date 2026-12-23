# Cambios para integrar en el consolidado (no aplicados aquí)

Preparado el 2026-12-20 sobre `consolidado/latex/Dimensiones_Z_opcion1_consolidado.tex` del
2026-12-20 23:11. Probado insertándolo en una copia: compila con pdflatex (80 páginas), sin
referencias indefinidas, sin cajas desbordadas y sin advertencias nuevas.

## 1. Sección nueva

Archivo: `seccion-noeuclidiana.tex` (rótulos `NE.*`, macros nuevas `\Kl` y `\LinO` con
`\providecommand`, que conviene mover al preámbulo).

Dónde: Parte II, entre `\section{Paralelismo}` y `\section{Orden y grupo II de Hilbert}`.
Se inserta justo antes del `\newpage` que precede a
`\section{Orden y grupo II de Hilbert}\label{sec.orden}`. Queda como Sección 13 y el orden pasa a 14.

## 2. Modelos nuevos en el Apéndice A

Archivo: `modelos-apendice.tex`, con los Modelos `M.omega` (familia `LinΩ`) y `M.klein` (Klein).
Dónde: en "Modelos del sistema mínimo", después de la línea
`\Lean{DosH, esDosH\_iff, sistema\_dosH, minimo\_dosH, hilbert\_dosH}` (fin del Modelo DosH).

El mismo archivo trae, comentadas, dos filas para la tabla de modelos (después de la fila de
`$\Dos\,\K$`) y siete filas para la tabla de correspondencia con Lean (después de la fila del
Teorema `8.T DosH`).

## 3. Correcciones en la Sección de Paralelismo

### 3.a Definición 8.D Playfair (el fondo puede ser ideal)

Reemplazar
```
En un conglomerado se lee sobre un fondo $o$ de nivel $d$, cualquiera en $\Z$ (también negativo),
como en la Sección~\ref{sec.hilbert}: un \textit{punto} es un objeto de nivel $d+1$ encima de $o$, una
\textit{recta} uno de nivel $d+2$ y un \textit{plano} uno de nivel $d+3$.
```
por
```
En un conglomerado se lee sobre un fondo de nivel $d$, cualquiera en $\Z$ (también negativo), real
como en la Sección~\ref{sec.hilbert} o ideal (Definición~\ref{NE.D fondo}): un \textit{punto} es un
objeto del fondo de nivel $d+1$, una \textit{recta} uno de nivel $d+2$ y un \textit{plano} uno de
nivel $d+3$.
```

### 3.b Observación "La existencia no se decide"

Motivo: con el fondo como objeto (lectura actual), la existencia falla en todo modelo, también en
`Af K` (Corolario `NE.C sin paralelas`, probado en Lean). En `Af K` vale sobre el fondo ideal.

Reemplazar el cuerpo de la observación por
```
Sobre un fondo que es objeto, la parte a) falla en todo modelo (Corolario~\ref{NE.C sin paralelas}).
Sobre un fondo ideal, el sistema mínimo no la decide: vale en $\Af\K$ sobre la cola $S_a$, $a\le0$,
donde $\pll$ es el paralelismo afín usual (Teorema~\ref{NE.T afin}), y falla en el modelo de Klein
(Corolario~\ref{NE.C klein}). También falla en LibreP, donde por un objeto de nivel $-k$ no pasa
ninguna paralela a una recta de nivel $1-k$, para todo $k\in\N$ (Proposición~\ref{8.P modelos}.c).
```

### 3.c "Resumen de Playfair" (tabla y párrafo)

En la frase de entrada, cambiar "Fijados un fondo $o$ de nivel $d\in\Z$ cualquiera" por
"Fijados un fondo de nivel $d\in\Z$ cualquiera, real o ideal". Reemplazar las filas de la tabla por
```
$\Af\K$, fondo ideal $S_a$ & sí & sí & exactamente una (geometría afín) \\
Klein, fondo ideal $S_a$ & no & sí & ninguna; infinitas no secantes (hiperbólica) \\
LibreP & no & sí & ninguna, para algunos $P$ y $\ell$ \\
cualquier modelo, fondo real & no & sí & ninguna (geometría proyectiva) \\ \hline
```
y en el párrafo que sigue, cambiar "La existencia depende del modelo: en la geometría sobre un fondo
de $\Lin\K$ dos rectas de un plano siempre se cortan (Proposición~\ref{O.P corte}), como en el
plano proyectivo, y no hay paralelas distintas; en $\Af\K$ se quitó un hiperplano y aparecen las
paralelas usuales." por "La existencia depende del fondo: sobre un fondo que es objeto dos rectas de
un plano siempre se cortan (Proposición~\ref{O.P corte}), en todo modelo, y no hay paralelas
distintas; sobre el fondo ideal de $\Af\K$, que es un hiperplano quitado, aparecen las paralelas
usuales, y sobre el de Klein no aparece ninguna (Sección~\ref{sec.noeuclid})."

### 3.d Ejemplo 8.E negativo (error: ℓ no está sobre el fondo o)

En el ejemplo, el fondo `o = S_{-4} + ⟨e0+e1+e2⟩` no está contenido en `ℓ = S_{-3} + ⟨e0, e1⟩`
(el vector `e0+e1+e2` tiene coordenada 2 no nula), así que `ℓ` no es una recta sobre `o`. Además,
por la Proposición `O.P corte`, sobre un fondo que es objeto no puede haber dos no secantes
coplanares. Con el fondo ideal `S_{-3}` el ejemplo es correcto tal cual (todos los objetos contienen
a `S_{-3}`, que no es objeto de `DosH` porque sus vectores tienen nulas las coordenadas 0 y 1).

Reemplazar
```
En $\Dos\,\K$ tómese el fondo $o=S_{-4}+\gen{e_0+e_1+e_2}$, de nivel $-3$, y
```
por
```
En $\Dos\,\K$ tómese el fondo ideal $S_{-3}$, de nivel $-3$ (no es objeto: sus vectores tienen
nulas las coordenadas $0$ y $1$), y
```
y
```
Sobre el fondo $o$, $P$ es un punto, $\ell,\ell',\ell''$ son rectas y $\Pi$ es el plano que las
contiene.
```
por
```
Sobre ese fondo, $P$ es un punto, $\ell,\ell',\ell''$ son rectas y $\Pi$ es el plano que las
contiene.
```

### 3.e Observación "Qué decide el sistema mínimo sobre el paralelismo"

Reemplazar el ítem
```
\item Existencia de Playfair: no se decide (vale en $\Af\K$; falla en LibreP y en $\Lin\K$).
```
por
```
\item Existencia de Playfair: falla sobre todo fondo que es objeto; sobre un fondo ideal no se
decide (vale en $\Af\K$, falla en Klein).
```

## 4. Problemas abiertos (opcional)

Se puede agregar: "Caracterizar los fondos ideales sin mencionar un modelo ambiente: ¿todo fondo
ideal de un modelo del sistema mínimo proviene de un subespacio oculto, como en la familia `LinΩ`?"

## 5. Agregado del 2026-12-20 (noche): asintóticas y ultraparalelas (solo incidencia)

La Sección "Fondos ideales y geometrías no euclidianas" ya está integrada. Este agregado es nuevo.

**5.a Subsección nueva.** Insertar el archivo `asintoticas-subseccion.tex` completo (sin las tres
líneas de comentario iniciales) justo después de
```
\Lean{klein\_no\_playfair}
```
y antes de `\subsection{El modelo afín sobre su fondo ideal: Playfair completo}`. Etiquetas nuevas:
`NE.S asint`, `NE.D concurre`, `NE.D asint`, `NE.T asint`. Usa solo macros existentes. Probado
insertado en una copia del consolidado del 2026-12-20 23:32: compila sin errores, sin referencias
indefinidas ni cajas desbordadas (87 páginas).

**5.b Tabla Lean del Apéndice.** Después de la fila de `Teorema~\ref{NE.T afin}`, agregar:
```
Definiciones~\ref{NE.D concurre} y~\ref{NE.D asint}, Teorema~\ref{NE.T asint} & \lean{Fondo.Concurre}, \lean{Fondo.Ultraparalelas}, \lean{Fondo.Asintoticas}, \lean{Fondo.no\_ambas}, \lean{concurre\_iff}, \lean{exterior\_existe}, \lean{polar\_e2}, \lean{borde\_c}, \lean{klein\_asintoticas\_ultraparalelas}, \lean{klein\_asintoticas\_negativo} \\ \hline
```

**5.c Lean.** Archivo nuevo `lean/NoEuclidiana/Asintoticas.lean` (sin `sorry`, axiomas estándar;
`axiomas.log` tiene ahora 36 resultados). Si la copia Lean del consolidado ya incluye
`NoEuclidiana/`, agregar este archivo y su `#print axioms`.

## 6. Agregado del 2026-12-21 (madrugada): asintóticas y orden

**6.a Subsección nueva.** Insertar `asint-orden-subseccion.tex` completo (sin las líneas de
comentario iniciales) al final de la Sección "Orden: existencia, independencia y modelos"
(`sec.ordenfinal`), justo antes de
```
\section{Pasch y perspectividad}\label{sec.paschaxo2}
```
Etiquetas nuevas: `OF.S asint`, `OF.D borde`, `OF.T asint`. Usa solo macros existentes.

**6.b Frase final de la subsección `NE.S asint`.** Reemplazar
```
de la teoría: es una no secante asintótica. Todo ocurre en niveles negativos y sin agregar axiomas; el orden (Sección~\ref{sec.orden}) no se usa.
```
por
```
de la teoría: es una no secante asintótica. Todo ocurre en niveles negativos y sin agregar axiomas; el orden (Sección~\ref{sec.orden}) no se usa. En la Subsección~\ref{OF.S asint} se ve que el orden da la misma distinción: la asintótica es el borde de las no secantes que pasan por un punto.
```

Probado: 6.a y 6.b sobre la copia del consolidado del 2026-12-21 03:10 compilan sin errores, sin
referencias indefinidas ni cajas desbordadas (98 páginas; la subsección queda como 15.7).

**6.c Tabla Lean del Apéndice.** Agregar la fila:
```
Definición~\ref{OF.D borde}, Teorema~\ref{OF.T asint} & \lean{Fondo.InteriorNS}, \lean{Fondo.BordeNS}, \lean{kSep}, \lean{secante\_dir}, \lean{secante\_t}, \lean{asintotica\_borde}, \lean{ultraparalela\_interior}, \lean{klein\_asintoticas\_orden}, \lean{klein\_asintoticas\_orden\_negativo} \\ \hline
```

**6.d Lean.** Archivo nuevo `lean/NoEuclidiana/AsintOrden.lean` (importa `NoEuclidiana.Asintoticas`
y `Orden.ModeloLin`; usa `linSep` y `lin_AxO1` tal como están). También cambia
`lean/NoEuclidiana/Asintoticas.lean`: el teorema queda como `klein_asint_ultra_de` (con las rectas
dadas) y `klein_asintoticas_ultraparalelas` se deduce de él; los nombres anteriores siguen. Sin
`sorry`; `axiomas.log` tiene 43 resultados, todos con propext, Classical.choice y Quot.sound.
