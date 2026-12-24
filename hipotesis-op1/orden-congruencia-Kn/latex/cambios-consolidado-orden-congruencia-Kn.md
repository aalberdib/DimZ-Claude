# Cambios para el consolidado: orden y congruencia en el espacio Kⁿ

Preparado sobre la versión de 135 páginas (la que usa el Ax3 por predecesores y sucesores). Con estos
cambios, una copia de prueba compila sin referencias rotas y queda en 141 páginas. No se agrega ningún
axioma. Los números de la vista previa son los de esa copia.

### 1. Sección nueva

Insertar `seccion-orden-congruencia-Kn.tex` en `03-hilbert.tex`, después de «La congruencia en
coordenadas» (`H.S congruencia`) y antes de «Ejemplos en niveles negativos».

Etiquetas nuevas: `H.S orden congruencia Kn`, `H.T orden Kn`, `H.T lados Kn`, `H.T separaciones Kn`,
`H.T congruencia Kn`, `H.T base Kn`, `H.P III4 Kn`, `H.T dato Kn`, `H.T fondos Kn`,
`H.P congruencia lin Kn`, `H.E congruencia Kn`, `H.O orden congruencia Kn`. Cita etiquetas que ya existen.

### 2. Lean

Copiar la carpeta `lean/OrdenCongruenciaKn` (14 archivos) en `lean_publico` y agregar en `lakefile.toml`
el nombre `"OrdenCongruenciaKn"` a `defaultTargets` y este bloque:

```toml
[[lean_lib]]
name = "OrdenCongruenciaKn"
globs = ["OrdenCongruenciaKn.+"]
```

En `LEEME.md` de `lean_publico`, una línea: «`OrdenCongruenciaKn`: orden y grupo III de Hilbert en el
espacio Kⁿ: un solo orden, dos lados de cada objeto, separaciones de una ventana y órdenes de K; igualdad
métrica ⟺ K conmutativo y pitagórico; ortocomplementación del hiperplano impropio; compatibilidad entre
planos y fondos; en todo nivel». Sumar `OrdenCongruenciaKn/Axiomas.lean` a la lista de archivos de axiomas.

### 3. `03-hilbert.tex`, observación final de la Subsección H.S congruencia

Dice:

```latex
Aquí la igualdad métrica se estudia en cada plano; queda abierto
cuándo las de todos los planos y niveles pueden elegirse compatibles entre sí.
```

Pasa a decir:

```latex
La
Subsección~\ref{H.S orden congruencia Kn} pasa del plano al espacio y prueba que las igualdades métricas de
todos los planos de una ventana pueden elegirse compatibles entre sí.
```

### 4. `01-presentacion.tex`, párrafo sobre los datos adicionales

Dice:

```latex
dato adicional de cada plano, y Arquímedes y Dedekind, del grupo V, son propiedades que un plano puede
tener o no (Subsecciones~\ref{H.S orden} y~\ref{H.S congruencia}).
```

Pasa a decir:

```latex
dato adicional de cada plano o de todo el espacio, y Arquímedes y Dedekind, del grupo V, son propiedades
que un plano puede tener o no (Subsecciones~\ref{H.S orden}, \ref{H.S congruencia}
y~\ref{H.S orden congruencia Kn}).
```

### 5. `01-presentacion.tex`, Organización, Parte II

Dice:

```latex
y el plano admite la congruencia del grupo III si y solo si el anillo es conmutativo y pitagórico;
```

Pasa a decir:

```latex
y el plano admite la congruencia del grupo III si y solo si el anillo es conmutativo y pitagórico; en el espacio $K^n$ vale lo mismo, con un solo orden y una sola igualdad métrica para todos los planos;
```

### 6. `10-lean.tex`, lista de bibliotecas

Dice:

```latex
\texttt{CongruenciaIII} (grupo III de Hilbert en coordenadas),
```

Pasa a decir:

```latex
\texttt{CongruenciaIII} (grupo III de Hilbert en coordenadas), \texttt{OrdenCongruenciaKn} (orden y grupo III en el espacio $K^n$),
```

### 7. `10-lean.tex`, tabla, después de la fila del Ejemplo H.E congruencia

Agregar estas filas:

```latex
Teoremas~\ref{H.T orden Kn}, \ref{H.T lados Kn} & \lean{EspAf.orden\_espacio}, \lean{EspAf.coordenada\_lado}, \lean{EspAf.dos\_lados\_objeto} \\ \hline
Teorema~\ref{H.T separaciones Kn} & \lean{EspAf.separacion\_unica}, \lean{EspAf.puntosDe}, \lean{EspAf.exists\_separacion} \\ \hline
Teorema~\ref{H.T congruencia Kn} & \lean{HilbertIIIE}, \lean{tieneIIIE\_iff}, \lean{EspAf.espacio\_III}, \lean{EspAf.espacio\_III\_plano}, \lean{EspAf.espacio\_III\_arq}, \lean{EspAf.espacio\_III\_completa} \\ \hline
Teorema~\ref{H.T base Kn} & \lean{representacionE}, \lean{congruencia\_de\_base}, \lean{EspAf.congruencia\_en\_coordenadas}, \lean{EspAf.espacio\_no\_unica} \\ \hline
Proposición~\ref{H.P III4 Kn} & \lean{III4\_iff}, \lean{III4\_base\_iff}, \lean{EspAf.III4\_en\_espacio} \\ \hline
Teorema~\ref{H.T dato Kn} & \lean{Ortocompl}, \lean{Ortocompl.nivel}, \lean{EspAf.ortocomplemento\_de\_III}, \lean{EspAf.ortocomplemento\_determina} \\ \hline
Teorema~\ref{H.T fondos Kn} & \lean{EspAf.restringe\_objeto}, \lean{EspAf.restringe\_plano}, \lean{Ortocompl.sube}, \lean{Ortocompl.baja}, \lean{EspAf.entre\_fondo}, \lean{EspAf.congruencia\_fondo} \\ \hline
Proposición~\ref{H.P congruencia lin Kn} & \lean{lin\_congruencia}, \lean{lin\_real}, \lean{lin\_racional}, \lean{lin\_real\_todo\_nivel} \\ \hline
```

### 8. `11-abiertos.tex`, punto 2 (se reemplaza)

Dice:

```latex
\item \textit{Congruencias compatibles entre planos y niveles.} En cada plano desarguesiano con
separación, el anillo de coordenadas decide si hay igualdad métrica con III.1--III.5, y la
perpendicularidad la determina (Teoremas~\ref{H.T congruencia} y~\ref{H.T congruencia dato}). Falta
saber cuándo las igualdades métricas de todos los planos y de todos los niveles pueden elegirse
compatibles entre sí. No se propone como axioma.
```

Pasa a decir:

```latex
\item \textit{Congruencias compatibles entre niveles.} Dentro de una ventana está resuelto: si un
plano admite igualdad métrica, hay una sola que sirve para todos los planos y, con separación coherente
entre niveles, para todos los fondos que están en el hiperplano impropio
(Teoremas~\ref{H.T congruencia Kn} y~\ref{H.T fondos Kn}). Falta saber si pueden elegirse compatibles
las de los fondos que no están en ese hiperplano y las de ventanas que no lo comparten, hasta cubrir
todo el modelo. No se propone como axioma.
```

### 9. `11-abiertos.tex`, punto 4 (se quita)

Dice:

```latex
\item \textit{Orden y congruencia en el espacio.} El orden y la igualdad métrica se leen en
coordenadas plano por plano (Subsecciones~\ref{H.S orden} y~\ref{H.S congruencia}). Falta llevar
esas lecturas al espacio $K^n$ (Subsección~\ref{H.S espacio Kn}).
```

Se quita: queda resuelto en la Subsección `H.S orden congruencia Kn`.

### 10. `05b-ordenfinal.tex`, Observación OF.O clasico, al final

Dice:

```latex
(por ejemplo $\K=\Q(i)$), está probado en la Subsección~\ref{OF.S general}.
\end{obs}
```

Pasa a decir:

```latex
(por ejemplo $\K=\Q(i)$), está probado en la Subsección~\ref{OF.S general}. La correspondencia entre
separaciones y órdenes está probada, en toda ventana generada con tres puntos por recta y Desargues, en el
Teorema~\ref{H.T separaciones Kn}.
\end{obs}
```

### 11. `05d-ordenfondos.tex`, Observación EF.O balance, parte d)

Dice:

```latex
$\Q(\sqrt2)$. Esta correspondencia es citada; los teoremas de la sección están en Lean.
```

Pasa a decir:

```latex
$\Q(\sqrt2)$. Dentro de cada ventana, la correspondencia está probada en el
Teorema~\ref{H.T separaciones Kn}.
```

## Cómo queda el Apéndice C

1. Coherencia entre niveles: sigue igual.
2. Congruencias compatibles entre niveles: resuelto dentro de una ventana para todos los planos y para los
   fondos del hiperplano impropio; sigue abierto para los demás fondos y para ventanas que no comparten ese
   hiperplano.
3. Anillos de fondos distintos: esta entrega no lo toca. Vale el texto de
   `anillos-fondos/latex/cambios-consolidado-anillos-fondos.md`, que lo reemplaza por «Anillos bajo un mismo techo».
4. Orden y congruencia en el espacio: cerrado, se quita.

Al integrar las dos entregas, el apéndice queda con tres problemas, en este orden: coherencia entre
niveles, congruencias compatibles entre niveles, anillos bajo un mismo techo.

## Integración junto con `anillos-fondos/`

Se probaron las dos entregas juntas en una copia del consolidado de 135 páginas: compila en 145 páginas, sin
etiquetas repetidas ni referencias rotas.

- **Orden en `03-hilbert.tex`:** «El espacio es Kⁿ», «Los anillos de fondos y alturas distintos»,
  «La congruencia en coordenadas», «Orden y congruencia en el espacio Kⁿ», «Ejemplos en niveles negativos».
- **Cambios que tocan el mismo archivo:** `01-presentacion.tex`, `03-hilbert.tex`, `10-lean.tex`,
  `11-abiertos.tex` y, en `lean_publico`, `lakefile.toml` y `LEEME.md`. Ninguno reemplaza el mismo texto que otro.
- **Agregado que solo vale con las dos entregas:** al final de la Observación `H.O orden congruencia Kn`, este
  párrafo. Se deduce de los dos teoremas que cita y no tiene un enunciado propio en Lean:

```latex
En un modelo grueso (Definición~\ref{H.D grueso}) con separación compatible, todas las ventanas generadas de
altura al menos $3$ tienen el mismo anillo $K$ (Teorema~\ref{H.T un anillo}). Por el
Teorema~\ref{H.T congruencia Kn}, o todas admiten igualdad métrica, sobre todo fondo de todo nivel, o no la
admite ninguna.
```
