# Cambios para el consolidado: congruencias compatibles en todo el modelo

Preparado sobre la versión de 145 páginas. Con estos cambios, una copia de prueba compila sin referencias
rotas ni etiquetas repetidas y queda en 150 páginas. No se agrega ningún axioma.

## 1. Sección nueva

Insertar `seccion-congruencias-compatibles.tex` en `03-hilbert.tex`, después de «Orden y congruencia en el
espacio Kⁿ» (`H.S orden congruencia Kn`) y antes de «Ejemplos en niveles negativos».

Etiquetas nuevas: `H.S congruencias compatibles`, `H.D familia compatible`, `H.T familia compatible`,
`H.C una ventana decide`, `H.C lin compatibles`, `H.O compatibles paralelas`, `H.P compatibles producto`,
`H.T sin familia`, `H.O alcance compatibles`, `H.E compatibles`.

## 2. Lean

Copiar la carpeta `lean/CongruenciaGlobal` (11 archivos) en `lean_publico` y agregar en `lakefile.toml` el
nombre `"CongruenciaGlobal"` a `defaultTargets` y este bloque:

```toml
[[lean_lib]]
name = "CongruenciaGlobal"
globs = ["CongruenciaGlobal.+"]
```

En `LEEME.md` de `lean_publico`, una línea: «`CongruenciaGlobal`: congruencias compatibles en todo el
modelo: una familia de perpendicularidades sobre todos los fondos y techos si toda ventana es un Kⁿ con K
pitagórico; una ventana con congruencia decide las demás; Lin K ⟺ K pitagórico; Lin K₁ × Lin K₂;
contraejemplo sin tres puntos por recta; en todo nivel». Sumar `CongruenciaGlobal/Axiomas.lean` a la lista de
archivos de axiomas.

## 3. Texto

### Observación H.O orden congruencia Kn

<!-- 03-hilbert.tex -->
Dice:

```latex
con separación coherente entre niveles, para todos los fondos que están en $I$. Queda abierto qué pasa con
los fondos que no están en $I$ y con ventanas que no comparten el hiperplano impropio
(Apéndice~\ref{ap.abiertos}).
```

Pasa a decir:

```latex
con separación coherente entre niveles, para todos los fondos que están en $I$. La
Subsección~\ref{H.S congruencias compatibles} trata los fondos que no están en $I$ y las ventanas que no
comparten el hiperplano impropio.
```

### Apéndice C, punto 2

<!-- 11-abiertos.tex -->
Dice:

```latex
\item \textit{Congruencias compatibles entre niveles.} Dentro de una ventana está resuelto: si un
plano admite igualdad métrica, hay una sola que sirve para todos los planos y, con separación coherente
entre niveles, para todos los fondos que están en el hiperplano impropio
(Teoremas~\ref{H.T congruencia Kn} y~\ref{H.T fondos Kn}). En un modelo grueso todas las ventanas tienen el
mismo anillo, así que todas admiten igualdad métrica o ninguna (Observación~\ref{H.O orden congruencia Kn}).
Falta saber si pueden elegirse compatibles las de los fondos que no están en ese hiperplano y las de
ventanas que no lo comparten, hasta cubrir todo el modelo. No se propone como axioma.
```

Pasa a decir:

```latex
\item \textit{Congruencias compatibles en modelos que no son gruesos.} En un modelo grueso, sin paralelas y con
toda ventana generada, el problema está resuelto: si una ventana admite igualdad métrica, la admiten todas y se
pueden elegir compatibles en todos los niveles (Corolario~\ref{H.C una ventana decide}); lo mismo vale en
$\Af\K$ y $\Dos\,\K$ con $\K$ pitagórico y en productos con dos anillos. Sin tres puntos por recta, las
perpendicularidades de todas las ventanas pueden no ser compatibles (Teorema~\ref{H.T sin familia}). Falta
saber si, en un modelo que no es grueso y cuyas ventanas generadas con tres puntos por recta admiten todas
igualdad métrica, los datos de esas igualdades métricas pueden elegirse compatibles
(Observación~\ref{H.O alcance compatibles}), y qué pasa en los modelos gruesos con paralelas que no están en un
modelo grueso sin ellas o que tienen ventanas no generadas. No se propone como axioma.
```

### Presentación, Parte II

<!-- 01-presentacion.tex -->
Dice:

```latex
en el espacio $K^n$ vale lo mismo, con un solo orden y una sola igualdad métrica para todos los planos;
```

Pasa a decir:

```latex
en el espacio $K^n$ vale lo mismo, con un solo orden y una sola igualdad métrica para todos los planos; y si toda recta tiene tres puntos, las igualdades métricas de todas las ventanas, en todos los niveles, pueden elegirse compatibles;
```

### Lean, lista de bibliotecas

<!-- 10-lean.tex -->
Dice:

```latex
\texttt{OrdenCongruenciaKn} (orden y grupo III en el espacio $K^n$),
```

Pasa a decir:

```latex
\texttt{OrdenCongruenciaKn} (orden y grupo III en el espacio $K^n$), \texttt{CongruenciaGlobal} (congruencias compatibles en todo el modelo),
```

### Lean, tabla

<!-- 10-lean.tex -->
Dice:

```latex
Proposición~\ref{H.P congruencia lin Kn} & \lean{lin\_congruencia}, \lean{lin\_real}, \lean{lin\_racional}, \lean{lin\_real\_todo\_nivel} \\ \hline
```

Pasa a decir:

```latex
Proposición~\ref{H.P congruencia lin Kn} & \lean{lin\_congruencia}, \lean{lin\_real}, \lean{lin\_racional}, \lean{lin\_real\_todo\_nivel} \\ \hline
Teorema~\ref{H.T familia compatible} & \lean{Compatible}, \lean{punto\_ideal}, \lean{paso\_existe}, \lean{paso\_unico}, \lean{compatibles}, \lean{igualdad\_en\_ventana}, \lean{congruencias\_compatibles} \\ \hline
Corolarios~\ref{H.C una ventana decide}, \ref{H.C lin compatibles} & \lean{ventanas\_red}, \lean{cierre}, \lean{lin\_cierre}, \lean{lin\_real\_cierre} \\ \hline
Proposición~\ref{H.P compatibles producto} & \lean{Compatible.prod}, \lean{ventana\_en\_factor}, \lean{prod\_cierre}, \lean{dos\_anillos\_cierre} \\ \hline
Teorema~\ref{H.T sin familia} & \lean{pega\_cartas}, \lean{ciclo\_no}, \lean{contraejemplo} \\ \hline
```
