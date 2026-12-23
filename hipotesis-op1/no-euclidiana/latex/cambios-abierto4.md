# Problema abierto 4 (asintóticas: incidencia y orden): cambios para el consolidado

Resultado: el problema queda **cerrado**. En todo fondo ideal F_a de Klein (a ≤ 0), todo plano, toda
recta ℓ, todo punto P fuera de ℓ y toda no secante m por P: asintótica ⟺ de borde, ultraparalela ⟺
interior, y siempre es una de las dos. No hay excepción. Todo está probado en Lean; no se cita nada.
Sin axiomas nuevos.

Probado en una copia de `consolidado/latex/partes` (la de hoy, 22-dic): `principal.tex` compila en
114 páginas, sin errores, sin referencias indefinidas y sin cajas desbordadas (`prueba-consolidado-abierto4.pdf`).
La subsección queda como 15.9; el lema 15.38, el teorema 15.39 y la observación 15.40.

## 1. `partes/05b-ordenfinal.tex`

a) Al final de la subsección `OF.S asint`, reemplazar

```
Que coincidan
para toda no secante por un punto es lo clásico en el plano de Klein, pero aquí solo está probado
para estas rectas; el caso general queda abierto (Apéndice~\ref{ap.abiertos}).
```

por

```
El Teorema~\ref{OF.T coinciden}
muestra que coinciden para toda no secante por todo punto, en todo plano de Klein.
```

b) A continuación (al final del archivo), agregar el contenido de `coinciden-subseccion.tex`
(subsección `OF.S coinciden`; etiquetas `OF.L iso`, `OF.T coinciden`, `OF.O sin asint`).
Solo usa macros que ya existen.

## 2. `partes/04c-noeuclidiana.tex`

Después de la frase «…la asintótica es el borde de las no secantes que pasan por un punto.»
(párrafo que sigue al Teorema `NE.T asint`), agregar:

```
 Por el Teorema~\ref{OF.T coinciden}, las dos distinciones coinciden en todo plano, para toda no secante por todo punto.
```

## 3. `partes/11-abiertos.tex`

Quitar el ítem `\item \textit{Asintóticas: incidencia y orden.} …` completo (hasta antes de
`\end{enumerate}`). Quedan 2 problemas abiertos. Si la presentación u otro lugar cuenta los
abiertos, actualizar el número.

## 4. `partes/10-lean.tex`

Agregar después de la fila de `Definición~\ref{OF.D borde}, Teorema~\ref{OF.T asint}`:

```
Lema~\ref{OF.L iso}, Teorema~\ref{OF.T coinciden} & \lean{iso\_perp}, \lean{iso\_temporal}, \lean{exterior\_gen}, \lean{ultra\_gen}, \lean{asint\_gen}, \lean{interior\_gen}, \lean{borde\_gen}, \lean{klein\_clasifica}, \lean{klein\_coinciden} \\ \hline
```

## 5. Lean público

- Copiar `lean/NoEuclidiana/Coinciden.lean` a `lean_publico/NoEuclidiana/Coinciden.lean`
  (importa `NoEuclidiana.AsintOrden`, que ya está). Comprobé que ningún nombre choca con los de
  `lean_publico`.
- Para el registro de axiomas, agregar al archivo de `#print axioms` del consolidado las 14 líneas de
  `lean/NoEuclidiana/AxiomasCoinciden.lean`. Resultado esperado (`lean/axiomas-coinciden.log`):
  todas usan solo `propext`, `Classical.choice`, `Quot.sound`.
- Si el consolidado cuenta los resultados de Lean, sumar los nuevos de `Coinciden.lean`
  (todos sin `sorry`).

## Probado en Lean y citado

- Probado en Lean: todo el Teorema 15.39 (los cuatro casos, la reducción a q(c) y la existencia de
  puntos exteriores) y el Lema 15.38.
- Citado: nada.
- Solo en el texto, no formalizado: el ejemplo de la Observación 15.40 (un plano cuya cónica no tiene
  puntos racionales; argumento elemental de descenso módulo 3). No interviene en el teorema.
