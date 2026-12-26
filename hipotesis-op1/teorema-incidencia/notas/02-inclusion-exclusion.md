# Qué falla en la inclusión-exclusión y qué usar en su lugar

## El paso que se rompe
Al agregar un objeto, el Ax4 da siempre δ(S↑A) = δS + δA − δ(S↓A). La inclusión-exclusión reemplaza (S↑A)↓B por
(S↓B)↑(A↓B). Eso es la ley distributiva, y los axiomas no la dan. La diferencia de niveles es el defecto D(B,S,A) ≥ 0.
El teorema de incidencia no hace ese reemplazo; por eso vale siempre.

## Fórmula exacta
δ(Sₙ) = IE − E, con E = Σ_J (−1)^{|J|+1} Σ_{i+1<mín J} D(A_J, S_i, A_{i+1}).
- Con tres objetos E = D ≥ 0: la inclusión-exclusión nunca se queda corta.
- Desde cuatro objetos E no tiene signo.

Sobre la cola S_n de Lin K, para todo entero n:

| Familia | IE | Nivel real | Suma de capas |
|---|---|---|---|
| Rombo: tres rectas de un plano por un punto | n+3 | n+2 | n+3 |
| Cuatro puntos en posición general | n+4 | n+3 | n+4 |
| Cuatro rectas de un plano, sin tres concurrentes | n+2 | n+3 | n+6 |
| Rombo y su techo | n+2 | n+2 | n+3 |

La última fila muestra que la cuenta puede salir bien por casualidad.

## Cuándo no aplicarla
Se calcula la suma de capas. La capa de J es el nivel de A_J menos el nivel del supremo de los A_J↓Aᵢ con i fuera de J; la capa
de la familia completa es el nivel de su ínfimo.
- Siempre: nivel del supremo ≤ suma de capas.
- Si son iguales, no hay rombos y la inclusión-exclusión se puede usar.
- Si no son iguales, hay un rombo y no se debe usar.

No bastan como prueba: que todas las ternas de la familia estén bien (cuatro puntos), ni que IE dé el número correcto (rombo y
techo).

Casos seguros sin cuentas: exponentes, ortantes y LibreP; en Lin K y en el afín, objetos escritos en una misma referencia
coordenada.

## Qué usar en su lugar
La fórmula de cadena: δ(Sₙ) = Σ δAᵢ − Σ μ(S_k, A_{k+1}). Vale para toda familia, en todo nivel, sin distributividad y sin cota
inferior común.

## Dónde se usa
**Consolidado:** solo en la sección del retículo, y siempre con su condición. No hay nada que corregir.

**Paper 6.1, §16:**
- Props. 99–106: correctas. Para tres objetos la condición está puesta.
- **Prop. 107, ida:** falla en el paso que cita la Prop. 101 y reescribe (S_{n−2}↑A_{n−1})↓Aₙ como supremo de ínfimos. Supone
  D(Aₙ, S_{n−2}, A_{n−1}) = 0 sin haberlo probado, y repite el supuesto en cada iteración. Son los términos de E.
- **Prop. 107, vuelta:** usa la distributividad en el caso «k = 2» y en el paso «k = n», y aplica la hipótesis de inducción a
  subfamilias, aunque solo se supuso la igualdad para la familia completa.
- **Prop. 108:** el mismo problema: la hipótesis de inducción se aplica a subfamilias que no la cumplen.
- Las tres fallan desde cuatro objetos, con contraejemplos en Lean. Se corrigen pidiendo que el subretículo generado no tenga
  rombos.
- §17–§19 no la usan. El paper no se modificó.

## Qué está en Lean y qué no
- **En Lean, sin sorry:** la fórmula exacta, la cota y el criterio de las capas, los cuatro puntos, las cuatro rectas y el
  rombo, en todo nivel.
- **Solo escrito:** los valores de la columna «Suma de capas», que con tres objetos esa suma coincide con IE, y la revisión del
  texto del paper.
- **Comprobación numérica aparte:** en 107 333 familias de tres a cinco subespacios de F₂⁴ se cumplieron la fórmula, la cota y el criterio.
