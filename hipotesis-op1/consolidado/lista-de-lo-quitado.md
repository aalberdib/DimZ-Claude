# Lo que salió del consolidado en la revisión exhaustiva (versión de 145 a 187 páginas)

Ningún resultado válido y único se perdió: cada línea dice dónde queda cubierto.

| Qué salió | Dónde estaba | Motivo | Dónde queda |
|---|---|---|---|
| Sección «El lema de corte» | Parte III | Repetía resultados de otras secciones | Filas siguientes |
| Teorema A.T corte y su segunda prueba | Sección «El lema de corte» | Es el Lema 6.L pred secante, que se prueba con menos | Lema 6.L pred secante |
| Lema A.L coatomo | Sección «El lema de corte» | Solo servía a esa prueba | Su versión Lean sigue en la biblioteca |
| Teorema A.T clases | Sección «El lema de corte» | Repetía las partes a) y b) del Teorema S.T riqueza | Teorema S.T riqueza, que ahora incluye la parte c) |
| Proposición A.P iso b | Sección «El lema de corte» | Era la prueba de la Proposición S.P iso.b separada de su enunciado | Dentro de la Proposición S.P iso |
| Teorema S.T tinf y la prueba propia de S.T x infinito | Sección de cardinalidad | Los supera un resultado para todo modelo | Corolario A.T tinf |
| Proposición 4.P fundamental | Sección 4 | Repetía la Observación (i) de la misma subsección | Observación (i), con sus nombres Lean |
| Proposición 9.P Mm | Sección 7 | Repetía las Observaciones (iii)–(iv) y la Proposición 4.P basicas c | Esas observaciones; nombres Lean en 4.P basicas |
| Párrafo final de la Sección 10 (preestructura de un solo objeto) | Sección 10 | Repetía el Teorema B.T independencia b | Teorema B.T independencia b |
| Frase sobre el caso de un único nivel | Sección 1 | Repetía la Observación B.O existencia | Observación B.O existencia |
| Ilustración de μ con el modelo afín de ℝⁿ sin niveles negativos | Sección 9 | No vale en niveles negativos | Misma cuenta en Af ℝ, en un nivel r ∈ ℤ cualquiera |
| Párrafo repetido sobre el uso del Ax3.b en el grupo I | Sección 11 | Repetía el Teorema 7.T existencia | Teorema 7.T existencia |
| Observación sobre K ≅ ℝ y el plano ℝ² | Sección 11 | Repetía H.P Rn, H.T continuidad y H.T anillo LinK | Esos tres resultados |
| Teorema 7.T sistema minimo como teorema aparte | Sección 11 | Caso particular de 7.T existencia | Pasa a corolario, con su nombre Lean |
| «Resumen de Playfair» | Sección 12 | Repetía observaciones, NE.T firma y la tabla NE.S resumen | Esos resultados |
| Verificaciones del Ejemplo 8.E negativo | Sección 12 | Eran la prueba del Teorema 8.T DosH con k = −1 | Teorema 8.T DosH; el ejemplo queda con la lectura de Playfair |
| Proposición NE.P real | Sección 13 | Caso particular del Corolario NE.C sin paralelas | Corolario NE.C sin paralelas, con su nombre Lean |
| Ejemplo FI.E real | Sección 13 | Repetía el Ejemplo NE.E real | Ejemplo NE.E real, con sus nombres Lean |
| Frase repetida «incidencia y orden coinciden» | Sección 15 | Aparecía tres veces | Introducción de la Subsección OF.S coinciden |
| Comentario LaTeX con instrucciones de edición | Sección 15 (fuente .tex) | Nota interna | — |
| Comentario LaTeX «antes de …» | Sección 11 (fuente .tex) | Nota interna | — |
| Teorema R.T cadena | Sección 18 | Repetía la primera fórmula del Teorema R.T cadena familia b | Teorema R.T cadena familia, con su nombre Lean y la lectura de Grassmann |
| Párrafo sobre asociatividad de ↑ y ↓ | Sección 18 | Repetía la Proposición R.P asociatividad | Proposición R.P asociatividad |
| «El modelo entero es distributivo si y solo si D ≡ 0» en R.T ie | Sección 19 | Repetía R.T defecto d | Teorema R.T defecto d |
| Problema abierto «Coherencia entre niveles» | Apéndice C | Resuelto: hay un modelo con separación compatible y ninguna coherente | Subsección «No todo modelo admite una separación coherente» de la Sección 17 |
| Problema abierto «Anillos bajo un mismo techo» | Apéndice C | Resuelto, con su única excepción y un modelo que la realiza | Teoremas H.T mismo techo y H.T excepcion techo |
| Problema abierto «Paralelismo e incrustaciones» | Apéndice C | Resuelto en la sección de morfismos | Teoremas MO.T testigo y MO.T conserva paralelas |
| Fila del Teorema R.T cadena en el Apéndice B | Apéndice B | Se quitó el teorema | Fila de R.T cadena familia |

Además se corrigieron errores (entre otros: el modelo DFU necesita infinitos irreducibles; «con a ≤ −3 todo ocurre en niveles negativos» pasa a a ≤ −4; el Teorema NE.T kH c pedía dos vectores que faltaban en el enunciado; la tabla de modelos tenía mal la columna de Playfair y agrupaba Z × {0,1} con la corbata), se precisaron hipótesis (varios resultados usan menos axiomas de los que decían) y se completó la correspondencia con Lean.
