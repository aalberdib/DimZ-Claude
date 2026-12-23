# Validación de las hipótesis usadas en el análisis de los grupos III a V

Fecha: 20 de diciembre de 2026. Comparado con el consolidado actual (83 p.).

Estados:
- **Lean**: teorema compilado sin `sorry`, solo axiomas estándar, en todo nivel (también negativo).
- **Texto**: prueba corta escrita, no formalizada.
- **Clásico**: teorema conocido de la literatura, citado; sus hipótesis se verificaron en la teoría
  donde se indica, pero el teorema mismo no está formalizado.
- **Dato / hipótesis de modelo**: no sale del sistema; no es axioma nuevo, sino una condición que
  elige modelos o una estructura adicional (como el orden).
- **Conjetura**: con evidencia, sin prueba.
- **Falso / corregido**: hay contraejemplo o se retiró.

| # | Hipótesis o afirmación | Estado | Evidencia | ¿Se puede evitar sin axiomas? |
|---|---|---|---|---|
| 1 | Sobre un fondo que es objeto, dos rectas de un plano se cortan (geometría proyectiva) | Lean | `corte` (consolidado) | — |
| 2 | ρ = 2M − δA − δB es una métrica | Lean | `rho_triangulo` y otros | — |
| 3 | ρ vale 2 entre puntos distintos de una ventana (discreta) | Lean | `rho_puntos` | — |
| 4 | No hay completitud entre niveles (cadenas descendentes sin cota) | Lean | `sin_cota_inferior` | — |
| 5 | Playfair completo en toda carta afín sobre un fondo | Lean | `playfair_carta` | — |
| 6 | Modelo distributivo ⇒ rectas de ≤ 2 puntos | Lean | `distributivo_dos_puntos` | — |
| 6b | ℚ₊, exponentes, ortantes, monoidal y LibreP son distributivos en sus ventanas | Texto / consolidado | ℚ₊ y exponentes: consolidado; LibreP: sus ventanas son subretículos de ℚ₊ | — |
| 7 | Hay ventanas generadas de altura ≥ 4 sobre todo fondo, en todo nivel | Lean | `existe_espacio` (consolidado) | — |
| 8 | Toda subventana de una ventana generada es generada | Lean | `generada_intervalo` | — |
| 9 | Una ventana dada es generada | Hipótesis sobre la ventana | falla en ℚ₊ (`[1/16, 1]`, consolidado) | sí: basta trabajar en las ventanas generadas, que existen (fila 7) |
| 10 | Las rectas tienen ≥ 3 puntos | Hipótesis de modelo | falsa en los distributivos (fila 6); verdadera en Lin K (`|K| + 1 ≥ 3`, texto) | no sale del sistema; elige modelos, como el orden |
| 11 | Axioma de Veblen–Pasch en las ventanas | Lean | `veblen` | — |
| 12 | Desargues para triángulos en planos distintos | Lean | `desargues_espacial` | — |
| 12b | Desargues en un plano | Clásico | se levanta a un plano fuera; necesita una ventana irreducible de altura ≥ 4 que contenga al plano | abierto: ¿hay un modelo con una ventana-plano no desarguesiana? |
| 13 | Veblen–Young (incidencia ⇒ anillo de división D) | Clásico | Veblen–Young (1910); Birkhoff, *Lattice Theory* | no hace falta axioma; falta formalizarlo |
| 14 | D es el mismo en todas las subventanas de una ventana generada | Lean (herencia) + clásico | `generada_intervalo`; sub y cociente de un espacio sobre D son sobre D | — |
| 15 | D es el mismo en todo el modelo | Texto en Lin K, Af K, DosH; abierto en general | sus ventanas son de Lin K | abierto |
| 16 | Af K y DosH: sobre un fondo que es objeto, la ventana es una ventana de Lin K | Texto + consolidado | todo objeto encima de un fondo que no está en `H` tampoco lo está; consolidado, Teorema «local» | — |
| 17 | II (separación) ⟺ D ordenable | Clásico | coherente con `Lin 𝔽₃` sin orden (Lean, consolidado) | — |
| 18 | III ⟺ D cuerpo ordenado pitagórico (con la ortogonalidad usual) | Clásico | Hilbert, *Grundlagen*; Hartshorne, *Geometry: Euclid and Beyond* | — |
| 19 | V.1 ⟺ D arquimediano (⊆ ℝ); V.2 ⟺ D = ℝ | Clásico | Hölder; Hilbert | — |
| 20 | Lin ℚ, Lin ℝ(t), Lin 𝔽₃ son modelos del sistema | Lean | Lin K para todo cuerpo (consolidado) | — |
| 21 | La igualdad métrica de Hilbert no es definible desde (C, δ, t) | Texto | automorfismos de Lin ℝ que actúan como el grupo afín en una ventana | por eso va como dato, no como axioma |
| 22 | Ortogonalidad como dato; perpendicular única, simetría, perpendiculares paralelas | Lean | `perpendicular_unica` y otros | es un dato, no un axioma |
| 23 | Restricción de la ortogonalidad entre ventanas, (M1) y (M2) | Propuesta (definición) | en texto; se cumple en Lin ℝ con producto escalar (texto) | es parte del dato |
| 24 | Lin ℚ tiene ortogonalidad pero falla III.1 | Clásico | falta √2 | — |
| 25 | Existencia de Playfair sobre un fondo que es objeto | Lean: **imposible** | `playfair_fondo_imposible`, igual al consolidado actual | — |
| 26 | «La existencia de Playfair vale en Af K» con la definición antigua | **Falso, ya corregido** en el consolidado (fondos ideales) | fila 25 | — |
| 27 | Paralelas por dirección = misma traza en cada hiperplano quitado | Conjetura | análogo finito F₂⁶, k = 0..3: sin excepciones | — |
| 28 | Existencia de Playfair sobre fondos ideales ⟺ un solo hiperplano quitado | **Lean** para la familia de hiperplanos coordenados (21 dic): `omegaK_no_playfair`, `lin_sin_paralelas`, `afin_playfair_existencia` | ver `07-playfair-hiperplanos.md` | — |
| 29 | En ℚ₊, ρ es la distancia de la suma entre exponentes | Texto | `↑` = máximo de exponentes y δ = suma | — |
| 30 | Arquímedes entre niveles | Texto (trivial) | δ toma valores en ℤ | — |

## Lo que pide decisión

1. Las filas 13, 17, 18 y 19 son teoremas clásicos citados. Se pueden dejar citados o formalizar
   alguno en Lean (Veblen–Young es el más largo).
2. La fila 12b es una pregunta propia de la teoría: si una ventana-plano puede ser no
   desarguesiana dentro de un modelo del sistema.
3. Las filas 27 y 28 son conjeturas con evidencia finita; se pueden intentar probar en la familia
   `LinΩ` del consolidado.

## Diferencia con el consolidado actual

- Fila 25: mismo resultado y misma prueba que el corolario del consolidado. Sin diferencia real.
- Filas 27 y 28: no están en el consolidado; son aporte nuevo (conjeturas con evidencia).
