# El espacio es Kⁿ (23 dic 2026)

Lean en `espacio-Kn/lean/EspacioKn` (proyecto completo en `lean/`, se compila con `lean/compila.sh` tras
`lake exe cache get`). Sin `sorry`. `lean/logs/axiomas-espacio.log`: solo
`propext, Classical.choice, Quot.sound`. Sin axiomas nuevos en la teoría. Vale sobre un fondo de
cualquier nivel, también negativo.

## Enunciado
Ventana generada `[o, Ω]` con tres puntos por recta y altura `δΩ − δo = n + 1`. Se quita un hiperplano
`I` (`δI = δΩ − 1`, cualquiera). `K` = puntos afines de una recta `O ⊔ E`; `V` = todos los puntos afines.

| Resultado | Lean |
|---|---|
| Suma y producto no dependen del plano en que se calculan | `T_indep`, `mul_indep`, `Kc_add`, `Kc_mul` |
| `V` es espacio vectorial a izquierda sobre `K` de dimensión `n` | `sumaE_asoc`, `mulE_sumaE`, instancias de `Vc`, `dim_total` |
| Las rectas son las rectas afines | `rectasE` |
| Objetos fuera de `I` = subespacios afines no vacíos; dimensión `δy − δo − 1` | `isoAfin`, `dim_subesp` |
| Objetos de `[o, I]` = subespacios vectoriales; dimensión `δd − δo` | `isoDirec`, `dim_direc` |
| Todo junto en coordenadas `Kⁿ` | `espacio_Kn`, `espacio_Kn_en_ventana` |
| Todas las rectas afines de la ventana dan el mismo anillo | `anillo_unico` |
| La ventana completa = subespacios de `K^(n+1)`, **si y solo si** es generada y tiene tres puntos por recta (altura ≥ 4) | `isoTotal`, `veblen_young` |
| Con AxO1, AxO2 y Dedekind en la recta: `K ≅ ℝ` y los puntos son `ℝⁿ` | `espacio_Rn` |
| En `Lin 𝕂` hay ventanas de toda altura en todo nivel, y sus puntos son `𝕂ⁿ` con el cuerpo del modelo (`ℝⁿ` si 𝕂 = ℝ) | `lin_ventanas_en_todo_nivel`, `lin_espacio_Kn` |

## Hipótesis
- `n ≥ 3` (altura ≥ 4): generada y tres puntos por recta. El recíproco prueba que no se puede pedir menos.
- `n = 2`: además Desargues (hay ventanas-plano sin él). `EspAf` cubre `n ≥ 2` con Desargues en todo plano.
- `n = 1`: la ventana es una recta sola; no hay anillo que construir.
- Vale en todo orden, también con rectas de 3, 4, 5 y 6 puntos (parte de los archivos de `planos-pequenos`).

## Idea de la prueba
- Las fórmulas de `tr` y `hm` son iguales en todo plano si se pone `I` en lugar de la recta impropia.
- `prisma`: si dos lados de un triángulo son paralelos a los de otro, el tercero también, cuando esos
  terceros lados están en un plano que no contiene al otro vértice. Solo usa modularidad (Ax4).
- Asociatividad y `a(P+Q) = aP + aQ`: si los puntos están en un plano, es el teorema del plano; si no,
  son independientes y se usa `prisma` dos veces. No quedan casos intermedios.
- Objetos: `genera` (un objeto que no está en `I` es supremo de sus puntos afines) y `une` (agregar un
  punto a un objeto es agregarlo al subespacio afín).

## Qué queda abierto
- Que el anillo `K` de una ventana sea único salvo isomorfismo entre todos los que dan un isomorfismo
  de retículos (teorema fundamental de la geometría proyectiva): clásico, no formalizado, no se usa.
- Relación entre los anillos de ventanas distintas (dos fondos o dos alturas). Para subventanas
  `[o, x]` con la misma recta es el mismo anillo por construcción; entre fondos distintos no se probó.
- Llevar el orden (AxO1, AxO2) y la congruencia del plano al espacio con coordenadas.

## Dependencia
`lin_espacio_Kn` usa `anillo_lin_K` (`hilbert-III-V/lean/HilbertIIIV/AnilloLin.lean`, nota 14), copiado aquí sin cambios.
