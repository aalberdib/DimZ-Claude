# Conjetura de Playfair: probada en Lean para la familia de hiperplanos coordenados

Fecha: 21 de diciembre de 2026. Sin axiomas nuevos, sin `sorry`, en todo nivel (a ≤ 0 cualquiera,
por ejemplo puntos en −3, rectas en −2, plano en −1).

Lean: `lean/NoEuclidiana/DosHiperplanos.lean` (compila dentro del proyecto `no-euclidiana/lean`,
sin modificar sus archivos; ver `lean/NoEuclidiana/LEEME.md`). LaTeX listo para el consolidado:
`latex/seccion-playfair-hiperplanos.tex`.

## Resultado

Familia `Ω_k` = espacio sin los `k` hiperplanos coordenados `x₀ = 0, …, x_{k−1} = 0`
(`k = 0`: Lin K; `k = 1`: Af K; `k = 2`: DosH). Sobre el fondo ideal de la cola `S_a`:

| k | Existencia de Playfair | Lean |
|---|---|---|
| 0 | no: dos paralelas son congruentes | `lin_sin_paralelas` |
| 1 | sí, exactamente una | `afin_playfair_existencia` (ya en el consolidado) |
| ≥ 2 | **no**: por el punto pasan dos no secantes distintas, ninguna paralela | `omegaK_no_playfair` |

Más general (`dos_hiperplanos_no_playfair`): basta que la región `Ω` no tenga vectores con
`f(0) = 0` ni con `f(1) = 0` y contenga dos vectores concretos; los demás hiperplanos no importan.
También se probó que el fondo de la cola es ideal en ese caso (`fondoOmega`, construcción general
para todo `LinΩ` cuya cola no tiene vectores de `Ω`).

**Conclusión:** en la familia de hiperplanos coordenados, Playfair completo sobre un fondo ideal
vale si y solo si se quita exactamente un hiperplano. La conjetura 28 de `05-validacion.md` pasa a
teorema para esta familia.

## Lo que sigue abierto

- Conjetura 27 (paralelas = misma traza en cada hiperplano quitado): para `k = 1` ya está en el
  consolidado; para `k ≥ 2` en el modelo infinito sigue abierta (evidencia finita completa).
- Hiperplanos no coordenados en posición general: el mismo argumento debería funcionar con un
  cambio de coordenadas; no está en Lean.
