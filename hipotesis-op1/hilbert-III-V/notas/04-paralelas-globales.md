# Línea 3: paralelas globales

Fecha: 20 de diciembre de 2026. Comparado con la versión actual del consolidado (83 p., sección
«Fondos ideales y geometrías no euclidianas», carpeta `no-euclidiana/`).

## 1. Existencia de Playfair sobre un fondo que es objeto: imposible

Probé en Lean (`lean/Transitividad/PlayfairFondo.lean`, `playfair_fondo_imposible`, compila en el
proyecto de transitividad sin tocar sus archivos) que si el punto `P` y la recta `ℓ` tienen un
objeto común debajo (en particular, un fondo que es objeto), ninguna recta por `P` es paralela por
dirección a `ℓ`.

**Comparación con el consolidado actual:** es el mismo resultado que el Corolario «Sin paralelas
sobre un fondo que es objeto» (`playfair_existencia_falla_sobre_fondo`), con la misma prueba. No hay
diferencia real. Mi aviso de que el consolidado decía que la existencia vale en Af K se basaba en la
versión de la mañana; la versión actual ya lo corrigió con los fondos ideales. Mi archivo Lean queda
como verificación independiente, no como corrección.

## 2. Sobre un fondo ideal (lo que ya está en el consolidado)

| Modelo | Existencia de Playfair sobre fondo ideal |
|---|---|
| Af K (cola `S_a`, `a ≤ 0`) | sí, exactamente una paralela (`afin_playfair_existencia`) |
| Klein | no; infinitas no secantes (`klein_no_playfair`) |
| LibreP | no |
| DosH | a lo sumo una; puede haber dos no secantes |

## 3. Lo nuevo de esta línea: evidencia sobre la hipótesis «un solo hiperplano»

Script `scripts/playfair_kH.py` (salida en `scripts/playfair_kH_n6.txt`). Análogo finito en
`F₂⁶`: objetos = subespacios con un vector de coordenadas `0..k−1` no nulas (se quitan `k`
hiperplanos coordenados), nivel = dimensión, `d(A,B) = dim(A∩B) + ε` (fórmula del consolidado
para órdenes graduados afines), paralelas por dirección. Versión de la existencia: `ℓ` de
dimensión `j ∈ {2,3}`, `Π ⊇ ℓ` de dimensión `j+1`, `P ⊆ Π` de dimensión `j−1`, `P ⊄ ℓ`, `P` sin
cota inferior común con `ℓ` (es lo que pasa sobre un fondo ideal).

| `k` (hiperplanos quitados) | análogo de | existe | falla |
|---|---|---|---|
| 0 | Lin K | (no hay configuraciones: todo par tiene `m`) | — |
| 1 | Af K | 66 960 | **0** |
| 2 | DosH | 4 200 | 64 320 |
| 3 | tres hiperplanos | 252 | 31 920 |

Además, en los cuatro casos, **dos rectas son paralelas por dirección si y solo si tienen la misma
traza en cada hiperplano quitado** (todos los pares comprobados, ninguna excepción).

**Hipótesis (no probada):** sobre un fondo ideal, la existencia de Playfair vale en todos los casos
si y solo si el modelo es una «carta afín global»: un modelo de tipo `Lin K` al que se le quitó
exactamente un hiperplano. Con dos o más hiperplanos quitados, la existencia falla casi siempre.

Advertencia: el análogo finito tiene niveles acotados (no cumple D1), así que sirve como indicio,
no como prueba.

## 4. Pendiente

- Probar en Lean, para la familia `LinΩ` del consolidado, que «paralelas = mismas trazas en los
  hiperplanos quitados» cuando la región se obtiene quitando hiperplanos.
- Probar o refutar la hipótesis de la sección 3 en el modelo infinito.
