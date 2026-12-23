# Distributividad sin axioma y revisión en niveles negativos (2026-12-18)

Decisión: la distributividad **no** se agrega como axioma; se busca la condición
mínima, sus consecuencias, y dónde se cumple y dónde no. Regla vigente: solo interesan resultados
que valgan también en niveles negativos.

## 1. Revisión de niveles negativos (resultados anteriores)
Ningún resultado usa δ ≥ 0: la valuación es entera de cualquier signo (`Valuado.v : α → ℤ`,
`EstructuraO.δ : P → ℤ`). Lo que estaba ubicado en niveles positivos eran solo los ejemplos;
ahora hay versiones en cualquier nivel:
- Rombo de `Lin K` con piso en cualquier nivel n (`rombo_en`), y la caída de distributividad y de
  las Props. 107–108 en todo nivel (`distributividad_falla_en`); caso concreto con piso −5
  (`distributividad_falla_negativo`). `Lin K` tiene objetos de todo nivel entero (S n de nivel n).
- Pivotes en ℤ³ en niveles negativos: A=(0,−1,−1) nivel −2, R=(−1,0,0) nivel −1, pivote derecho
  {(−1,0,−1),(−1,−1,0)}, izquierdo {(0,0,−1),(0,−1,0)} (`ejemplo_Z3_negativo`).
- Regularidad pivotal (Props. 94–98 y §3 de Parte II), defecto D, cadena, rombo de tres: sin
  cambios, ya valían en todo nivel.

## 2. Condición mínima (archivo `Resto/DistMinima.lean`)
- Tres objetos: la condición mínima es D(A,B,C) = 0. Equivale a cada ley distributiva y al
  teorema dimensional de tres objetos (`prop104`, `dist_inf_iff`). Es mínima porque es
  equivalente, no solo suficiente.
- Suficientes fáciles de verificar: dos de los tres comparables (`D_comparables`); C corta a
  A↑B solo dentro de A, es decir C ↓ (A↑B) ≤ A (`D_cero_de_corte`).
- n objetos (local): si D = 0 en un subretículo L que contiene la familia (`DistribEn L`), valen
  el teorema dimensional n-ario (`ie_en`), la Prop. 107 (las dos formas, `prop107_en`) y la
  Prop. 108 (`prop108_en`). Minimalidad: `DistribEn L` ⟺ teorema dimensional de tres objetos
  dentro de L (`distribEn_iff_ie3`). En la opción 1 se aplica dentro de cada `Arriba L` (familias
  con cota inferior común, la condición de la Def. 47 ya absorbida).
- Global: el modelo es distributivo ⟺ D ≡ 0 (`distrib_iff_D`).
- **No basta mirar las ternas de generadores** (`cuatro_puntos`, `cuatro_puntos_lineal`): en
  `Lin K`, en cualquier nivel n, cuatro puntos S n + ⟨e_n⟩, ⟨e_{n+1}⟩, ⟨e_{n+2}⟩,
  ⟨e_n+e_{n+1}+e_{n+2}⟩ tienen sus cuatro ternas con D = 0, pero el teorema dimensional de los
  cuatro falla (IE = n+4, supremo de nivel n+3). La condición debe valer en el subretículo
  generado, no solo en las ternas de la familia.

## 3. Dónde se cumple y dónde no
- Se cumple en todo el modelo (D ≡ 0, todos los niveles enteros): exponentes ℤ³ (`distrib_Z3`,
  vale igual para ℤᵏ), Canedo ℚ₊ (exponentes de primos). El modelo monoidal de Canedo
  ℕ[X₊ ⊔ X₋] es distributivo según la revisión de canedo/ (no re-verificado aquí).
- Se cumple localmente en `Lin K`: objetos coordenados (subespacios generados por una cola y
  vectores básicos) forman un subretículo distributivo con objetos de todo nivel
  (`coordenados_distrib`, `S_coordenado`); allí valen el teorema dimensional n-ario y las
  Props. 107–108.
- No se cumple: cualquier familia cuyo subretículo generado contenga un rombo (M3), por ejemplo
  el rombo de `Lin K` en cualquier nivel (dos átomos coordenados y uno no coordenado,
  S n + ⟨e_n + e_{n+1}⟩), y los cuatro puntos de arriba.
- LibreP (con paralelas): no verificado en esta tarea.
- Sin Lean aquí: el recíproco global de Dedekind (D ≠ 0 ⟹ existe un rombo M3 en el
  subretículo generado); es un teorema clásico de retículos modulares.

## Verificación
`lake build`: 18569 pasos, sin sorry, solo axiomas estándar. Archivos en resto/lean/Resto/
(`RomboNegativo.lean`, `DistMinima.lean`, `Resumen.lean`).
