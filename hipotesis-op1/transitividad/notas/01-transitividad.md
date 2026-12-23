# ¿Ax5 implica la transitividad del paralelismo? (opción 1)

Fecha: 18 dic 2026. Carpeta: `hipotesis-op1/transitividad/` (lean/ y notas/). No toca el paper oficial, dimz-inicio, el consolidado ni el Doc.

## Respuesta

**No.** Hay un modelo del sistema mínimo de la opción 1 (D0–D2, Ax1, Ax2.b, Ax3.a, Ax3.b, Ax4, Ax5.i), con niveles en todo ℤ, en el que el paralelismo no es transitivo **en ningún nivel**, ni en el mismo nivel ni entre niveles distintos. En el mismo modelo falla también la unicidad de Playfair (por un punto pasan dos paralelas distintas a una recta). El grupo I de Hilbert generalizado (ventanas generadas) sí vale en él, porque vale en todo modelo del sistema mínimo.

En `Lin K` y en `LibreP` las dos formulaciones de transitividad sí valen (probado en Lean). Esos modelos no la refutan, pero tampoco la obligan.

## El modelo `DosH K`

* `V = ℤ →₀ K` (`K` cualquier cuerpo), colas `S n = ⟨e_i : i < n⟩`, como en `Lin K` y `Afin K`.
* Objetos: subespacios conmensurables `W` (encajonados `S a ≤ W ≤ S b`) **no contenidos en `H₀ = {f₀ = 0}` ni en `H₁ = {f₁ = 0}`**. Equivale a que `W` tenga un vector con `f₀ ≠ 0` y `f₁ ≠ 0` (`esDosH_iff`).
* Orden: inclusión. Grado: dimensión relativa `dimRel` (toma todos los enteros, también negativos). `t` = cubrimiento (`A ≤ B`, `δB = δA + 1`), la misma `t` de `Afin` y `Lin`; `≅` es la igualdad.
* Es el modelo afín `Afin K` con un **segundo** hiperplano quitado. Las pruebas de `Afin` se trasladan casi literalmente; el único paso nuevo es que, si `A ⊓ B` no es objeto, dentro de `A` hay un vector con las dos coordenadas no nulas (suma de los testigos de `f₀ ≠ 0` y `f₁ ≠ 0`).
* Es un `RedAfin` ⇒ cumple Ax1, Ax2O, Ax3O, Ax4 (modular) y Ax5 completo (`sistema_dosH`) ⇒ sistema mínimo (`minimo_dosH`) ⇒ grupo I de Hilbert en todo nivel (`hilbert_dosH`).

## El contraejemplo (todo nivel `k ∈ ℤ`)

Base `Z` de dimensión relativa `k − 2`, nula en las coordenadas 0, 1, 2 (`base`: `Z = S(k−2)` si `k ≤ 2`; `Z = S0 + ⟨e₃, …, e_{k}⟩` si `k > 2`).

| Objeto | Definición | Nivel | Invariante de sus vectores |
|---|---|---|---|
| `ℓ₁` | `Z + ⟨e₁, e₀ + e₂⟩` | `k` | `g₀ = g₂` |
| `ℓ₂` | `Z + ⟨e₀, e₁⟩` | `k` | `g₂ = 0` |
| `ℓ₃` | `Z + ⟨e₀, e₁ + e₂⟩` | `k` | `g₁ = g₂` |
| `R` | `Z + ⟨e₀ + e₁ + e₂⟩` | `k − 1` | — |
| `Π` | `ℓ₂ + ⟨e₂⟩` | `k + 1` | — |

* `ℓ₁ ∥ ℓ₂`: un vector común cumple `g₀ = g₂ = 0`, así que ningún objeto está debajo de los dos (no hay `m`); `ℓ₁ ⊔ ℓ₂ = Π` sube un nivel.
* `ℓ₂ ∥ ℓ₃`: un vector común cumple `g₁ = g₂ = 0`; igual que antes.
* `ℓ₁ ∦ ℓ₃`: son distintas (`e₀ ∈ ℓ₃`, `e₀ ∉ ℓ₁`) y `R` está debajo de las dos (hay `m`).
* Playfair: `ℓ₁` y `ℓ₃` pasan por `R`, son paralelas a `ℓ₂` y distintas. Con fondo `o ≤ R` de nivel `k − 2`, `R` es punto, las `ℓ` son rectas y `Π` es el plano (lenguaje de ventanas generadas).

Lectura proyectiva (`k = 1`): en el plano `⟨e₀, e₁, e₂⟩`, `ℓ₂` corta a `ℓ₁` en `⟨e₁⟩ ⊂ H₀` y a `ℓ₃` en `⟨e₀⟩ ⊂ H₁`: las dos intersecciones quedan fuera del modelo. Pero `ℓ₁ ∩ ℓ₃ = ⟨e₀ + e₁ + e₂⟩` sí es objeto.

Por qué con un solo hiperplano (`Afin`) no pasa: si se quita un solo `H`, una recta `C ⊄ H` corta a `H` en un solo hiperplano de `C`, y `C ∥ D` equivale a «misma traza en `H`», que es transitiva. Con dos hiperplanos, la traza puede caer en `H₀` o en `H₁`, y se pierde la transitividad. (Esta explicación es de papel, sin Lean.)

## Dos formulaciones de transitividad

1. **Mismo nivel** (`TransMismoNivel`): `C ∥ D ∧ D ∥ E ⟹ C ∥ E`, con `∥` = `ParaleloO`.
2. **Niveles distintos** (`TransCadena`): `A ∥ B` si `d(A,B) = mín(δA, δB)` (`ParaleloD`: la dirección común llena al menor). Si `δA ≤ δB ≤ δC`, `A ∥ B` y `B ∥ C`, entonces `A ∥ C`. En el mismo nivel coincide con la 1 (`paraleloD_iff`), y la 2 implica la 1 (`mismoNivel_de_cadena`).

| Modelo | Mismo nivel | Niveles distintos | Lean |
|---|---|---|---|
| `DosH K` | falla en todo nivel | falla en todo nivel (`A, B, C` de niveles `k, k+1, k+2`) | `no_transitivo`, `cadena_falla`, `resumen_dosH` |
| `Lin K` | vale (todo par tiene `m`, `∥` es `=`) | vale: `A ∥ B ⟺ A ≤ B` | `lin_transitivo`, `lin_cadena`, `paraleloD_iff_le` |
| `LibreP` | vale (ya en ax45) | vale: `A ∥ B ⟺ A ≤ B` fuera de las coordenadas especiales y, en ellas, `A ≤ B` o se reparten (2 frente a 3) | `libreP_transitivo`, `LibreP.paraleloD_iff_Q`, `LibreP.cadena` |

En `DosH`, para niveles distintos: `A = ℓ₁` (nivel `k`), `B = ℓ₂ + ⟨e_b⟩` (`k + 1`), `D = ℓ₃ + ⟨e_b⟩ ∥ B`, `C = D + ⟨e_{b+1}⟩` (`k + 2`), con `e_b`, `e_{b+1}` fuera de la ventana. `A ∥ B` porque `ℓ₂ ≤ B`; `B ∥ C` porque `D ≤ C`; `A ∦ C` porque `R` está debajo de los dos y `A ⊄ C` (`e₁ ∈ A` no cumple `g₁ = g₂`), así que `d(A,C) = m(A,C) < δA` (`dComun_lt`).

## Consecuencias

* Por 5.17 (`unicidad_de_transitividad`), transitividad ⟹ unicidad de Playfair; aquí fallan las dos. Junto con LibreP (falla la existencia de Playfair), el sistema mínimo no decide ninguna de las dos partes de Playfair: si se quieren, son axiomas nuevos (análogos al grupo IV de Hilbert), independientes de Ax1–Ax5.
* `DosH` es un modelo nuevo para la lista: con paralelas, no de exponentes, con todos los niveles negativos y Hilbert grupo I, y con paralelismo «hiperbólico» (varias paralelas por un punto).

## Lean y compilación

* Archivos nuevos: `lean/Transitividad/Modelo.lean` (modelo y `RedAfin`), `Contraejemplo.lean` (trío en todo nivel, Playfair), `Niveles.lean` (dos formulaciones, `Lin K`, `LibreP`), `Minimo.lean` (sistema mínimo, Hilbert, resumen). El resto de `lean/` es copia del proyecto `consolidado/lean` (sin cambios).
* Lean `v4.37.0`, Mathlib `863b4fa6`. Verificación: `lake build` de las dependencias y `lake env lean` archivo por archivo: los cuatro archivos compilan **sin errores ni advertencias** propias (`logs/compila_*.log`, solo el aviso general de «module system»). Sin `sorry`.
* `#print axioms` de los 17 teoremas principales: solo `propext`, `Classical.choice`, `Quot.sound` (`logs/axiomas_transitividad.log`).
* Aviso técnico: `lake build` completo de `Transitividad.Minimo` termina sin memoria al leer la traza de `Consolidado.Sistema` (1,5 GB, problema previo del proyecto); por eso la verificación final de `Minimo.lean` se hizo con `lake env lean` (compila limpio).

## Paralelas por dirección (19 dic 2026)

Vocabulario nuevo: la relación anterior (`ParaleloO`: mismo nivel, nada debajo en común, juntas suben un nivel) se llama **no secantes** (`C ≍ D`). **Paralelas** (`C ∥ D`, Lean `ParaleloDir`): mismo nivel y `d(C,X) = d(D,X)` para todo `X`. **Dirección contenida** (`A ⪯ B`, Lean `DirLe`): `δA ≤ δB` y `d(A,X) ≤ d(B,X)` para todo `X`. Sin axiomas nuevos.

| Resultado | Lean |
|---|---|
| `∥` es de equivalencia; `⪯` es preorden (transitividad en cadena) | `paraleloDir_equiv`, `dirLe_trans`, `cadena_dir` |
| `∥ ⟺ ⪯` en los dos sentidos; `d(C,C) = δC` | `paraleloDir_iff_dirLe`, `dComun_self` |
| `∥ ⟹ ≍`; `⪯ ⟹ d(A,B) = mín` | `paraleloO_de_dir`, `paraleloD_de_dirLe` |
| **Unicidad de Playfair: teorema** | `playfair_unicidad` |
| Si todo par tiene `m`: `∥ = ≅` (ℚ₊, Canedo, Lin K) | `paraleloDir_iff_cong`, `lin_dir_iff` |
| Orden graduado afín: `d = μ + ε` | `dComun_eq_mu` |
| Afín: `d(C,X) = dimRel(C ∩ X ∩ H) + 1`; `∥ = ≍` (paralelismo usual, transitivo) | `dComun_afin`, `afin_dir_iff`, `afin_transitivo` |
| LibreP: `∥ = ≍` | `libreP_dir_iff`, `libreP_transitivo_dir` |
| DosH: `ℓ₁ ≍ ℓ₂` pero `ℓ₁ ∦ ℓ₂`, en todo nivel | `dosH_separa` |

Existencia de Playfair: no se decide (vale en el afín, sin Lean propio; falla en LibreP y Lin K). Archivo `lean/Transitividad/PorDireccion.lean`, compila limpio; `#print axioms` de 15 teoremas: estándar (`logs/axiomas_direccion.log`). Sección LaTeX para el consolidado reescrita con este vocabulario: `latex/seccion-transitividad.tex`.
