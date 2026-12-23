# Generalización del modelo de Canedo: la familia de ortantes

Fecha: 2026-12-18.
Criterio: solo interesan modelos y teoremas que funcionen en
**dimensiones negativas**; no ofrecer resultados que solo valgan con δ > 0 (o δ ≥ 0).

Lean: `canedo/lean/Canedo/Ortante.lean` (634 líneas) y `Canedo/Negativos.lean` (67 líneas).

## 1. Definición

Cada coordenada `i ∈ ι` tiene un tipo: `ent` (valores en ℤ), `pos` (en ℕ) o `neg` (en −ℕ).
Objetos: `v : ι →₀ ℤ` que respetan los tipos. `δ(v)` = suma de coordenadas.
`t A B` ⟺ `B = A + eᵢ` para algún `i`.

* Todo `ent`: modelo de exponentes `ι →₀ ℤ` (el `ℚ₊` de Canedo con `ι = ℕ`).
* `ι = X₊ ⊔ X₋`, `pos` en `X₊`, `neg` en `X₋`: el conglomerado monoidal de Canedo
  (isomorfismo probado: `deCanedo_iso`).

`U⁻` = coordenadas sin cota inferior (`ent` o `neg`); `U⁺` = sin cota superior (`ent` o `pos`).

## 2. Resultados (todos en Lean, sin `sorry`, axiomas estándar)

| Teorema | Enunciado |
|---|---|
| `rico_iff` | D1–D2 valen ⟺ hay `i ∈ U⁺`, `j ∈ U⁻` con `i ≠ j` |
| `todo_nivel` | con D1–D2, **todo nivel entero, también los negativos**, tiene objetos |
| `cong_iff`, `u_iff` | `≅` es la igualdad; `≤ᵤ` es el orden coordenada a coordenada |
| `sin_paralelas`, `distributiva`, `sin_rombo` | siempre: `m(A,B)` existe, retículo distributivo, sin rombo |
| instancia `Ax2` | Ax2 oficial vale en toda la familia |
| `caracterizacion` | **sistema mínimo de la opción 1 ⟺ `U⁻` y `U⁺` infinitos** |
| `oficial_iff` | sistema oficial (Ax1, Ax3) ⟺ `U⁻` y `U⁺` infinitos |
| `ax3a_falla` | `U⁻` finito ⇒ falla Ax3.a (al bajar de nivel; el contraejemplo vive en niveles negativos) |
| `ax3b_falla` | `U⁺` finito ⇒ falla Ax3.b (al subir de nivel) |
| `hilbert` | en toda la familia admisible, grupo I de Hilbert generalizado en **todo nivel `d ∈ ℤ`** |
| `representable_iff` | es un modelo de exponentes ⟺ todas las coordenadas son `ent` |
| `no_representable` | con una coordenada `pos` o `neg`, no es de exponentes en ninguna base |

Así queda demostrada (no conjetura) la condición de la nota 01 §6.

## 3. Qué entra y qué queda fuera (criterio de dimensiones negativas)

* **Admisibles** (`U⁻` y `U⁺` infinitos): todos tienen todos los niveles enteros, cumplen el
  sistema oficial, el mínimo y Hilbert en todo nivel, con `t` y Ax3 intactos. Incluyen:
  exponentes (todo `ent`), Canedo con `X₊` y `X₋` infinitos, y todas las mezclas. Las que
  tienen alguna coordenada `pos` o `neg` son modelos nuevos (no de exponentes).
* **Fuera de interés**:
  * `U⁻ = ∅` (por ejemplo, todas las coordenadas en ℕ; o ℕ[X] con `X₋ = ∅`, como el Ej. 1 del
    documento en su forma monoidal): no hay niveles negativos y ni siquiera vale D1.
  * `U⁻` finito: falla Ax3.a justamente al bajar a niveles negativos.
  * `U⁺` finito: falla Ax3.b al subir.
  * Sin `Rico` (por ejemplo, una sola coordenada `ent`, que es ℤ): no es conglomerado.

## 4. Revisión de mis respuestas anteriores con el criterio δ ≥ 0

| Resultado anterior | ¿Dependía de δ ≥ 0? | Ajuste |
|---|---|---|
| Hahn (signo de `d`) | no: el error es justamente que `d` toma valores negativos | ninguno |
| «`d` sobreyectiva ⇒ infinitos» falso (`X₊ = X₋ = {∗}`) | no; ese modelo tiene todos los niveles, pero falla Ax3 | solo contraejemplo, no se ofrece como modelo |
| La definición exige `X₊`, `X₋` infinitos | Ax3.a falla en niveles −2, −3 (negativos); Ax3.b falla al subir | ninguno; la condición es la de §3 |
| Ej. 1 (DFU) | **sí**: en la forma ℕ[X] con `X₋ = ∅` solo hay δ ≥ 0 | marcado **fuera de interés**; el `ℚ₊` con exponentes en ℤ sí tiene niveles negativos y es admisible |
| Ej. 2, Ej. 4 | no intervienen niveles | ninguno |
| Errata del orden | general | ninguno |
| `↓(x ∨ x') ≠ ↓x ∩ ↓x'` | el contraejemplo estaba en niveles 1 y 0 | ahora también en **todo nivel negativo**: `abajo_sup_falla_neg` (niveles `1−k`, `−k`) |
| `x = y ∨ z` falso con `y = z` | contraejemplo en niveles 1 y 0 | ahora en **todo nivel negativo**: `cor_falla_neg` |
| Prop. final falsa | el contraejemplo ya estaba en nivel −1; falla porque `M(X₊)` solo tiene δ ≥ 0 | la versión corregida usa generadores negativos |
| No representable por exponentes | usa objetos de niveles 1, 0, −1, pero la conclusión es global | ninguno |

## 5. Para el consolidado

Si se agrega el modelo de Canedo, conviene definirlo así:

* `X = X₊ ⊔ X₋` con **ambos infinitos** (no basta `X` infinito: con `X₋` finito falla Ax3.a
  al bajar a niveles negativos).
* O bien directamente la familia de ortantes con la condición «`U⁻` y `U⁺` infinitos»,
  que incluye exponentes y Canedo, y cuyos miembros son de exponentes solo si todas las
  coordenadas son `ent`.
* No incluir el Ej. 1 del documento en su forma ℕ[X] (sin niveles negativos).

## 6. Compilación

* `Canedo/Modelo.lean`, `Revision.lean`, `Ortante.lean`, `Negativos.lean`: compilados con
  `lake env lean … -o`, 0 errores, 0 `sorry`.
* `CanedoAxiomas.lean`: 51 resultados; 50 dependen de `propext`, `Classical.choice`,
  `Quot.sound` y uno (`canedo_U`) solo de `propext`, `Quot.sound`.
* Base del consolidado: 18551 pasos (ver nota 01 §7 sobre el `lake build` completo).
