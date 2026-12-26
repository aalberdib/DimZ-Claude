# ¿Todo modelo con separación compatible tiene una coherente entre niveles?

**Respuesta: no.** Hay un modelo del sistema mínimo (seis enunciados, Ax3 por predecesores y sucesores), con niveles
en todo ℤ, que tiene una separación con (O1) y (O2) y donde ninguna relación con (O1) es coherente entre niveles. La
falla aparece al subir de n a n + 1, para todo n ∈ ℤ. No se agrega ningún axioma.

## Idea
- Modelo `G × Lin ℚ`, con `G` una geometría de bloques numerable. Vista desde cada punto, `G` es el plano proyectivo
  racional, así que cada fondo tiene su orden, traído de `Lin ℚ`.
- La coherencia traslada la separación de un punto a otro. En tres planos de `G` el traslado x → y → z → x vuelve con una
  terna rotada (p₀, p₁, p₂) → (p₁, p₂, p₀), y eso contradice los axiomas de separación.
- `G` se construye desde 13 puntos con coordenadas enteras, agregando de a un punto en posición genérica.

## Probado en Lean (sin sorry; solo propext, Classical.choice, Quot.sound; ver `lean/axiomas.log`)
| Archivo | Contenido |
|---|---|
| `Vec` | álgebra de ℚ³ |
| `Etapas` | `Est.paso`: agregar un punto a una geometría finita |
| `Inicial` | los 13 puntos; `tabla_ind`, `tabla_sim` por cálculo dentro del núcleo de Lean |
| `Limite` | `lim`: la geometría numerable; `lim_pi`: conserva las posiciones iniciales |
| `Planos` | `Local.geo`: es una geometría de bloques |
| `Giro` | `giro_rota`, `giro_no_nivel`, `giro_no_coherente`: un giro impide la coherencia |
| `Restriccion` | `Inm.O1`, `Inm.O2`: traer una separación por una inmersión sobre un solo fondo |
| `Residuo` | `inm`: lo que está sobre un punto entra en `Lin ℚ` |
| `Compatible` | `hay_compatible`: el modelo tiene una separación con (O1) y (O2) |
| `SinCoherente` | `contra_sistema`, `contra_sin_coherente`, `contra_todo_nivel`, `no_todo_modelo` |

## Fuera de Lean
- Que los únicos bloques con más de tres de los 13 puntos son los doce del giro (cuenta finita aparte; no se usa en la
  prueba).
- El Ejemplo `EF.E giro negativo` es el caso n = −5 de `giro_no_nivel`.

## Compilar
Copiar `lean/OrdenFondos/` sobre `consolidado/lean_publico/OrdenFondos/` y compilar `OrdenFondos.SinCoherenteAxiomas`.
