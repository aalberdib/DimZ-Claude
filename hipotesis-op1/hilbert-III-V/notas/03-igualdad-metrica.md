# Línea 2: la igualdad métrica (grupo III) como dato

Fecha: 20 de diciembre de 2026. Sin axiomas nuevos: la igualdad métrica entra como dato adicional,
igual que la separación del grupo II. Todo vale sobre fondos de cualquier nivel entero.
Lean: `hilbert-III-V/lean/HilbertIIIV/Ortogonalidad.lean`, sin `sorry`, axiomas estándar.

## 1. Por qué un dato y no una definición

En `Lin ℝ`, los automorfismos del modelo actúan sobre la ventana `[S₋₅, S₋₂]` como todo el grupo
proyectivo PGL(3, ℝ), y fijando la recta impropia como todo el grupo afín. Ese grupo lleva
cualquier segmento a cualquier otro. Una igualdad métrica definible desde `(C, δ, t)` sería
invariante por él, y todos los segmentos serían iguales: falla III.1. Lo mismo que pasó con el
orden (que tampoco es definible: `Lin 𝔽₃`).

## 2. El dato mínimo: ortogonalidad en cada carta

**Definición (Lean `Ortogonalidad`).** En una carta afín (plano `P` sobre un fondo `o`, recta
impropia `h`), una *ortogonalidad* es una función `ι` de los puntos de `h` en sí mismos que es una
involución sin puntos fijos. Dos rectas afines `ℓ, m` son *perpendiculares* si
`ι(ℓ ⊓ h) = m ⊓ h`: la dirección de `m` es la ortogonal de la de `ℓ`.

Es la «involución absoluta» de la geometría clásica: en el plano euclídeo usual, la dirección de
pendiente `s` va a la de pendiente `−1/s`.

**Teoremas (Lean), en toda carta sobre todo fondo:**

| Resultado | Lean |
|---|---|
| Por todo punto afín pasa **exactamente una** perpendicular a una recta | `perpendicular_unica` |
| La perpendicularidad es simétrica | `perp_simetrica` |
| Ninguna recta es perpendicular a sí misma | `perp_irreflexiva` |
| Rectas paralelas tienen las mismas perpendiculares | `perp_de_paralelas` |
| Dos perpendiculares a una misma recta son paralelas o iguales | `perpendiculares_paralelas` |

## 3. De la ortogonalidad a la igualdad métrica (clásico, no formalizado)

Con la ortogonalidad se definen las *simetrías axiales*: la simetría respecto de `ℓ` fija `ℓ` y
lleva cada punto `A` al punto `A'` de la perpendicular por `A` con el pie como punto medio. Dos
segmentos son *iguales* si una composición de simetrías lleva uno al otro (método de
Bachmann). Con orden (grupo II) y esta igualdad:

- III.2–III.5 valen en toda carta con coordenadas en un cuerpo ordenado (conmutativo).
- **III.1 (transporte de segmentos) vale si y solo si el cuerpo es pitagórico**: toda suma de dos
  cuadrados es un cuadrado (hace falta `√(a² + b²)` para llevar un segmento oblicuo a un eje).

Formalizar este paso en Lean es largo (hace falta el cuerpo de coordenadas de la línea 1).

## 4. Compatibilidad entre ventanas y niveles (propuesta)

Para que la igualdad métrica sea una sola en todo el modelo, y no una por carta, la propuesta es,
análoga a (O1) y (O2) del orden:

- **(M1)** En cada ventana de altura ≥ 3 sobre cada fondo, con un hiperplano impropio `H`, una
  *polaridad absoluta* sin puntos autoconjugados sobre `H` (en el plano, es la involución `ι`).
- **(M2) Coherencia.** La polaridad de una subventana es la restricción de la de la ventana, y la de
  un cociente `[x, Ω]` es la inducida. Así la métrica no cambia al subir o bajar de nivel.

Con (M1) y (M2), los teoremas de la sección 2 valen en toda carta de toda ventana, y la igualdad
métrica de dos segmentos no depende de la ventana desde la que se mire.

## 5. Modelo con métrica en todos los niveles

**Lin ℝ con métrica coordenada.** Producto escalar de `V = ℝ^(ℤ)` con la base `(eᵢ)` ortonormal.
En cada ventana `[o, Ω]` se toma el espacio euclídeo `Ω ∩ o^⊥`, de dimensión `δΩ − δo`; (M1) y (M2)
valen porque todas las ventanas usan el mismo producto escalar.

Ejemplo en niveles negativos: fondo `S₋₅`, plano `S₋₂`, recta impropia `h = S₋₃`. Los puntos de `h`
son las direcciones `S₋₅ + ⟨x·e₋₅ + y·e₋₄⟩` (nivel −4), y la ortogonalidad es
`ι(⟨(x, y)⟩) = ⟨(−y, x)⟩`, sin puntos fijos porque `x² + y² ≠ 0`. En la carta (puntos de nivel −4)
da la perpendicularidad y la distancia usuales del plano ℝ².

| Modelo | Ortogonalidad | III.1–III.5 |
|---|---|---|
| Lin ℝ, métrica coordenada | sí, en todo nivel | sí |
| Lin ℚ, la misma fórmula | sí | falla III.1 (`√2` no está en ℚ) |
| Lin ℂ | no hay orden (grupo II), y en ℂ toda involución de la recta tiene puntos fijos | no |
| Modelos distributivos | puede haberla (intercambiar los dos puntos de `h`), pero no hay orden: rectas de ≤ 2 puntos | no |

## 6. Para decidir más adelante

- Si la igualdad métrica se adopta como dato con (M1) y (M2), igual que el orden.
- Si se formaliza el paso de la sección 3 (simetrías y III.1–III.5), que depende de las coordenadas.
