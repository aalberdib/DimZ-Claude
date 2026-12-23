# Grupos III, IV y V de Hilbert en la teoría (opción 1): mapa inicial

Fecha: 20 de diciembre de 2026. Base: el sistema mínimo del consolidado (Axioma D, Ax1–Ax5), el
grupo I por ventanas generadas y el grupo II por separación compatible. No se agrega ningún axioma.
Todo lo que sigue vale sobre fondos de cualquier nivel entero, también negativo.

Lean: `hipotesis-op1/hilbert-III-V/lean/HilbertIIIV/` (Metrica, PlayfairCarta, Distributivo).
Compila sin `sorry`; 13 resultados con solo los axiomas estándar de Lean (`logs/axiomas.log`).

> **Erratas (20 dic 2026, noche).** (1) La tabla de la sección 1.2 y la fila «IV existencia global»
> de la tabla resumen usaban la definición de Playfair de la mañana. Sobre un fondo que es objeto la
> existencia es imposible en todo modelo (consolidado actual y `playfair_fondo_imposible`); sobre un
> fondo ideal vale en Af K y falla en Klein y LibreP. (2) «no secantes: existencia vale en Af K y
> DosH» vale solo sobre fondos ideales. Ver `04-paralelas-globales.md` y `05-validacion.md`.

---

## 0. Punto de partida

1. **Sobre un fondo, la geometría es proyectiva.** Dos rectas de un plano sobre un fondo siempre se
   cortan (Proposición «corte» del consolidado). Por eso el grupo II se hizo en cartas afines
   (se quita una recta impropia `h`).
2. **Hay dos direcciones de medida.**
   - *Vertical*: entre niveles distintos (cadenas `a ≤ b`, objetos de niveles distintos).
   - *Horizontal*: dentro de una ventana `[o, Ω]`, entre objetos del mismo nivel (puntos, rectas).
   Los grupos III y V de Hilbert hablan de la dirección horizontal.
3. **Nombre.** La «congruencia» de Hilbert (igualdad de longitudes y de ángulos) no es la
   congruencia `≅` de la teoría (mismo `t_*`). Propuesta: llamar a la de Hilbert
   **igualdad métrica**, símbolo `≡`.
4. **Puntos de cualquier nivel.** Un objeto de nivel `k` es un punto sobre cualquier fondo de nivel
   `k−1` que tenga debajo. Así, «segmentos entre objetos de cualquier nivel» no necesita una
   definición aparte: basta cambiar de fondo, igual que en el grupo I.

---

## 1. Grupo IV: el axioma de las paralelas

Hilbert IV: en un plano, por un punto fuera de una recta pasa **a lo sumo una** recta que no la
corta. (La existencia es un teorema de la geometría absoluta, con el grupo III.)

### 1.1 En toda carta afín: teorema, con existencia y unicidad

**`playfair_carta`** (Lean, sin `sorry`). Sean un fondo `o` de cualquier nivel, un plano `P` sobre
`o`, una recta impropia `h` de `P`, una recta afín `ℓ ≠ h` de `P` y un punto afín `A` fuera de
`ℓ`. Llamemos paralelas en la carta a dos rectas sin punto afín común. Entonces por `A` pasa
**exactamente una** paralela a `ℓ`, que es `A ⊔ (ℓ ⊓ h)`.

- Idea: `X = ℓ ⊓ h` es un punto (corte); `A ⊔ X` es una recta que corta a `ℓ` solo en `X`, que es
  impropio. Si otra recta `ℓ''` por `A` no corta a `ℓ` en un punto afín, el corte `ℓ ⊓ ℓ''` está en
  `h`, así que es `X`, y `ℓ'' = A ⊔ X` por GI2.
- Solo usa Ax2–Ax4 (el marco del grupo II). No usa orden, congruencia ni continuidad.
- Vale en todo modelo y en todo nivel.

**Ejemplo en niveles negativos (Lin ℝ).** Fondo `o = S_{-5}` (nivel −5), plano `P = S_{-2}`
(nivel −2), recta impropia `h = S_{-3}`. Los puntos afines son
`S_{-5} + ⟨x·e_{-5} + y·e_{-4} + e_{-3}⟩` (nivel −4), es decir el plano afín ℝ² con coordenadas
`(x, y)`.
- `ℓ = S_{-5} + ⟨e_{-5}, e_{-3}⟩` (nivel −3) es la recta `y = 0`; su punto impropio es
  `X = S_{-5} + ⟨e_{-5}⟩`.
- `A = S_{-5} + ⟨e_{-4} + e_{-3}⟩` es el punto `(0, 1)`.
- La única paralela es `A ⊔ X = S_{-5} + ⟨e_{-5}, e_{-4} + e_{-3}⟩`, la recta `y = 1`.

En los modelos distributivos (`ℚ₊`, exponentes, ortantes, monoidal) el teorema vale pero es casi
vacío: cada recta tiene a lo sumo dos puntos (`distributivo_dos_puntos`), y un plano sin su recta
impropia tiene un solo punto afín.

### 1.2 Lectura global (entre fondos distintos)

| Lectura | Unicidad | Existencia |
|---|---|---|
| «no secantes» (literal de Hilbert: coplanares sin punto común) | **falla** en DosH: por un punto pasan dos no secantes (Ejemplo 8.E, nivel −2) | vale en Af K y DosH; falla en LibreP (para algunos puntos) y en Lin K |
| «paralelas por dirección» (elegida) | **teorema** | abierta: vale en Af K; falla en LibreP y Lin K |

### 1.3 Relación entre las dos lecturas (hipótesis, sin probar)

En Af K las paralelas globales son las rectas que se cortan en el hiperplano quitado `H`: Af K se
comporta como **una carta afín global** de Lin K. Hipótesis de trabajo: la existencia global de
Playfair equivale a que el modelo sea una carta afín global de un modelo sin pares sin `m`. Si se
prueba, la existencia global dejaría de ser una pregunta abierta y pasaría a ser una
caracterización de modelos.

**Conclusión del grupo IV.** Sin axioma nuevo: IV (y también la existencia) es un teorema en toda
carta afín, en todo nivel. La existencia global es una propiedad del modelo, no del sistema.

---

## 2. Grupo III: congruencia

Hilbert III: III.1 transporte de segmentos, III.2 transitividad, III.3 suma de segmentos,
III.4 transporte de ángulos, III.5 criterio de triángulos (lado-ángulo-lado). Todos suponen el
orden del grupo II (semirrectas, ángulos).

### 2.1 Dirección vertical: una métrica propia de la teoría (teorema)

Definición: para objetos `a, b` de **cualquier** nivel,

    ρ(a, b) = 2·M(a, b) − δ(a) − δ(b).

Existe siempre, porque `M` existe para todo par (Ax2), también para pares sin `m`.

Teoremas (Lean, `Metrica.lean`):
- `rho_nonneg`, `rho_symm`, `rho_eq_zero_iff`, `rho_triangulo`: **ρ es una métrica** en `C/≅`, en
  todo modelo del sistema mínimo. La desigualdad triangular usa Ax4.
- `rho_eq_sup_sub_inf`: si existe `m`, `ρ = M − m`.
- `rho_cadena`, `rho_aditiva`: en una cadena `a ≤ b ≤ c`, `ρ` es la diferencia de niveles y se
  suma: análogo vertical de III.3.
- `rho_transporte`: desde cualquier objeto hay objetos a distancia `n` hacia arriba y hacia abajo:
  análogo vertical de III.1. Hacia abajo usa los niveles negativos sin límite.

Ejemplos:
- `ℚ₊`: ρ es la distancia de la suma (taxi) entre vectores de exponentes:
  `ρ(q, q') = Σ_p |v_p(q) − v_p(q')|`. Por ejemplo `ρ(2/3, 5) = 3`;
  `ρ(1/6, 1/10) = 2` (dos puntos de nivel −2 sobre el fondo `1/30`, de nivel −3).
- Lin K: `ρ(W, W') = dim((W + W')/(W ∩ W'))`. Por ejemplo `S_{-3} + ⟨e_5⟩` y `S_{-3} + ⟨e_6⟩`
  (nivel −2) están a distancia 2.
- LibreP, sin `m`: `ρ(2/7, 3/7) = 2·1 − 0 − 0 = 2`.

**Límite.** `rho_puntos`: dos puntos distintos sobre un mismo fondo están siempre a distancia 2.
Dentro de una ventana ρ es discreta, así que no puede ser la congruencia de Hilbert (falla la
unicidad de III.1 y la suma III.3 en una recta). ρ es una medida nueva, propia de la teoría: mide
distancia entre niveles, no longitud dentro de un nivel.

### 2.2 Dirección horizontal: no se puede definir, va como dato

**No es definible a partir de `(C, δ, t)`.** En Lin ℝ, toda transformación lineal invertible de
`⟨e_{-5}, e_{-4}, e_{-3}⟩`, extendida por la identidad en las demás `e_i`, es un automorfismo del
modelo (conserva la conmensurabilidad, δ y la inclusión) y actúa sobre la ventana `[S_{-5}, S_{-2}]`
como todo el grupo proyectivo PGL(3, ℝ). Una igualdad métrica definible tendría que ser invariante
por ese grupo, que lleva cualquier par de puntos distintos de una recta a cualquier otro. Entonces
todos los segmentos de una recta serían iguales, y falla III.1. (Argumento en papel, no en Lean;
mismo tipo de argumento que el de `Lin 𝔽₃` para el orden.)

**Propuesta, siguiendo el camino del orden: igualdad métrica como dato adicional.**
- Dato mínimo clásico: en cada carta afín, una *ortogonalidad*, es decir una involución sin puntos
  fijos sobre la recta impropia `h` (la «involución absoluta»). Con ella se definen las simetrías y,
  por ellas, la igualdad de segmentos y de ángulos (método de Bachmann).
- Condiciones de compatibilidad, análogas a (O1) y (O2): la ortogonalidad de una ventana se
  restringe a sus subventanas, y es la misma vista desde fondos distintos dentro de una ventana común.
- Resultado clásico esperado: con orden y ortogonalidad, III.1–III.5 valen si y solo si el cuerpo
  de coordenadas de la ventana es **ordenado y pitagórico** (toda suma de dos cuadrados es un
  cuadrado).

**Ángulos entre objetos de cualquier nivel.** En Lin ℝ con producto escalar, el ángulo entre dos
objetos `A, B` sobre un fondo `o` es la lista de ángulos principales (de Jordan) entre
`A ⊖ o` y `B ⊖ o`. Para rectas por un punto es el ángulo usual; para dos planos de un espacio es el
ángulo diedro. Vale igual con el fondo en cualquier nivel.

**Modelo con métrica en todos los niveles: Lin ℝ con métrica coordenada.** Se toma el producto
escalar de `V = ℝ^(ℤ)` con la base `(e_i)` ortonormal. En cada ventana `[o, Ω]` el espacio
`Ω ∩ o^⊥` es euclídeo de dimensión `δΩ − δo` (cabe en `⟨e_a, …, e_{b−1}⟩` si
`S_a ⊆ o ⊆ Ω ⊆ S_b`). La métrica es coherente entre ventanas anidadas y existe en todos los niveles,
también negativos. En la carta del ejemplo 1.1 (puntos de nivel −4) da la distancia usual entre
los pares `(x, y)`.

| Modelo | Orden (II) | Igualdad métrica (III) |
|---|---|---|
| Lin ℝ con métrica coordenada | sí | sí, III.1–III.5 |
| Lin ℚ | sí | falla III.1: no pitagórico (no hay √2) |
| Lin 𝔽₃ | no (teorema del consolidado) | no |
| ℚ₊, exponentes, ortantes, monoidal, LibreP (ventanas distributivas) | no: rectas de ≤ 2 puntos | no |
| Af K, DosH | como Lin K (sus ventanas sobre un fondo son ventanas de Lin K) | como Lin K |

---

## 3. Grupo V: continuidad

Hilbert V.1 (Arquímedes) y V.2 (completitud lineal: la recta no se puede ampliar conservando
I–III y V.1).

### 3.1 Dirección vertical: Arquímedes automático, completitud imposible

- **Arquímedes de niveles (teorema trivial).** δ toma valores en ℤ: entre dos objetos comparables
  hay una cadena finita de `δb − δa` pasos, y ρ toma valores enteros. Nada que agregar.
- **`sin_cota_inferior`** (Lean): una cadena estrictamente descendente no tiene ninguna cota
  inferior. Una «completitud entre niveles» (toda cadena acotada tiene ínfimo) es, por lo tanto,
  trivial para cadenas acotadas (son finitas) e imposible de pedir para las demás sin contradecir
  D1. Es coherente con la idea central: los niveles negativos no tienen fondo.

### 3.2 Dirección horizontal: propiedad del cuerpo de coordenadas

- **Coordenadas (clásico, no formalizado).** Una ventana generada de altura ≥ 4 (espacio de
  dimensión ≥ 3) cuyas rectas tienen al menos tres puntos es, por el teorema de Veblen–Young, el
  retículo de subespacios de `D^n` para un anillo de división `D`. La ventana es modular (Ax4) y
  generada (atomística), que es lo que pide el teorema. Con separación compatible, `D` es ordenado.
- **V.1 sin congruencia.** En una carta afín de una ventana así hay traslaciones (Desargues vale en
  dimensión ≥ 3). Arquímedes se enuncia con ellas: iterando una traslación se pasa cualquier punto.
  V.1 equivale a que `D` sea arquimediano, es decir `D ⊆ ℝ`.
- **V.2.** Con V.1, equivale a `D = ℝ`.

| Modelo | V.1 | V.2 |
|---|---|---|
| Lin ℝ | sí | sí |
| Lin ℚ | sí | no |
| Lin K con K = ℝ(t), t infinitesimal (orden no arquimediano) | no | no |
| Modelos distributivos | no hay orden | no hay orden |

El sistema mínimo con orden no decide V.1 ni V.2: Lin ℝ, Lin ℚ y Lin ℝ(t) lo muestran.

Pregunta abierta: si en un modelo con todas las ventanas generadas y con rectas de ≥ 3 puntos el
cuerpo `D` es el mismo en todas las ventanas de todos los niveles. En Lin K lo es (`D = K`).

---

## 4. Tabla resumen

| Axioma de Hilbert | Lectura en la teoría | Estado | Cumplen | Fallan | Niveles negativos |
|---|---|---|---|---|---|
| IV (unicidad) en carta afín | rectas sin punto afín común | **teorema** (`playfair_carta`) | todos | ninguno | sí, todo fondo |
| IV existencia en carta afín | idem | **teorema** (`playfair_carta`) | todos | ninguno | sí |
| IV unicidad global | paralelas por dirección | **teorema** (consolidado) | todos | ninguno | sí |
| IV existencia global | paralelas por dirección | abierto (propiedad del modelo) | Af K | LibreP, Lin K | sí |
| Distancia entre niveles | ρ = 2M − δa − δb | **teorema: métrica** | todos | ninguno | sí |
| III.1, III.3 verticales | transporte y suma en cadenas | **teorema** | todos | ninguno | sí |
| III.1–III.5 horizontales | igualdad métrica en cada carta | dato adicional (no definible) | Lin ℝ con métrica | Lin ℚ (III.1), distributivos, Lin 𝔽₃ | sí, con el dato |
| V.1 vertical | Arquímedes de niveles | **teorema** (δ ∈ ℤ) | todos | ninguno | sí |
| Completitud vertical | cadenas infinitas | imposible (`sin_cota_inferior`) | — | todos | es lo que la impide |
| V.1 horizontal | D arquimediano | propiedad del cuerpo | Lin ℝ, Lin ℚ | Lin ℝ(t) | sí |
| V.2 horizontal | D = ℝ | propiedad del cuerpo | Lin ℝ | Lin ℚ, Lin ℝ(t) | sí |

---

## 5. Obstáculos

1. La igualdad métrica horizontal y la continuidad no se pueden definir ni deducir del sistema
   mínimo (automorfismos de Lin ℝ; Lin ℚ y Lin ℝ(t) son modelos). Para no agregar axiomas, van
   como dato adicional, igual que el orden.
2. Los modelos distributivos (`ℚ₊`, exponentes, monoidal de Canedo, ortantes, LibreP) quedan fuera
   de los grupos II, III y V: sus rectas tienen a lo sumo dos puntos (`distributivo_dos_puntos`).
   Siguen siendo modelos del sistema y del grupo I.
3. Formalizar Veblen–Young en Lean es un trabajo grande (Mathlib no lo tiene). La primera versión
   sería en texto, con Lean solo para los pasos de la teoría.

---

## 6. Opciones para seguir

- **A. Coordenadas de las ventanas** (recomendada): probar que cada ventana generada de altura ≥ 4
  con rectas de ≥ 3 puntos tiene cuerpo de coordenadas, y traducir II, III y V a propiedades de
  ese cuerpo. Es la base común de III y V y no agrega axiomas.
- **B. Igualdad métrica como dato**: definir la ortogonalidad compatible (como la separación),
  probar III.1–III.5 y construir Lin ℝ con métrica coordenada en todos los niveles.
- **C. Paralelas globales**: integrar el IV de la carta afín y estudiar si la existencia global
  equivale a que el modelo sea una carta afín global.
- **D. Métrica de niveles ρ**: desarrollarla como resultado propio (geodésicas, isometrías,
  relación con la dirección común `d`).
