# Modelos no euclidianos de la opción 1

Fecha: 2026-12-20. No se tocó el consolidado, el paper oficial, dimz-inicio ni el Doc.
Lean en `../lean` (sin `sorry`, axiomas estándar). Script de geometrías finitas en `../scripts`.

## 1. Resultado central: una sola familia contiene a todas

Sea `K` un cuerpo cualquiera, `V = K^(ℤ)` con las colas `S_a = ⟨e_i : i < a⟩` y la dimensión
relativa de `Lin K`. Para un conjunto `Ω ⊆ V` no vacío (la «región visible»), sea

  `LinΩ = { W conmensurable : W contiene algún vector de Ω }`,

con la inclusión y la dimensión relativa.

**Teorema (`sistema_omega`).** Para todo cuerpo `K` y todo `Ω ≠ ∅`, `LinΩ` cumple el sistema
mínimo completo (Ax1, Ax2, Ax3.a, Ax3.b, Ax4, Ax5) y tiene objetos en todos los niveles de `ℤ`
(`omega_todo_nivel`). No se agrega ningún axioma: la prueba muestra que `LinΩ` es un orden
graduado afín (la misma estructura que ya usaban `Af K` y `Dos K`).

Idea: los objetos forman un conjunto cerrado hacia arriba dentro de `Lin K`, así que el supremo es
la suma y, cuando hay cota inferior común, el ínfimo es la intersección; la fórmula de Grassmann
relativa da Ax4; y si `A`, `B` no tienen cota inferior común, `A∩B` no tiene vectores de `Ω`, de
modo que `(A∩B)+⟨x⟩` y `(A∩B)+⟨y⟩`, con `x ∈ A∩Ω`, `y ∈ B∩Ω`, son el par no secante que pide Ax5.

Casos de la familia:

| Región `Ω` | Modelo | Geometría que aparece |
|---|---|---|
| todo `V` | `Lin K` | proyectiva; con `K = ℝ`, la elíptica (en su forma de incidencia) |
| `f(0) ≠ 0` | `Af K` | afín (euclídea: una paralela) |
| `f(0) ≠ 0` y `f(1) ≠ 0` | `Dos K` | dos hiperplanos quitados (no secantes no transitiva) |
| `q(f) < 0`, `q = −f(0)² + Σ_{i≠0} f(i)²` | **Klein** (nuevo) | **hiperbólica** (Beltrami–Klein) |
| `Ω` convexo abierto en ℝ | geometrías de Hilbert | hiperbólica generalizada |
| `K = F_q` | finitas | `PG(2,q)`, `AG(2,q)`, «Klein finito» (interior de una cónica) |

## 2. Dónde vive lo no euclidiano: fondo real y fondo ideal

**Teorema (`rectas_coplanares_se_cortan`).** En todo modelo del sistema (solo Ax2 y Ax4), sobre un
fondo `o` que es objeto del modelo, dos rectas distintas de un mismo plano se cortan en un punto
sobre `o`. Es decir: **sobre un fondo real, todo plano es proyectivo (elíptico)**.

Prueba: `m(ℓ,ℓ')` existe porque `o` está debajo de las dos; `M = δo+3` porque el supremo está en el
plano y sube un nivel; Ax4 da `m = (δo+2)+(δo+2)−(δo+3) = δo+1`, y el ínfimo queda encima de `o`.

**Consecuencia (`playfair_existencia_falla_sobre_fondo`).** Con la lectura "sobre un fondo `o`
que es objeto", la existencia de Playfair falla en **todo** modelo: si `ℓ'` pasa por `P` y es
paralela por dirección a `ℓ`, y `o` está debajo de `P` y de `ℓ`, entonces `ℓ'` y `ℓ` tienen `m`,
así que son congruentes y `P` está en `ℓ`.

Por eso las geometrías afín e hiperbólica aparecen solo **sobre un fondo ideal**: un subespacio
`L` de `Lin K` que no es objeto del modelo (no contiene vectores de `Ω`), por ejemplo la cola
`S_a` con `a ≤ 0` en `Af K` o en Klein (`fondo_ideal`). Sobre `L`, los puntos son `L + ⟨v⟩` con
`v ∈ Ω`, las rectas y los planos los objetos de uno y dos niveles más que contienen a `L`.

**Nota para el consolidado.** El consolidado (Sección de paralelismo, resumen de Playfair y
Observación "la existencia no se decide") dice que la existencia de Playfair vale en `Af K` con la
lectura "sobre un fondo `o`" de la Definición de Playfair. Leída literalmente (fondo = objeto),
falla en todo modelo, incluido `Af K`; vale en `Af K` solo sobre el fondo ideal `S_a`. Conviene
ajustar esa frase o la definición (ver opción 1 abajo).

## 3. El plano hiperbólico de Klein en niveles negativos (Lean)

Modelo: `Klein = LinΩ` sobre `ℚ` con `Ω = {q < 0}`. Para cualquier `a ≤ 0`, sobre el fondo ideal
`S_a` (nivel `a`), el plano `Π = S_a + ⟨e₀,e₁,e₂⟩` (nivel `a+3`) es el disco de Klein
`x₁² + x₂² < x₀²`. Con `a = −4`: puntos en el nivel `−3`, rectas en `−2`, plano en `−1`.

Ejemplo (`klein_plano_hiperbolico`, `klein_niveles_negativos`):

- `P = S_a + ⟨e₀⟩` (el centro del disco), nivel `a+1`.
- `ℓ = S_a + ⟨5e₀+3e₁, e₂⟩` (la cuerda `x₁ = 3x₀/5`), nivel `a+2`; `P` no está en `ℓ`.
- `ℓ₁ = S_a + ⟨e₀, e₂⟩`: corta a `ℓ` en `⟨e₂⟩`, punto exterior: **ultraparalela**.
- `ℓ₂ = S_a + ⟨e₀, 3e₁+4e₂⟩`: corta a `ℓ` en `⟨5e₀+3e₁+4e₂⟩`, que está en el borde (`q = 0`):
  **paralela asintótica** (límite).
- `ℓ₁ ≠ ℓ₂`, las dos pasan por `P`, están en `Π` y son no secantes con `ℓ`.
- **Ningún** objeto por `P` es paralelo por dirección a `ℓ`.

Lo último sale de un teorema general (`dos_no_secantes_ninguna_paralela`,
`ninguna_paralela_por_P`): si por un punto pasan dos no secantes distintas a `ℓ`, ninguna es
paralela por dirección a `ℓ`. Así, en una geometría de tipo hiperbólico la paralela por dirección
no aparece: es una noción euclídea. La "paralela" de Bolyai–Lobachevsky (la asintótica) se ve en
el modelo como no secante, no como paralela por dirección.

Qué cumple Klein: el sistema mínimo completo; grupo I de Hilbert sobre todo fondo real (teorema del
sistema, y ahí el plano es proyectivo); sobre el fondo ideal valen también GI1–GI8 en la forma
clásica de la geometría hiperbólica (prueba en papel, no formalizada: toda recta que contiene un
punto interior contiene infinitos). Unicidad de Playfair: sí (teorema). Existencia de Playfair: no.
Transitividad de no secantes: no (como en `Dos K`).

## 4. Geometrías finitas (script `finitas.py`, salida en `finitas-salida.txt`)

En el plano `PG(2,q)` sobre un fondo ideal, contando cuántas rectas por un punto visible `P` son no
secantes con una recta `ℓ` que no pasa por `P`:

| Región | q = 5 | q = 7 | q = 11 | GI7 |
|---|---|---|---|---|
| todo (proyectiva) | 0 | 0 | 0 | sí |
| `x₀ ≠ 0` (afín) | 1 | 1 | 1 | sí |
| interior de una cónica (Klein finito) | 3 o 4 | 4 o 5 | 6 o 7 | sí (falla con q = 3) |

En el Klein finito hay siempre `(q+1)/2` o `(q+3)/2` no secantes por `P`: la firma hiperbólica en
versión finita. Todas son modelos del sistema por el teorema general (con cualquier `F_q`).

## 5. Lo que no entra

- **Esfera (elíptica doble):** dos puntos antípodas están en infinitos círculos máximos y no hay
  una menor cota superior común: falla Ax2.
- **De Sitter (exterior de la bola):** con colas de vectores espaciales, toda cola sería visible y
  el modelo coincide con `Lin K`; no aparece un fondo ideal.

## 6. Fondo ideal como definición (2026-12-20)

Sin axiomas nuevos (`Fondo.lean`). Un **fondo de nivel `n`** (`n ∈ ℤ` cualquiera) es un conjunto
`F` de objetos tal que:

1. si `X ∈ F` y `X u Y`, entonces `Y ∈ F` (cerrado hacia arriba);
2. todo `X ∈ F` tiene nivel `≥ n + 1`;
3. para `X, Y ∈ F`, el ínfimo ideal cumple `μ(X,Y) ≥ n`;
4. todo `X ∈ F` tiene debajo un objeto de `F` de nivel `n + 1`.

Puntos, rectas, planos y espacios sobre `F` son los objetos de `F` de nivel `n+1, …, n+4`. El
fondo es **real** si algún objeto está debajo de todos los de `F` (es el fondo de la Sección de
Hilbert del consolidado) e **ideal** si ninguno lo está. La ventana es **generada** si en toda
subventana ningún objeto propio contiene a todos los puntos.

Teoremas (sistema mínimo, todo nivel):

- `sube_uno`: sobre un fondo, agregar un punto que no yace en `X` sube exactamente un nivel
  (sale de `δ(X↑p) = δX + δp − μ` y de la condición 3).
- `GI1`–`GI5` sobre todo fondo, real o ideal; `GI6`, `GI7`, `GI8` en espacios generados.
- `real_sin_paralelas`: sobre un fondo real, por un punto fuera de una recta no pasa ninguna
  paralela por dirección.
- `PlayfairExiste F`: definición de la existencia de Playfair sobre un fondo.

En Klein (`KleinFondo.lean`), para `a ≤ 0`:

- `F_a` = objetos que contienen a la cola `S_a` es un fondo de nivel `a` (`fondoKlein`), **ideal**
  (`fondoKlein_ideal`) y con **todas** sus ventanas generadas (`fondoKlein_generado`), porque la
  región `q < 0` es abierta en rectas (`abierto_klein`).
- Hay un espacio de dimensión 3 sobre `F_a` (`espacio_klein`), así que valen **GI1–GI8**: es el
  espacio hiperbólico de Klein. Con `a = −5`, puntos en el nivel `−4` y el espacio en `−1`
  (`klein_hilbert_negativo`).
- `klein_no_playfair`: sobre `F_a` falla la existencia de Playfair.

En el modelo afín (`AfinPlayfair.lean`), sobre el fondo ideal `S_a` (`a ≤ 0`):
`afin_playfair_existencia`: por un punto fuera de una recta de un plano pasa la recta
`P + (ℓ ∩ H)`, paralela por dirección; con la unicidad (teorema general) vale **Playfair completo**.

Esto corrige la lectura del consolidado: la existencia de Playfair en el modelo afín vale sobre el
fondo ideal, y sobre un fondo real falla en todo modelo.

Cuadro de Playfair por tipo de fondo:

| Fondo | Modelo | Paralelas por un punto exterior |
|---|---|---|
| real (cualquier modelo) | todos | ninguna (plano proyectivo) |
| ideal `S_a` | afín | exactamente una |
| ideal `S_a` | Klein | ninguna paralela por dirección; infinitas no secantes |
| ideal `S_a` | `Dos K` | a lo sumo una; puede haber dos no secantes |

## 7. Opciones para seguir

1. **Llevar al consolidado:** sección de fondos (real e ideal), la familia `LinΩ`, Klein y las
   geometrías finitas, y la corrección de Playfair en el modelo afín (como archivo aparte para que
   lo integre el trabajo del consolidado).
2. **Asintóticas con el orden:** distinguir asintótica de ultraparalela con la separación del grupo II.
3. Pausar aquí.

## 8. Asintóticas y ultraparalelas (2026-12-20, noche)

Resultado: no hace falta el orden. Alcanza la incidencia, mirando el punto común (ideal) de dos
no secantes desde un punto fuera del plano.

- **Concurrencia vista desde O** (definición, sin axioma): `k` concurre con `ℓ, m` si todo objeto
  debajo de `O⇧ℓ` y de `O⇧m` está debajo de `O⇧k`. En un modelo lineal: `k ⊇ ℓ ∩ m`.
- **Ultraideal desde O:** hay una recta `n` del plano (polar) que corta sobre el fondo a toda recta
  del plano que concurre con `ℓ, m`.
- **Ultraparalelas:** no secantes y ultraideal desde todo punto exterior (y hay alguno).
  **Asintóticas:** no secantes y no ultraideal desde ningún punto exterior. Se excluyen (`no_ambas`).
- **Klein** (todo `a ≤ 0`; con `a = −4`, rectas en −2 y plano en −1):
  - `concurre_iff`: desde cualquier punto exterior, concurrir = contener a `ℓ ∩ m` (ley modular).
  - `ℓ, ℓ₁` ultraparalelas: punto ideal `⟨e₂⟩`, polar `n₀ = S_a + ⟨e₀, e₁⟩`.
  - `ℓ, ℓ₂` asintóticas: punto ideal `⟨5e₀+3e₁+4e₂⟩` (borde). Para cada recta `n` del plano se
    construye una recta por ese punto que no la corta (plano tangente `B(c,·)=0`).
- Primer intento descartado: definir el punto ideal como un fondo cualquiera `G` un nivel arriba.
  Fallaba porque se puede elegir `G` a medida (con solo las dos rectas), y entonces cualquier par
  resulta «ultraparalelo». La versión con el punto exterior no tiene ese problema.
- Lean: `NoEuclidiana/Asintoticas.lean`, 36 resultados en `axiomas.log`, sin `sorry`.
- LaTeX: `latex/asintoticas-subseccion.tex` (subsección 13.5 al insertarla), instrucciones en
  `latex/cambios-consolidado.md` §5. Probado insertado: 87 páginas, sin errores.
- No formalizado: que en Klein toda no secante por `P` sea asintótica o ultraparalela (en el texto
  clásico sí; aquí solo los dos ejemplos), y la relación con el orden (las asintóticas son el borde
  del haz de no secantes).

## 9. Asintóticas y orden (2026-12-21, madrugada)

Resultado: el orden da la misma distinción que la incidencia.

- **Definición (sin axiomas):** en el haz de rectas por un punto real `P` de un plano, `N` = no
  secantes con `ℓ`. `m ∈ N` es *interior* si dos no secantes `u, v` (distintas de `m`) separan a
  `m` de toda secante; es *de borde* si no.
- El haz por `P` es una recta sobre el fondo real `P`, y en Klein todo lo que contiene a `P` es
  objeto: la separación es exactamente `linSep` de `Lin ℚ` (cumple O1 y O2).
- **Klein, `a ≤ 0`:** secante ⟹ `9y² < 16x²`; `(3+t, 4)` es secante para `t > 0`; la asintótica
  `(3,4)` es de borde (prueba: para `u, v` dadas se elige `t` chico, la razón doble muestra que `ℓ₂` y
  una de ellas separan a la otra de la secante, y S3 contradice); la ultraparalela `(0,1)` es
  interior con `u = (1,2)`, `v = (1,−2)`.
- Lean: `NoEuclidiana/AsintOrden.lean`, 43 resultados en `axiomas.log`, sin `sorry`.
- LaTeX: `latex/asint-orden-subseccion.tex` (subsección 15.7 al insertarla) y `cambios-consolidado.md` §6.
- No formalizado: la coincidencia para toda no secante por `P` (solo estas rectas).
