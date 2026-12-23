# Línea 1: coordenadas de las ventanas

Fecha: 20 de diciembre de 2026. Sin axiomas nuevos. Todo vale sobre fondos de cualquier nivel
entero, también negativo. Lean: `hilbert-III-V/lean/HilbertIIIV/Coordenadas.lean`, sin `sorry`,
solo axiomas estándar (`logs/axiomas.log`).

## 1. Qué se busca

Una ventana generada `[o, Ω]` de altura ≥ 4 es la geometría de un espacio de dimensión ≥ 3 sobre
el fondo `o`. La pregunta es si esa geometría «tiene coordenadas»: si es isomorfa al retículo de
subespacios de `Dⁿ` para algún anillo de división `D` (el *cuerpo de coordenadas* de la ventana).

El camino clásico es el teorema de Veblen–Young: un espacio proyectivo de dimensión ≥ 3 cuyas
rectas tienen al menos tres puntos tiene coordenadas en un anillo de división. Sus hipótesis son
solo de incidencia. El trabajo de esta línea es probar, dentro de la teoría, que las ventanas
cumplen esas hipótesis, y ver qué dice el cuerpo sobre los grupos II, III y V.

## 2. Lo que la teoría ya da (probado en Lean)

| Hipótesis de Veblen–Young | Resultado en la teoría | Lean |
|---|---|---|
| Por dos puntos pasa una sola recta | GI1, GI2 (consolidado) | `GI1`, `GI2`, `pto_inf`, `sup_eq_rec` |
| Axioma de Veblen–Pasch: si `ab` y `cd` se cortan, también `ac` y `bd` | **teorema** | `veblen` |
| Desargues para triángulos en planos distintos | **teorema** (los tres cortes están en la recta `π ⊓ π'`) | `desargues_espacial` |
| Dimensión ≥ 3 | existen ventanas generadas de toda altura sobre todo fondo (consolidado) | `existe_espacio` |
| Rectas con ≥ 3 puntos | **no sale del sistema**: falla en los modelos distributivos | `distributivo_dos_puntos` |

Además, la herencia de la generación:

- `generada_cociente`: si `[o, Ω]` es generada y `o ≤ x`, entonces `[x, Ω]` es generada.
- `existe_complemento`: en una ventana generada todo `x` tiene un complemento `c`
  (`x ⊔ c = Ω`, `x ⊓ c = o`). La ventana es un retículo modular complementado.
- `punto_en`: en una ventana generada, todo objeto por encima del fondo contiene un punto.
- `generada_sub` y `generada_intervalo`: **toda subventana `[x, y]` de una ventana generada es
  generada**.

Consecuencia: todas las subventanas de una misma ventana generada tienen el mismo cuerpo de
coordenadas (un subespacio y un cociente de un espacio sobre `D` siguen siendo sobre `D`). Las
subventanas viven en niveles distintos, así que el cuerpo no cambia al subir o bajar de nivel
dentro de una ventana.

## 3. El teorema de coordenadas (enunciado; la parte clásica no está formalizada)

**Teorema.** Sea `[o, Ω]` una ventana generada de altura `n + 1 ≥ 4`, sobre un fondo `o` de
cualquier nivel, en la que cada recta tiene al menos tres puntos. Entonces existe un anillo de
división `D`, único salvo isomorfismo, tal que `[o, Ω]` es isomorfa al retículo de subespacios de
`Dⁿ⁺¹`, con `δ(x) = δ(o) + dim`.

Prueba: las hipótesis de incidencia están en la tabla de la sección 2 (todas probadas en la
teoría); el resto es Veblen–Young (Desargues en el plano se obtiene levantando la figura a un plano
fuera, que existe porque la altura es ≥ 4, y Desargues da el anillo de división). Esta última
parte no está en Lean: Mathlib no la tiene y formalizarla es un trabajo largo.

**Estructura general (clásico, Birkhoff–von Neumann).** Si se quita la condición de tres puntos,
una ventana generada se descompone como producto de espacios proyectivos irreducibles (cada uno con
su anillo) y de factores de dos elementos. Los modelos distributivos (`ℚ₊`, exponentes, monoidal,
ortantes, LibreP) tienen solo factores de dos elementos: sus ventanas son álgebras de Boole y no
tienen cuerpo de coordenadas.

## 4. Qué significan II, III y V para el cuerpo

| Grupo | Condición sobre `D` | Fuente |
|---|---|---|
| II (separación compatible) | `D` es ordenable | clásico: espacios proyectivos ordenados ↔ anillos de división ordenados |
| III (igualdad métrica, con ortogonalidad) | `D` cuerpo ordenado **pitagórico** | clásico (Hilbert, Hartshorne) |
| V.1 (Arquímedes) | `D` arquimediano, es decir `D ⊆ ℝ` (y entonces conmutativo) | Hölder |
| V.2 (completitud) | `D = ℝ` | clásico |

Coherencia con el consolidado: en `Lin 𝔽₃` el cuerpo es `𝔽₃`, que no se puede ordenar; por eso
no hay separación compatible (teorema del consolidado, prueba independiente).

## 5. Ejemplos en niveles negativos

| Modelo | Ventana | Cuerpo |
|---|---|---|
| Lin ℝ | `[S₋₅, S₋₁]` (niveles −5 a −1) | ℝ: II, III (con métrica), V.1 y V.2 |
| Lin ℚ | `[S₋₇, S₋₃]` | ℚ: II y V.1; falla III.1 (no pitagórico) y V.2 |
| Lin ℝ(t) | `[S₋₉, S₋₅]` | ℝ(t) ordenado no arquimediano: II; falla V.1 |
| Lin 𝔽₃ | `[S₋₄, S₀]` | 𝔽₃: sin orden |
| Af K, DosH | cualquier ventana sobre un fondo | K (sus ventanas son ventanas de Lin K) |
| ℚ₊ | `[1/210, 1]` (niveles −4 a 0) | ninguno: álgebra de Boole (tetraedro) |

En Lin K el cuerpo es el mismo, K, en todas las ventanas de todos los niveles.

## 6. Pendiente de esta línea

1. Formalizar Desargues en el plano (levantamiento) y el paso de Desargues al anillo de división.
   Es largo; propuesta: dejarlo en texto con cita clásica, salvo que se quiera la formalización.
2. Unicidad del cuerpo en todo el modelo: dentro de una ventana generada ya está probada (vía
   `generada_intervalo`). Para ventanas sin fondo común (pares sin `m`) queda abierta en general;
   en Lin K, Af K y DosH vale porque todas sus ventanas son de Lin K.
3. Relación con la parte parecida del paper original (pendiente).
