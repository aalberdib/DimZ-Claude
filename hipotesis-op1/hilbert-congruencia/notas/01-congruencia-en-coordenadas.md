# 01 · La congruencia (grupo III de Hilbert) en coordenadas (22 dic 2026)

Lean: `lean/Congruencia/*.lean` (≈ 2 400 líneas, sin `sorry`; 36 `#print axioms` estándar en
`lean/logs/axiomas.log`). Todo es relativo al fondo `o`, cuyo nivel es un entero cualquiera, también
negativo. **No se agrega ningún axioma**: AxO1 y AxO2 son los del orden; la congruencia es un dato.

## Respuesta corta
Plano desarguesiano con recta impropia `h`, AxO1 y AxO2; `K` = anillo de división ordenado de la
recta de coordenadas `L = O ⊔ E` (notas 11–13 de hilbert-III-V).

| Parte del grupo III | En coordenadas | Lean |
|---|---|---|
| **Existe** una congruencia con III.1–III.5 | ⟺ `K` es **conmutativo y pitagórico** (suma de dos cuadrados = cuadrado) | `congruencia_iff`, `congruencia_en_ventana` |
| III.2, III.3, III.4, III.5 | basta `K` conmutativo | `sin_transporte_carta`, `Coo.sin_transporte` |
| III.1 (transporte de segmentos), en la congruencia de un marco | ⟺ `K` pitagórico | `Coo.transporte_iff` |
| **Cuál** es la congruencia | **no se traduce: sigue siendo dato** | `congruencia_no_unica`, `no_invariante` |
| El dato que falta | exactamente la ortogonalidad `ι` en `h` (la de la nota 03) | `ortogonalidad_de_III`, `iota_determina` |

## Definición usada (`Definicion.lean`)
`HilbertIII E seg ang`, para una relación «entre» `E` cualquiera; en el plano `E` es `EntreAf` del
grupo II. Son los III.1–III.5 de Hilbert: III.1 solo pide existencia (la unicidad se prueba:
`seg_unico`), III.5 es la forma débil (de LAL se obtiene un ángulo; el tercer lado se prueba:
`sas_seg`). Aclaraciones:
- `seg_sim`, `ang_sim`, `ang_rayo` son convenciones: un segmento no tiene sentido de recorrido y un
  ángulo es un par de semirrectas.
- `III4t`, transitividad de la igualdad de ángulos, está incluida como en la primera edición de
  Hilbert (y en Hartshorne, C5). En las ediciones posteriores es un teorema (Hilbert, teorema 19);
  esa deducción es **citada**, no formalizada. No se necesita para el sentido «del anillo a III».

## Del grupo III al anillo (`Absoluta`, `Necesidad`), sin Arquímedes
1. LAL y ALA, ángulos suplementarios, opuestos por el vértice y alternos. Con ellos, la igualdad de
   segmentos y ángulos es invariante por traslaciones (`seg_tras`, `ang_tras`) y la de segmentos por
   homotecias (`LL.homot`).
2. Diagonales del rombo perpendiculares, perpendicular única, ángulos rectos iguales, marco
   ortonormal `e, f`, giro de 90°, isometrías lineales entre marcos (`isometria`, `giro`).
3. Si `a e + b f` es unitario, el rombo de lados `e` y `a e + b f` da `b = x(1+a)`, `1−a = x b` para
   un `x ∈ K`; entonces `ab = ba` y `a² + b² = 1` (`alg1`). Los unitarios se multiplican como números
   `a + b i`; por unicidad del inverso, las coordenadas de dos unitarios conmutan (`Uni.conm`).
4. `(1, t)` es múltiplo de un unitario `(k, kt)`, así que todo `t = k⁻¹(kt)` conmuta con todo:
   `conmutativo`. Y `1 + t² = k⁻²`: `pitagorico`.

## Del anillo al grupo III (`Norma`, `Dato`)
En coordenadas `v = X e + Y f`: `AB ≡ CD` si `B−A` y `D−C` tienen igual `X² + Y²`; ángulos iguales si
tienen igual cotangente `⟨u,w⟩/|det(u,w)|` (no usa raíces). Por eso III.4 no necesita «pitagórico».
`representacion`: **toda** congruencia es la de cualquiera de sus marcos ortonormales, en segmentos y
en ángulos. No hay otras.

## Qué sigue siendo dato
- `congruencia_no_unica`: si hay una congruencia, en el mismo plano hay otra que compara distinto dos
  segmentos.
- `no_invariante`: ninguna congruencia de `K²` se conserva por todas las biyecciones lineales. Es la
  versión en Lean, a nivel de plano, del argumento de la nota 03 (allí con los automorfismos de Lin ℝ).
  Que esas biyecciones se extienden a automorfismos del modelo Lin K completo sigue en papel.
- `ortogonalidad_de_III`: toda congruencia da una involución `ι` sin puntos fijos de `h`
  (`Ortogonalidad`, nota 03) cuyas perpendiculares son las de la congruencia.
- `iota_determina`: si dos congruencias tienen la misma `ι`, son la misma. En un marco,
  `(x,y) ⟂ (x',y')` ⟺ `xx' + yy' = 0` (`perp_iff`).
- Ojo: no toda involución sin puntos fijos viene de una congruencia; viene de una solo si en algún
  marco es `pendiente s ↦ −1/s`.

## Con la continuidad (notas 12 y 13)
- Arquímedes: `K` ya es conmutativo; III ⟺ `K` pitagórico (`congruencia_arq`).
- Dedekind: `K ≅ ℝ`; **siempre** hay congruencia (`congruencia_completa`); solo falta elegir `ι`.

## Ejemplos y correcciones
- `no_racional`: en `ℚ²` no hay **ninguna** congruencia con III.1–III.5 (`1+1` no es un cuadrado). Las
  notas 01 y 03 de hilbert-III-V decían solo que falla la fórmula usual; ahora falla cualquiera.
- `si_real`: en `ℝ²` sí hay.
- Citado (clásico): hay anillos de división ordenados no conmutativos; `Lin D` sobre uno de ellos
  tendría orden y no congruencia. No formalizado.

## Hipótesis
- `congruencia_iff` y los teoremas de `Carta`/`Ortogonal`: `Carta o π h` (plano desarguesiano), AxO1,
  AxO2 y dos puntos afines `O ≠ E`. Vale para toda elección de `O, E`.
- `congruencia_en_ventana`: ventana generada, `v Ω ≥ v o + 4`, tres puntos por recta, AxO1, AxO2. La
  carta sale sin pedir número de puntos.
- Quedan fuera, como en los grupos II y V, los modelos cuyas rectas tienen dos puntos.

## Sin formalizar / abierto
- Que en los modelos concretos `Lin ℝ` y `Lin ℚ` el anillo de coordenadas sea ℝ y ℚ (pendiente en
  hilbert-III-V). Por eso los ejemplos se prueban en `ℝ²` y `ℚ²`.
- Coherencia de la congruencia entre planos y niveles ((M1) y (M2) de la nota 03): aquí se trata
  plano por plano. Falta probar cuándo las `ι` de todos los planos se pueden elegir compatibles.
- Clasificar qué involuciones `ι` vienen de una congruencia con una condición puramente de incidencia
  (candidata clásica: las tres alturas de un triángulo concurren).
