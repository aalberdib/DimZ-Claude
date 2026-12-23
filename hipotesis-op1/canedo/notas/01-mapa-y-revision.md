# Revisión de «Conglomerados Monoidales Conmutativos» (M. Canedo, documento parcial)

Fuente: `canedo/fuente/Conglomerados_Monoidales_Abelianos.tex` (copia sin cambios).
Lean: `canedo/lean/` (copia del consolidado + `Canedo/Modelo.lean`, `Canedo/Revision.lean`).
Fecha: 2026-12-18.

## 1. Veredicto

El modelo de Canedo es **un modelo nuevo y válido de la opción 1**, siempre que la definición
pida **`X₊` y `X₋` infinitos** (el documento pide solo `X` infinito).

* Cumple el **sistema oficial** (Ax1, Ax2, Ax3) y por lo tanto el **sistema mínimo** de la
  opción 1 (Ax1, Ax2.b, Ax3.a, Ax3.b, Ax4, Ax5.i) y el completo.
* Cumple el **grupo I de Hilbert generalizado en todo nivel entero** (requisito del proyecto):
  la relación `t` es la del documento y Ax3 vale tal cual.
* **Es nuevo**: no tiene paralelas (≠ LibreP), no tiene rombo (≠ `Lin K`, ≠ ℝⁿ) y **no es
  representable por exponentes en ninguna base** (≠ Canedo `ℚ₊`, ≠ cualquier `ι →₀ ℤ`).
  Esto responde la pregunta abierta de `repr/notas/01` §4: *distributivo y sin paralelas no
  implica exponentes*.
* El documento tiene **8 enunciados falsos tal como están escritos** (todos con contraejemplo
  en Lean y versión corregida cuando existe). La idea central y las pruebas de D1, D2 y de la
  última proposición son correctas en sustancia.

## 2. El modelo

* Objetos: `ℕ[X]`, sumas formales con coeficientes naturales, `X = X₊ ⊔ X₋`.
* `d(x) = +1` en `X₊`, `−1` en `X₋`, extendida por linealidad.
* `α ≺ β` (relación `t`): `β = α + x` con `x ∈ X₊`, o `α = β + x` con `x ∈ X₋`.
* Herramienta de la formalización: el **vector con signo** `vec α ∈ ℤ^(X)` (`+α(x)` en `X₊`,
  `−α(x)` en `X₋`). Es inyectivo, su imagen es el ortante `{≥ 0 en X₊, ≤ 0 en X₋}`, que es
  un subretículo convexo de los exponentes `ℤ^(X)`, y `d = grado ∘ vec`. El orden `≤ᵤ`
  es el orden coordenada a coordenada de `vec` (`u_iff`) y `≅` es la igualdad (`cong_iff`).

## 3. Mapa del documento, sección por sección

| § / enunciado | Qué dice | ¿Prueba en el doc? | Veredicto | Lean |
|---|---|---|---|---|
| Introducción, Conclusiones | (vacías, marcadores) | — | sin contenido | — |
| §2 Prop. (Hahn) | `d = d₊ + d₋ + d₀`, con `d₊, d₋, d₀ ∈ Hom(V, ℕ)` | sí | **falsa** (signo): suma de valores en ℕ no da `−1`. Correcta: `d = d₊ − d₋ (+ d₀)` | `hahn_falla`, `hahn_corregido` |
| §2 Corolario | `ℕ[X] = ℕ[X₊] ⊕ ℕ[X₋]`, `d = Σaᵢ − Σbⱼ` | breve | correcto (es la forma corregida) | `hahn_corregido` |
| §2 Obs. | `d` sobreyectiva ⇒ `X₊`, `X₋` infinitos | no | **falsa**: con `X₊ = X₋ = {∗}` ya es sobreyectiva | `sobreyectiva_finito` |
| §2 Def. conglomerado monoidal | `X` infinito, `d = ±1` | — | **insuficiente**: hace falta `X₊` y `X₋` infinitos. Con `X₋` finito falla Ax3.a; con `X₊` finito falla Ax3.b | `ax3a_falla_N_finito`, `ax3b_falla_P_finito` |
| §2 Ej. 1 (DFU) | `R'/~ ≅ M(P)`, `d = Σ v_p`, se extiende al grupo de Grothendieck | esbozo | es conglomerado (modelo `ℚ₊`/DFU ya formalizado en el consolidado), pero **no es de la forma de la Def.**: `X₋ = ∅` y en `ℕ[X]` no hay niveles negativos; el grupo de Grothendieck `ℤ^(P)` es otro modelo (exponentes) | (consolidado: `minimo_canedo`, `minimo_dfu`) |
| §2 Ej. 2 (`ℤ^∞`) | todo subespacio de dim. finita es `V₊ ⊕ V₋` | no | **falso**: `V = ⟨e₊ + e₋⟩` tiene `V₊ = V₋ = 0` | `ejemplo2_falla` |
| §2 Ej. 3 (`V* × V`) | (enunciado vago) | no | no evaluable | — |
| §2 Ej. 4 (`ℝ^∞`, forma `b`) | `V₊ = {b(x,x) > 0}` | no | **falso** que sea subespacio: no contiene 0; `(2,1) + (−2,1) = (0,2)` sale de `V₊` | `ejemplo4_falla` |
| §3 Def. `≺` | relación `t` | — | correcta | instancia `EstructuraConglomerado` |
| §3 Def. orden `≤` | `∃ x ∈ M(X₊), y ∈ M(X₋)`, `β + y = α + y` | — | **errata**: debe ser `β + y = α + x`; con eso es `vec α ≤ vec β` | `u_iff` (forma vectorial) |
| §3 | `α ≤ β ⇒ dα ≤ dβ` | breve | correcto | `encaje_exponentes` |
| §3 Def. `∨`, `∧` | máx. en `X₊` / mín. en `X₋` (y al revés) | — | correctas: son supremo e ínfimo de `≤ᵤ` | `canSup_coord`, `canInf_coord`, `canSup_le_iff`, `le_canInf_iff` |
| §3 Obs. | `↑(x∨x') = ↑x ∩ ↑x'` y `↓(x∨x') = ↓x ∩ ↓x'` | no | la 1.ª correcta; la 2.ª **falsa** (debe ser `↓(x∧x')`) | `abajo_sup_falla`, `le_canInf_iff` |
| §3 Prop. | `d(x∨x') + d(x∧x') = dx + dx'` | **no** | correcta (es Ax4, modular) | `igualdad_fundamental` |
| §3 Cor. | `x ≺ x' ⇒ dx' = dx + 1` | sí | correcto (D0) | instancia |
| §3 Cor. | `z ≺ x`, `y ≺ x ⇒ x = y ∨ z` | sí | **falso** si `y = z`; correcto con `y ≠ z` | `cor_falla`, `cor_corregido` |
| §3 Cor. | `∀ y ≺ x, y ≺ x' ⇒ x = x'` | sí | correcto (Ax1) | `cor_tercero` |
| §3 Prop. | `≺` es relación `t` (D1, D2) | sí | correcta; en D1 escribe `α ∈ M(X₊)` donde quiere un generador (menor) | instancia |
| §3 Prop. final | `α ≤ β`, `z < dβ` ⇒ `∃ x ∈ M(X₊)` con `dx = z`, `β = α ∨ x` (y dual) | sí | **falsa** tal como está (`d ≥ 0` en `M(X₊)`, basta `z = −1`); la prueba construye en realidad `x = β +` negativos frescos `∈ M(X)`. Corregida, es Ax3 | `prop_final_falla`, `prop_final_corregida`, `prop_final_corregida_dual` |

## 4. Axiomas de la opción 1 en el modelo (con `X₊`, `X₋` infinitos)

| Axioma | Cumple | Lean |
|---|---|---|
| D0, D1, D2 | sí | instancia `EstructuraConglomerado (Obj P N)` |
| Ax1 (oficial) | sí; `≅` es la igualdad | instancia `Ax1`, `cong_iff` |
| Ax2 (oficial, reforzado) | sí; `m(A,B)` = `A ∧ B` siempre existe | instancias `ax2Reforzado`, `Ax2`; `sin_paralelas` |
| Ax3 (oficial) | sí (usa coordenadas frescas en `X₋` para 3.a y en `X₊` para 3.b) | instancia `Ax3` |
| Sistema mínimo: Ax1, Ax2.b, Ax3.a, Ax3.b, Ax4, Ax5.i | sí | `minimo` (vía `oficial_implica_minimo`) |
| Ax4 en la forma de Canedo | sí | `igualdad_fundamental` |
| Distributividad | sí | `distributiva` |
| Grupo I de Hilbert generalizado (GI1–GI8, todo nivel `d`) | sí | `hilbert` |
| Rombo | no hay | `sin_rombo` |
| Representable por exponentes | **no**, en ninguna base | `no_representable` |
| `X₋` finito / `X₊` finito | falla Ax3.a / Ax3.b | `ax3a_falla_N_finito`, `ax3b_falla_P_finito` |

**Por qué no es de exponentes.** En `ℤ^(ι)` todo intervalo `[v − eⱼ, v + eⱼ]` es una cadena
(un único elemento de nivel intermedio). En el modelo de Canedo, con `A = x₊`, `B = 0` y `C`
cualquier cubierta inferior de `B` (necesariamente `C = x₋`, nivel −1), el intervalo `[C, A]`
tiene dos elementos de nivel 0: `B = 0` y `x₊ + x₋`. Ninguna biyección que lea el orden y `δ`
puede llevar uno a otro.

## 5. Evaluación del enfoque frente a la opción 1

* **Lo que aporta.** Construye `t` desde una estructura algebraica (monoide libre + grado) y
  obtiene de regalo Ax4 (la «igualdad fundamental»), la distributividad y Ax5 (no hay
  paralelas). Las pruebas de D1, D2 y de Ax3 son cortas. Da una **familia de modelos nueva**
  (un modelo por cada par de cardinales infinitos) que separa «distributivo sin paralelas» de
  «exponentes».
* **Rombo n-ario y distributividad generalizada.** En este modelo no hay rombo de ningún orden
  y la ley distributiva vale sin condiciones (defecto `D = 0` en la notación de `resto/`). Si
  se elige el «Axioma distributivo» en `resto/`, este modelo lo cumple; `Lin K` no.
* **Límite.** Todo conglomerado monoidal en el sentido del documento es distributivo, así que
  el marco **no puede contener** a `Lin ℝ` (subespacios de ℝⁿ, con rombo) ni a LibreP (con
  paralelas). Como fundamento general para «ℝⁿ con dimensiones negativas» no sustituye a la
  axiomática de la opción 1: es una fuente de ejemplos distributivos.
* **El Ej. 1 del propio documento (DFU/`ℚ₊`) no entra en su definición**: haría falta permitir
  coordenadas en `ℤ` además de `ℕ` y `−ℕ`.
* **Hilbert grupo I**: se cumple completo en todo nivel, con `t` y Ax3 intactos.

## 6. Propuesta (no probada): familia de ortantes

Generalizar la definición: cada coordenada `x ∈ X` toma valores en `ℤ`, en `ℕ` o en `−ℕ`
(grado = suma). Incluye a `ℚ₊`/exponentes (todo `ℤ`) y al modelo de Canedo (`ℕ` y `−ℕ`).
**Conjetura:** cumple el sistema mínimo ⟺ hay infinitas coordenadas no acotadas inferiormente
e infinitas no acotadas superiormente (contando las de tipo `ℤ` en ambas). Los dos
contraejemplos de §3 (`X₋` o `X₊` finitos) muestran la necesidad en el caso de Canedo.

## 7. Compilación

* Base (copia del consolidado): `lake build` → «Build completed successfully (18551 jobs)»,
  0 errores (resumen en `lean/logs/build_base.log`).
* `Canedo/Modelo.lean` (411 líneas) y `Canedo/Revision.lean` (486 líneas): compilados con
  `lake env lean … -o`, 0 errores, **sin `sorry`**.
* `CanedoAxiomas.lean`: los 29 teoremas dependen solo de `propext`, `Classical.choice`,
  `Quot.sound` (`lean/logs/axiomas_canedo.log`).
* Nota técnica: un segundo `lake build` completo se cae por memoria del contenedor, porque
  Mathlib imprime 55,9 millones de veces la advertencia «imports Mathlib … module system» y
  Lake la guarda en memoria. No es un error de las pruebas.
