# Independencia de los axiomas de la opción 1

Fecha: 2026-12-17. Lean: `hipotesis-op1/indep/lean` (copia del proyecto Lake de esta tarea).
Compilación completa: **18463 jobs, sin `sorry`**, todos los teoremas de la tabla dependen solo de
`propext`, `Classical.choice`, `Quot.sound` (ver los `#print axioms` al final de `Dimz/Indep/Tabla.lean`).
La base (`Seccion1–4.lean`, `OpcionBase.lean`) es copia sin cambios de `hipotesis-op1/lean`.

## 1. Qué significa "independiente" aquí

Varios axiomas usan objetos que solo tienen sentido si otro axioma vale (por ejemplo, Ax3 del Doc usa
`A ⇧ C`, que necesita el supremo de Ax2). Para hablar de independencia sin esa trampa:

1. **D0–D2** son campos de la estructura (`EstructuraConglomerado`): todo modelo los cumple. Su
   independencia no se estudia en Lean (habría que salir de la estructura); ver §6.
2. **Ax3** se reemplaza por su **forma de orden** `Ax3Orden` (sin `⇧`, `⇩`), partida en `Ax3a`, `Ax3b`.
   Se prueba que, bajo Ax2, cada mitad equivale a la del Doc (`ax3Oa_iff`, `ax3Ob_iff`,
   `ax3O_iff_partes`). Así "falla Ax3.a" tiene sentido aunque Ax2 falle.
3. **Ax4** (`ModularO`) y **Ax5** usan `M` y `m` como números (`sInf`/`sSup`), que están definidos
   siempre; en los modelos donde se usan sin Ax2 completo, al menos vale Ax2.0 (cota común).
4. **Ax5** se parte en Ax5.i (sin `m` hay par paralelo debajo), Ax5.ii (con `m`, `d = m`) y
   Ax5.iii (sin `m`, `M = δA + δB − d + 1` donde `d` está definido). `axDireccion_iff` prueba que
   AxDireccion es exactamente la conjunción.

Un axioma es **independiente** si hay un modelo (estructura con D0–D2) que cumple todos los demás del
sistema mínimo y falla ese. Es **dependiente** si se deduce de los otros.

## 2. Dependencias (teoremas)

| Axioma | Se deduce de | Teorema |
|---|---|---|
| Ax2.0 (cota común) | Ax2.b | `ax2b_cota` |
| Ax2.a (ínfimo con `m`) | Ax2.b para todas las parejas | `ax2b_ax2a` |
| Ax2 completo | Ax2.b | `ax2O_iff_ax2b`, `dep_ax2` |
| Ax5.ii | Ax2 + Ax4 | `ax5ii_de` |
| Ax5.iii | Ax2 + Ax4 | `ax5iii_de` |
| Ax5 completo ⟺ Ax5.i | bajo Ax2 + Ax4 | `axDireccion_iff_ax5i`, `dep_ax5` |

Sistema mínimo independiente: **Ax1, Ax2.b, Ax3.a, Ax3.b, Ax4, Ax5.i** (sobre D0–D2).

## 3. Separadores (cada uno cumple todos los demás y falla uno)

| Falla | Modelo | Teorema |
|---|---|---|
| Ax1 | `Punto × ℤ^(ℕ)` con `(p,0)` duplicado | `tabla_ax1` |
| Ax2.b | `Corbata × ℤ^(ℕ)` | `tabla_ax2b` |
| Ax3.a | caja `v₂, v₃, … ≥ 0` | `tabla_ax3a` |
| Ax3.b | caja `v₂, v₃, … ≤ 0` | `tabla_ax3b` |
| Ax4 | `Hexágono × ℤ^(ℕ)` | `tabla_ax4` |
| Ax5.i | `Gancho × ℤ^(ℕ)` | `tabla_ax5i` |
| (nada) | `Punto × ℤ^(ℕ)` = ℤ^(ℕ) | `tabla_consistencia` |

Con Ax2.b fallando, el separador conserva Ax1, Ax2.0 (cota), Ax3 en forma de orden, Ax4 y Ax5.

### Cómo están hechos

* **Marco común** (`OrdenGrad.lean`): todo orden parcial graduado con rango `r` que cumple
  intervalos saturados, ilimitado arriba y abajo y una condición de separación, es una estructura con
  `t` = cubrimiento, `δ = r`; en ella `≅` es la igualdad (por tanto vale Ax1) y `≤ᵤ` es el orden.
  Entonces Ax2, Ax3, Ax4 y Ax5 se vuelven propiedades de orden (supremos, ínfimos, ley modular).
* **Producto** (`Producto.lean`): `Q × ℤ^(ℕ)` con `Q` finito graduado y orden por coordenadas;
  el factor `ℤ^(ℕ)` (vectores enteros con soporte finito, = ℚ₊ por divisibilidad) da D1, D2 y Ax3.
  Las propiedades de `Q` se comprueban con `decide` (`Modelos.lean`).
  * `Punto`: `Q` de un elemento. Modelo completo.
  * `Corbata`: `0 < a, b < c, d < 1`. `a` y `b` tienen dos cotas mínimas `c`, `d`: sin supremo.
  * `Hexágono`: `0 < a₁ < a₂ < 1`, `0 < b₁ < b₂ < 1`. `M(a₁,b₁) = 3`, `m = 0`, pero
    `δa₁ + δb₁ − m = 2`: falla la ley modular.
  * `Gancho`: `0 < x < T`, `y < T`. `0` e `y` no tienen cota inferior común ni par paralelo debajo.
* **Cajas** (`Caja.lean`): `ℤ^(ℕ)` con las coordenadas 0 y 1 libres y las demás `≥ 0` (o `≤ 0`).
  Con `A = 0`, `B = e₀ + e₁`, `z = 0`: en la caja `≥ 0` no hay `C` de nivel 0 cuyo supremo con `A`
  sea `B` (haría falta `e₀ + e₁ − 2e₂`). La caja `≤ 0` es el caso dual para Ax3.b con `w = 1`.
* **Duplicado** (`Duplicado.lean`, `Transferencia.lean`): a `𝒟 = ℤ^(ℕ)` se le agrega una copia
  `a₀'` de `a₀ = 0`, con los mismos elementos debajo, pero que solo está totalmente en `b₀ = e₀`.
  Entonces `a₀' ≅ a₀` y `a₀ t e₁`, pero no `a₀' t e₁`: falla Ax1. La proyección `a₀' ↦ a₀`
  conserva `δ` y `≤ᵤ` (hasta congruencia), y un teorema general de transferencia lleva Ax2, Ax3,
  Ax4 y Ax5 de `𝒟` al duplicado. Ax1 no se transfiere porque depende de `t`, no solo de `u`.

## 4. Comparación con los modelos anteriores (punto de partida del encargo)

No los volví a verificar; la tabla nueva no los necesita.
* Bloques (falla Ax5), ZZ (falla Ax3), ZBool e Y (fallan Ax2.0), Ventana (falla D1 y Ax3.a):
  según el Doc, cada uno falla más de un subaxioma o no se sabe si cumple los demás, por lo que no
  bastan como separadores "solo uno". Los faltantes señalados (solo Ax4, solo Ax1) ya están:
  Hexágono y Duplicado.

## 5. Observaciones

* Ax2.0 y Ax2.a no pueden ser independientes del resto: se deducen de Ax2.b. Si el Doc quiere un
  axioma 2 más corto, basta con Ax2.b.
* Igual Ax5.ii y Ax5.iii bajo Ax2 + Ax4: el axioma de dirección podría enunciarse solo como Ax5.i
  (existencia de dirección común sin `m`) y las fórmulas pasar a proposiciones.
* Ningún separador tiene parejas sin `m` salvo Corbata y Gancho; los otros son "sin paralelas".

## 6. D0–D2

Son campos de la estructura y todos los modelos los cumplen. Para separarlos habría que estudiar
estructuras sin ellos; no lo hice. Pistas: Ventana (del Doc) falla D1; quitar D2 permite cadenas
(un solo elemento por nivel), donde Ax2 y Ax4 valen trivialmente.

## 7. Propuesta para el Doc (no aplicada)

Agregar una pestaña «Independencia de los axiomas» con: la convención de §1, la tabla de
dependencias de §2, la tabla de separadores de §3 con una línea por modelo, y la observación de que
el sistema mínimo es Ax1, Ax2.b, Ax3.a, Ax3.b, Ax4, Ax5.i. No cambia la definición oficial de M.

## Archivos Lean (en `indep/lean/Dimz/Indep/`)

`Abstracto` (dependencias, Ax3Orden), `OrdenGrad`, `Libre` (ℤ^(ℕ)), `Producto`, `Modelos` (los `Q`
finitos), `SepProducto` (Corbata, Hexágono, Gancho), `Caja`, `Transferencia`, `Duplicado`, `Tabla`
(resumen y `#print axioms`). Para compilar: `lake build` en `indep/lean`.
