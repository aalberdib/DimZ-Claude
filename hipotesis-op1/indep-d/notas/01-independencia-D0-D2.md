# Independencia de D0, D1 y D2 en el sistema mínimo de la opción 1

Fecha: 2026-12-18. Lean: `hipotesis-op1/indep-d/lean/IndepD/` (`Pre.lean`, `Puente.lean`, `Tabla.lean`),
sobre una copia de `consolidado/lean` (sin cambios en los archivos copiados). Sin `sorry`; todos los
teoremas dependen solo de `propext`, `Classical.choice`, `Quot.sound` (`logs/axiomas_indepd.log`).
Compilado archivo por archivo con `lake env lean` (`lake build IndepD` se queda sin memoria aquí).

## 1. Marco

D0–D2 son campos de `EstructuraConglomerado`; para tratarlos como hipótesis se usa una
**preestructura** `Pre 𝒞 = (δ, t)` sin condiciones. Las nociones `≺`, `≅`, `u`, `u^*`, `u_*`, `M`,
`m`, `∥`, `d` y los axiomas Ax1, Ax2.b (forma libre), Ax3.a, Ax3.b (forma de orden), Ax4 (modular) y
Ax5.i se escriben con el mismo texto que en el consolidado. `pre_minimo_iff` prueba que, sobre una
estructura de conglomerado, el sistema mínimo de `Pre` **es** el del consolidado.

Enunciados:

* D0: `AtB ⟹ δB = δA + 1`.
* D1: todo `A` tiene `B` con `δB = δA + 1`, `AtB`, y `C` con `δC = δA − 1`, `CtA`.
* D2: todo `A` tiene `B'` con `δB' = δA + 1`, no `AtB'`, y `C'` con `δC' = δA − 1`, no `C'tA`.
* D★ (nuevo): existen `A`, `B` con `δA ≠ δB`.

## 2. Resultados

| Enunciado | Resultado | Teorema |
|---|---|---|
| D0 | independiente | `sepD0_canedo`, `sepD0_libreP`, `sepD0_linR`; en general `sepD0_de` |
| D0 | es una normalización de `t` | `Pre.normalizar`, `Pre.sistema_conT` |
| D1 | se deduce de D2 + Ax1 + Ax2.b + Ax5.i | `Pre.d1_de_d2` |
| D2 | se deduce de D1 + Ax3.a + Ax3.b | `Pre.d2_de_d1` |
| D1 ∧ D2 | ⟺ D★, dentro del sistema mínimo | `Pre.d12_iff`, `Pre.sistemas_equiv`, `reemplazo` |
| D★ | independiente | `Pre.un_nivel`, `Pre.sep_d12` |

Ninguna prueba usa D0, ni supone signo de los niveles.

## 3. Ideas de las pruebas

**D0.** Ninguna noción del sistema mira `t` fuera de niveles consecutivos: `≺` y `≅` miran el nivel
`δA − 1`; `u` usa cadenas con `δ(D_i) = i`; Ax1 trabaja con `δC = δA + 1`. Si dos relaciones `t`, `t'`
coinciden entre niveles consecutivos, dan los mismos `≺`, `≅`, `u` y por tanto los mismos `M`, `m`,
`∥`, `d`, Ax1–Ax5, D1 y D2 (`cong_conT`, `U_conT`, `ord_conT`, `ax1_conT`, `d1_conT`, `d2_conT`).
Separador: en cualquier modelo, `t' = t ∪ {(A,B) : δB ≠ δA + 1}` (por ejemplo `A t' A`). Falla D0
y todo lo demás queda igual. Hecho en Canedo (ℚ₊), LibreP (con paralelas) y `Lin ℝ`; los tres
ocupan todos los niveles enteros. Lectura: D0 es independiente, pero solo fija que `t` une niveles
consecutivos; recortar `t` a esos pares (`tNorm`) da D0 sin cambiar nada más.

**D2 desde D1 (con Ax3).** Arriba: D1 dos veces da `A t A₁ t B`, `δB = δA + 2`. Ax3.a con
`z = δA + 1` da `C` en el nivel `δA + 1` con `B` = menor cota superior de `A` y `C`. Si fuera `AtC`,
`C` sería cota superior común, y `B u C` con `δB > δC`: absurdo. Así `C` es el `B'` de D2.
Abajo: dual, con `B t C₁ t A` y Ax3.b con `w = δA − 1`.

**D1 arriba (con Ax1 y Ax2.b).** Si hay un `X` de nivel mayor que `δA`, Ax2.b da una cota superior
común `E` con `δE > δA`. La cadena de `A u E` empieza en `D_{δA} ≅ A` y sigue con
`D_{δA} t D_{δA+1}`. Como `A ≺ D_{δA}`, Ax1 da `A t D_{δA+1}`.

**D1 abajo (con Ax5.i).** Si `A` no tuviera nada debajo por `t`, todo `C u A` sería del nivel de `A`
(el último paso de la cadena caería en `A` por `≅`). Tomando `Y` de nivel menor que `δA`: `A`, `Y`
no tienen cota inferior común (no hay `m`), y Ax5.i pide un par paralelo `C u A`, `D u Y` del mismo
nivel; pero `δC = δA > δY ≥ δD`. Absurdo.

**Todos los niveles (con Ax2.b y Ax3).** Si hay dos niveles distintos, Ax2.b da `P u E` con
`δP < δE`. Ax3.a da objetos en todo nivel `z < δE`, Ax3.b en todo nivel `w > δP`. Con esto D★ da
D1 (arriba y abajo) y luego D2.

**D★ es independiente.** Toda preestructura con un solo nivel `d` (cualquier entero, también
negativo) cumple el sistema mínimo: `≅` y `u` relacionan todo, `M = m = d`, Ax3 es vacío, siempre
hay `m`. Fallan D1, D2 y D★. Es la única forma de fallar: con dos niveles vale todo.

## 4. Sobre los criterios del proyecto

* Todo vale sobre preestructuras cualesquiera, sin suponer signo en los niveles.
* El separador de D0 ocupa todos los niveles enteros (negativos incluidos) y tiene los mismos `δ`,
  `u` y `≅` que el modelo original, de modo que Ax3, `t` entre niveles consecutivos y todo lo que
  se arma con `u` y `≅` (incluido el grupo I de Hilbert por ventanas generadas) queda igual. Lo
  único que cambia son pares de `t` que ninguna noción mira.
* El separador de D★ tiene un solo nivel, que puede ser negativo (`sep_d12 (-3)`). Tener un solo
  nivel es justamente la falla de D★, así que no puede tener otros niveles.
* No se usa distributividad.

## 5. Propuesta (no aplicada)

Reemplazar D1 y D2 por D★ en el sistema mínimo: D0 + D★ + Ax1, Ax2.b, Ax3.a, Ax3.b, Ax4, Ax5.i.
Las proposiciones que usan D1 y D2 siguen valiendo (`sistemas_equiv`, `reemplazo`). Pendiente de
decisión del autor; el consolidado no se modificó.
