# Primer grupo de Hilbert bajo la opción 1

Fecha: 2026-12-16.
Código: `hilbert/lean/` (proyecto Lake propio, Lean 4.37.0, Mathlib master).
Compilación: 18465 jobs, sin `sorry`; `#print axioms` de los 26 resultados da solo
`propext, Classical.choice, Quot.sound` (ver `lean/axiomas.log`, `lean/build.log`).

Numeración I1–I8: la del paper (§7, Ejem 3–10), que sigue la 1.ª edición de Hilbert:
I1 dos puntos determinan una recta; I2 dos puntos de una recta la determinan; I3 tres puntos
no colineales determinan un plano; I4 tres puntos no colineales de un plano lo determinan;
I5 recta con dos puntos en un plano está en el plano; I6 dos planos con un punto común tienen
otro; I7 toda recta tiene dos puntos y todo plano tres no colineales; I8 hay cuatro puntos no
coplanarios.

## Marco

Se trabaja en el cociente por ≅: `u` es un orden `≤`, `⇧` es el supremo `⊔`, `m(A,B)` es el
nivel del ínfimo cuando existe. Clase `EstructuraO` (Estructura.lean): semirretículo superior
con nivel δ estrictamente monótono, objetos de todo nivel arriba y abajo (prop16a/b), ínfimo
cuando hay cota inferior común (Ax2.a op1), Ax3.a y Ax3.b de la opción 1 en forma de orden.
Clase aparte `ModularO`: Ax4 (`δ(A⇧B) + m = δA + δB`). No se usa Ax5 (dirección).

Puente con dimz (propuesto, no hecho): cada campo es un teorema ya formalizado en dimz-inicio
(prop13c, prop16a/b, flechas_duales/arriba_specO, prop22cO, ax3O_iff_orden, ModularO). Hacer
la instancia exige tocar archivos de dimz-inicio, por eso queda como propuesta.

Lecturas:
* **Global**: punto = cualquier objeto de nivel 0 (como en §7 del paper).
* **Ventana** `[o, Ω]` con δo = −1, δΩ = 3: solo objetos entre o y Ω.

## Tabla

| Axioma | Global | En una ventana | Lean |
|---|---|---|---|
| I1 existencia | **Refutado** (Ax3.a) | **Probado** (Ax4) | `no_hilbert_I1`, `Ventana.I1` |
| I1 unicidad = I2 | **Probado** (solo orden) | Probado | `recta_eq_sup`, `hilbert_I2` |
| I3 | **Refutado** (Ax3.a); relativizado (A⇧B, A⇧C rectas distintas) **probado** con Ax4 | **Probado** (Ax4) | `no_hilbert_I3`, `hilbert_I3_rel`, `Ventana.I3` |
| I4 | **Probado** (sin Ax3 ni Ax4; exige no colinealidad, P7.5) | Probado | `hilbert_I4` |
| I5 | **Probado** | Probado | `hilbert_I5` |
| I6 | **Refutado** (Ax3.b); dentro de un objeto de nivel 3 **probado** con Ax4 | **Probado si la ventana cumple I7** | `no_hilbert_I6`, `hilbert_I6_en_espacio`, `Ventana.I6` |
| I7 | **Probado** (prop16b + Ax3.a) | **Independiente** | `hilbert_I7_recta`, `hilbert_I7_plano`; `I7_rectas_libre`, `I7_planos_libre`, `no_I7_degenerada` |
| I8 | **Probado** (trivialmente) | **Independiente** | `hilbert_I8`; `I8_tetraedro`, `no_I8_degenerada` |

"Independiente" = vale en unas ventanas y falla en otras del mismo modelo de exponentes
ℕ →₀ ℤ (≅ Canedo ℚ₊), que cumple todo el sistema abstracto (`instEstructuraOE`,
`instModularOE`).

## Consecuencias

1. **La opción 1 no levanta `no_hilbert_I1`.** El obstáculo es Ax3.a, no la definición de M:
   dado un punto A y B ≥ A de nivel k, Ax3.a da un punto C con A⇧C = B (`punto_con_supremo`).
   Lo mismo pasa dentro de un objeto Ω de nivel 3 (Ax3.a sobre (A, Ω)).
2. **Ax3.b refuta I6** globalmente: hay planos distintos con un solo punto común. La salida del
   paper ("no hay objetos en [4]") es inconsistente (P7.1, `sin_nivel_cuatro_imposible`).
3. **Interpretación a del paper.** Con Ax4: dos puntos con m están en una recta ⇔ m = −1
   (`recta_iff_m`); y hay pares de puntos con m = −k para todo k ≥ 1
   (`pares_corte_profundo`). "Puntos distintos ⇒ m = −1" es falso.
4. **Dentro de una ventana la geometría es proyectiva.** Dos rectas coplanarias distintas se
   cortan siempre en un punto (`rectas_coplanarias_se_cortan`) y dos planos distintos se cortan
   en una recta (`planos_se_cortan`). El axioma de las paralelas (grupo IV de Hilbert) falla en
   toda ventana. Paralelas euclidianas solo pueden salir de pares sin m, es decir, fuera de toda
   ventana común; ahí manda Ax5 (dirección). Abierto, ligado al modelo afín de dimz-inicio.
5. **I7 e I8 en ventanas dependen de la ventana.** En exponentes: si Ω − o tiene coordenadas
   0/1 ("libre de cuadrados"), I7 vale (`I7_rectas_libre`, `I7_planos_libre`) y por tanto I6
   también. El **tetraedro** o = −e₀, Ω = o + e₁ + e₂ + e₃ + e₄ (en ℚ₊: [1/2, 1155/2]) cumple
   I1–I8: es el modelo mínimo de Hilbert (4 puntos, 6 rectas, 4 planos). La ventana
   **degenerada** [o, o + 4e₁] (en ℚ₊: [1/2, 81/2]) es una cadena con un solo punto: I7 e I8
   fallan.

## Propuestas para el Doc (no aplicadas)

* Sección "Primer grupo de Hilbert bajo la opción 1" con la tabla de arriba.
* En §7: leer los axiomas de incidencia relativos a una ventana [o, Ω] y no globalmente;
  definir "espacio" como ventana que cumple I7 (en ℚ₊: Ω/o libre de cuadrados).
* Corregir la interpretación a (m = −1 solo para puntos alineados) y la e (no colineales
  = (A⇧B) ≇ (A⇧C), no "∃ m").
* Nota: dentro de ventanas no hay paralelas; el grupo IV queda para pares sin m y Ax5.

## Abiertos

* ¿Todo modelo de la opción 1 tiene una ventana que cumpla I7? (Cierto en ℚ₊.)
* Paralelas (grupo IV) con pares sin m y Ax5.
* Instancia puente `EstructuraO` para el cociente de dimz.
