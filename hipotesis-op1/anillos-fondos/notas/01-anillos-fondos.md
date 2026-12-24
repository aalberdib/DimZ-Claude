# Anillos de coordenadas de fondos y alturas distintos (24 de diciembre de 2026)

Pregunta del Apéndice C del consolidado: cómo se relacionan los anillos de ventanas sobre fondos distintos o de
alturas distintas. Todo vale sobre fondos de cualquier nivel, también negativo, y sin axiomas nuevos.

## Respuesta

- **Si toda recta de todo fondo tiene tres puntos (modelo «grueso»), hay un solo anillo `K` en todo el modelo.**
  Toda ventana generada de altura `N` es el retículo de subespacios de `K^N`. `Lin K`, `Af K` y `DosH K` son
  gruesos, y su anillo es `K`.
- **Sin esa propiedad puede haber varios anillos**, aun sobre el mismo fondo y con todas las ventanas generadas:
  `Lin K₁ × Lin K₂`. Por eso «tres puntos por recta» no se deduce del sistema mínimo.

## Qué parte común obliga a que los anillos coincidan

| Dos ventanas de altura ≥ 3 comparten | Resultado | Lean |
|---|---|---|
| nada, pero el modelo es grueso | mismo anillo | `anillos_iguales`, `anillo_del_modelo`, `anillo_del_modelo_minimo` |
| una ventana de altura ≥ 3 | mismo anillo | `solape` |
| el fondo y un punto (o hay un tercer punto en una recta que las une) | mismo anillo | `mismo_fondo` |
| lo anterior, visto desde un `j` encima de los dos fondos, con tres niveles libres | mismo anillo | `criterio_general` |
| el techo y un hiperplano, con cota inferior común de los fondos | mismo anillo | `mismo_techo_general` |
| solo el fondo | pueden ser distintos | `dos_anillos_distintos` |
| una ventana de altura 2 | mismo cardinal, y nada más; si son finitos, mismo anillo | `solape_dos`, `solape_dos_cardinal`, `solape_dos_finito` |
| un paso (altura 1) | pueden ser distintos | `solape_uno` |

## Ideas

- El orden de una ventana de altura ≥ 3 determina su anillo (`anillo_de_orden`): es la parte del teorema fundamental
  de la geometría proyectiva que la nota de `espacio-Kn` dejaba sin formalizar.
- Sobre un fondo, «la recta que une dos puntos tiene un tercer punto» es una relación transitiva (solo usa el Ax4). Por
  eso el supremo de dos ventanas enlazadas vuelve a ser generado y con tres puntos por recta.
- Caso global: un sucesor `o'` de `o` es un punto sobre `o`, y `[o', Ω]` es subventana de `[o, Ω]`. Se sube así de `o₁` y de
  `o₂` hasta `o₁ ↑ o₂`, que siempre existe. No hace falta que haya ínfimo.
- Contraejemplos con solape: pegado de Hall y Dilworth de dos retículos de subespacios, por `ℤ^(ℕ)`.
- De paso (`ventana_arbitraria`): todo retículo modular acotado, con niveles sin huecos, es una ventana de un modelo del
  sistema mínimo. El sistema no impone a las ventanas ninguna ley de orden aparte de la modular.

## Qué queda abierto

Dos ventanas con el mismo techo y un hiperplano común, cuyos fondos no tienen cota inferior común, en un modelo que no es
grueso y con parte común de altura 1 o 2. En los demás casos hay prueba o contraejemplo.

## Relación con el orden y la congruencia en Kⁿ

En un modelo grueso los órdenes y las igualdades métricas de fondos distintos se leen todos en el mismo anillo `K`
(salvo isomorfismo). Sirve `anillo_del_modelo` para no tratar un anillo por fondo.
