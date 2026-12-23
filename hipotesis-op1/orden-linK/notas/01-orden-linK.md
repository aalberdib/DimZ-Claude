# Problema abierto 1: orden en Lin K para todo cuerpo K

Estado: **cerrado**. Probado en Lean, sin `sorry`, solo axiomas estándar (`propext`,
`Classical.choice`, `Quot.sound`; ver `lean/axiomas_ordenlinK.log`). Ningún axioma nuevo.

## Enunciado probado (Teorema OF.T general)

Para todo cuerpo K y todo nivel n ∈ ℤ (también negativo), son equivalentes:

1. hay una relación con (O1) en la recta S_{n+2} sobre el fondo S_n y con (O2);
2. Lin K tiene separación compatible ((O1) y (O2) en todo fondo y toda recta);
3. K admite un orden de cuerpo.

Corolario: si −1 es un cuadrado (ℚ(i), 𝔽₅, ℂ, …) no hay orden compatible en ningún nivel; con
separación compatible K es formalmente real.

## Idea de la prueba

- Las proyectividades `X t ↦ X(bt)` (ya estaban, `mult`) y `X t ↦ X(t+c)` (nuevas, `trasl`:
  recta auxiliar m' = S_n + ⟨f, w⟩, centros ⟨e + w⟩ y ⟨e + cf + w⟩) conservan y reflejan la
  separación (`proyectividad_iff`).
- Positivos: a ≠ 0 tal que X0, Q no separan X1 de Xa. Con S1–S6 y esas proyectividades: car ≠ 2,
  X0Q // X1X(−1), tricotomía, cerrados por + y ×. Eso es un cono de orden (Mathlib:
  `LinearOrder.ofAddSubmonoid`, `IsOrderedRing.ofSubsemiring`).
- La recíproca es `OK.lin_AxO1`, `OK.lin_AxO2` (ya en OrdenFinal).

## Archivos

- `lean/OrdenLinK/Cono.lean`: estructura abstracta `DatosRecta` (recta con separación, puntos
  X t, Q, multiplicaciones y traslaciones) ⟹ K ordenable. No depende de Lin K.
- `lean/OrdenLinK/Teorema.lean`: traslación como proyectividad en Lin K, `datosLin`,
  `ordenable_de_sep`, `linK_orden_iff`, `linK_orden_iff_nivel`, `sin_orden_si_i`,
  `formalmente_real_de_sep`.
- `lean/OrdenLinK/Resumen.lean`: ejemplo en el nivel −5 y `#print axioms`.
- `lean/`: copia del `lean_publico` actual del consolidado más la biblioteca `OrdenLinK`
  (agregada a `lakefile.toml` y a `defaultTargets`). Orden y OrdenFinal sin cambios.
- `latex/seccion-orden-linK.tex`: subsección nueva (labels OF.S general, OF.P trasl, OF.D pos,
  OF.L cono, OF.T general, OF.C i, OF.E Qi, OF.O artin). Va en 05b-ordenfinal.tex después de la
  Observación OF.O clasico y antes de «Independencia».
- `latex/apendice-lean-filas.tex`: filas para la tabla del Apéndice Lean.
- `latex/cambios-*.diff`: cambios probados sobre la copia de `consolidado/latex/partes` (fuente al
  22-12 02:47, que ya incluye 05d-ordenfondos): inserción de la subsección, última frase de
  OF.O clasico, filas y nombre de la biblioteca en 10-lean, y quitar el ítem 1 de 11-abiertos.
- `latex/prueba-consolidado-con-seccion.pdf`: `partes/principal.tex` compilado con esos cambios:
  111 p., 3 pasadas, sin errores ni referencias indefinidas.

## Probado en Lean vs. citado

- Lean: todo lo de la subsección (traslación, cono, teorema, corolario, ejemplo).
- Citado, sin usar en las pruebas (Observación OF.O artin): Artin–Schreier (formalmente real ⟹
  ordenable) y la correspondencia biyectiva «separaciones compatibles de una recta ↔ órdenes de K».

## Sugerencias para el integrador

- En 05d-ordenfondos, Obs. ítem e): «K es ordenable» ahora es el Teorema OF.T general (Lean), no
  hace falta el resultado clásico para eso. El ítem d) (cuántas separaciones hay) sigue citando la
  correspondencia biyectiva.
- Posible siguiente paso, no hecho: probar en Lean que la separación de partida coincide con
  `linSep` del orden obtenido (signo de la razón doble); cerraría también la cita de d).
