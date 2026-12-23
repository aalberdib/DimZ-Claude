# Axiomas de orden reforzados (AxO1, AxO2) y grupo II de Hilbert, en todo nivel

Criterios aplicados: todo debe valer en
dimensiones negativas (nada que solo funcione con δ > 0) y la distributividad no es axioma (se usa
solo como condición local D = 0).

## Por qué cambia la forma del axioma
En la opción 1, sobre un fondo, dos rectas de un plano siempre se cortan (`corte`, y antes
`rectas_coplanarias_se_cortan` en hilbert/): la geometría sobre cada fondo es proyectiva. En una
recta proyectiva el orden natural es la **separación** AB // CD («C y D separan a A y B»), no un
«entre» ternario. Hilbert II se recupera en cada **carta afín**: se fija una recta h del plano
(recta impropia) y «B está entre A y C» significa AC // B X∞, con X∞ = (A ↑ C) ↓ h.
Esto reemplaza los C-rayos de la Parte II (que, como se vio, pueden ser constantes y no ordenar nada).

## Axiomas (renombrados para no chocar con Ax4 modular y Ax5 dirección)
Sobre todo fondo o, de cualquier nivel δo ∈ ℤ: punto = δo+1, recta = δo+2, plano = δo+3.
- **AxO1 (separación)**: en cada recta sobre cada fondo valen los axiomas de separación de Coxeter
  (distintos; simetrías; exclusión AB//CD ⇒ no AC//BD; totalidad; transitividad AB//CD y AC//BE ⇒
  AB//DE; existencia: dados A, B, C hay D con AB//CD). Lean: `Orden.Sep`, `AxO1`.
- **AxO2 (perspectividad)**: en cada plano, la proyección X ↦ (Z ↑ X) ↓ m desde un punto Z fuera de
  dos rectas ℓ, m lleva separaciones de ℓ a separaciones de m. Lean: `AxO2`.

## Teoremas (Lean, sin sorry, en orden/lean/Orden/Pasch.lean y Separacion.lean)
En toda carta afín de todo plano sobre todo fondo:
- II.1 `hilbert_II1`; II.2 `hilbert_II2`; II.3 «exactamente uno» `hilbert_II3`; densidad
  `hilbert_densidad`; **II.4 Pasch `hilbert_II4`** (casos: ℓ paralela a AC, a BC, o general).
- Paso unidimensional de Pasch `Sep.sep_parte`.
- Distributividad local: tres puntos distintos de una recta tienen D = 1 (`D_tres_puntos`); con
  D = 0 una recta tiene ≤ 2 puntos (`dos_puntos_si_D0`) y AxO1, AxO2 valen con separación vacía
  (`orden_vacio_si_D0`). **El orden de Hilbert vive exactamente donde D > 0.**

## Consistencia y modelos
- ℚ con AB//CD ⇔ (C−A)(C−B)(D−A)(D−B) < 0 (signo de la razón doble) cumple AxO1 (`sepQ_sep`).
- Lin ℚ: sobre el fondo S n, para todo n ∈ ℤ (también negativo), una recta con infinitos puntos
  (`linN_pivote_infinito`) y un orden estricto denso sin extremos (`linN_orden_fuerte`).
- Canedo/ℤ³ (D = 0): AxO1 y AxO2 valen trivialmente, sin orden.
- **Lin ℚ cumple AxO1 y AxO2 en todos los fondos (19-12-2026, Lean)**: `linSep` (signo de la razón
  doble), `lin_AxO1`, `lin_AxO2`, `lin_hilbert_II4`; no vacío en todo nivel n: `lin_entre_no_vacio`.
  Archivos SepVec.lean (Coxeter en ℚ² por Plücker) y ModeloLin.lean.
- **Por qué AxO es axioma** (criterio: no aumentar axiomas): Lin 𝔽₃ cumple el sistema
  (`sistema_lineal`) y cada recta sobre S n (todo n) tiene 4 puntos; una recta con 3 o 4 puntos no
  admite separación (`sep_cuatro`), así que ninguna relación cumple AxO1 (`AxO1_no_se_deduce`).
  Ni se deduce ni se puede definir desde ≤. AxO agrega una sola relación primitiva con dos
  cláusulas. Abierto: si AxO2 se deduce de AxO1 + sistema.
- Sección para el consolidado: orden/latex/seccion-orden.tex.

## Niveles negativos en la revisión anterior
Los contraejemplos de 02-revision.md estaban en niveles ≥ 0. Ahora valen en todo nivel k ∈ ℤ
(orden/lean/Orden/Niveles.lean, traslación de ℤ³): `no_vacuidad_todo_nivel`,
`pivote_dos_todo_nivel`, `II3_todo_nivel`, `II3_falla_todo_nivel`, `II2_paso_todo_nivel`,
`constante_no_II2_todo_nivel`; Lin ℚ en todo nivel (LinNivel.lean). El ejemplo con ℚ≥0 era un
orden de puntos, no un nivel; queda con cualquier mínimo c ∈ ℚ (`ax4_con_minimo`).

Build (19-12): `lake build` 18593 pasos, sin sorry; `Resumen.lean` imprime 117 `#print axioms`: solo
propext, Classical.choice y Quot.sound (axiomas-resumen.txt). Para compilar sin agotar memoria se
agregó `allowNonModules = true` al lakefile (silencia un aviso de mathlib que se repetía).
