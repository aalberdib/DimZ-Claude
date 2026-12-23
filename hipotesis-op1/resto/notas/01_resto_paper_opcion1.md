# Resto del paper oficial (§9 en adelante) frente a la opción 1

Fecha: 2026-12-18. Lean en `hipotesis-op1/resto/lean` (copia del consolidado + biblioteca `Resto`).
Compilación: `lake build`, 18563 pasos, sin `sorry`; todos los resultados de `Resto/Resumen.lean`
usan solo `propext`, `Classical.choice`, `Quot.sound`.

## Idea central
En la opción 1 el cociente es un retículo superior con `m` donde hay cota común, y Ax4 es
`δ(A↑B)+δ(A↓B)=δA+δB`. Sobre cualquier cota `L` los objetos forman un **retículo con valuación**
(`Resto.Arriba.valuado`). Ahí:
- asociatividad de `↑` es la del supremo; la de `↓` (con CAG) es la del ínfimo en `Arriba L`;
- **Prop. 99** (modularidad) = `Valuado.modular` (tres líneas con Ax4);
- defecto `D(a,b,c) = δ(a↑b)+δ(a↑c)+δ(b↑c) − δa − δb − δc − δ(a↑b↑c) + δ(a↓b↓c)`, simétrico, `D ≥ 0`;
  cada ley distributiva de la terna vale sii `D = 0` (`dist_sup_iff`, `dist_inf_iff`);
  Props. 100, 101, 102, 104 son corolarios inmediatos (`D_nonneg`, `prop101`, `prop104`);
  Prop. 103 (igualdad larga) es Ax4 sumado tres veces.

## Foco 1: rombo (teorema dimensional) para n objetos
- Con solo Ax4 vale la **forma de cadena** (`Valuado.cadena`, Teorema de Incidencia, Prop. 65):
  `δ(A₀↑…↑Aₙ) = Σ δAᵢ − Σ_{k<n} δ((A₀↑…↑A_k)↓A_{k+1})`.
- Para tres objetos: `δ(A↑B↑C) = IE₃ − D` (`rombo3`).
- La **inclusión-exclusión completa** para n objetos vale en todo modelo distributivo
  (`ie_distrib`): Canedo/DFU, exponentes, LibreP (dentro de cada `Arriba L`).
- No vale en todo modelo: en `Lin K` hay rombo con `D = 1` (`D_rombo`, `rombo_lineal`).

## Foco 2: distributividad generalizada (§16, Def. 47, Props. 105–108)
- **Condiciones absorbidas por completo**: Def. 47 (y las condiciones CD3) equivalen a que la
  familia tenga cota inferior común; con ella (a) y (b) se cumplen solas (`def47_de_cota`) y todos
  los `m` existen (`Arriba.isGLB_inf`). Sin paralelas (Canedo, Lin K) se cumplen siempre.
- **La ley no se deduce**: `Lin K` cumple el sistema completo y en su rombo falla la
  distributividad de tres objetos (`distributividad_no_se_deduce`).
- **Prop. 107 es falsa para 4 objetos en ambas direcciones** (rombo `A ≤ X,Y,Z ≤ B`):
  ida: familia (Y,Z,A), pivote X: vale `X↑(Y↓Z↓A) ≅ ↓(X↑·)` pero `δ(⋁)=n+2 ≠ IE=n+3`
  (`prop107_ida_falla`); vuelta: familia (Y,Z,B): `IE = δ(⋁)` (el techo la vuelve trivial) pero
  la distributividad con pivote X falla (`prop107_vuelta_falla`).
- **Prop. 108 falsa**: familia (Y,Z,A), pivote X: vale la forma con `↑`, no la forma con `↓`
  (`prop108_falla`).
- Causa: la prueba del paper usa, en cada paso, distributividad de tres objetos que no se
  sigue de los axiomas; un objeto por debajo de todos no cambia la IE (`IE_insert_bot`) y uno por
  encima la vuelve trivial (`IE_insert_top`).
- Props. 105–106 (flechas generalizadas, semidistributividad general): valen como
  desigualdades de orden en `Arriba L`; no formalizadas aquí.

## Foco 3: regularidad pivotal (§15)
- Props. 94, 95 a) b), 96 a) b), 97 valen en todo modelo de la opción 1 con solo Ax4
  (`prop94`, `lema95a`, `lema95b`, `prop96a`, `prop96b`, `prop97`: biyección `B ↦ A↑B` con
  inversa `S ↦ R↓S`). En el cociente todo el pivote está sobre `m(A,R)` (`pivote_sobre_glb`).
- **Prop. 98 es falsa tal como está**: si B = C, `(B, A↑B)` nunca es 1-pivotal (`prop98_falla`).
  Con la hipótesis `B ≇ C` vale (`prop98`); la prueba del paper ya usa la Prop. 96 a), que la pide.
- Ejemplo no trivial: en ℤ³ (exponentes de 2, 3, 5): A=2, R=15, pivote derecho {3, 5},
  izquierdo {6, 10} (`ejemplo_Z3`).
- Veredicto: **conservable**, consistente, es teorema (no axioma nuevo), con la corrección de la 98.

## Tabla por sección
| Sección | Resultados | Frente a la opción 1 |
|---|---|---|
| §9 | Props. 48–55 | Igual o prueba más corta (↑ es supremo); 50, 53, 54 usan Ax3, ya cubierto por Ax3O. No formalizado aquí. |
| §10 | Props. 56–65, Defs. 17–21 | Prueba más corta: asociatividad = la del retículo; CAG = cota común; Prop. 65 = `cadena`. |
| §11–§14 | Props. 66–93 | Sin revisar en esta tarea frente a la opción 1 (el mapa previo marca erratas E2–E7 en 73, 74.b, 78.c/f, 86–93). |
| §15 | Props. 94–98 | Igual; 98 cambia enunciado (falta B≇C). |
| §16 | Props. 99–104 | Prueba nueva y corta con `D`. |
| §16 | Def. 47, Props. 105–106 | Condiciones absorbidas (cota común); 105–106 valen, sin Lean. |
| §16 | Props. 107–108 | Caen para 4 objetos (Lin K); valen en modelos distributivos. |
| §17–§19 | Props. 109–118 | Sin revisar en esta tarea (mapa: 113 con paso inválido, §18 clase vacía, §19 sin axiomas). |

## Propuesta para extender el .tex del consolidado (sin hacer)
1. Nueva §9 «El retículo del cociente»: `Arriba L`, asociatividad, Prop. 99 y CAG = cota común.
2. Nueva §10 «Defecto de distributividad y teorema dimensional»: `D`, Props. 100–104, cadena,
   IE en modelos distributivos, rombo de Lin K como contraejemplo.
3. §11 «Distributividad general»: Def. 47 absorbida, Props. 107–108 con el contraejemplo, y
   según la decisión del autor: axioma de distributividad o enunciado con `D`.
4. §12 «Regularidad pivotal»: Props. 94–98 con la 98 corregida y el ejemplo en ℤ³.

## Comparación con «Axiomas de Orden, Parte II» (§2–§3), para la tarea de orden/
Fuente: orden/fuente/Axiomas_de_Orden_Parte_II.tex. Solo se fijó la definición; la revisión
completa de ese documento queda para la tarea de orden/.
- **Definiciones (§2) coinciden con las del paper y con el Lean de esta tarea**: par 1-pivotal
  (δR = δA+1, ∃ m(A,R), δ(R↑A) = δR+1), pivote derecho [A;R⟩ = `PivDer`, izquierdo ⟨A;R] =
  `PivIzq`, φ(B) = B↑A, ψ(S) = S↓R. No hace falta cambiar la definición.
- **Su resultado final de la §2 repite la Prop. 98 sin B ≇ C**: la misma corrección aplica
  (`prop98_falla`, `prop98`). Hay dos erratas tipográficas en notas al pie: «(A,B)» por (A,R) y
  «m(A,B)» por m(A,R).
- **§3, cuatro resultados verificados en el cociente de la opción 1** (solo `EstructuraO` +
  `ModularO`, archivo `Resto/PivotalOrden.lean`, sin sorry):
  - existencia de par pivotal desde el objeto izquierdo (`existe_par_izq`) y desde el derecho
    (`existe_par_der`); usan Ax3 (ax3b) y la modularidad;
  - existencia de ↓ en pivotes: B ∈ [A;R⟩ ⇒ m(A,B) existe y es A↓R (`flecha_abajo_pivote`);
  - ↓ de finitos objetos del pivote, de nivel δA − 1 (`flecha_abajo_finita`);
  - caracterización: todo objeto está en algún pivote derecho (`caracterizacion`).
- Lo demás de ese documento (m-acotación, ternas triangulizables, C-linealización, axiomas de
  orden y Pasch, §4–§6) no se revisó aquí.
- Build: 18565 pasos, solo axiomas estándar (propext, Classical.choice, Quot.sound).
