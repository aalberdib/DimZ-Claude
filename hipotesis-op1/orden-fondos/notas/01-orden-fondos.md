# Orden entre fondos (problema abierto 2 del Apéndice C)

**Respuesta.** Sí se pueden usar órdenes distintos sobre fondos distintos, sin ninguna restricción, en todo nivel entero. Por eso la coherencia entre niveles no se deduce del sistema con (O1) y (O2). No se propone ningún axioma.

## Probado en Lean (sin sorry; solo propext, Classical.choice, Quot.sound; 28 `#print axioms` en lean/axiomas.log)
- `compatible_porFondo`, `mezcla_compatible`, `compatible_porFondoS`: una separación compatible por fondo, elegida libremente, da una separación compatible (dos puntos distintos determinan su fondo). En todo modelo del sistema.
- `sepMixta_compatible`: en Lin K, cualquier función σ de fondos en órdenes de K. `sep_signo`, `sepMixta_inj`: σ se recupera de la separación.
- `coherente_iff_en`, `AxO2_de_coherente`, `coherente_niveles`, `inducida_indep`: coherencia (X ↦ Z⊔X), con (O1) implica (O2); de un nivel a cualquiera.
- `sepMixta_coherente_iff`: coherente ⟺ σ constante. `linK_coherente_unica`: un solo fondo determina una separación coherente (K cualquiera).
- `q2_salto` (todo n ∈ ℤ), `coherencia_no_se_deduce`: ℚ(√2) con √2 > 0 hasta el nivel n y √2 < 0 desde n+1.
- `afin_mixta`, `dosH_mixta`: lo mismo en Af K y DosH K (modelos con pares sin m).

## En papel
- Los valores del Ejemplo EF.E q2 en el nivel −5 (casos de `sep_signo`).
- II.1–II.4 para sepMixta: aplicación directa de los teoremas `hilbert_II*` ya formalizados.

## Citado
- Sobre cada fondo de Lin K, las separaciones con (O1)+(O2) corresponden a los órdenes de K (clásico; es el problema 1, tarea aparte en orden-linK/). Solo se usa en EF.O balance d) y e).

## Sin decidir
- Si todo modelo del sistema con una separación compatible tiene también una coherente. En Lin K sí (con el resultado citado).

## Compilar
Copiar OrdenFondos/ dentro de consolidado/lean_publico (ver latex/cambios-en-el-consolidado.md). `lake build` completo se cae por memoria con 15 GB: compilar archivo por archivo.
