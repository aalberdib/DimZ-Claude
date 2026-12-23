# Lean: distributividad mínima (LibreP y recíproco de Dedekind)

Proyecto = copia de resto/lean (que a su vez parte del consolidado) + biblioteca `DistribMin`:
- `DistribMin/Dedekind.lean`: rombos (`Diamante`), construcción de Dedekind (`dd`, `ee`, `pr`),
  altura `2·D` (`v_ee`), recíproco de Dedekind local y global (`distribEn_iff_sin_rombo`,
  `distrib_iff_sin_rombo`), rombo en el subretículo generado (`rombo_en_generado`).
- `DistribMin/LibreP.lean`: `D ≡ 0` sobre toda cota en LibreP, en todo nivel; leyes parciales sin
  cota común; ejemplo 6, 2, 3.
- `DistribMin/Resumen.lean`: rombo explícito de los cuatro puntos, enunciado para todo sistema de
  la opción 1, rombo de `Lin K` en todo nivel.
- `DistribMinAxiomas.lean`: `#print axioms` de los 26 resultados principales
  (salida en logs/axiomas_distribmin.log: solo propext, Classical.choice, Quot.sound). Sin sorry.

Compilación: toolchain v4.37.0, Mathlib según lake-manifest.json (`lake exe cache get`).
`lake build Resto` y `lake build DistribMin.Dedekind` terminan bien. En este contenedor
(16 GB) `lake build DistribMin.LibreP` agotó la memoria en el propio proceso `lake` (no en Lean);
los tres archivos de `DistribMin` se compilaron con
`lake env lean -DmaxSynthPendingDepth=3 -Dweak.linter.mathlibStandardSet=true F.lean -o ... -i ...`,
sin errores ni advertencias (logs/compila_*.log).
