# Cambios para integrar el Teorema de Incidencia general y el análisis de la inclusión-exclusión

`python3 inserta-en-copia.py <latex/partes> <carpeta nueva>` hace los seis cambios sobre una copia, sin tocar el original.
Probado con la versión de 177 páginas (26-12-2026): todos los puntos de inserción se encuentran, no queda ninguna referencia
sin rótulo y no hay rótulos repetidos. La copia compila sin errores ni referencias indefinidas y queda en 182 páginas.
Páginas nuevas en `vista-previa-incidencia.pdf`.

1. **Sección `sec.reticulo`**, después del Teorema `R.T incidencia`: bloque A de `seccion-incidencia-general.tex`.
   Rótulos nuevos: `R.T incidencia ax4`, `sec.incidencia general`, `R.D representa`, `R.P representa`, `R.T mu unico`,
   `R.T incidencia general`, `R.T existe representa`, `R.E tres paralelas`, `R.T limites representa`.
2. **Sección `sec.distrib`**, entre la Observación `R.O falla` y «Dónde vale»: bloque B. Rótulos nuevos: `sec.ie falla`,
   `R.T ie exacta`, `R.E ie signos`, `R.D capas`, `R.T capas`, `R.O usar`.
3. **Tabla de Lean (`ap.lean`)**: seis filas de `apendice-lean-filas.tex`, antes de la del Teorema `R.T libreP`.
4. **Lista de bibliotecas (`ap.lean`)**: se nombra `Incidencia`.
5. **Problemas abiertos (`ap.abiertos`)**: un ítem nuevo, `abierto-nuevo.tex`.
6. **Presentación, Parte III**: se completa la frase sobre el teorema de incidencia.

**Lean**: copiar `lean/Incidencia/` (9 archivos) a `lean_publico/Incidencia/`, y `lean/logs/axiomas-incidencia.log` a
`lean_publico/logs/`. En `lakefile.toml`, agregar `"Incidencia"` a `defaultTargets` y
`[[lean_lib]] name = "Incidencia" globs = ["Incidencia.+"]`. En `LEEME.md`, la línea que está en `lean/LEEME.md`.
Si el texto da el número de módulos, suma nueve.

No se quita ni se corrige ningún enunciado: el consolidado usa la inclusión-exclusión siempre con su condición. Los axiomas no
cambian. El representante del ínfimo es una definición.
