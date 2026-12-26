# DimZ-Claude: hipótesis opción 1 de «Dimensiones en ℤ»

Trabajo sobre la hipótesis opción 1 de la teoría de Andrés Alberdi Baptista que generaliza la dimensión a los
números enteros. La opción 1 define M(A,B) por el orden, como el menor nivel de una cota superior
común. La definición oficial del paper no cambia mientras el autor no lo decida.

Última actualización: 24 de diciembre de 2026 a las 00:06 UTC (23 de diciembre, 20:06 en Bolivia).

## Por dónde empezar

- **Consolidado vigente (187 páginas):** `hipotesis-op1/consolidado/latex/Dimensiones_Z_opcion1_consolidado.pdf`, con su `.tex` al lado.
- **Lean que lo acompaña:** `hipotesis-op1/consolidado/lean_publico/`, descrito en su `LEEME.md`.
- **Documento de trabajo «Hipótesis opción 1»:** `doc-claude/`, en PDF, Word y Markdown (14 pestañas unidas).
- **Histórico del proyecto (documentos y blog de Andrés Alberdi):** `historico/`, con índice por fecha y versión en su `README.md`.

## Mapa de carpetas

Se conservan las rutas originales. Dentro de cada carpeta de `hipotesis-op1/` suele haber `lean/`, `latex/` y `notas/`.

| Carpeta | Contenido |
|---|---|
| `consolidado` | Compendio total: LaTeX, versiones previas, Lean de trabajo y Lean público |
| `latex` | Secciones 4 a 6 del paper 6.1 reescritas con la opción 1 |
| `lean`, `notas`, `scripts` | Modelo LibreP y variante de exponentes |
| `retro` | Resultados oficiales frente a la opción 1 |
| `ax45` | Consecuencias de Ax4 y Ax5 |
| `indep` | Independencia de los axiomas |
| `indep-d`, `indep-d-min` | Independencia de D0–D2 y base mínima (Axioma D) |
| `ax1-orden` | Ax1 frente a los axiomas de orden |
| `repr` | Representación de los modelos sin paralelas |
| `canedo` | Revisión del conglomerado monoidal de Marcos Canedo y ortantes; `canedo/fuente/` es un borrador suyo |
| `resto`, `secciones11-19`, `abiertos11-19` | Resto del paper frente a la opción 1 |
| `prop11-2` | Proposición 11.2 (operador p) |
| `transitividad` | Paralelas por dirección, Playfair y modelo DosH |
| `teorema-incidencia` | Teorema de Incidencia para toda familia finita, qué falla en la inclusión-exclusión y qué usar en su lugar |
| `distrib-min`, `sin-rombos` | Distributividad mínima y subretículos sin rombos |
| `hilbert` | Grupo I de Hilbert generalizado |
| `orden`, `orden-final`, `orden-linK`, `orden-fondos`, `pasch-axo2` | Grupo II de Hilbert: separación, Pasch, orden en Lin K y entre fondos |
| `orden-parte-II-corregido` | Artículo «Axiomas de Orden, Parte II» corregido, con los cambios marcados, la lista de cambios y su Lean |
| `hilbert-III-V` | Coordenadas, orden y continuidad, plano igual a K², anillo de Lin K |
| `hilbert-congruencia` | Grupo III de Hilbert (congruencia) en coordenadas |
| `planos-pequenos` | Anillo de coordenadas con tres puntos por recta |
| `espacio-Kn` | Espacio igual a Kⁿ, con coordenadas en el anillo de división |
| `anillos-fondos` | Comparación de los anillos de coordenadas de ventanas sobre fondos y alturas distintos |
| `orden-congruencia-Kn` | Orden y congruencia (grupos II y III de Hilbert) en el espacio Kⁿ, en todo nivel |
| `morfismos` | Qué conserva cada morfismo entre conglomerados, qué axiomas pasan o se reflejan, cuándo se conserva el paralelismo, y dualidad |
| `morfismos-corregido` | «Parte 2: morfismos» 2.0 y la Sección 14 de la 6.1, con correcciones marcadas |
| `coordenadas-cartesianas` | Sistemas de ejes y coordenadas cartesianas en todo nivel, solo con incidencia: demostración paso a paso, sección LaTeX y Lean |
| `no-euclidiana` | Modelos no euclidianos, Klein y asintóticas |
| `fondos-internos` | Fondos ideales, envolvente modular, modelo de Witt y completación libre |
| `ejemplos-didacticos` | La escalera, la gradería y otros ejemplos para la versión didáctica: propuesta, muestra dibujada y comprobación de las cuentas |
| `didactico`, `didactico2` | Versiones didácticas (la segunda, en pausa) |

## Cómo agregar documentos nuevos

1. Trae primero lo último de la rama principal; si no puedes escribir en ella, usa una rama propia y pide unirla.
2. Copia solo la carpeta que cambió, con la misma ruta: `hipotesis-op1/<carpeta>/`. No toques las demás.
3. Este repositorio es público: antes de subir, quita mensajes personales, correos, identificadores internos,
   enlaces privados y rutas locales. No subas claves ni capturas de pantalla.
4. Haz un commit que diga qué resultado agrega. Sin `force push` y sin borrar lo que ya está.
5. Compara lo subido con el origen desde un clon nuevo. Si la carpeta es nueva, agrégala al mapa.

## Versiones y compilación

- Lean `v4.37.0`, fijado en cada `lean-toolchain`; tres carpetas antiguas usan `v4.37.0-rc2`.
- Mathlib en la revisión `863b4fa6ef1ceaa4cc239a10006b71955bb73dcd`, fijada en `lake-manifest.json`; las tres
  carpetas antiguas usan `efb448445f31fa215b43ce9f0d58418a72679e45`.

```sh
cd hipotesis-op1/consolidado/lean_publico
lake exe cache get
lake build
```

No ejecutes `lake update`: el `lakefile.toml` apunta a la rama `master` de Mathlib y cambiaría la revisión
fijada. Los registros de compilación y de axiomas (`*.log`) están junto a cada proyecto.

Para el documento:

```sh
cd hipotesis-op1/consolidado/latex
pdflatex Dimensiones_Z_opcion1_consolidado.tex   # tres pasadas
```

## Diferencias con los archivos de trabajo

- El paper oficial 6.1 no está completo: solo hay extractos (`consolidado/fuente/`) y las secciones 4 a 6 reescritas
  (`latex/`). De su formalización de origen, llamada `dimz-inicio` en las notas, hay una copia en `retro/lean_oficial/`.
- No se incluyen los registros internos de trabajo.
- En algunas notas y comentarios de Lean se quitaron referencias internas. No cambió ningún enunciado ni ninguna
  demostración.
- En `orden/fuente/` se quitó el correo del autor.
