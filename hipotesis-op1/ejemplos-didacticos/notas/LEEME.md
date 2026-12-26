# Ejemplos didácticos: la escalera, la gradería y el ojo

- `latex/Ejemplos_didacticos.pdf` (10 páginas): propuesta, catálogo de las imágenes de las presentaciones con su
  página, muestra dibujada con niveles negativos, tabla de ejemplo por objeto y propiedad, y lugar de cada uno.
- `latex/Ejemplos_didacticos.tex`: fuente. Se compila con dos pasadas de `pdflatex`. La macro `\grada` y la caja
  `imagen` se pueden copiar al preámbulo de la versión didáctica.
- `scripts/verificar_ejemplos.py`: comprueba todas las cuentas de los dibujos (`python3 verificar_ejemplos.py`, usa numpy).

Sistema: opción 1, con el Ax3 por predecesores y sucesores. No se agregan axiomas y todo vale en niveles negativos.
La versión didáctica y el consolidado no se modificaron.
