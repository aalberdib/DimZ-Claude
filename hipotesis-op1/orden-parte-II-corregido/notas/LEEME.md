# Axiomas de Orden, Parte II: copia corregida

Copia corregida del artículo «Proyecto Dimensiones en ℤ: Axiomas de Orden, Parte II», de Andrés Alberdi.

- `Axiomas_de_Orden_Parte_II_corregido.tex` y `.pdf`: artículo corregido (51 páginas).
- `Axiomas_de_Orden_Parte_II_cambios_marcados.pdf`: en rojo lo que se quita y en azul lo que se agrega (62 páginas).
- `Lista_de_cambios.pdf`: qué decía, qué dice, por qué y el teorema de Lean.
- `latex/`: fuentes de los dos documentos anteriores.
- `lean/OrdenII/`: pasos nuevos, sin `sorry`; `lean/axiomas.log` tiene los axiomas usados.
- El texto de partida está en `hipotesis-op1/orden/fuente/`.

Para compilar `OrdenII`, copia la carpeta dentro de una copia de `hipotesis-op1/pasch-axo2/lean/`, agrega al
`lakefile.toml` una `[[lean_lib]]` con `name = "OrdenII"` y `globs = ["OrdenII.+"]`, y ejecuta
`lake exe cache get` y `lake build OrdenII`.
