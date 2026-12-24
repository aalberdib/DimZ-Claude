# AnillosFondos: comparación de los anillos de coordenadas

Biblioteca de Lean 4 (v4.37.0) que se compila sobre `consolidado/lean_publico`, sin cambiar nada de ese
proyecto:

1. Copiar la carpeta `AnillosFondos` dentro de una copia de `consolidado/lean_publico`.
2. Agregar al `lakefile.toml`:

   ```toml
   [[lean_lib]]
   name = "AnillosFondos"
   globs = ["AnillosFondos.+"]
   ```

3. `lake exe cache get` y `lake build AnillosFondos`.

Orden de los archivos: `Unicidad`, `Ventana`, `Enlace`, `Global`, `Modelos`, `ProductoLin`, `Pega`,
`PegaModelo`, `Axiomas`. No hay `sorry`. `logs/axiomas-anillos.log` tiene la salida de los 40 `#print axioms`:
solo `propext`, `Classical.choice` y `Quot.sound`.
