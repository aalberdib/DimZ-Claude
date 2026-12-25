# Anillos bajo un mismo techo

Cuatro archivos de Lean 4 (v4.37.0) que se agregan a la carpeta `AnillosFondos` de `consolidado/lean_publico`. No
cambian ningún archivo existente, y `lake build AnillosFondos` los incluye.

- `Techo`: el teorema general y el caso de los hiperplanos enlazados.
- `PegaTecho`: dos retículos pegados por arriba.
- `PegaTechoModelo`: el modelo de la excepción y el enunciado para todo modelo del sistema mínimo.
- `AxiomasTecho`: los 36 `#print axioms`; la salida está en `logs/axiomas-techo.log`.

No hay `sorry`. Solo se usan `propext`, `Classical.choice` y `Quot.sound`.
