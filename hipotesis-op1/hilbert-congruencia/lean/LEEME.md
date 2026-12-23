# Lean de la congruencia (grupo III) en coordenadas

- `Congruencia/*.lean` depende de `hilbert-III-V/lean` (carpetas `Hilbert`, `HilbertIIIV`, `Orden`, `Resto`).
  Para compilar: copiar esas carpetas junto a `Congruencia/`, usar el `lakefile.toml` de aquí (es el
  de hilbert-III-V más la librería `Congruencia`), `lake exe cache get` y `lake build Congruencia`.
- Lean 4.37.0, Mathlib según `lake-manifest.json`. `logs/axiomas.log`: 36 `#print axioms`, todos con
  `propext, Classical.choice, Quot.sound`. Sin `sorry`.
- Orden: Definicion → Vectorial → Absoluta → Necesidad → Norma → Dato → Carta → Ortogonal → Axiomas.
