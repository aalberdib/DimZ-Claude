# hilbert/lean

Proyecto Lake independiente (no toca dimz-inicio). Lean v4.37.0, Mathlib master por git.
Se compiló en una copia local del contenedor porque Mathlib no debe
vivir en la carpeta compartida; aquí están las fuentes y los registros.

* Hilbert/Estructura.lean — clases `EstructuraO` (opción 1 sin dirección) y `ModularO` (Ax4).
* Hilbert/Global.lean — I1–I8 en lectura global.
* Hilbert/Ventana.lean — I1–I8 en ventanas [o, Ω]; sin paralelas.
* Hilbert/Exponentes.lean — modelo ℕ →₀ ℤ; tetraedro y ventana degenerada.
* Axiomas.lean / axiomas.log — `#print axioms` de 26 resultados.
* build.log — 18465 jobs, sin errores.

Notas: ../notas/01_hilbert_opcion1.md

## Segunda ronda (17-12-2026): grupo I generalizado
- `Hilbert/Generalizado.lean`: GI1–GI8 sobre un fondo de cualquier nivel; espacios generados;
  `existe_espacio` (por Ax3.b).
- `Hilbert/Puente.lean`: el cociente de todo conglomerado de dimz con Ax2O y Ax3O es una
  `EstructuraO`; ModularO de dimz ⇒ ModularO abstracto.
- `Hilbert/Modelos.lean`: Canedo, LibreP, `Lin K`; `punto_iff_t`; alternativa B.
- `Dimz/`: copias sin cambios de archivos de dimz (hipotesis-op1/lean y hipotesis-op1/repr/lean).
- `lakefile.toml` agrega `lean_lib Dimz`. Build: `build2.log` (18490 jobs). Axiomas: `axiomas2.log`.
- Notas: `../notas/02_hilbert_generalizado.md`.
