# Lean: modelo de Canedo (conglomerados monoidales)

Copia del proyecto `consolidado/lean` más la biblioteca `Canedo`:

* `Canedo/Modelo.lean`: el modelo `Obj P N` (`ℕ[X₊ ⊔ X₋]`), su vector con signo, la relación
  `t` del documento y las instancias de D0–D2, Ax1, Ax2 y Ax3 oficiales.
* `Canedo/Revision.lean`: sistema mínimo (`minimo`), Hilbert (`hilbert`), `resumen`,
  `sin_rombo`, `no_representable`, operaciones `∨`/`∧` del documento, igualdad fundamental,
  distributividad y los contraejemplos a los enunciados falsos del documento.
* `Canedo/Ortante.lean`: la familia de ortantes (coordenadas en ℤ, ℕ, −ℕ): caracterización
  del sistema mínimo y del oficial (`U⁻`, `U⁺` infinitos), Hilbert, todo nivel ocupado,
  representación por exponentes ⟺ todo `ent`, isomorfismo con el modelo de Canedo.
* `Canedo/Negativos.lean`: contraejemplos del documento en todo nivel negativo.
* `CanedoAxiomas.lean`: `#print axioms` de los 51 resultados (log en `logs/`).

Compilar: `lake build` (base) y `lake env lean Canedo/Revision.lean`. Ver
`../notas/01-mapa-y-revision.md` §7.
