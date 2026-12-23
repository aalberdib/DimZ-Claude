# Base mínima: D0, D1 y D2 reducidas (opción 1)

Fecha: 2026-12-19. Carpeta `hipotesis-op1/indep-d-min/`. No toca el paper oficial, dimz-inicio, el consolidado ni el Doc.

## Resultado

- **D1 y D2 → un solo enunciado, el Axioma D (no trivialidad): existen A, B con δA ≠ δB.** No menciona t.
- **D0 deja de ser hipótesis**: es la forma normal de t. La normalizada t̂ (pares de t entre niveles consecutivos) cumple D0 por definición y da los mismos ≺, ≅, u, M, m, ∥/no secantes, d, Ax1–Ax5, D1, D2.
- **Base mínima** = Axioma D + Ax1, Ax2, Ax3.a, Ax3.b, Ax4, Ax5. Sin D0, D1, D2.
- `Pre.base_iff`: una preestructura cumple la base mínima ⟺ su normalizada cumple D0+D1+D2+sistema mínimo.
- `Pre.clasico_iff`: con D0, sistema clásico ⟺ base mínima.
- `Pre.base_estructura`: de la base mínima sale una `EstructuraConglomerado` con el sistema mínimo oficial y los mismos δ, u, ≅ ⇒ todo el Lean del consolidado se aplica.
- Formas equivalentes de D (con Ax1–Ax5): t̂ ≠ ∅ (`dstar_iff_paso`); δ sobreyectiva sobre ℤ (`dstar_iff_niveles`); dos objetos no congruentes (`dstar_iff_no_cong`, sin axiomas).
- Independencia: D no sale de Ax1–Ax5 ni con D0 (un objeto en el nivel d, cualquier d ∈ ℤ, p. ej. −3: `base_independiente`). D0 no sale de la base pero no le agrega nada (`sinD0_base`: t ∪ pares no consecutivos cumple la base y su normalizada es el modelo).
- Modelos (base mínima, t normalizada, todo nivel entero incluidos los negativos): Canedo ℚ₊/ℤ^(ℕ), DFU, monoidal de Canedo (X₊, X₋ infinitos, vía ortantes), LibreP, Lin ℝ, Lin ℚ, Afín ℚ, DosH ℚ (`Modelos.lean`), y en general todo modelo del sistema mínimo (`modelo_base`).
- Cero axiomas nuevos: se pasa de tres condiciones (D0, D1, D2) a una (D).

## Lean

`lean/BaseMin/Base.lean`, `Modelos.lean`, `Axiomas.lean` (sobre IndepD/Pre, Puente). Compilados con `lake env lean -o` archivo por archivo (el `lake build` completo se cae por memoria al repetir advertencias). Sin sorry. 23 resultados con solo propext, Classical.choice, Quot.sound (`norm_D0` sin axiomas; `norm_de_D0`, `D0_iff_norm` sin Classical.choice): `lean/logs/axiomas_basemin.log`.

## LaTeX

`latex/seccion-base-minima.tex`: sección «Base mínima» lista para el consolidado (sin historial). Reemplaza la subsección «Independencia de D0, D1 y D2». Notas de integración en comentarios al final. Probada con el preámbulo del consolidado: 4 páginas, sin errores ni cajas sobrellenas.
