# repr/lean: representación de modelos sin paralelas

Proyecto Lake `dimzrepr` (Lean v4.37.0, Mathlib rev 863b4fa6ef1c… en `lake-manifest.json`).
Resultado principal: `Dimz.Exponentes.respuesta_negativa` (el retículo lineal `Lin K` cumple el sistema
completo de la opción 1 con `m` siempre y no es representable por exponentes).

Compilación: `lake exe cache get && lake build` → `Build completed successfully (18475 jobs)`.
Axiomas: `lake env lean Dimz/Axiomas.lean` (ver `axiomas.log`). Sin `sorry`.
Explicación: `../notas/01-representacion-sin-paralelas.md`.
