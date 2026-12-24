# Orden y congruencia en el espacio Kⁿ (Lean 4)

Biblioteca `OrdenCongruenciaKn`. Se compila sobre el proyecto `consolidado/lean_publico` (Lean 4.37.0 y
Mathlib según su `lake-manifest.json`): usa `EspacioKn`, `CongruenciaIII`, `HilbertIIIV`, `OrdenFinal`,
`OrdenFondos` y `Orden`. No modifica ningún archivo de ese proyecto.

Para compilar, con una copia de `lean_publico` ya compilada en la carpeta `COPIA`:

    bash compila.sh COPIA

Archivos, en orden:

| Archivo | Contenido |
|---|---|
| `Orden` | un solo orden de K da «entre» en todo el espacio (`EspAf.orden_espacio`) |
| `Lados` | un objeto separa en dos lados al que lo contiene con un nivel más (`EspAf.dos_lados_objeto`) |
| `Definicion` | el grupo III en el espacio (`HilbertIIIE`; III.4 en el plano dado) |
| `Metrica` | formas simétricas anisótropas: qué parte del grupo III cumplen |
| `Representa` | toda congruencia del espacio sale de una forma (`representacionE`) |
| `Existe` | criterio en Kⁿ, base ortonormal, III.4 en dimensión al menos 3 |
| `Orto` | la perpendicularidad determina la forma salvo un factor |
| `Espacio` | lo anterior en una ventana, en cualquier nivel (`EspAf.espacio_III`) |
| `Dato` | ortocomplementación del hiperplano impropio (`Ortocompl`) |
| `Fondos` | todos los planos y todos los fondos del hiperplano impropio (`EspAf.congruencia_fondo`) |
| `Unica` | el orden de K determina la separación en la ventana |
| `Separacion` | todo orden de K da una separación en la ventana |
| `Modelos` | Lin K, Lin ℝ y Lin ℚ en todo nivel |
| `Axiomas` | `#print axioms` de los 41 resultados principales |

Verificación: ningún `sorry`; la salida de `Axiomas` está en `logs/axiomas.log` (solo `propext`,
`Classical.choice` y `Quot.sound`).
