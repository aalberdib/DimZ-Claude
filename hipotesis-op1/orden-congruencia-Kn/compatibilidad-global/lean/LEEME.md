# Congruencias compatibles en todo el modelo (Lean 4)

Biblioteca `CongruenciaGlobal`. Se compila sobre el proyecto `consolidado/lean_publico` (Lean 4.37.0 y
Mathlib según su `lake-manifest.json`): usa `AnillosFondos`, `OrdenCongruenciaKn`, `EspacioKn`, `HilbertIIIV`,
`OrdenFinal` y `Resto`. No modifica ningún archivo de ese proyecto.

Para compilar, con una copia de `lean_publico` ya compilada en la carpeta `COPIA`:

    bash compila.sh COPIA

| Archivo | Contenido |
|---|---|
| `Semilineal` | teorema fundamental: un isomorfismo de orden entre subespacios viene de una aplicación semilineal |
| `Forma` | formas definidas positivas con valores cuadrados, y su cambio de coordenadas |
| `Marco` | coordenadas de un intervalo y perpendicularidad euclídea (`Euclid`) |
| `Paso` | agregar una dirección: existe una y solo una extensión (`paso_existe`, `paso_unico`) |
| `Punto` | un punto elegido a la vez sobre todos los fondos (`punto_ideal`) |
| `Sistema` | sistemas compatibles y lema de Zorn hacia arriba (`sube`) |
| `Dual` | el orden inverso y la familia completa (`compatibles`) |
| `Igualdad` | de la familia a III.1 a III.5 en cada ventana (`congruencias_compatibles`) |
| `Modelos` | modelos gruesos (`cierre`), Lin K, Lin ℝ y productos con dos anillos |
| `Contraejemplo` | dos ventanas K³ sin perpendicularidades compatibles, en todo nivel (`contraejemplo`) |
| `Axiomas` | `#print axioms` de los 20 resultados principales |

Verificación: ningún `sorry`; la salida de `Axiomas` está en `logs/axiomas.log` (solo `propext`,
`Classical.choice` y `Quot.sound`).
