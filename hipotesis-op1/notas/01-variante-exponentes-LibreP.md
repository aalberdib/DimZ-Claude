# Variante de exponentes con paralelas: modelo LibreP

Fecha: 16 de diciembre de 2026. Tarea «Buscar variante del modelo de exponentes con paralelas».

## Resultado

Existe un modelo del sistema completo de la opción 1 con parejas sin m.

Teorema Lean `Dimz.consistencia_sistema_opcion1_con_paralelas`:
`Ax1 LibreP ∧ Ax2O LibreP ∧ Ax3O LibreP ∧ ModularO LibreP ∧ AxDireccion LibreP ∧ ∃ A B, ¬ mExiste A B`.

- `lake build`: Build completed successfully (18445 jobs), sin `sorry`.
- `#print axioms`: [propext, Classical.choice, Quot.sound] (solo los axiomas estándar de Lean/Mathlib).
- Ejemplo: `P2_P3_datos`: δ(2) = δ(3) = 1, M(2,3) = 2, dirección común d(2,3) = 1; 2 y 3 no tienen m.

## El modelo

Objetos: vectores de exponentes v : ℕ →₀ ℤ con v(0), v(1) ∈ {0,1} y v(0)+v(1) ≥ 1; las demás
coordenadas libres en ℤ. En ℚ₊: los números 2^a·3^b·s con a, b ∈ {0,1} no ambos 0 y s coprimo
con 6, es decir, los de la forma 2s, 3s o 6s.

- δ(v) = suma de coordenadas; t(A,B) si B = A + e_i para algún i.
- u es el orden coordenada a coordenada; ≅ es la igualdad.
- m(A,B) existe si y solo si A ⊓ B es objeto; entonces m = δ(A ⊓ B). M(A,B) = δ(A ⊔ B) siempre.
- A⇧C = A ⊔ C; B⇩D = B ⊓ D (cuando existe m).
- Parejas sin m: exactamente las que reparten las coordenadas especiales, una con (1,0) y la
  otra con (0,1) (como 2s y 3s'). Su ínfimo Z = A ⊓ B no es objeto (tiene (0,0)).
- Dirección común sin m: d = δ(Z) + 1, con el par paralelo C = Z + (coordenadas especiales de A),
  D = Z + (las de B). Así M = δA + δB − d + 1, que es Ax5(iii).

## Por qué fallaban los anteriores

- Libre (Canedo, ℚ₊ completo): el retículo es distributivo y completo hacia abajo; toda pareja
  tiene m, no hay paralelas.
- Bloques: quitar un bloque deja parejas sin m cuyo conjunto de direcciones queda vacío (no hay
  pares paralelos debajo), y Ax5(i) falla.
- Quitar un conjunto hacia abajo sin acotar las coordenadas especiales (búsqueda «especiales sin
  caja») falla Ax5 por el mismo motivo: debajo de la pareja no aparece un par paralelo.
- La clave de LibreP es la «caja» {0,1}² sin el (0,0) en dos coordenadas: el hueco es un solo
  punto y queda siempre un par paralelo justo encima del ínfimo que falta.

## Pruebas en ventanas finitas

Script `hipotesis-op1/scripts/variante_exponentes.py`:
LibreP con 2 coordenadas libres: 27 objetos, 81 parejas sin m, 0 fallos; con 3: 81 objetos,
729 parejas sin m, 0 fallos. Bloques(2+2): 144 fallos de Ax5(i); especiales sin caja: 972.

## Archivos Lean

`hipotesis-op1/lean/` (proyecto Lake; toolchain v4.37.0-rc2, Mathlib efb4484…):
- Seccion1–3: copia textual de dimz-inicio. Seccion4: copia parcial (solo lo que usa la base).
- OpcionBase: copia textual de las definiciones de OrdenAlt, Opcion1 y Direccion que forman el
  sistema (MValO, Ax2O, ⇧/⇩, Ax3O, ModularO, ParaleloO, dirSet, dComun, AxDireccion), sin los
  modelos de esos archivos. Algunas pruebas auxiliares se rehicieron más cortas; los enunciados
  son los mismos.
- ModeloLibreP: el modelo y el teorema.
- build.log: salida del build.

Pendiente de integrar: al juntar con dimz-inicio conviene importar los archivos originales en vez
de la base mínima (comprobar que compila igual).

## Añadidos propuestos al Doc (no aplicados)

1. En «Estado»: el sistema completo de la opción 1 es consistente con parejas sin m (modelo LibreP,
   Lean, sin sorry). Cierra el punto abierto «modelo del sistema completo con parejas sin m».
2. Sección de modelo: definición de LibreP (2s, 3s, 6s en ℚ₊), tabla de m, M, ⇧, ⇩ y el ejemplo
   2, 3 (niveles 1 y 1, M = 2, d = 1).
3. Nota: el modelo afín de dimensión relativa sigue siendo interesante como segundo modelo, pero
   ya no es necesario para la consistencia.
