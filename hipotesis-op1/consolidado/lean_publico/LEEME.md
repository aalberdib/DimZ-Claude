# Dimensiones en ℤ, opción 1: formalización en Lean 4

Acompaña al documento «Dimensiones en ℤ. Opción 1: M definido por el orden. Compendio de
axiomas, teoremas y modelos». Cada resultado del documento cita al pie el teorema de este proyecto.

Bibliotecas:
- `Dimz`: estructura, axiomas Ax1–Ax5, operadores ↑ y ↓, modelos e independencia.
- `Hilbert`: grupo I de Hilbert sobre un fondo de nivel arbitrario; ventanas-plano sin Desargues en todo nivel.
- `HilbertIIIV`: Desargues espacial y Desargues en todo plano de un espacio con tres puntos por recta (parte geométrica de Veblen–Young); grupo de traslaciones y anillo de división de coordenadas de un plano desarguesiano con tres puntos por recta (planos de orden 2 a 5 incluidos; planos finitos y orden 2); el plano es K²; el anillo de Lin K es K; orden y continuidad en coordenadas (anillo ordenado, Arquímedes, Dedekind); en todo nivel.
- `EspacioKn`: el espacio es Kⁿ, un solo anillo por ventana y el teorema de Veblen–Young completo (ventana generada de altura ≥ 4 con tres puntos por recta ⟺ retículo de subespacios de K^N); ℝⁿ con orden y Dedekind; Kⁿ en Lin K, en todo nivel.
- `CongruenciaIII`: el grupo III de Hilbert en coordenadas: igualdad métrica con III.1–III.5 ⟺ anillo conmutativo y pitagórico; el dato que queda es la perpendicularidad; ejemplos en ℚ² y ℝ²; en todo nivel.
- `Ax3Debil`: el Ax3 por predecesores y sucesores (forma del documento): formas equivalentes (consecutiva, sin niveles, pares lejanos); el Ax3 completo (`Ax3O`, usado en las demás bibliotecas) como teorema, la parte b) con Ax2 y la parte a) con Ax2, Ax4 y Ax5; el sistema mínimo no cambia (`minimo_iff_pred`); base mínima sin la condición D (`Pre.base_iff_pred`); límites (ramillete, pares cercanos); independencia con los mismos modelos; grupo I de Hilbert con solo el Ax3.b; la propiedad fundamental de la congruencia con el Ax3 por predecesores y sucesores (la vuelta hacia arriba usa solo el Ax3.b).
- `AnillosFondos`: comparación de los anillos de ventanas sobre fondos y con alturas distintos: el orden de la ventana determina su anillo; mismo fondo con un punto enlazado; mismo techo; en un modelo grueso (toda recta con tres puntos) un solo anillo para todo el modelo; Lin K₁ × Lin K₂ con dos anillos sobre un fondo; toda ventana modular aparece; solapes de altura 1 y 2; en todo nivel.
- `OrdenCongruenciaKn`: orden y grupo III de Hilbert en el espacio Kⁿ: un solo orden, dos lados de cada objeto, separaciones de una ventana y órdenes de K; igualdad métrica ⟺ K conmutativo y pitagórico; ortocomplementación del hiperplano impropio; compatibilidad entre planos y fondos; en todo nivel.
- `Consolidado`: sistema mínimo, equivalencias y resumen.
- `Canedo`: conglomerado monoidal y familia de ortantes.
- `IndepD`, `BaseMin`: preestructuras, normalización de `t`, Axioma D y base mínima (D0 como forma
  normal, D1 y D2 como teoremas).
- `Congruencia`: propiedad fundamental de la congruencia; familias finitas, fórmulas de cadena y
  teorema de incidencia.
- `Resto`: retículo sobre una cota, defecto de distributividad, regularidad pivotal.
- `SinRombos`: puntos independientes, subretículos coordenados y caracterización de los
  subretículos sin rombos; aplicación a `Lin K`, `Afin K` y `DosH K` en todo nivel.
- `DistribMin`: rombos y recíproco de Dedekind; distributividad en LibreP.
- `Secciones`: versión conjuntista, clases, subestructuras, cardinalidad, espectro, linealizables.
- `Abiertos`: lema de corte, clases (A)_C y cardinalidad de t_*(A) en todo modelo.
- `Orden`: separación compatible y grupo II de Hilbert; modelo Lin ℚ.
- `OrdenFinal`: existencia e independencia de la separación; orden en cada modelo (Lin K, K finito, Lin ℂ).
- `OrdenLinK`: Lin K tiene separación compatible si y solo si K es ordenable, para todo cuerpo y todo nivel.
- `OrdenFondos`: órdenes distintos en fondos distintos y coherencia entre niveles.
- `PaschAxO2`: con (O1), Pasch en todas las cartas equivale a (O2); en Lin ℂ Pasch falla en todo nivel.
- `Ax1Orden`: Ax1 sigue siendo independiente con (O1) y (O2), con el orden leído en el cociente, en todo nivel.
- `OperadorP`: pares sin cota inferior común (operador p).
- `Transitividad`: paralelas por dirección, Playfair y el modelo DosH.
- `NoEuclidiana`: fondos ideales, la familia LinΩ, el modelo de Klein (geometría hiperbólica), asintóticas y ultraparalelas por incidencia y por el orden (que coinciden en todo plano de Klein), la existencia de Playfair en el modelo afín y su falla con dos o más hiperplanos quitados, y las paralelas descritas por sus trazas.
- `FondosInternos`: fondos descritos por sus puntos (solo u y el nivel), envolvente modular y propiedad del triángulo (modelos sin paralelas, LinΩ, LibreP), subespacio oculto y fondo máximo, triángulos reales, fondo ideal degenerado en Lin K; propiedad del haz, geometrías de bloques por Lin ℚ (sistema completo), modelo de Witt S(3,6,22) sin envolvente modular y falla de la propiedad del triángulo con la configuración de cinco rectas, completación libre que da esa configuración, en todo nivel.

Compilación: toolchain en `lean-toolchain`, Mathlib según `lake-manifest.json`
(`lake exe cache get`). Con poca memoria, compilar archivo por archivo con
`lake env lean -DmaxSynthPendingDepth=3 Archivo.lean -o ...`.

Verificación: ningún `sorry`. Los archivos `Axiomas*.lean`, `CanedoAxiomas.lean`,
`DistribMinAxiomas.lean`, `BaseMin/Axiomas.lean`, `OperadorPAxiomas.lean`, `NoEuclidianaAxiomas.lean`, `SinRombosAxiomas.lean`, `FondosInternosAxiomas.lean`, `HilbertNoDesarguesAxiomas.lean`, `HilbertIIIVAxiomas.lean`, `HilbertIIIV/AxiomasPequenos.lean`, `EspacioKn/Axiomas.lean`, `CongruenciaIII/Axiomas.lean`, `Ax3Debil/Axiomas.lean`, `AnillosFondos/Axiomas.lean`, `OrdenCongruenciaKn/Axiomas.lean`, `IndepD/Tabla.lean` y los `Resumen.lean` (también `PaschAxO2/Resumen.lean`, `Ax1Orden/Resumen.lean`, `OrdenFondos/Resumen.lean` y `OrdenLinK/Resumen.lean`) imprimen `#print axioms` de los
resultados principales; la salida está en `axiomas.log` (solo `propext`, `Classical.choice` y
`Quot.sound`).
