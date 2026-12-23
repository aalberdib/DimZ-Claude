# 11 · Mitad algebraica de Veblen–Young en Lean (22 dic 2026)

Fuente Lean: `lean/HilbertIIIV/{Libre,Traslaciones,Homotecias,Anillo}.lean` (proyecto `lean/`,
compila archivo por archivo tras `DesarguesPlano`). Sin `sorry`. `#print axioms` en
`lean/logs/axiomas-traslaciones.log` y `lean/logs/axiomas-anillo.log`: solo
`propext, Classical.choice, Quot.sound`.

## Marco
`Carta o π h`: plano `π` sobre un fondo `o` de **cualquier nivel**, recta impropia `h ≤ π`,
Desargues plano (`DesPl`) y elección genérica (`libre`, ver abajo). Puntos afines: puntos de `π`
fuera de `h`. Direcciones: puntos de `h`.

## Etapa 1 · Suma (Traslaciones.lean)
- Traslación que lleva `A` a `B`, por paralelogramos (`tr`, total `T`), bien definida por el
  pequeño Desargues (centro en `h`, `desargues_paralelas`).
- Composición de traslaciones (`T_comp`), inversa (`T_inv`), unicidad (`tr_unico`).
- Con origen `O`: `X + Y = T_{O→X}(Y)`. `grupo`: los puntos afines forman un grupo abeliano;
  `subgrupo`: cada recta por `O` es un subgrupo.

## Etapa 2 · Producto (Homotecias.lean, Anillo.lean)
- Homotecia de centro `O` que lleva `A` a `B` (`hm`, total `Hm`), por el gran Desargues con centro
  afín `O` (`desargues_centro`).
- Composición, inversa, inyectividad, preserva direcciones (`Hm_dil`), lleva paralelogramos en
  paralelogramos (`Hm_tr`) y es aditiva (`Hm_suma`).
- Unicidad de Artin (`uniq`): un endomorfismo aditivo que fija trazas (lleva cada `X` a la recta
  `O ⊔ X`) queda determinado por la imagen de `E`.
- En la recta `L = O ⊔ E`: `a · b = Hm_{E→a}(b)` (y `O · b = O`), `a⁻¹ = Hm_{a→E}(E)`.
  Asociatividad, unos, distributividad izquierda (aditividad) y derecha (por `uniq`), inversos.
- `anillo`: `Lin o π h O E` (puntos afines de `L`) es un `DivisionRing` de Mathlib.
- `anillo_en_ventana`: en una ventana generada de altura ≥ 4 con tres puntos por recta (donde
  Desargues plano es teorema, nota 10), si cada recta del plano tiene al menos 8 puntos, cada recta
  afín es un anillo de división. `anillo_en_ventana_inf`: con rectas infinitas.

## La hipótesis «el plano no es unión de finitas rectas»
- **Para qué hace falta**: solo para elegir puntos auxiliares genéricos: un punto afín fuera de
  hasta 6 rectas dadas. Se usa en 18 lugares (traslación a lo largo de la propia recta, composición
  y conmutatividad de traslaciones, homotecias sobre la recta `O ⊔ A`, composición de homotecias,
  aditividad, unicidad de Artin, inverso). La lista más larga tiene 6 objetos (composición de
  dos traslaciones de direcciones distintas, `T_comp_nc`).
- **Reducida** (Libre.lean, `libre_de_puntos`): si `π` tiene un punto afín y cada recta de `π`
  tiene al menos `k + 2` puntos, se esquivan `k` objetos cualesquiera que no contengan a `π`
  (palomar: cada objeto toma a lo sumo una recta por un punto fijo, y a lo sumo un punto de la
  recta elegida). La `Carta` ahora pide la elección solo para listas de longitud ≤ 6, y
  `Carta.de_puntos` la obtiene de **8 puntos por recta**.
- **Qué casos quedan fuera**: solo los planos finitos con 3 a 7 puntos por recta, es decir de orden
  2, 3, 4 y 5. Los desarguesianos de esos órdenes son los planos sobre los cuerpos de 2, 3, 4 y 5
  elementos. El teorema clásico vale también para ellos; esta prueba no los cubre.
- **No es axioma**: es hipótesis del teorema. La cumplen, en todo nivel (también negativo),
  `ℝⁿ`, `ℚⁿ`, todo `Lin K` con `K` infinito y todo `Lin K` con al menos 7 elementos.
- Quitarla del todo exigiría reescribir las elecciones caso por caso para planos de orden ≤ 5
  (o una prueba aparte para planos finitos). No se hizo.

## Lo que sigue sin formalizar
- Identificar el plano con `K²` y la ventana con el espacio de `K` (el isomorfismo completo de
  Veblen–Young), y que anillos de distintas rectas o de distintos `O, E` son isomorfos.
- Separación (Hilbert II) y continuidad (V) en términos del anillo: orden del cuerpo y completitud,
  enlazar con «Lin K admite separación compatible ⟺ K ordenable» (problema 1).
