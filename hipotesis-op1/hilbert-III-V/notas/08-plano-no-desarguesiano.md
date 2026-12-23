# 08 · Ventanas-plano sin Desargues (22 dic)

Pregunta: ¿una ventana-plano de un modelo del sistema puede no cumplir Desargues?
Respuesta: **sí, en todo nivel, también negativo.** Probado en Lean sin `sorry`
(`lean/NoEuclidiana/PlanoNoDesargues.lean`, axiomas estándar en `axiomas-nodesargues.log`).
No se agrega ningún axioma.

## 1. El enunciado

Sea Π un plano proyectivo cualquiera: dos puntos distintos están en una única recta, dos rectas
distintas se cortan, toda recta tiene dos puntos distintos y deja un punto fuera (clase
`PlanoProy`). Sea Q un modelo graduado modular del sistema (clase `RedModular`, por ejemplo
`Lin ℚ`, que tiene objetos de todo nivel entero). Entonces, para todo n ∈ ℤ:

1. `Sub Π × Q` cumple el sistema completo de la opción 1 (Ax1, Ax2O, Ax3O, ModularO,
   AxDirección) y toda pareja tiene m (`producto_sistema`).
2. Hay una ventana [o, Ω] con δo = n, δΩ = n + 3, generada por sus puntos (`generada_ι`,
   `generada_plano`).
3. Si esa ventana cumple Desargues, Π cumple Desargues (`desargues_inc_de_ventana`,
   `desargues_ι`).

Teorema final: `ventana_plano_sin_desargues` (Q cualquiera) y `ventana_plano_sin_desargues_lin`
(Q = Lin ℚ).

Como hay planos proyectivos que no cumplen Desargues, la ventana correspondiente tampoco lo
cumple. Esa existencia es clásica y **no** está formalizada:

- Hilbert, *Grundlagen der Geometrie* (1899): primer plano no desarguesiano.
- F. R. Moulton, "A simple non-Desarguesian plane geometry", Trans. AMS 3 (1902).
- Planos de Hall (M. Hall, 1943): los menores planos no desarguesianos tienen orden 9.

## 2. Cómo se construye

- **`Sub Π`**: los subespacios de Π (vacío, puntos, rectas, todo), con la inclusión. Es un
  retículo modular de altura 3 con valuación 0, 1, 2, 3 y pasos de a uno; todo subespacio no
  contenido en otro tiene un punto fuera (`atomo`). Eso da los cubrimientos (`instRedAcotada`).
- **Producto**: `δ(x, q) = v(x) + δ(q)`. Los pasos, los cubrimientos y la ley modular se hacen
  coordenada por coordenada; los objetos de abajo y las salidas los pone Q, porque `Sub Π` es
  acotado (`instProducto`). Así el producto es un `RedModular` y hereda el sistema completo.
- **La capa e**: `ι e x = (x, e)` preserva ⊔, ⊓, el orden y la igualdad, y suma δe a la
  valuación. Todo objeto entre (⊥, e) y (⊤, e) está en la capa (`en_capa`). Por eso Desargues y
  "generada" pasan de `Sub Π` a la ventana y vuelven (`desargues_ι`, `generada_ι`).
- **Nivel**: en todo modelo graduado modular hay objetos de cualquier nivel entero
  (`existe_nivel`); con δe = n la ventana va de n a n + 3.

Desargues en la ventana (`DesarguesV`) se dice solo con ⊔, ⊓ y niveles: triángulos abc, a'b'c'
en perspectiva desde p, no degenerados, con lados correspondientes distintos; los tres cortes
(a⊔b)⊓(a'⊔b'), (a⊔c)⊓(a'⊔c'), (b⊔c)⊓(b'⊔c') están en una recta de la ventana. `DesarguesInc` es
el mismo enunciado con incidencias en Π.

## 3. Qué significa para la teoría

- **Desargues plano no sale del sistema mínimo.** Tampoco sale de los 8 axiomas del grupo I
  generalizados (la ventana es generada) ni de la modularidad.
- **En el espacio sí sale.** `desargues_espacial` (Coordenadas.lean) prueba Desargues para
  triángulos en planos distintos de una ventana de altura 4. Lo clásico (Hilbert, Veblen–Young)
  es: un plano que vive dentro de un espacio proyectivo de dimensión ≥ 3 cumple Desargues. En la
  teoría eso se lee así: una ventana-plano dentro de una ventana generada de altura ≥ 4 con tres
  puntos en cada recta es desarguesiana. **Ahora está en Lean** (`desargues_en_ventana`, notas 10).
- **Dónde está la frontera.** En el ejemplo, toda ventana de altura 4 que contiene la
  ventana-plano es [(⊥, e), (⊤, e')] con e' un nivel arriba: es `Sub Π × {e, e'}`, reducible.
  Por eso no contradice lo anterior.

Para coordenar un plano (grupos III y IV de Hilbert en el plano) hace falta Desargues. Sin
agregar axiomas hay dos caminos:

1. Trabajar en ventanas generadas irreducibles de altura ≥ 4: ahí Desargues es teorema y el
   anillo de coordenadas existe (Veblen–Young).
2. Definir "ventana desarguesiana" como propiedad, no como axioma, y enunciar los resultados
   planos con esa hipótesis.

Agregar Desargues plano como axioma iría contra "NO AUMENTEMOS AXIOMAS"; no se propone.

## 4. Qué queda citado y qué está probado

| Afirmación | Estado |
|---|---|
| Producto plano × modelo es modelo del sistema completo, en todo nivel | Lean |
| La ventana-plano es generada y es copia de `Sub Π` | Lean |
| Ventana desarguesiana ⟹ Π desarguesiano | Lean |
| Existen planos no desarguesianos (Hilbert, Moulton, Hall) | Clásico, citado |
| Plano dentro de ventana generada de altura ≥ 4 con tres puntos por recta ⟹ Desargues | Lean (notas 10) |
