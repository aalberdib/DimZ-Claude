# Congruencias compatibles en todo el modelo: qué se probó y con qué hipótesis

## La pregunta
Dentro de una ventana ya se sabía elegir una igualdad métrica para todos los planos y para los fondos que
están en el hiperplano impropio. Faltaba elegir a la vez las de todas las ventanas del modelo.

## Cómo se precisó
El dato de una igualdad métrica es una perpendicularidad en el intervalo [o, I]. Una familia τ(o, I) es
compatible si τ(o', I')(d) = (τ(o, I)(d) ↑ o') ↓ I' siempre que o u o' u I' u I.

## Teorema de existencia
Hipótesis: toda ventana es un Kⁿ, K es ordenado y pitagórico, y hay alguna ventana de altura al menos 3.
No se pide coherencia de la separación entre niveles. Pasos de la prueba:
1. se fija una ventana y su forma;
2. para agregar un nivel hacia arriba se elige, sobre todos los fondos a la vez, el punto perpendicular
   nuevo (un filtro maximal) y una sola escala; la extensión en cada ventana es única;
3. el lema de Zorn lleva los techos por encima de cualquier objeto;
4. el orden inverso hace lo mismo con los fondos.

La prueba usa el axioma de elección (lema de Zorn), que es de la teoría de conjuntos y no del sistema.

## Necesidad de «pitagórico»
Si una ventana admite igualdad métrica, su anillo es conmutativo y pitagórico. Así, en Lin K la condición es
exacta.

## Contraejemplo
Se pegan dos K³ por una parte común de altura 2, con una permutación de sus puntos que mueve solo tres, en
ciclo. Dos perpendicularidades euclídeas que coincidieran a través de ese ciclo darían una involución sin
puntos fijos en un conjunto de tres puntos.

Alcance: habla de las perpendicularidades de las ventanas. La ventana de abajo de ese modelo no es el [o, I]
de una igualdad métrica, así que el ejemplo no decide la pregunta para las congruencias mismas en modelos que
no son gruesos. Eso queda abierto.

## Qué está en Lean y qué no
En Lean: el teorema de existencia, su paso a III.1 a III.5, el corolario para modelos gruesos, Lin K, Lin ℝ, el
producto con dos anillos y el contraejemplo. Por escrito, sin enunciado en Lean: el paso a Af K y DosH K, y
el argumento sobre el alcance del contraejemplo.
