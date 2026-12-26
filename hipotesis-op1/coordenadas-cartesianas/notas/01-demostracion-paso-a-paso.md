# La demostración, paso a paso

## 1. El enunciado

Si los A_i de [x], i = 1…n−1, solo tienen en común B, de [x−1], y forman C en [x+n−1], entonces existe A_n en [x], fuera de
C y con B u A_n, tal que los A_i, i = 1…n, forman D en [x+n].

**Índices.** Los niveles son exactos si los índices empiezan en 0, que es la convención de la §10 (I_n = {0,…,n}): los n
objetos A_0,…,A_{n−1} forman C en [x+n−1] y los n+1 objetos A_0,…,A_n forman D en [x+n]. Con índices desde 1 hay n−1
objetos y su supremo tiene a lo sumo nivel x+n−2; los dos niveles bajan en uno. El resto no cambia.

**«Solo tienen B en común».** No alcanza con que sea de a dos (tres rectas de un plano por un punto). Pero la condición
«forman C en [x+n−1]» ya dice lo que falta: ese es el nivel máximo posible y se alcanza si y solo si cada objeto nuevo corta
al supremo de los anteriores solo en B. El enunciado no necesita otra hipótesis.

## 2. Un eje más (Ax2, Ax3.b, Ax4)

1. Ax3.b en (B, C): hay un sucesor A_n de B que no está debajo de C. Tiene nivel x.
2. B es cota inferior común de C y A_n, así que existe C ↓ A_n (Ax2), y está entre B y A_n.
3. Entre B y A_n hay un solo nivel y C ↓ A_n no es A_n; luego C ↓ A_n ≅ B.
4. Ax4: δ(C ↑ A_n) = (x+n−1) + x − (x−1) = x+n.

Con la fórmula de incidencia: δ(D) = (n+1)x − Σ m(S_k, A_{k+1}) = (n+1)x − n(x−1) = x+n.

**Al revés:** si todo sistema de ejes se puede prolongar, vale el Ax3.b. El enunciado equivale a ese axioma.

## 3. Un nivel más abajo (además Ax3.a y Ax5)

1. C tiene un predecesor H que no está sobre B y corta a B (predecesor secante). Sea o = B ↓ H, de nivel x−2.
2. a_i = A_i ↓ H tiene nivel x−1, y B ↑ a_i ≅ A_i.
3. B, a_0, …, a_{n−1} son n+1 ejes por o con el mismo supremo C.

Alternando los pasos 2 y 3 se obtiene un sistema indexado por todo ℤ, con objetos en todos los niveles.

## 4. Las coordenadas (Ax2 y Ax4)

Con H = ⋁ a_i, D = B ↑ H y H_i = ⋁_{j≠i} a_j, la coordenada i de Q es (Q ↑ H_i) ↓ A_i. Cada Q de D que corta a H solo en o
tiene una coordenada por eje; las coordenadas lo determinan, Q ≅ ⋀ (q_i ↑ H_i), y toda elección de coordenadas aparece.

## 5. Qué no da la incidencia sola

* Que haya más de una coordenada por eje: tres puntos en B ↑ a_i (en ℚ₊ solo está el origen).
* Que los ejes tengan las mismas coordenadas: un tercer punto en a_1 ↑ a_i (falla en Lin K₁ × Lin K₂).
* Sumar y multiplicar: ventana generada, tres puntos por recta y, en el plano, Desargues (Teorema «El espacio es Kⁿ»).
* Si dos puntos no tienen cota inferior común, no hay fondo común y la paralela al eje puede no existir (Playfair).

Lean: `../lean/CoordCart`. Sección para el consolidado: `../latex/seccion-coordenadas.tex`.
