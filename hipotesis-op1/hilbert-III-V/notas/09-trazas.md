# 09 · Conjetura de las trazas: probada (22 dic)

Conjetura (Apéndice C del consolidado, "Paralelas y trazas"): en la familia Ω_k, ¿dos rectas son
paralelas por dirección si y solo si tienen la misma traza en cada hiperplano quitado?

Respuesta: **sí, para todo k ≥ 1, para objetos de cualquier nivel (también negativo) y para
cualquier cuerpo.** Probado en Lean sin `sorry` (`lean/NoEuclidiana/Trazas.lean`, axiomas
estándar en `axiomas-trazas.log`). No se agrega ningún axioma.

## 1. Enunciado

Sea I un conjunto finito no vacío de índices, H_i = {f : f(i) = 0} y
Ω_I = {f : f(i) ≠ 0 para todo i ∈ I} (el espacio sin los hiperplanos H_i). En LinΩ K Ω_I:

    C ∥ D  ⟺  δC = δD  y  C ∩ H_i = D ∩ H_i para todo i ∈ I.

(`LinOmega.paraleloDir_iff_trazas`.) Con I = {0, …, k−1} es Ω_k (`omegaK_eq`,
`paraleloDir_iff_trazas_K`, k ≥ 1). Con k = 1 recupera el modelo afín.

Más fuerte (`trazas_comunes`): si C ≠ D son paralelas, **todas** sus trazas son la misma, T = C ∩ D,
que está un nivel abajo y dentro de todos los hiperplanos quitados.

Con k = 0 (nada quitado) no vale: no hay paralelas distintas (`lin_sin_paralelas`), pero la
condición de trazas sería vacía.

## 2. Idea de la prueba

Fórmula base: d(C, X) = dimRel(C ∩ X) + ε, con ε = 0 si C ∩ X tiene un vector de Ω y ε = 1 si no
(`dComun_omega`).

**Mismas trazas ⟹ paralelas.** Si C ≠ D tienen la misma traza en H_i, esa traza está en C ∩ D,
tiene un nivel menos que C y C ∩ D también; luego todas las trazas son T = C ∩ D. Para todo X:
- si C ∩ X tiene un vector de Ω, ese vector no está en T y dimRel(C ∩ X) = dimRel(T ∩ X) + 1, ε = 0;
- si no, todo vector de C ∩ X fuera de T estaría fuera de todos los H_i, o sea en Ω; luego
  C ∩ X = T ∩ X y ε = 1.

En ambos casos d(C, X) = dimRel(T ∩ X) + 1, y lo mismo para D (`dComun_traza`).

**Paralelas ⟹ mismas trazas.** Con X = C sale que T = C ∩ D tiene un nivel menos que C. Si T no
estuviera dentro de H_i, se toma U = C ∩ H_i y X = U + ⟨w⟩, con w ∈ Ω fuera de C + D (el vector
`testigo`, con coordenada 1 en cada i ∈ I y en un índice N lejano). Entonces X ∩ C = U, que no
tiene vectores de Ω, y X ∩ D = T ∩ H_i, que tiene dos niveles menos que C. Queda
d(C, X) = δC y d(D, X) ≤ δC − 1, contra el paralelismo. Luego T ⊆ H_i, y por niveles
C ∩ H_i = T = D ∩ H_i.

No hace falta que el cuerpo sea infinito: el argumento nunca usa que un subespacio dentro de una
unión de hiperplanos esté dentro de uno de ellos.

## 3. Consecuencias

- El Apéndice C pierde el abierto "Paralelas y trazas".
- Junto con Playfair (notas 07): en Ω_k con k ≥ 2 las paralelas se describen igual que en el
  modelo afín (misma traza), pero por un punto exterior a una recta puede no pasar ninguna. Lo
  que cambia con k ≥ 2 es la existencia, no la descripción.
- Las notas 04 y 07 decían "abierta para k ≥ 2": quedan superadas por estas.
