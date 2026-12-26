# El Teorema de Incidencia (§10 del paper) con el nuevo enfoque

## Respuesta
Se sigue cumpliendo, y con menos hipótesis. Además se generaliza a toda familia finita, sin cota inferior común, en todo
modelo con envolvente modular, como Lin K, el afín, DosH, Klein y LibreP. No hace falta ningún axioma nuevo.

## Hipótesis, una por una
| Paper, §10 | Opción 1 |
|---|---|
| Ax1, Ax2, Ax3 | Solo Ax2 y Ax4. Con cota común no se usan Ax1, Ax3 ni Ax5 |
| Condición de Asociatividad General | Equivale a que la familia tenga una cota inferior común |
| Que exista m entre los objetos y los supremos parciales | Sale sola de la cota común |
| n ≥ 2 | Con dos objetos es una identidad; con tres ya equivale al Ax4 |

Los sumandos dependen del orden en que se toman los objetos; el total no.

## Teorema general
Para toda familia A₀,…,Aₙ:

    δ(Sₙ) − μ(A₀,…,Aₙ) = Σ_{k<n} [ v(L_k ∨ A_{k+1}) − μ(S_k, A_{k+1}) ]

- S_k es el supremo de A₀,…,A_k, y L_k su ínfimo ideal, calculado en la envolvente modular.
- μ(A₀,…,Aₙ) es el nivel de Lₙ. Extiende el μ de un par.
- Ese número se lee dentro del modelo con dos objetos X, Y («representante»):
  ínf(Aᵢ↑X) ≅ X, ínf(Aᵢ↑Y) ≅ Y y (Aᵢ↑X)↓(Aᵢ↑Y) ≅ Aᵢ para todo i. Entonces μ(A₀,…,Aₙ) = μ(X,Y).
- Con cota inferior común es exactamente el teorema original.

Ejemplo afín: tres paralelas de nivel −3 que no están en un plano, con dirección común de nivel −4. El supremo tiene
nivel −1, μ = −4 y la diferencia es 3 = 2 + 1.
Ejemplo en LibreP: 2/5⁴, 3/5⁴ y 14/5⁵, de nivel −3. El supremo es 42/5⁴ (nivel −1), μ = −5 y la diferencia es 4 = 2 + 2.

## Límites
- Sin envolvente modular el valor puede no ser único: en Witt × Lin ℚ, en todo nivel, un mismo par tiene representantes con
  valores n y n − 1.
- Con envolvente puede no haber representante dentro del modelo (LinΩ con Ω de tres vectores, tres rectas). El teorema vale
  igual, con el número leído en la envolvente.

## Qué está en Lean y qué no
- **En Lean, sin sorry:** la equivalencia con el Ax4, el teorema general, la existencia en Lin K, afín, DosH, Klein y LibreP, y
  los dos límites, en todo nivel.
- **Solo escrito:** las cuentas de los dos ejemplos y que en LinΩ y LibreP cada L_k ∨ A_{k+1} es un objeto del modelo.

## Abierto
1. Describir el valor μ de una familia sin representante usando solo u, ↑, ↓ y δ.
2. Qué modelos sin envolvente modular tienen un valor único para toda familia.
