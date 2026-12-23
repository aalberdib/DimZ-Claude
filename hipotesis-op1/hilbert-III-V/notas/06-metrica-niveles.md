# Línea 4: la métrica de niveles ρ

Fecha: 20 de diciembre de 2026. Sin axiomas nuevos. Todo vale en todo nivel, también negativo.
Lean: `HilbertIIIV/Metrica.lean` (marco abstracto de la opción 1) y `Transitividad/Rho.lean`
(sobre el sistema mínimo del consolidado). Sin `sorry`, axiomas estándar.

## 1. Definición

Para objetos `A, B` de cualquier nivel, iguales o distintos, con o sin `m`:

    ρ(A, B) = 2·M(A, B) − δ(A) − δ(B).

## 2. Resultados

| Resultado | Enunciado | Lean |
|---|---|---|
| Métrica | `ρ ≥ 0`, `ρ = 0 ⟺ A ≅ B`, simétrica, triangular | `rho_nonneg`, `rho_eq_zero_iff`, `rho_symm`, `rho_triangulo` |
| Corte ideal | `ρ(A,B) = (δA − μ) + (δB − μ)`, con `μ` el ínfimo ideal (con `m`: `μ = m`) | `rho_mu` (sistema mínimo del consolidado) |
| Camino por arriba | `ρ(A,B) = ρ(A, A↑B) + ρ(A↑B, B)` | `rho_por_arriba` |
| Camino por abajo (con `m`) | `ρ(A,B) = ρ(A, A↓B) + ρ(A↓B, B)` | `rho_por_abajo` |
| Distancia del grafo de `t` | todo camino de pasos de `t` (subir o bajar un nivel) de `A` a `B` tiene al menos `ρ(A,B)` pasos; la cadena que sube a `A↑B` y baja a `B` tiene exactamente `ρ(A,B)` | `rho_le_camino`, `rho_paso` (cota); cadenas de la definición de `u` (texto) |
| Niveles | `|δA − δB| ≤ ρ(A,B)` | `rho_cota_niveles` |
| Paridad | `ρ(A,B) ≡ δA − δB (mód 2)` | `rho_paridad` |
| En cadenas | si `A ≤ B`, `ρ = δB − δA`, y es aditiva | `rho_cadena`, `rho_aditiva` |
| Transporte | desde todo objeto hay objetos a distancia `n` hacia arriba y hacia abajo | `rho_transporte` |
| Dentro de una ventana | puntos distintos: `ρ = 2` | `rho_puntos` |

**Lectura.** `ρ` es la distancia en el grafo de la incidencia `t` (módulo `≅`): cuántos pasos de
«estar en» hacen falta para ir de un objeto a otro. Las geodésicas suben hasta `A↑B` y bajan; si
existe `m`, también bajan hasta `A↓B` y suben. Sin `m` (paralelas, cruzadas), el camino por abajo
pasaría por el corte ideal `μ`, que no es objeto; por eso solo queda el camino por arriba, pero la
longitud se calcula igual con `μ`.

## 3. Valores típicos sobre un fondo de nivel `d` (cualquier entero)

| Par | ρ |
|---|---|
| punto en una recta | 1 |
| dos puntos distintos | 2 |
| punto fuera de una recta (en un plano) | 3 |
| dos rectas secantes de un plano | 2 |
| dos rectas paralelas por dirección (sin `m`, `M = δ + 1`) | 2 |
| dos rectas cruzadas de un espacio | 4 |

ρ no distingue rectas secantes de paralelas (las dos dan 2): mide la posición de incidencia, no la
longitud. Por eso no reemplaza a la igualdad métrica de la línea 2; la complementa entre niveles.

## 4. Ejemplos en niveles negativos

- ℚ₊: `ρ` es la distancia de la suma entre vectores de exponentes. `ρ(1/6, 1/10) = 2` (puntos de
  nivel −2 sobre el fondo `1/30`, de nivel −3); `ρ(1/30, 7/2) = 3`: exponentes `(−1,−1,−1,0)` y
  `(−1,0,0,1)`, suma de diferencias `0+1+1+1 = 3`; como `1/30 ≤ 7/2`, es también `0 − (−3)`.
- Lin K: `ρ(W, W') = dim((W+W')/(W∩W'))`. `S₋₃ + ⟨e₅⟩` y `S₋₃ + ⟨e₆⟩` (nivel −2): `ρ = 2`.
- LibreP, sin `m`: `ρ(2/7, 3/7) = 2`, con `μ = −1`: `(0 − (−1)) + (0 − (−1)) = 2`.

## 5. Isometrías

Todo automorfismo del modelo conserva `ρ` (conserva `δ` y `M`). En ℚ₊ y LibreP, multiplicar por un
racional `s` (coprimo con 6 en LibreP) traslada todos los niveles en `δ(s)` y es una isometría: la
métrica es la misma en niveles positivos y negativos.

## 6. Pendiente

- Formalizar la cota superior (existencia de la cadena de longitud ρ) en el marco del consolidado,
  donde `u` se define con cadenas de `t`.
- Estudiar si `ρ` y la dirección común `d` juntos determinan el tipo de posición de dos objetos
  (secantes, paralelas, cruzadas).
