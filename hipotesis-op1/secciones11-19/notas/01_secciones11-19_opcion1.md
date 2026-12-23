# Secciones 11–14 y 17–19 del paper frente a la opción 1

Fecha: 2026-12-18. Fuente: paper oficial «Dimensiones en ℤ» v6.1 (dimz-inicio, `dimz/paper/Propuesta_6.1_utf8.tex`, sin tocar).
Sistema: opción 1, sistema mínimo D0–D2, Ax1, Ax2 (Ax2.b, M por el orden), Ax3.a, Ax3.b, Ax4 (modular), Ax5.i.
Lean: `secciones11-19/lean` (copia del proyecto de `resto/` + biblioteca `Secciones`). `lake build`: 18575 pasos, sin `sorry`;
los 45 resultados de `Secciones/Resumen.lean` usan solo `propext`, `Classical.choice`, `Quot.sound` (`logs/axiomas.log`).

Criterio de niveles: ningún enunciado supone δ ≥ 0; todo vale para cualquier nivel entero. Los contraejemplos son
universales (fallan en todo modelo) o están en `LibreP` (ℚ₊, niveles en ℤ, con paralelas) y `ZTres` (ℤ × Fin 3).

Numeración: §11 = Props. 66–71, §12 = 72–85, §13 sin proposiciones, §14 = 86–93, §17 = 109–113, §18 = 114, §19 = 115–118.

## Tabla

| Resultado | Frente a la opción 1 | Lean / contraejemplo |
|---|---|---|
| 66 a, b (w conmutados ⇒ ≅) | Vale igual | `prop66a`, `prop66b` |
| 67 a, b (A≅B ⟺ w = u por niveles) | Vale igual | `prop67a`, `prop67b` |
| 68 a, b (versión global) | Vale igual | `prop68a` (b es dual) |
| 69 Ax1c | Cambia el enunciado (corrección del 16-dic, ajena a la opción 1): `t_*(A)⊂t_*(B) ⟹ t^*(B)⊂t^*(A)` | `prop69`; texto: `ax1c_falla` (ZTres) |
| 70 Ax2c | Vale igual con M por el orden; conviene la forma libre que no presupone M | `prop70b`, `ax2bLibre_iff` |
| 71 Ax3c | Vale igual | `prop71` |
| Def. Conglomerado de Incidencia | Cambia la definición: debe pedir el sistema mínimo (agrega Ax4, Ax5.i) | `SistemaMinimo`; Canedo y DFU: `minimo_canedo`, `minimo_dfu` |
| 72 (e_C de equivalencia) | Vale igual | `prop72` |
| 73 (∃ B ∈ (A)_C, B ≇ A) | **Cae** en todo modelo (también en el oficial): si C u A, (A)_C es la clase de A. Corregida: con ∃ m(A,C) y no C u A | `prop73_falla`; `prop73_corregida` (prueba nueva) |
| 74.a | Vale igual (prueba más corta: asociatividad del supremo) | `prop74a` |
| 74.b | **Cae** en todo modelo: (A)_C y (A↑E)_C están en niveles distintos. Lo que la prueba muestra: (A↑E)↑C ≅ A↑C | `prop74b_falla`; `prop74b_corregida` |
| 74.c, 74.d | Vale igual | `prop74c`, `prop74d` |
| 75 | Vale igual | `prop75` |
| 76 (separación de u_*(A)_x) | Vale igual | `prop76` |
| 77.a–c, 78.a,b,d,e, 79.a–c, 81–83 | Vale igual (álgebra de conjuntos con p(B)) | sin Lean propio |
| 77.d | Cambia el enunciado: falta la hipótesis BtA (o BuA) | `prop77d`; sin ella falla en LibreP: `prop77d_texto_falla` (A=2, B=3) |
| 78.c, 78.f | **Cae** con paralelas: lo correcto es cp_*(A,B)_{δA} = p(B)_{δA} (y cn_* = [δA] − Ā − p(B)) | `prop78c`, `prop78f`; LibreP: `prop78c_texto_falla`, `prop78f_texto_falla` (A=2, B=2/5, C=3) |
| 79.d | Cambia el enunciado: falta BuA; con ella w_*(A,B)_{δA} = Ā, sin ella = ∅ | `prop79d` |
| 80, 84, 85 (separaciones de [x], u_*, 𝒞) | Vale igual | `prop80`, `prop84` (85 es la unión sobre x) |
| §13 Defs. | Cambia la definición de subconglomerado de incidencia: sistema mínimo en 𝒰 con u, M relativos a 𝒰; en Obs 13.9 «A,B ∈ 𝒞» debe ser 𝒰 | ℤ² (primos 2, 3) es subestructura de Canedo y no cumple Ax3: `ZZ_opcion1` |
| 86–89 (p-dim, t-dim) | Vale igual (no usan axiomas) | — |
| 90.a | Errata de signo (ajena a la opción 1): γ(φB) = γ(φA)+1 | `prop90a_texto_falla` |
| 90.b, c; 91.a, b | Vale igual (cadenas; no usan M) | sin Lean propio |
| 91.c, d | Vale igual; prueba corta: un isomorfismo de orden preserva supremo e ínfimo | `prop91c`, `prop91d` |
| 92, 93 | Vale igual (teoría de conjuntos) | — |
| 109, 110, 111 | Vale igual | `prop109`, `prop110` |
| 112 (|[x]|_c ≥ ℵ₀) | Vale igual; falta un paso: A_y ≅ A_y' ⇒ A_x↑A_y ≅ A_x↑A_y' ⇒ y = y' | `prop112`, `prop112_infinito` |
| 113 (|t_*(A)|_c ≥ ℵ₀) | Cambia la prueba: el caso b usa M = máx+1 sin m (falso en la opción 1) y el paso «sin m común ⇒ algún par sin m» es inválido. Prueba nueva sin paralelas; vale en LibreP; con paralelas en general queda abierto | `prop113_sin_paralelas`, `prop113_libreP` |
| 114 y Def. 18 | **Cae** (clases vacías): en todo [x] hay pares con M = x+1 y M = x+2, aun excluyendo A ≅ B. Sustituto: espectro {M(A,B) : B ∈ [δA]} = [δA, ∞) | `no_hay_Mxk`, `no_hay_mxk`, `espectroM`, `espectroM_eq` |
| 115–118 (linealizables) | Vale igual (no usan axiomas de conglomerado). Linealizable ⟺ r(X) es el segmento inicial de un preorden total; todo conjunto es linealizable con r(X) = σ | `prop115a`, `prop117`, `lin_iff`, `lin_trivial` |

## Observaciones
- {A} → Ā: en 76, 77.d, 78.c, 79.d y Obs 12.x el texto escribe {A} donde corresponde la clase de congruencia;
  en DFU hay A ≅ B con A ≠ B (`minimo_dfu`). Error previo a la opción 1.
- Erratas tipográficas: falta el índice x en `cn_*(A,B)` de 80; Def. 14.D.c «h(A) ≅ X» por «f(A) ≅ X»; (B_i)_{i=1}^k en Def. 14.D;
  en la prueba de 118 (caso a1) «Z > X» por «Z < X»; en 114 se repite la definición a).
- Ninguna proposición de estas secciones necesita distributividad; ninguna usa D = 0.

## Abiertos
1. 73 corregida cuando no existe m(A,C) (paralelas): ¿siempre hay B ≇ A en (A)_C si no C u A?
2. 113 en modelos con paralelas en general (vale en LibreP).
3. 91.b (preservación de u por relaciones-T) sin Lean propio; la prueba del texto no usa M.
