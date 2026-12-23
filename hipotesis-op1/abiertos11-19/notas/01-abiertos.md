# Abiertos de las secciones 11–19: los tres cerrados (2026-12-19)

Lean: `abiertos11-19/lean`, biblioteca `Abiertos` (Abiertos.lean, Minimo.lean, Resumen.lean). Sin sorry;
los 11 resultados usan solo propext, Classical.choice, Quot.sound (`logs/axiomas.log`). Ningún enunciado
supone niveles ≥ 0. LaTeX para el consolidado: `latex/seccion-abiertos.tex` (con notas de integración en comentarios).

| Abierto | Resultado | Lean |
|---|---|---|
| Herramienta | Lema de corte: si L u A, δL < δA, hay B ∈ t_*(A) con L ⋢ B y ∃ m(L,B). Usa Ax3.a y Ax5 (vía Teo. 6.T, con Ax2, Ax4) | `lema_corte`, `coatomo_sobre`, `arriba_cubre` |
| 1. (A)_C sin m | Verdadero: sin m(A,C) hay B ∈ (A)_C, B ≇ A. Con 73 corregida: (A)_C ≠ clase de A ⟺ no C u A | `clase_sin_m`, `clase_completa`, `clase_completa_minimo` |
| 2. t_*(A) | Verdadero en todo modelo del sistema mínimo, con o sin pares sin m; no usa Ax1 ni depende de la noción de paralela | `tInf_infinito`, `tInf_infinito_cociente`, `tInf_infinito_minimo` |
| 3. Prop. 91.b | Probada: φ sobreyectiva con AtB ⟺ φA t' φB preserva y refleja ≅ y u. Solo D0, D1 | `prop91b_cong`, `prop91b_u` |

Prueba de 2: la de "todo par tiene m" con B_n del lema de corte en vez de Ax3.a.
Prueba de 1: caso δE = δA+1 con lema de corte sobre C u E; caso δE > δA+1 con Q ⊑ C de un par no secante de nivel d(A,C) y Ax3.a sobre Q u E.
Ejemplo LibreP: A = 6, L = 2: Ax3.a puede dar F = 3/5 (sin m con 2); el lema da p. ej. B = 6/5.
