# Revisión de «Axiomas de Orden, Parte II» bajo la opción 1

> Actualización 18-12-2026: todos los contraejemplos valen ahora en todo nivel, también negativo, y la propuesta de refuerzo quedó reemplazada por AxO1/AxO2; ver 03-axiomas-reforzados.md.

Todo lo marcado [Lean] está demostrado en orden/lean/Orden/*.lean, sin sorry; `Orden/Resumen.lean`
imprime los axiomas de 56 teoremas: solo propext, Classical.choice y Quot.sound (dos usan menos).

## Hallazgo central
Los nuevos Ax4 (Orden) y Ax5 (Pasch) son consistentes con el sistema mínimo, pero de forma
trivial: el rayo constante r X = S es un C-rayo en cualquier pivote, no ordena nada y cumple
Ax4 y Ax5 en todo modelo [Lean: constante_orden, constante_pasch]. Con él falla Hilbert II.2
[Lean: constante_no_II2, constante_no_II2_Z3]. Por lo tanto II.2 (y con ella el grupo II) **no se
deduce** de Ax1–Ax5 de la Parte II tal como están. Hay que reforzar los axiomas.

## Tabla por sección
| Resultado | Veredicto opción 1 | Lean |
|---|---|---|
| §2 Props. 94–97 | Valen igual (con Ax4 modular) | Resto/PivotalOrden (se cita) |
| §2 resultado final (= Prop. 98) | Enunciado cambia: necesita B ≇ C | Resto prop98_falla |
| Pivote [A;R⟩ | Prueba nueva: son los puntos de la recta R sobre el fondo o = A⊓R; depende de A solo por o | mem_pivDer_iff, pivDer_eq_puntos, pivDer_eq_of_inf_eq |
| Ternas en un pivote | B ≠ C en el pivote ⇒ Δ{A,B,C} automática; «admite ternas» literal (con B = C) nunca vale | triang_de_pivote, admite_literal_falla |
| Equivalencia de ternas triangulizables | Vale igual | equiv_ternas |
| «No vacuidad» y Prop. siguiente | Caen con contraejemplo ℤ³ (A=3, R=4, pivote {2}); la prueba asume la conclusión | no_vacuidad_falla, existe_triang_falla |
| Def. C-rayo | Equivale a un preorden total; X ∈ r X se deduce | eq_preorden, rayo_de_preorden, mem_self |
| C-linealizable | Vacía: todo conjunto tiene rayo (elección) | existe_rayo |
| Ax4 Orden (a), (b) | Consistente pero se cumple con el rayo constante; (b) solo prohíbe máximo, no mínimo (ℚ≥0) | ax4a_constante, ax4b_constante, ax4_sin_minimo |
| Ax5 Pasch | Su conclusión es un teorema de todo retículo valuado (dos rectas de un plano se cortan); no dice que el punto esté entre A y C ⇒ más débil que Hilbert II.4 | pasch_debil, pasch_siempre |
| §6 II.1 | Vale por definición de «entre» (con datos lineales) | entre_datos |
| §6 II.2 | Cae: no se deduce (rayo constante); paso de la prueba falso en ℤ³ (P=(1,−1,1)); «sin pérdida A<C» inválido | constante_no_II2, II2_paso_falla, ax4_sin_minimo |
| §6 II.3 | Cae en Canedo para todo sistema de rayos (A,B,C de valor 0 sin pivote común); el doc dice «al menos uno» y Efimov «a lo sumo uno»; rayos por par (A,R) pueden dar B<C y C<B | II3_falla, II3_sin_pivote_comun, dos_rayos_opuestos |
| §6 II.4 | Prueba sin terminar («Por tricotomía vemos que») | — |
| §6 d) regularidad pivotal | Vacía: todo objeto tiene pareja | — |
| Anexo 1 | Ya demostrado en hilbert/ (Puente.lean) | — |
| Anexo 2 | Correcto con ajustes: recíproco mezcla estricto/no estricto; def. b) circular; orden invertido respecto de §4 | — |
| Anexo 3 | Incompleto | — |

## Distributividad (elección pendiente: «Axioma distributivo» / «Solo Ax4 con D»)
En un retículo distributivo (Canedo, exponentes) todo pivote tiene a lo sumo 2 puntos, el rayo es
trivial y ningún objeto está entre otros [Lean: pivote_distrib, rayo_trivial_dos, distrib_sin_entre,
pivote_dos_puntos, canedo_sin_entre]. El «Axioma distributivo» hace imposible un orden no trivial.
Con «Solo Ax4 con D» (Lin K) los pivotes son infinitos [Lean: lin_pivote_infinito] y un orden fuerte
(rayo estricto, denso, sin extremos) es consistente en Lin ℚ [Lean: existe_rayo_estricto, lin_orden_fuerte].

## Consistencia y recuperación de Hilbert
- Ax1–Ax5 de la Parte II + sistema mínimo: consistentes (cualquier modelo con rayos constantes).
- Recuperación de Hilbert II en ℝⁿ: no, II.2 y II.3 no se deducen; en Lin ℝ los rayos naturales
  (orden de la recta) sí las cumplen, pero hay que exigirlo con axiomas.
- Niveles negativos: el pivote depende solo del fondo o, de cualquier nivel, así que el orden se puede
  definir sobre todo fondo como en el grupo I (ventanas generadas).

## Propuesta de refuerzo (para decidir)
1. Renombrar Ax4/Ax5 de la Parte II (choque con Ax4 modular y Ax5 dirección): AxO1 (Orden), AxO2 (Pasch).
2. Rayos estrictos e indexados por (fondo, recta), no por el par (A,R).
3. AxO1 simétrico: sin máximo y sin mínimo, además de ]B,C[ ≠ ∅.
4. Coherencia entre pivotes (la proyección central φ conserva «entre»).
5. Pasch con conclusión de orden: el punto de corte está entre A y C.
6. II.3 con hipótesis de fondo común (1-m-acotación).

## Erratas
"(A,B)" por (A,R); "m(A,B)" por m(A,R); Pp vs Pp_1; «1-pivote izquierdo» debe ser derecho en ↓ finitos;
prueba de II.1 con "{C,S}".
