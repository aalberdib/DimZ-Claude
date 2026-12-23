# Retrospectiva: resultados oficiales frente a la opción 1

Fecha: 2026-12-16. Resultados oficiales y sus equivalentes con la opción 1.
Fuente oficial: paper «Dimensiones en ℤ» + formalización Lean de dimz-inicio (22 archivos, copia exacta en retro/lean_oficial/). No se tocó el paper, el Doc oficial ni la definición oficial de M.

## Verificación
- Build oficial copiado: 18477 jobs, OK.
- Con retro/lean_nuevo/Dimz/Retro.lean: 18479 jobs, 0 errores, 0 sorry.
- Axiomas.lean: 455 `#print axioms` (23 nuevos). Todos los nuevos dependen solo de propext, Classical.choice, Quot.sound.
- Comparación mecánica §4–§6 contra OrdenAlt: retro/scripts/cmp_oficial_opcion1.py → cmp_salida.txt.

## Leyenda
igual · prueba (cambia la prueba) · enunciado (cambia el enunciado; se da el equivalente) · cae (contraejemplo) · nuevo.

## Resumen de conteos
- §1–§3, Ax1c, Ejemplos: todo igual (no usan M; verificado con grep).
- §4–§6 (mecánico): 76 igual, 10 prueba, 4 enunciado; 4 retiradas que pasan a otra forma (Prop 20a/b, 40a/b).
- Hallazgos de la formalización (Obs65, Ax2Debil, Paralelismo, Negativos, Cociente, modelos, §7): ver tablas.
- Retro.lean: 23 teoremas nuevos (equivalentes y contraejemplos).

## §4 (Def. 14 y Ax2)
| Oficial | Opción 1 | Lean |
|---|---|---|
| Def. 14: M = δA+δB−m, o max+1 | redefinida: M = mín δ(u^*) | MValO, MValO_eq_MSup, MValO_isLeast |
| Oficial ⟺ opción 1 + fórmula | nuevo | ax2_iff_ax2O_formula (Retro), oficial_implica_opcion1 |
| Ax2 | enunciado: Ax2O = cota superior común (C1) + ax2a, ax2b con igualdad | Ax2O; ax2O_iff_simetrico (Retro) |
| Prop 17, 18, 19, m(A,B), Obs 4.1 | igual | prop17a/b, prop18, prop19, mVal_isGreatest |
| le_MVal | enunciado: pide la cota común | MValO_isLeast |
| Obs 4.4, Obs 4.9 | enunciado: bajo Ax2O | obs4_4O, obs4_9O (OrdenAlt) |
| Obs 4.8, 4.10, Prop 21b, 25, ax2_iff_reforzado | prueba | sufijo O en OrdenAlt |
| Prop 20a: sin m, M = max+1 | enunciado: M ≥ max+1, y puede ser estricta | prop20aO, prop20aO_estricta (Bloques: M=2>1) (Retro) |
| Prop 20b: con m, M = δA+δB−m | pasa a axioma: Ax4 modular | ModularO, modular_iff_def14_con_m |
| Obs 4.2 a) | pasa a Ax4 | formula_modularO |
| Obs 4.2 b) | cae | prop20aO_estricta |
| Obs 4.3 | igual (vía cota + MValO_isLeast) | MValO_isLeast |
| Props 21a, 22, 23, 24, 26, 27, 28; Obs 4.6, 4.7 | igual | mismos nombres con sufijo O |

## §5 (flechas ↑ ↓)
| Oficial | Opción 1 | Lean |
|---|---|---|
| ↑, Props 29–39, Obs 5.1, 5.7, 5.8 | igual (texto de prueba idéntico) | sufijo O en OrdenAlt |
| ↓ (flechaAbajo) | prueba | flechaAbajoO |
| Prop 40a | con m: fórmula modular (Ax4) | formula_modularO, prop40aO_cociente (Retro) |
| Prop 40b: sin m, δ(A↑B) = max+1 | enunciado: δ(A⇧B) ≥ max+1 | obs8_7O, prop40bO (Retro) |
| Nota: 28b, 37, 39b | texto idéntico, pero apoyan en lemas con prueba nueva | — |

## Cociente (Clase)
| Oficial | Opción 1 | Lean (Retro) |
|---|---|---|
| ↑ en el cociente, supremo | igual con ⇧ | arribaO, arribaO_isLUB, arribaO_assoc, semilatticeSupO |
| ↓ en el cociente, ínfimo | igual con ⇩ (bajo Ax2OriginalO) | abajoO, abajoO_isGLB |
| Prop 40a/b en el cociente | ver §5 | prop40aO_cociente, prop40bO_cociente |
| Ax3a/b, Prop 37 en el cociente | igual con ⇧/⇩ | ax3aO_cociente, ax3bO_cociente, prop37O_cociente |

## §6 (Ax3)
| Oficial | Opción 1 | Lean |
|---|---|---|
| Ax3, Obs 6.1–6.3, Props 42, 43, 37 | igual | sufijo O |
| Obs 6.6, Props 41a, 41b | prueba | sufijo O |
| Obs 6.5 (vacía en el oficial) | recupera sentido: hay modelo con pares sin m | obs6_5O = consistencia_afin (Retro) |
| ZZ no cumple Ax3 | igual: ZZ no cumple Ax3O | ZZ_opcion1 |

## Obs65 (hallazgo: en el oficial m existe siempre)
| Oficial | Opción 1 | Lean |
|---|---|---|
| delta_arriba_sin_m | enunciado: cota max+1 ≤ δ(A⇧B) | obs8_7O (Retro) |
| paso_sin_m | prueba | paso_sin_mO, nivel_libre_sin_m (Retro) |
| mismo_nivel_sin_m | cae | mismo_nivel_sin_m_falla (Retro) |
| mExiste_siempre | cae | mExiste_siempre_falla, sin_m_niveles_distintos_afin (Retro) |
| abajo_spec_siempre | cae (solo con m) | abajo_specO |
| existeInf_siempre | cae | existeInf_falla_afin (Retro) |

## Ax2Debil, Paralelismo, Negativos
| Oficial | Opción 1 | Lean |
|---|---|---|
| ax2_iff_simetrico (C1 + C2) | enunciado: desaparece C2 (fórmula) | ax2O_iff_simetrico (Retro) |
| ax2_iff_sinFormula | enunciado | ax2O_iff_sinFormula |
| ax3_iff_orden | igual con ⇧/⇩ | ax3O_iff_orden |
| formula_obliga_m | no aplica (no hay fórmula) | — |
| consistencia_paralelismo | ahora con el sistema completo | consistencia_opcion1, sistema_afin |
| formula_siempre | enunciado: fórmula unificada | formula_unificada |
| corte_profundo, pares_corte_profundo | igual en versión O | corte_profundoO, pares_corte_profundoO |
| span_en_ventana, ax3_sale_de_la_ventana | prueba | span_en_ventanaO, ax3_sale_de_la_ventanaO (Retro) |

## Modelos
| Oficial | Opción 1 | Lean |
|---|---|---|
| Libre (Canedo) cumple Ax1–Ax3 | igual, y cumple todo el sistema | consistencia_sistema_opcion1 |
| ZZ falla Ax3 | igual | ZZ_opcion1 |
| ZBool falla Ax2 (Prop 21b) | falla Ax2O (sin cota común) | ZBool_no_ax2O |
| Y falla Ax2 (fórmula) | falla Ax2O | Y_no_ax2O |
| Bloques (paralelas) | cumple Ax1–Ax4, falla Ax5 | Bloques_opcion1, no_axDireccion |
| Afín de dimensión relativa | nuevo: sistema completo con pares sin m | sistema_afin, consistencia_afin |

## §7 (Hilbert): se cita la carpeta hilbert, no se duplica
- sin_nivel_cuatro_imposible: igual (es la Prop 4).
- puntos_con_supremo_alto: ver hilbert/lean/Hilbert/Global.lean (punto_con_supremo).
- no_hilbert_I1: sigue valiendo; «La opción 1 no levanta no_hilbert_I1; el obstáculo es Ax3.a» (hilbert/notas/01_hilbert_opcion1.md). Cubre también I2–I8.

## Lectura
1. La opción 1 no pierde nada de §1–§3 ni del cuerpo de §5–§6: el núcleo es literal.
2. Lo que cambia está concentrado en la Def. 14: Prop 20a/b y 40a/b pasan a una cota (sin m) y al axioma modular Ax4 (con m).
3. Los cinco resultados de Obs65 que decían que m existe siempre caen, y Obs 6.5 deja de ser vacía: es lo que buscaba la hipótesis.
4. §7 no mejora: el obstáculo a I1 es Ax3.a, no la definición de M.
