# Consecuencias básicas de Ax4 y Ax5 (opción 1)

Resultados básicos e inmediatos de Ax4 y Ax5.

Contexto: opción 1, M(A,B) = mín δ(u^*(A,B)). Ax4 (modular): con m, M = δA + δB − m. Ax5 (dirección): (i) d existe, (ii) con m, d = m, (iii) sin m, M = δA + δB − d + 1. μ = d − ε (ínfimo ideal).

Lean: `lean/Dimz/Ax45.lean` (proyecto completo en `lean/`, copia literal de dimz-inicio más este archivo). `lake build`: 18483 jobs, sin `sorry`. `#print axioms` de los 37 teoremas: solo propext, Classical.choice, Quot.sound (`axiomas-ax45.log`).

No repite lo ya probado (formula_unificada, formula_infimo_ideal, modular_iff_formula, obs8_7_paralelas_fuertes, no_axDireccion, sin_paralelas_de_niveles, corte_profundoO, etc.).

## 1. Ax4 (modular)

| # | Enunciado | Axiomas | Lean |
|---|---|---|---|
| 4.1 | Ley del rombo: con m, M − δA = δB − m | Ax4 | `rombo` |
| 4.2 | Mismo nivel x, con m: M − x = x − m; M = x+1 ⟺ m = x−1 | Ax4 | `mismo_nivel` |
| 4.3 | Ley de cadenas: A u A', con m(A,B) ⇒ existe m(A',B), Δm ≥ 0, ΔM ≥ 0, Δm + ΔM = δA' − δA | Ax2O, Ax4 | `ley_cadenas` |
| 4.4 | Cubrimiento (δA' = δA+1): sube exactamente uno de m, M | Ax2O, Ax4 | `alternativa_cubrimiento` |
| 4.5 | Δm ≤ δA' − δA y ΔM ≤ δA' − δA | Ax2O, Ax4 | `subida_acotada` |
| 4.6 | Ley modular de Dedekind: A u C, m(A,B), m(B,C) ⇒ A↑(B↓C) ≅ (A↑B)↓C | Ax2O, Ax4 | `ley_modular_dedekind` (aux. `MValO_arriba_de_u`, solo Ax2O) |

Necesidad de Ax4: el separador Hexágono × ℤ^(ℕ) de la tarea de independencia (indep/, `tabla_ax4`) cumple todo menos Ax4. El rombo es Ax4 reescrito, así que falla ahí; la ley de Dedekind también falla (A = a₁, C = a₂, B = b₁: A↑(B↓C) = a₁, (A↑B)↓C = a₂; cálculo a mano, sin Lean).

## 2. Dirección común y paralelas sin axiomas

| # | Enunciado | Lean |
|---|---|---|
| 5.0a | ∥ es invariante por ≅ | `paraleloO_cong` |
| 5.0b | Paralelas con m son congruentes (dos paralelas distintas no tienen nada en común debajo) | `paraleloO_con_m` |
| 5.1 | d(A,B) = d(B,A) | `dirSet_comm`, `dComun_comm` |
| 5.2 | A ≅ A' ⇒ d(A,B) = d(A',B) | `dirSet_cong`, `dComun_cong` |
| 5.3 | A u A' ⇒ dirSet(A,B) ⊆ dirSet(A',B); si hay dirección, d(A,B) ≤ d(A',B) | `dirSet_mono`, `dComun_mono` |
| 5.4 | A u B ⇒ d(A,B) = δA | `dComun_de_u` |
| 5.5 | A ∥ B ⟺ δA = δB, hay dirección común y d(A,B) = δA | `paraleloO_iff_dComun` |

## 3. Ax5 (y su combinación con Ax2O, Ax4)

| # | Enunciado | Axiomas | Lean |
|---|---|---|---|
| 5.6 | A ∥ B ⟺ δA = δB = d(A,B) | Ax5(i) | `paraleloO_iff_ax5` |
| 5.7 | d monótona en u | Ax5(i) | `dComun_mono_ax5` |
| 5.8 | Con m, toda pareja de paralelas C u A, D u B está a nivel ≤ m | Ax5(ii) | `paralelas_bajo_m` |
| 5.9 | Sin m, M ≥ máx + 1 | solo Ax2O | `MValO_sin_m` |
| 5.10 | μ monótona en u | Ax5(i),(ii) | `infimoIdeal_mono` |
| 5.11 | Ley de cadenas general (toda pareja): Δμ ≥ 0, ΔM ≥ 0, Δμ + ΔM = δA' − δA | Ax2O, Ax4, Ax5 | `ley_cadenas_general` (aux. `MValO_formula_mu`: M = δA + δB − μ) |
| 5.12 | ΔM ≤ δA' − δA para toda pareja | Ax2O, Ax4, Ax5 | `MValO_lipschitz` |
| 5.13 | Caso mixto (cubrimiento δA' = δA+1, sin m abajo, con m arriba): m(A',B) = d(A,B), M(A',B) = M(A,B). Sin δA' = δA+1 falla (LibreP: A=2, B=3, A'=30, M sube de 2 a 3) | Ax2O, Ax4, Ax5 | `caso_mixto` |
| 5.14 | Cubrimiento, toda pareja: sube exactamente uno de μ, M | Ax2O, Ax4, Ax5 | `alternativa_general` |
| 5.15 | Sin m: d = mín ⟺ M = máx + 1 | Ax5(iii) | `sin_m_fuerte_iff` |
| 5.16 | d(A,B) se alcanza por un par paralelo | Ax5(i) | `dComun_mem_ax5` |
| 5.17 | Si ∥ es transitivo, por un objeto pasa a lo sumo una paralela a D | ninguno | `unicidad_de_transitividad` |

## 4. Contraejemplos (modelo Bloques: Ax1, Ax2O, Ax3O, Ax4 valen; Ax5 falla)

| Qué muestra | Lean |
|---|---|
| ∥ no es transitivo: P₀ ∥ P₁, P₁ ∥ P₂, P₀ ∦ P₂ (P₀ = −e(f,0), P₁ = −e(t,0), P₂ = −e(f,1)) | `Bloques.paralelo_no_transitivo` |
| Dos paralelas distintas a P₁ por el mismo «punto» Pt = −e(f,0) − e(f,1) (falla Playfair) | `Bloques.dos_paralelas_por_un_punto` |
| Sin Ax5(i), d no es monótona: R false u 0, d(R false, R true) = 0, d(0, R true) = −2 | `Bloques.dComun_no_monotona` |
| Sin Ax5(i), 5.6 falla: S false, S true de nivel 0, d = 0 y no paralelas | `Bloques.S_no_paralelas` |

## 5. Paralelismo en LibreP (cumple Ax1, Ax2O, Ax3O, Ax4, Ax5, con parejas sin m)

`lean/Dimz/ModeloLibreP.lean` es copia del archivo de la tarea de la variante de exponentes, cambiando solo `import Dimz.OpcionBase` por `import Dimz.Direccion`: compila con las definiciones originales de dimz-inicio. Archivo nuevo: `lean/Dimz/Ax5LibreP.lean`.

| Qué muestra | Lean |
|---|---|
| Dos paralelas distintas reparten las coordenadas especiales (2s y 3s con el mismo s) | `LibreP.paralelo_distinto` |
| ∥ es transitivo en LibreP | `LibreP.paralelo_transitivo` |
| Unicidad de Playfair en LibreP | `LibreP.paralela_unica` |
| Falla la existencia de Playfair: Pq = 2·5/7² (nivel 0) y la recta 2 (nivel 1): ninguna paralela a 2 pasa por Pq | `LibreP.sin_paralela_por_Pq` |

Conclusión: Ax1–Ax5 no implican la existencia de Playfair. Transitividad y unicidad valen en LibreP y en Afin, así que esos modelos no las refutan.

## Abierto

- ¿Ax5 implica la transitividad de ∥ (y con ella la unicidad de Playfair, por 5.17)? Bloques solo muestra que Ax1–Ax4 no bastan; LibreP y Afin cumplen Ax5 y son transitivos. Conjetura en papel: la geometría de incidencia del plano hiperbólico cumple la aritmética de niveles de Ax4/Ax5 pero no Playfair.
- Cierre hacia abajo de dirSet (z ≤ d ⇒ z ∈ dirSet): vale en Afin y LibreP; sin prueba general.

## Doc

2026-12-18: pestaña «Consecuencias de Ax4 y Ax5» agregada al Doc de la hipótesis (orden Z, sin tocar las demás). El PDF consolidado lo incorpora la tarea del consolidado (dueña de esos archivos).
