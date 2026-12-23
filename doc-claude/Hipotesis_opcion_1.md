# Hipótesis opción 1: M por el orden, axiomas y modelos

Dec 16, 2026 · @Andres

Este documento reúne la hipótesis de la opción 1 (M definido por el
orden) como sistema completo. La versión oficial del paper no cambia
mientras no se decida adoptarla.

## Resumen

- **Cambiar M no hace perder los modelos de Canedo.** Todo modelo del
  sistema oficial Ax1 + Ax2 + Ax3 es también modelo del sistema completo
  de la opción 1 (Lean: oficial_implica_opcion1).

- **El sistema completo es consistente.** El modelo de exponentes de
  Canedo (ℚ₊) cumple los cinco axiomas (Lean:
  consistencia_sistema_opcion1), y también la versión con unidades,
  donde ≅ no es la igualdad (Lean: consistencia_sistema_opcion1_dfu).

- **Hay un modelo del sistema completo con paralelas.** El modelo afín
  de dimensión relativa cumple los cinco axiomas y tiene parejas sin m
  (Lean: consistencia_afin). Por eso la opción 1 es estrictamente más
  general que el sistema oficial, que obliga a que m exista siempre.

## 1. Definiciones

Notación del paper: \[z\] es la clase de nivel z; u^*(A,B) = {E : AuE ∧
BuE} son las cotas superiores comunes y u\_*(A,B) = {D : DuA ∧ DuB} las
inferiores; u^*(A,B)z y u*(A,B)\_z son sus partes de nivel z.

- **Def. 14.a (sin cambio).** Si u\_*(A,B) ≠ ∅: m(A,B) = máx
  δ(u\_*(A,B)).

- **Def. 14.b (nueva, opción 1).** M(A,B) = mín δ(u^\*(A,B)). El
  conjunto no es vacío por Ax2.0 y está acotado por debajo por máx{δA,
  δB}.

- **Para comparar, Def. 14.b oficial.** M(A,B) = δA + δB − m(A,B) si
  existe m, y máx{δA, δB} + 1 si no.

- **Flechas.** A ↑ B es un E ∈ \[M(A,B)\] con AuE y BuE; es único salvo
  ≅ y es la menor cota superior común. A ↓ B, cuando existe m, es un D ∈
  \[m(A,B)\] con DuA y DuB, la mayor cota inferior común. Así m/M y ↓/↑
  quedan duales (Lean: dualidad_mM, flechas_duales).

- **Paralelismo.** C ∥ D si δC = δD y, o bien C ≅ D, o bien no existe
  m(C,D) y M(C,D) = δC + 1.

- **Dirección común.** d(A,B) = máx {δC : CuA, DuB, C ∥ D}.

- **Ínfimo ideal.** μ(A,B) = d(A,B) − ε, con ε = 0 si existe m(A,B) y ε
  = 1 si no.

## 2. Sistema de axiomas

- **D0–D2 (estructura, sin cambio).** AtB ⟹ δB = δA + 1; todo A tiene un
  B con AtB y un C con CtA; todo A tiene un B’ de nivel δA + 1 sin AtB’
  y un C’ de nivel δA − 1 sin C’tA.

- **Ax1 (sin cambio).** Si δA = δB, δC = δA + 1, BtC y A ≺ B, entonces
  AtC.

- **Ax2 (opción 1).**

  - Ax2.0: para todo A, B, u^\*(A,B) ≠ ∅.

  - Ax2.a: si existe m(A,B), hay D ∈ \[m(A,B)\] con u\_*(A,B)z =
    u*(D)\_z para todo z ≤ mín{δA, δB}.

  - Ax2.b: hay E ∈ \[M(A,B)\] con u^*(A,B)\_z = u^*(E)\_z para todo z ≥
    máx{δA, δB}.

- **Ax3 (mismo texto, con el nuevo ↑).** Si AuB y δA \< δB:

  - Ax3.a: para todo z \< δB hay C ∈ \[z\] con B ≅ A ↑ C.

  - Ax3.b: para todo w \> δA hay D ∈ \[w\] tal que existe m(B,D) y A ≅ B
    ↓ D.

- **Ax4 (modular, nuevo).** Si existe m(A,B), entonces M(A,B) = δA + δB
  − m(A,B).

- **Ax5 (dirección, nuevo).**

  - \(i\) Para todo A, B hay C ∥ D con CuA y DuB.

  - \(ii\) Si existe m(A,B), d(A,B) = m(A,B).

  - \(iii\) Si no existe m(A,B), M(A,B) = δA + δB − d(A,B) + 1.

- **Teorema (fórmula unificada).** Con Ax2, Ax4 y Ax5: δ(A ↑ B) = δA +
  δB − μ(A,B) para toda pareja (Lean: formula_unificada,
  formula_infimo_ideal).

Relación con la versión oficial: el Ax2 oficial es exactamente el Ax2 de
la opción 1 más la igualdad «M por el orden = M por la fórmula» (Lean:
ax2_iff_sinFormula, ax2O_iff_sinFormula).

## 3. Modelos × axiomas

✓ = probado en Lean; ✗ = refutado en Lean; «exacto» = cálculo exhaustivo
en ventanas finitas; «papel» = prueba en papel sin formalizar; — = no
aplica o no revisado.

| Modelo                                    | Ax1                | Ax2 (op. 1)     | Ax3 (op. 1) | Ax4 modular | Ax5 dirección | Parejas sin m |
|-------------------------------------------|--------------------|-----------------|-------------|-------------|---------------|---------------|
| Exponentes de Canedo, ℚ₊                  | ✓                  | ✓               | ✓           | ✓           | ✓             | no            |
| Exponentes con unidades (DFU, ℤ)          | ✓                  | ✓               | ✓           | ✓           | ✓             | no            |
| ℤ × ℤ                                     | ✓                  | ✓               | ✗           | ✓           | ✓             | no            |
| ZBool (ℤ × {0,1})                         | ✓                  | ✗ (falla Ax2.0) | —           | —           | —             | sí            |
| Y (dos ramas y una cadena aparte)         | —                  | ✗ (falla Ax2.0) | —           | —           | —             | sí            |
| Bloques                                   | ✓                  | ✓               | ✓           | ✓           | ✗             | sí            |
| Ventana (subespacios de dimensión finita) | no es conglomerado | —               | ✗ (Ax3.a)   | ✓           | —             | no            |
| Afín de dimensión relativa                | ✓                  | ✓               | ✓           | ✓           | ✓             | ✓ sí          |

Teoremas de Lean por fila: consistencia_sistema_opcion1,
consistencia_sistema_opcion1_dfu, ZZ_opcion1, ZBool_no_ax2O, Y_no_ax2O,
Bloques_opcion1, Ventana.modular, Ventana.no_ax3a. La Ventana tiene
niveles acotados, así que falla D1: sirve solo como imagen local de ℝⁿ.
El cálculo exacto del modelo afín cubrió todas las parejas de F₂³, F₂⁴,
F₂⁵, F₃³ y F₃⁴ (hasta 47 278 parejas), con 0 fallos. El modelo afín
completo, en dimensión infinita, está probado en Lean: sistema_afin
(cinco axiomas sobre cualquier cuerpo), afin_sin_m (una pareja sin m) y
consistencia_afin (ambas cosas con K = ℚ).

Comparación con la versión oficial: ZBool e Y tampoco cumplen el Ax2
oficial, y ℤ × ℤ tampoco cumple el Ax3 oficial. Ningún modelo que
funcionaba deja de funcionar al cambiar M.

## 4. Qué cambia respecto de la versión oficial

- **Oficial ⟹ opción 1** (Lean): Ax2 ⟹ Ax2 (op. 1) y modular; Ax2 + Ax3
  ⟹ Ax3 (op. 1) y dirección, porque con el sistema oficial m existe
  siempre (Obs. 6.5 refutada, mExiste_siempre).

- **La recíproca falla sin Ax5**: Bloques cumple Ax1, Ax2, Ax3 y modular
  de la opción 1 con parejas sin m, algo que el sistema oficial prohíbe.

- **Con Ax5 también es más general** (Lean): el modelo afín cumple el
  sistema completo y tiene parejas sin m, algo que el sistema oficial
  prohíbe.

## 5. El modelo afín: retículo de subespacios conmensurables

El modelo afín cumple los cinco axiomas de la opción 1 y además tiene
paralelas. Sus niveles cubren todos los enteros, negativos incluidos,
sin cota en ningún sentido.

### Construcción paso a paso

1.  **Espacio.** V = ℤ →₀ K: sucesiones indexadas por los enteros, con
    valores en un cuerpo K y solo un número finito de coordenadas no
    nulas. e_i es la sucesión con 1 en la posición i y 0 en las demás.

2.  **Colas.** S n es el subespacio generado por los e_i con i \< n.
    Cada cola tiene dimensión infinita, y crecen de una en una: … ⊂
    S(−1) ⊂ S(0) ⊂ S(1) ⊂ …

3.  **Subespacios conmensurables.** W es conmensurable si está
    encajonado entre dos colas: S a ⊆ W ⊆ S b con a ≤ b. Entre S a y S b
    hay solo b − a dimensiones, así que W difiere de una cola en una
    cantidad finita.

4.  **Dimensión relativa.** δ(W) = dim(W ∩ ⟨e_a, …, e\_{b−1}⟩) + a,
    usando cualquier ventana \[a, b) que encajone a W. El valor no
    depende de la ventana elegida (Lean: dimRel_eq). En particular
    δ(S n) = n (Lean: dimRel_S).

5.  **Hiperplano H y carta afín.** H = {f : f(0) = 0}. El modelo toma
    solo los conmensurables que no están dentro de H, es decir, que
    tienen algún vector con coordenada 0 no nula. Es lo mismo que en
    geometría proyectiva: quitar un hiperplano deja un espacio afín, y
    con él aparecen las paralelas.

6.  **Relaciones.** u es la inclusión; A ↑ B es la suma A + B, que sigue
    fuera de H; AtB significa A ⊆ B con δB = δA + 1. La congruencia ≅
    resulta ser la igualdad (Lean: cong_iff), así que el cociente no
    añade nada.

### Por qué aparecen las paralelas

La intersección A ∩ B de dos objetos puede caer dentro de H. Entonces
ninguna cota inferior común es objeto del modelo y m(A, B) no existe. La
intersección conserva su dimensión relativa, y esa es justamente el
ínfimo ideal: μ(A, B) = δ(A ∩ B). La fórmula de Grassmann δ(A + B) =
δA + δB − δ(A ∩ B) vale siempre (Lean: dimRel_modular), y da la fórmula
unificada del §2.

### Ejemplo de dos paralelas (Lean: afin_sin_m)

| Objeto | Subespacio           | δ     |
|--------|----------------------|-------|
| A      | S 1 = ⟨e_i : i \< 1⟩ | 1     |
| B      | S 0 + ⟨e₀ + e₁⟩      | 1     |
| A ∩ B  | S 0, dentro de H     | 0 = μ |
| A ↑ B  | S 2                  | 2 = M |

Como A ∩ B está dentro de H, m(A, B) no existe. La dirección común es
d(A, B) = 1 y M = δA + δB − d + 1 = 2 = δA + 1, así que A ∥ B: son
paralelas fuertes, como dos rectas paralelas del plano afín.

### Puente general

Toda red graduada (un orden con supremos y un grado δ que avanza de uno
en uno, sin topes) da un conglomerado con Ax1 y Ax3 (Lean: RedGraduada).
Si además tiene un ínfimo ideal μ con ley modular, cumple el sistema
completo (Lean: RedAfin, sistema_opcion1). El modelo afín es una red de
este tipo, y lo será cualquier otro modelo que se construya con la misma
forma.

Una corrección a la nota 18: allí se afirmó que todo subespacio
conmensurable contiene una cola. En ℤ →₀ K eso es falso; por ejemplo, el
núcleo de f ↦ Σ\_{i\<0} f(i) dentro de S 0 no contiene ninguna cola. Por
eso el modelo exige el encajonamiento S a ⊆ W ⊆ S b.

## 6. Qué falta

1.  La consistencia del sistema completo está cerrada en Lean con el
    modelo de Canedo.

2.  La consistencia del sistema completo con paralelas está cerrada en
    Lean con el modelo afín.

3.  Falta decidir si la opción 1 reemplaza a la Def. 14.b oficial. Si se
    adopta, hay que reescribir las pruebas de §4–§8 del paper según la
    nota 16 (Prop. 20, Obs. 4.2.b, Prop. 40 y Obs. 8.7 caen; otras diez
    cambian solo la prueba).

## 7. Archivos

Carpeta dimz/lean: OrdenAlt.lean, Opcion1.lean, Direccion.lean,
Negativos.lean, SistemaOpcion1.lean, RedGraduada.lean y ModeloAfin.lean.
La compilación terminó con 18 477 trabajos, 0 errores y 0 sorry; los 432
\#print axioms usan solo propext, Classical.choice y Quot.sound. Notas
en dimz/notas/16, 17, 18 y 19.

# Retrospectiva: oficial vs opción 1

Cada resultado numerado del paper «Dimensiones en ℤ» y cada hallazgo de
su formalización Lean, clasificado bajo la opción 1 (M(A,B) = mín
δ(u^\*(A,B))), con el teorema Lean que lo respalda. El paper, su Doc y
la definición oficial de M no cambian. Fecha: 2026-12-16.

## Resumen

- **§1–§3, Ax1c, Ejemplos:** todo igual, porque no usan M.

- **§4–§6 (comparación mecánica con OrdenAlt):** 76 iguales, 10 con
  prueba nueva, 4 con enunciado nuevo, y 4 que pasan a otra forma (Props
  20a/b y 40a/b).

- **Hallazgos de la formalización:** los cinco resultados que decían que
  m existe siempre caen bajo la opción 1, y la Obs 6.5 deja de ser
  vacía.

- **Lean:** 23 teoremas nuevos en Retro.lean; build completo de 18479
  jobs sin errores ni sorry; 455 \#print axioms, los nuevos solo con
  propext, Classical.choice y Quot.sound.

## Lectura

1.  La opción 1 conserva literalmente el núcleo: §1–§3 y casi todo
    §5–§6.

2.  Lo que cambia se concentra en la Def. 14. Sin m, la igualdad M =
    max+1 pasa a la cota M ≥ max+1, que puede ser estricta. Con m, la
    fórmula M = δA+δB−m pasa a ser el axioma modular Ax4.

3.  Lo que el oficial obligaba (m existe siempre) cae, y aparecen
    modelos del sistema completo con parejas sin m. Esto es lo que
    buscaba la hipótesis.

4.  §7 no mejora: no_hilbert_I1 sigue valiendo, porque el obstáculo es
    Ax3.a y no la definición de M.

Leyenda: **igual** · **prueba** (cambia la prueba) · **enunciado**
(cambia el enunciado; se da el equivalente) · **cae** (contraejemplo) ·
**nuevo**.

## §4: Def. 14 y Ax2

| Oficial                                         | Opción 1                                                         | Lean                                                       |
|-------------------------------------------------|------------------------------------------------------------------|------------------------------------------------------------|
| Def. 14: M = δA+δB−m, o max+1                   | redefinida: M = mín δ(u^\*)                                      | MValO, MValO_eq_MSup, MValO_isLeast                        |
| Oficial ⟺ opción 1 + fórmula                    | nuevo                                                            | ax2_iff_ax2O_formula (Retro), oficial_implica_opcion1      |
| Ax2                                             | enunciado: Ax2O = cota superior común + ax2a y ax2b con igualdad | Ax2O, ax2O_iff_simetrico (Retro)                           |
| Props 17, 18, 19; m(A,B); Obs 4.1               | igual                                                            | prop17a/b, prop18, prop19, mVal_isGreatest                 |
| le_MVal                                         | enunciado: pide la cota común                                    | MValO_isLeast                                              |
| Obs 4.4, Obs 4.9                                | enunciado: bajo Ax2O                                             | obs4_4O, obs4_9O                                           |
| Obs 4.8, 4.10; Props 21b, 25; ax2_iff_reforzado | prueba                                                           | versiones O en OrdenAlt                                    |
| Prop 20a: sin m, M = max+1                      | enunciado: M ≥ max+1, a veces estricta                           | prop20aO; prop20aO_estricta en Bloques, M = 2 \> 1 (Retro) |
| Prop 20b: con m, M = δA+δB−m                    | pasa a axioma (Ax4 modular)                                      | ModularO, modular_iff_def14_con_m                          |
| Obs 4.2 a)                                      | pasa a Ax4                                                       | formula_modularO                                           |
| Obs 4.2 b)                                      | cae                                                              | prop20aO_estricta (Retro)                                  |
| Obs 4.3                                         | igual, vía la cota común                                         | MValO_isLeast                                              |
| Props 21a, 22–24, 26–28; Obs 4.6, 4.7           | igual                                                            | versiones O en OrdenAlt                                    |

## §5: flechas

| Oficial                           | Opción 1                                                 | Lean                                        |
|-----------------------------------|----------------------------------------------------------|---------------------------------------------|
| ↑; Props 29–39; Obs 5.1, 5.7, 5.8 | igual (texto de prueba idéntico)                         | versiones O en OrdenAlt                     |
| ↓                                 | prueba                                                   | flechaAbajoO, abajo_specO                   |
| Prop 40a                          | con m: fórmula modular                                   | formula_modularO, prop40aO_cociente (Retro) |
| Prop 40b: sin m, δ(A↑B) = max+1   | enunciado: δ(A⇧B) ≥ max+1                                | obs8_7O, prop40bO (Retro)                   |
| Props 28b, 37, 39b                | texto idéntico, pero se apoyan en lemas con prueba nueva | —                                           |

## Cociente

| Oficial                         | Opción 1                       | Lean (Retro)                                           |
|---------------------------------|--------------------------------|--------------------------------------------------------|
| ↑ en el cociente es supremo     | igual con ⇧                    | arribaO, arribaO_isLUB, arribaO_assoc, semilatticeSupO |
| ↓ en el cociente es ínfimo      | igual con ⇩, bajo Ax2OriginalO | abajoO, abajoO_isGLB                                   |
| Props 40a/b en el cociente      | como en §5                     | prop40aO_cociente, prop40bO_cociente                   |
| Ax3a/b y Prop 37 en el cociente | igual con ⇧/⇩                  | ax3aO_cociente, ax3bO_cociente, prop37O_cociente       |

## §6: Ax3

| Oficial                            | Opción 1                                       | Lean                                |
|------------------------------------|------------------------------------------------|-------------------------------------|
| Ax3; Obs 6.1–6.3; Props 37, 42, 43 | igual                                          | versiones O                         |
| Obs 6.6; Props 41a, 41b            | prueba                                         | versiones O                         |
| Obs 6.5 (vacía en el oficial)      | recupera sentido: hay modelo con parejas sin m | obs6_5O = consistencia_afin (Retro) |
| ZZ no cumple Ax3                   | igual: no cumple Ax3O                          | ZZ_opcion1                          |

## Hallazgo oficial: m existe siempre (Obs65)

| Oficial            | Opción 1                  | Lean                                                        |
|--------------------|---------------------------|-------------------------------------------------------------|
| delta_arriba_sin_m | enunciado: max+1 ≤ δ(A⇧B) | obs8_7O (Retro)                                             |
| paso_sin_m         | prueba                    | paso_sin_mO, nivel_libre_sin_m (Retro)                      |
| mismo_nivel_sin_m  | cae                       | mismo_nivel_sin_m_falla (Retro)                             |
| mExiste_siempre    | cae                       | mExiste_siempre_falla, sin_m_niveles_distintos_afin (Retro) |
| abajo_spec_siempre | cae; vale solo con m      | abajo_specO                                                 |
| existeInf_siempre  | cae                       | existeInf_falla_afin (Retro)                                |

## Ax2 débil, paralelismo y negativos

| Oficial                                 | Opción 1                                         | Lean                                              |
|-----------------------------------------|--------------------------------------------------|---------------------------------------------------|
| ax2_iff_simetrico (cota + fórmula)      | enunciado: desaparece la condición de la fórmula | ax2O_iff_simetrico (Retro)                        |
| ax2_iff_sinFormula                      | enunciado                                        | ax2O_iff_sinFormula                               |
| ax3_iff_orden                           | igual con ⇧/⇩                                    | ax3O_iff_orden                                    |
| formula_obliga_m                        | no aplica: no hay fórmula                        | —                                                 |
| consistencia_paralelismo                | ahora con el sistema completo                    | consistencia_opcion1, sistema_afin                |
| formula_siempre                         | enunciado: fórmula unificada                     | formula_unificada                                 |
| corte_profundo, pares_corte_profundo    | igual en versión O                               | corte_profundoO, pares_corte_profundoO            |
| span_en_ventana, ax3_sale_de_la_ventana | prueba                                           | span_en_ventanaO, ax3_sale_de_la_ventanaO (Retro) |

## Modelos

| Oficial                       | Opción 1                                  | Lean                            |
|-------------------------------|-------------------------------------------|---------------------------------|
| Libre (Canedo) cumple Ax1–Ax3 | igual, y cumple todo el sistema           | consistencia_sistema_opcion1    |
| ZZ falla Ax3                  | igual                                     | ZZ_opcion1                      |
| ZBool falla Ax2 (Prop 21b)    | falla Ax2O: no hay cota común             | ZBool_no_ax2O                   |
| Y falla Ax2 (fórmula)         | falla Ax2O                                | Y_no_ax2O                       |
| Bloques (paralelas)           | cumple Ax1–Ax4, falla Ax5                 | Bloques_opcion1, no_axDireccion |
| Afín de dimensión relativa    | nuevo: sistema completo con parejas sin m | sistema_afin, consistencia_afin |

## §7: Hilbert

Se cita el trabajo de la tarea de Hilbert, sin duplicarlo.

- **sin_nivel_cuatro_imposible:** igual (es la Prop 4).

- **puntos_con_supremo_alto:** su equivalente es punto_con_supremo, en
  hilbert/lean/Hilbert/Global.lean.

- **no_hilbert_I1:** sigue valiendo; la opción 1 no lo levanta porque el
  obstáculo es Ax3.a (hilbert/notas/01_hilbert_opcion1.md, que cubre
  también I2–I8).

## Archivos

- Tabla y notas: hipotesis-op1/retro/notas/retrospectiva.md

- Lean nuevo: hipotesis-op1/retro/lean_nuevo/Dimz/Retro.lean, con
  Axiomas.lean y los registros de build y axiomas

- Copia exacta del Lean oficial: hipotesis-op1/retro/lean_oficial/

- Comparación mecánica:
  hipotesis-op1/retro/scripts/cmp_oficial_opcion1.py y cmp_salida.txt

# Modelo LibreP: el sistema de la opción 1 con paralelas

> Nota de vocabulario (20 de diciembre): en esta pestaña «paralelas»
> significa no secantes (≍). Las paralelas se definen ahora por la
> dirección común; en LibreP las dos nociones coinciden. Ver [Paralelas
> por dirección y Playfair](#_Ref000000001).

## Resultado

El sistema completo de la opción 1 (D0–D2, Ax1, Ax2 opción 1, Ax3 con el
nuevo ↑, Ax4 modular y Ax5 de dirección) tiene un modelo con parejas sin
m. Esto cierra el punto abierto «modelo del sistema completo con parejas
sin m».

Teorema Lean consistencia_sistema_opcion1_con_paralelas:

Ax1 LibreP ∧ Ax2O LibreP ∧ Ax3O LibreP ∧ ModularO LibreP ∧ AxDireccion
LibreP ∧ ∃ A B, ¬ mExiste A B

- Sin sorry; lake build completo con 18445 jobs.

- \#print axioms: propext, Classical.choice, Quot.sound (los estándar de
  Lean y Mathlib).

- Archivo: hipotesis-op1/lean/Dimz/ModeloLibreP.lean. La base es una
  copia de las definiciones de dimz-inicio (Secciones 1–4, OrdenAlt,
  Opcion1, Direccion) con los mismos enunciados.

## El modelo

Objetos: vectores de exponentes v con soporte finito y valores en ℤ,
tales que las dos coordenadas especiales v(0) y v(1) valen 0 o 1 y no
las dos 0. Las demás coordenadas son libres en ℤ.

En ℚ₊: los números 2^a · 3^b · s con a, b ∈ {0, 1}, no ambos 0, y s
coprimo con 6. Es decir, los de la forma 2s, 3s o 6s.

- δ(v) = suma de las coordenadas (el grado).

- t(A, B) cuando B se obtiene de A sumando 1 a una coordenada.

- u es el orden coordenada a coordenada, y ≅ es la igualdad.

- m(A, B) existe si y solo si A ⊓ B es objeto; entonces m(A, B) = δ(A ⊓
  B).

- M(A, B) = δ(A ⊔ B) siempre (el mínimo común múltiplo).

- A ⇧ C = A ⊔ C, y B ⇩ D = B ⊓ D cuando existe m.

## Las paralelas

Las parejas sin m son exactamente las que reparten las coordenadas
especiales: una tiene (1, 0) y la otra (0, 1). Su ínfimo Z = A ⊓ B tiene
(0, 0), así que no es objeto.

La dirección común es d(A, B) = δ(Z) + 1, y la realiza el par paralelo C
= Z + (coordenadas especiales de A), D = Z + (las de B). Con eso M(A, B)
= δA + δB − d(A, B) + 1, que es Ax5(iii).

Ejemplo: 2 y 3. Los dos están en el nivel 1, no tienen m, M(2, 3) = δ(6)
= 2 y d(2, 3) = 1 (son paralelas entre sí). Teorema P2_P3_datos.

## Por qué fallaban los intentos anteriores

- Libre (Canedo, ℚ₊ completo): toda pareja tiene m, así que no hay
  paralelas.

- Bloques: deja parejas sin m sin ningún par paralelo debajo; el
  conjunto de direcciones queda vacío y falla Ax5(i).

- Quitar un conjunto hacia abajo sin acotar las coordenadas especiales
  falla Ax5 por el mismo motivo.

- Lo que hace funcionar a LibreP es la «caja» {0, 1}² sin el (0, 0): el
  hueco es un solo punto, y siempre queda un par paralelo justo encima
  del ínfimo que falta.

Pruebas en ventanas finitas antes de Lean: con 2 coordenadas libres, 27
objetos y 81 parejas sin m; con 3, 81 objetos y 729 parejas sin m;
ningún fallo de los axiomas.

## Relación con otros resultados del canal

El modelo afín de dimensión relativa sigue siendo un segundo modelo
interesante, pero ya no hace falta para la consistencia. En LibreP la
existencia de Playfair falla, mientras que la transitividad y la
unicidad de las paralelas se cumplen (resultado de la tarea de Ax4 y
Ax5).

# Independencia de los axiomas de la opción 1

Resultado (17 de diciembre de 2026): el sistema **mínimo e
independiente** de la opción 1 es **Ax1, Ax2.b, Ax3.a, Ax3.b, Ax4 y
Ax5.i**, sobre D0–D2. Los demás subaxiomas se deducen de estos. Todo
está probado en Lean, sin sorry y solo con los axiomas estándar
(propext, Classical.choice, Quot.sound); compilación completa de 18463
jobs. La definición oficial de M no cambia.

## Convención

1.  D0–D2 son parte de la estructura en las tablas de arriba. Su
    independencia se estudia aparte, sobre una preestructura (δ, t) sin
    condiciones: ver «Independencia de D0, D1 y D2».

2.  Ax3 del Doc usa A ⇧ C y B ⇩ D, que necesitan Ax2. Para hablar de Ax3
    cuando Ax2 falla se usa su **forma de orden**: Ax3.a dice que existe
    C de nivel z, con C u B, tal que toda cota superior común de A y C
    está sobre B; Ax3.b es la dual. Con Ax2, cada mitad equivale a la
    del Doc (ax3Oa_iff, ax3Ob_iff).

3.  Ax5 se parte en tres: **Ax5.i** (sin m hay un par paralelo debajo,
    es decir, d está definido), **Ax5.ii** (con m, d = m) y **Ax5.iii**
    (sin m, M = δA + δB − d + 1).

4.  Un axioma es **independiente** si hay un modelo que cumple todos los
    demás y falla ese; es **dependiente** si se deduce de los otros.

## Dependencias

| Axioma                      | Se deduce de                 | Teorema en Lean      |
|-----------------------------|------------------------------|----------------------|
| Ax2.0 (cota superior común) | Ax2.b                        | ax2b_cota            |
| Ax2.a (ínfimo cuando hay m) | Ax2.b para todas las parejas | ax2b_ax2a            |
| Ax2 completo                | Ax2.b                        | ax2O_iff_ax2b        |
| Ax5.ii                      | Ax2 + Ax4                    | ax5ii_de             |
| Ax5.iii                     | Ax2 + Ax4                    | ax5iii_de            |
| Ax5 completo ⟺ Ax5.i        | bajo Ax2 + Ax4               | axDireccion_iff_ax5i |

## Modelos que fallan un solo axioma

| Falla solo | Modelo                                                   | Teorema en Lean    |
|------------|----------------------------------------------------------|--------------------|
| Ax1        | ℤ^(ℕ) con una copia del 0 que solo está totalmente en e₀ | tabla_ax1          |
| Ax2.b      | Corbata × ℤ^(ℕ)                                          | tabla_ax2b         |
| Ax3.a      | ℤ^(ℕ) con las coordenadas desde la 2 en adelante ≥ 0     | tabla_ax3a         |
| Ax3.b      | ℤ^(ℕ) con las coordenadas desde la 2 en adelante ≤ 0     | tabla_ax3b         |
| Ax4        | Hexágono × ℤ^(ℕ)                                         | tabla_ax4          |
| Ax5.i      | Gancho × ℤ^(ℕ)                                           | tabla_ax5i         |
| ninguno    | ℤ^(ℕ) (= ℚ₊ por divisibilidad)                           | tabla_consistencia |

En el separador de Ax2.b siguen valiendo Ax1, Ax2.0, Ax3 en forma de
orden, Ax4 y Ax5.

## Cómo están hechos los modelos

- **Marco común.** Un orden parcial graduado (rango r, intervalos
  saturados, sin máximo ni mínimo y con una condición de separación) es
  un modelo con t = “cubre a” y δ = r. En él ≅ es la igualdad, así que
  vale Ax1, y u es el mismo orden; Ax2, Ax3, Ax4 y Ax5 pasan a ser
  propiedades de supremos, ínfimos y ley modular.

- **Productos Q × ℤ^(ℕ).** Q es un orden finito graduado y el orden es
  por coordenadas; el factor ℤ^(ℕ) (vectores enteros con soporte finito)
  da D1, D2 y Ax3. Las propiedades de cada Q se comprueban por cálculo.

- **Corbata:** 0 \< a, b \< c, d \< 1. La pareja a, b tiene dos cotas
  mínimas, c y d, y ningún supremo.

- **Hexágono:** 0 \< a₁ \< a₂ \< 1 y 0 \< b₁ \< b₂ \< 1. Para a₁ y b₁, M
  = 3 y m = 0, pero δa₁ + δb₁ − m = 2: falla la ley modular.

- **Gancho:** 0 \< x \< T e y \< T. La pareja 0, y no tiene cota
  inferior común ni par paralelo debajo.

- **Cajas.** Con A = 0, B = e₀ + e₁ y z = 0, en la caja ≥ 0 no existe el
  C que pide Ax3.a (haría falta e₀ + e₁ − 2e₂). La caja ≤ 0 es el caso
  dual para Ax3.b.

- **Duplicado.** A ℤ^(ℕ) se le agrega una copia 0′ del 0, con los mismos
  elementos debajo, que solo está totalmente en e₀. Entonces 0′ ≅ 0 y 0
  t e₁, pero no 0′ t e₁: falla Ax1. La proyección que manda 0′ a 0
  conserva δ y u, y un teorema general de transferencia lleva Ax2, Ax3,
  Ax4 y Ax5 al duplicado.

## Observaciones

- El axioma 2 podría enunciarse solo como Ax2.b, y el axioma de
  dirección solo como Ax5.i; las demás partes pasan a ser proposiciones.

- Los modelos anteriores (Bloques, ZZ, ZBool, Y, Ventana) no se
  volvieron a verificar: la tabla nueva no los necesita.

- La independencia de D0–D2 está resuelta en la sección siguiente: solo
  D0 es independiente.

Archivos: hipotesis-op1/indep/lean/Dimz/Indep/Tabla.lean (resumen y
\#print axioms) y hipotesis-op1/indep/notas/01-independencia-axiomas.md.

## Independencia de D0, D1 y D2

Resultado (18 de diciembre de 2026): de las tres, **solo D0 es
independiente**, y solo como convención sobre t. Dentro del sistema
mínimo, D1 y D2 se deducen una de la otra, y juntas equivalen a **D★:
existen dos objetos de nivel distinto**. Para tratarlas como hipótesis
se usa una preestructura (δ, t) sin condiciones, con las mismas
definiciones que el consolidado (pre_minimo_iff). Todo está en Lean, sin
sorry y con los axiomas estándar.

| Enunciado      | Resultado                                                                        | Teorema en Lean                        |
|----------------|----------------------------------------------------------------------------------|----------------------------------------|
| D0             | independiente: falla al agregar a t los pares de niveles no consecutivos         | sepD0_canedo, sepD0_libreP, sepD0_linR |
| D1             | se deduce de D2 + Ax1 + Ax2.b + Ax5.i                                            | Pre.d1_de_d2                           |
| D2             | se deduce de D1 + Ax3.a + Ax3.b                                                  | Pre.d2_de_d1                           |
| D1 y D2 juntas | equivalen a D★                                                                   | Pre.d12_iff, Pre.sistemas_equiv        |
| D★             | independiente: falla solo con un único nivel d (cualquier d ∈ ℤ, por ejemplo −3) | Pre.un_nivel, Pre.sep_d12              |

Ninguna prueba usa D0 ni supone signo en los niveles. Los separadores de
D0 (ℤ^(ℕ) = ℚ₊, LibreP con paralelas y Lin ℝ) ocupan todos los niveles
enteros, negativos incluidos.

- **D0.** Ninguna noción del sistema mira t fuera de niveles
  consecutivos: ≺ y ≅ miran el nivel δA − 1, las cadenas de u cumplen
  δ(Dᵢ) = i y Ax1 usa δC = δA + 1. Por eso, agregar a t todos los pares
  con δB ≠ δA + 1 falla D0 y deja iguales δ, u, ≅, Ax1–Ax5, D1 y D2.
  Recortar t a niveles consecutivos da D0 sin cambiar nada más
  (Pre.normalizar).

- **D2 desde D1.** D1 dos veces da A t A₁ t B. Ax3.a con z = δA + 1 da C
  tal que B es la menor cota superior de A y C. Si fuera A t C, C sería
  cota superior común y δB ≤ δC, absurdo. Abajo es el caso dual con
  Ax3.b.

- **D1 arriba, desde Ax1 y Ax2.b.** Si hay un objeto de nivel mayor que
  δA, Ax2.b da E con A u E y δE \> δA. La cadena empieza en D ≅ A con D
  t D′; como A ≺ D, Ax1 da A t D′.

- **D1 abajo, desde Ax5.i.** Si nada estuviera totalmente en A, todo C u
  A sería del nivel de A. Con Y de nivel menor, A e Y no tienen m, y
  Ax5.i pide un par paralelo de un mismo nivel bajo ambos: imposible.

- **Todos los niveles.** Con dos niveles distintos, Ax2.b da P u E con
  δP \< δE. Ax3.a da objetos en todo nivel menor que δE y Ax3.b en todo
  nivel mayor que δP.

- **Un solo nivel.** Si todo está en el nivel d, ≅ y u relacionan todo,
  M = m = d y Ax3 es vacío: vale el sistema mínimo y fallan D1, D2 y D★.
  Tener un solo nivel es justamente la falla de D★, así que ese
  separador no puede tener otros niveles.

Propuesta, no aplicada: reemplazar D1 y D2 por D★ en el sistema mínimo.
reemplazo prueba que D0 + D★ + sistema mínimo da una estructura de
conglomerado que cumple el sistema mínimo oficial.

Archivos: hipotesis-op1/indep-d/lean/IndepD/Tabla.lean y
hipotesis-op1/indep-d/notas/01-independencia-D0-D2.md.

# Consecuencias básicas de Ax4 y Ax5

> Nota de vocabulario (20 de diciembre): en esta pestaña «paralelas» (∥)
> significa no secantes (≍). Con las paralelas definidas por la
> dirección común, la transitividad y la unicidad de Playfair son
> teoremas del sistema mínimo; la transitividad de ≍ no se decide (falla
> en DosH K). Ver [Paralelas por dirección y Playfair](#_Ref000000001).

Resultados básicos e inmediatos del axioma modular (Ax4) y del axioma de
dirección (Ax5) en el sistema de la opción 1, con M(A,B) = mín
δ(u\*(A,B)). Cada resultado indica los axiomas que usa y el teorema de
Lean que lo prueba, o el modelo que da el contraejemplo.

**Notación.** Ax4: si existe m(A,B), M(A,B) = δA + δB − m(A,B). Ax5: (i)
toda pareja tiene dirección común; (ii) con m, d(A,B) = m(A,B); (iii)
sin m, M(A,B) = δA + δB − d(A,B) + 1. C ∥ D significa δC = δD y, o bien
C ≅ D, o bien no hay m(C,D) y M(C,D) = δC + 1. d(A,B) es el mayor nivel
de un par C ∥ D con C u A y D u B. μ(A,B) = d(A,B) − ε, con ε = 0 si hay
m y ε = 1 si no (ínfimo ideal). Δ indica la diferencia entre A’ y A
cuando A u A’.

**Verificación.** 37 teoremas en Lean 4 con Mathlib (archivos Ax45.lean
y Ax5LibreP.lean), sin sorry, sobre las definiciones originales del
proyecto; compilación completa de 18483 pasos; solo usan los axiomas
estándar propext, Classical.choice y Quot.sound. No se repiten
resultados ya probados, como la fórmula unificada, la del ínfimo ideal o
la independencia de Ax5 en Bloques.

## 1. Consecuencias del axioma modular (Ax4)

| \#  | Enunciado                                                                                        | Axiomas   | Lean                    |
|-----|--------------------------------------------------------------------------------------------------|-----------|-------------------------|
| 4.1 | Ley del rombo: si existe m(A,B), M(A,B) − δA = δB − m(A,B).                                      | Ax4       | rombo                   |
| 4.2 | Mismo nivel: si δA = δB = x y existe m, M − x = x − m; en particular M = x + 1 ⟺ m = x − 1.      | Ax4       | mismo_nivel             |
| 4.3 | Ley de cadenas: si A u A’ y existe m(A,B), existe m(A’,B), Δm ≥ 0, ΔM ≥ 0 y Δm + ΔM = δA’ − δA.  | Ax2O, Ax4 | ley_cadenas             |
| 4.4 | Cubrimiento: si además δA’ = δA + 1, sube exactamente uno de m(·,B) y M(·,B), en un nivel.       | Ax2O, Ax4 | alternativa_cubrimiento |
| 4.5 | Subida acotada: Δm ≤ δA’ − δA y ΔM ≤ δA’ − δA.                                                   | Ax2O, Ax4 | subida_acotada          |
| 4.6 | Ley modular de Dedekind: si A u C y existen m(A,B) y m(B,C), entonces A ↑ (B ↓ C) ≅ (A ↑ B) ↓ C. | Ax2O, Ax4 | ley_modular_dedekind    |

Para 4.6 se usa el lema auxiliar MValO_arriba_de_u (solo Ax2O): si A u
C, M(A ↑ B, C) = M(B,C).

**Necesidad de Ax4.** La ley del rombo es Ax4 reescrito, así que falla
en el separador Hexágono × ℤ^(ℕ) de la pestaña «Independencia de los
axiomas», que cumple todo menos Ax4 (allí M(a₁,b₁) = 3 y m(a₁,b₁) = 0
con δa₁ = δb₁ = 1). La ley de Dedekind también falla en ese modelo: con
A = a₁, C = a₂ y B = b₁ queda A ↑ (B ↓ C) = a₁, pero (A ↑ B) ↓ C = a₂
(cálculo a mano, sin Lean).

## 2. Dirección común y paralelas: hechos sin axiomas

Valen en cualquier estructura de conglomerado.

| \#   | Enunciado                                                                                              | Lean                      |
|------|--------------------------------------------------------------------------------------------------------|---------------------------|
| 5.0a | ∥ es invariante por ≅: si C ≅ C’, D ≅ D’ y C ∥ D, entonces C’ ∥ D’.                                    | paraleloO_cong            |
| 5.0b | Dos paralelas con m son congruentes: dos paralelas distintas no tienen ningún objeto debajo en común.  | paraleloO_con_m           |
| 5.1  | Simetría: d(A,B) = d(B,A).                                                                             | dirSet_comm, dComun_comm  |
| 5.2  | Invariancia: si A ≅ A’, d(A,B) = d(A’,B).                                                              | dirSet_cong, dComun_cong  |
| 5.3  | Si A u A’, las direcciones comunes de (A,B) lo son de (A’,B); si (A,B) tiene alguna, d(A,B) ≤ d(A’,B). | dirSet_mono, dComun_mono  |
| 5.4  | Parejas comparables: si A u B, d(A,B) = δA.                                                            | dComun_de_u               |
| 5.5  | Caracterización: A ∥ B ⟺ δA = δB, la pareja tiene dirección común y d(A,B) = δA.                       | paraleloO_iff_dComun      |
| 5.17 | Si ∥ es transitivo, por un objeto P pasa a lo sumo una paralela a D (unicidad de Playfair, salvo ≅).   | unicidad_de_transitividad |

## 3. Consecuencias del axioma de dirección (Ax5)

| \#   | Enunciado                                                                                                                                                                                                         | Axiomas        | Lean                |
|------|-------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------|----------------|---------------------|
| 5.6  | A ∥ B ⟺ δA = δB = d(A,B).                                                                                                                                                                                         | Ax5(i)         | paraleloO_iff_ax5   |
| 5.7  | d es monótona: si A u A’, d(A,B) ≤ d(A’,B).                                                                                                                                                                       | Ax5(i)         | dComun_mono_ax5     |
| 5.8  | Si existe m(A,B), toda pareja de paralelas C u A, D u B está a nivel ≤ m(A,B).                                                                                                                                    | Ax5(ii)        | paralelas_bajo_m    |
| 5.9  | Sin m, la unión sube sobre el mayor: M(A,B) ≥ máx{δA, δB} + 1.                                                                                                                                                    | solo Ax2O      | MValO_sin_m         |
| 5.10 | μ es monótona: si A u A’, μ(A,B) ≤ μ(A’,B).                                                                                                                                                                       | Ax5(i), (ii)   | infimoIdeal_mono    |
| 5.11 | Ley de cadenas general (toda pareja, con o sin m): si A u A’, Δμ ≥ 0, ΔM ≥ 0 y Δμ + ΔM = δA’ − δA. Generaliza 4.3.                                                                                                | Ax2O, Ax4, Ax5 | ley_cadenas_general |
| 5.12 | M crece a lo sumo como el nivel: si A u A’, ΔM ≤ δA’ − δA.                                                                                                                                                        | Ax2O, Ax4, Ax5 | MValO_lipschitz     |
| 5.13 | Caso mixto: si A u A’ con δA’ = δA + 1, (A,B) sin m y (A’,B) con m, entonces m(A’,B) = d(A,B) y M(A’,B) = M(A,B). La hipótesis δA’ = δA + 1 es necesaria: en LibreP, con A = 2, B = 3 y A’ = 30, M sube de 2 a 3. | Ax2O, Ax4, Ax5 | caso_mixto          |
| 5.14 | Cubrimiento general: si A u A’ con δA’ = δA + 1, para todo B sube exactamente uno de μ(·,B) y M(·,B), en un nivel. Generaliza 4.4.                                                                                | Ax2O, Ax4, Ax5 | alternativa_general |
| 5.15 | Sin m: d(A,B) = mín{δA, δB} (paralelas fuertes) ⟺ M(A,B) = máx{δA, δB} + 1.                                                                                                                                       | Ax5(iii)       | sin_m_fuerte_iff    |
| 5.16 | La dirección común se alcanza: hay C u A, D u B con C ∥ D de nivel d(A,B).                                                                                                                                        | Ax5(i)         | dComun_mem_ax5      |

5.11 usa la forma de nivel de la fórmula del ínfimo ideal, M(A,B) = δA +
δB − μ(A,B) (MValO_formula_mu). Según la pestaña «Independencia de los
axiomas», con Ax2 y Ax4 las partes (ii) y (iii) de Ax5 son teoremas; por
eso, en presencia de Ax2O y Ax4, todo lo de esta sección depende solo de
Ax5(i).

## 4. Contraejemplos en Bloques

En el modelo Bloques valen Ax1, Ax2O, Ax3O y Ax4, y falla Ax5. Notación:
e(b,i) es el vector básico del bloque b ∈ {f, t} en la coordenada i.

| Qué muestra                                                                                                                                      | Lean                               |
|--------------------------------------------------------------------------------------------------------------------------------------------------|------------------------------------|
| El paralelismo no es transitivo: P₀ = −e(f,0), P₁ = −e(t,0), P₂ = −e(f,1) cumplen P₀ ∥ P₁ y P₁ ∥ P₂, pero P₀ y P₂ no son paralelas (se cortan).  | Bloques.paralelo_no_transitivo     |
| Dos paralelas distintas por un mismo punto: P₀ y P₂ son paralelas a P₁, no congruentes, y ambas contienen Pt = −e(f,0) − e(f,1). Falla Playfair. | Bloques.dos_paralelas_por_un_punto |
| Sin Ax5(i), d no es monótona: R(f) u 0, pero d(R(f), R(t)) = 0 (no hay dirección común) y d(0, R(t)) = −2, con R(b) = −2e(b,0).                  | Bloques.dComun_no_monotona         |
| Sin Ax5(i), 5.6 falla: S(b) = 2e(b,1) − 2e(b,0) tiene nivel 0, d(S(f), S(t)) = 0 y S(f), S(t) no son paralelas.                                  | Bloques.S_no_paralelas             |

Conclusión: Ax1–Ax4 no implican ni la transitividad del paralelismo ni
Playfair.

## 5. Paralelismo en LibreP: falla la existencia de Playfair

LibreP cumple Ax1, Ax2O, Ax3O, Ax4 y Ax5 y tiene parejas sin m (pestaña
«Modelo LibreP (con paralelas)»). Sus paralelas distintas son
exactamente los pares 2s y 3s con el mismo s.

| Qué muestra                                                                                                             | Lean                       |
|-------------------------------------------------------------------------------------------------------------------------|----------------------------|
| Dos paralelas distintas reparten las coordenadas especiales (exponentes de 2 y 3) y coinciden en las demás.             | LibreP.paralelo_distinto   |
| El paralelismo es transitivo.                                                                                           | LibreP.paralelo_transitivo |
| Unicidad de Playfair: por un objeto pasa a lo sumo una paralela a una recta dada.                                       | LibreP.paralela_unica      |
| Falla la existencia de Playfair: Pq = 2·5/7² tiene nivel 0 y la recta 2 nivel 1, pero ninguna paralela a 2 pasa por Pq. | LibreP.sin_paralela_por_Pq |

Conclusión: el sistema completo Ax1–Ax5 no implica la existencia de
Playfair. La transitividad y la unicidad valen en LibreP y en el modelo
afín, así que estos modelos no las refutan.

El modelo LibreP se compiló con las definiciones originales del proyecto
(no con la copia mínima que usaba su tarea) y el resultado no cambia, lo
que confirma que esa copia reproduce fielmente los enunciados.

## Preguntas abiertas

- ¿Ax5 implica la transitividad del paralelismo? Si la implica, por 5.17
  también implica la unicidad de Playfair. Bloques solo muestra que
  Ax1–Ax4 no bastan. Conjetura en papel: la geometría de incidencia del
  plano hiperbólico cumpliría la aritmética de niveles de Ax4 y Ax5 sin
  cumplir la unicidad de Playfair, y entonces tampoco la transitividad;
  falta comprobarlo.

- Cierre hacia abajo de las direcciones comunes: ¿si z ≤ d(A,B), hay
  paralelas C u A, D u B de nivel z? En LibreP y en el modelo afín se
  cumple en los ejemplos revisados a mano; no hay prueba general.

# Grupo I de Hilbert generalizado (ℝⁿ y niveles negativos)

Objetivo: que los 8 axiomas del primer grupo de Hilbert se cumplan,
extendidos a ℝⁿ y a dimensiones negativas, con la relación t y Ax3
intactos. Los enunciados se relativizan a un fondo común. Base elegida
el 18 de diciembre de 2026: **ventanas generadas**, sin axioma nuevo.

## Por qué hace falta un fondo

Si «punto» es cualquier objeto de nivel 0, la existencia de la recta por
dos puntos (I1 clásico) es falsa: por Ax3.a, bajo un plano Ω y para un
punto A \< Ω hay otro objeto C de nivel 0 con A ↑ C = Ω (no_hilbert_I1).
Dos objetos de nivel 0 generan un objeto de nivel −m(A,B), y eso vale 1
solo cuando m = −1. Además, con Ax4 hay pares de puntos con m = −k para
todo k ≥ 1, así que «puntos distintos ⇒ m = −1» es falso. Ax3.b refuta
I6 global: hay planos distintos con un solo punto común.

## Formulación generalizada

Se fija un fondo o de cualquier nivel d, también negativo. Sobre o:

- **punto:** p con o u p y δp = d + 1 (con Ax1 equivale a t(o,p),
  punto_iff_t);

- **recta:** nivel d + 2; **plano:** nivel d + 3; **espacio de dimensión
  n:** Ω con o u Ω y δΩ = d + n + 1;

- **ventana generada** \[o, Ω\]: todo objeto de \[o, Ω\] distinto de Ω
  deja fuera algún punto de \[o, Ω\].

Con d = −1 y n = 3 se recupera la lectura clásica.

| Axioma     | Enunciado generalizado                                                                                  | Estado                                            | Lean                                          |
|------------|---------------------------------------------------------------------------------------------------------|---------------------------------------------------|-----------------------------------------------|
| GI1        | Dos puntos distintos sobre o están en la recta p ↑ q.                                                   | teorema, todo fondo                               | GI1                                           |
| GI2        | Esa recta es única.                                                                                     | teorema, todo fondo                               | GI2                                           |
| GI3        | Tres puntos no colineales están en el plano p ↑ q ↑ s.                                                  | teorema, todo fondo                               | GI3                                           |
| GI4        | Ese plano es único.                                                                                     | teorema, todo fondo                               | GI4                                           |
| GI5        | Una recta con dos puntos en un plano está en el plano.                                                  | teorema, todo fondo                               | GI5                                           |
| GI6        | Dos planos de un espacio de dimensión 3 con un punto común comparten una recta, y por tanto otro punto. | recta: todo espacio; otro punto: espacio generado | GI6_recta, GI6                                |
| GI7        | Toda recta tiene 2 puntos y todo plano 3 no colineales.                                                 | teorema en espacio generado                       | GI7_recta, GI7_plano                          |
| GI8        | Hay 4 puntos no coplanares.                                                                             | teorema en espacio generado                       | GI8                                           |
| Existencia | Sobre todo fondo, de cualquier nivel, hay un espacio generado de cada dimensión n (los ℝⁿ).             | teorema, por Ax3.b                                | existe_espacio, espacio_hilbert_en_todo_nivel |

Las subventanas de una ventana generada son generadas (sep_hered, usa
Ax4). Axiomas usados: Ax2O, Ax3O (a y b) y Ax4. No se usan Ax5 ni Ax1
(Ax1 solo para leer «punto» como t).

**Puente con el proyecto.** Para todo conglomerado con Ax2O y Ax3O, el
cociente por ≅ es una estructura de orden de la opción 1
(Puente.estructuraO), y Ax4 pasa al cociente (Puente.modularO). Por eso
todo lo anterior vale en cualquier conglomerado de la opción 1.

## Modelos

- **Canedo / exponentes (ℚ₊):** grupo I generalizado en todo nivel
  (canedo_hilbert). La ventana \[o, o + 4e₁\] no es generada
  (degenerada_no_generada).

- **LibreP (con paralelas):** grupo I generalizado en todo nivel
  (libreP_hilbert).

- **Lin K** (con K = ℝ contiene los ℝⁿ): toda ventana es generada
  (lin_separa), así que GI1–GI8 valen en cualquier ventana de altura 4
  (lin_hilbert).

La alternativa descartada era un axioma nuevo de complementos relativos
(toda ventana generada): Lin ℝ lo cumple (lin_complementos), pero Canedo
no (canedo_no_complementos), así que se perdía ℚ₊ como modelo.

## Dentro de una ventana no hay paralelas

Dentro de una ventana la geometría es proyectiva: dos rectas coplanarias
distintas se cortan siempre en un punto y dos planos distintos se cortan
en una recta. Las paralelas euclidianas solo pueden venir de pares sin
m, fuera de toda ventana común; ahí rige Ax5 (ver la pestaña
«Consecuencias de Ax4 y Ax5»).

## Verificación y abiertos

Lean 4 con Mathlib: 25 resultados nuevos, compilación de 18490 pasos,
sin sorry, solo los axiomas estándar propext, Classical.choice y
Quot.sound.

Abierto: la lectura afín con paralelas dentro de una ventana. Quitar un
hiperplano al infinito pide rectas con al menos 3 puntos, y el tetraedro
de Canedo tiene 2 por recta.

# Modelos sin paralelas: ¿son solo los de exponentes?

> Nota de vocabulario (20 de diciembre): «sin paralelas» significa aquí
> que toda pareja tiene m, es decir, sin parejas no secantes distintas.
> En esos modelos las paralelas por dirección también son solo las
> congruentes. Ver [Paralelas por dirección y Playfair](#_Ref000000001).

Pregunta: en el sistema completo de la opción 1 (D0–D2, Ax1, Ax2O, Ax3O,
Ax4, Ax5), si toda pareja tiene m, ¿el modelo es, salvo ≅, un modelo de
exponentes ℤ^(ι) (vectores con soporte finito, orden coordenada a
coordenada y δ = suma de coordenadas)?

**Respuesta: no.** Los modelos sin paralelas son los retículos
ℤ‑graduados modulares con las condiciones de Ax3; los de exponentes son
solo los distributivos.

## 1. Contraejemplo: el retículo lineal Lin K

Para todo cuerpo K, Lin K está formado por los subespacios W de V =
K^(ℤ) encajonados entre dos colas S_a ≤ W ≤ S_b, ordenados por
inclusión, con la dimensión relativa como nivel. Cumple Ax1, Ax2O, Ax3O,
Ax4 y Ax5, toda pareja tiene m, y no admite ninguna función φ : Lin K →
ℤ^(ι) que lea el orden y el nivel, sea o no sobreyectiva
(respuesta_negativa; caso K = ℚ: respuesta_negativa_Q).

**Por qué.** Lin K contiene un rombo M₃ (rombo): con e₀, e₁ vectores
básicos, S₀ ≤ X = S₀ + ⟨e₀⟩, Y = S₀ + ⟨e₁⟩, Z = S₀ + ⟨e₀ + e₁⟩ ≤ S₂, de
niveles 0, 1, 1, 1, 2, con X, Y, Z dos a dos incomparables. En ℤ^(ι) el
orden es distributivo y un retículo distributivo graduado no tiene
rombos (sin_rombo): si x ⊔ y = w y z ⊓ x = z ⊓ y = v, entonces z = z ⊓
(x ⊔ y) = (z ⊓ x) ⊔ (z ⊓ y) = v, imposible por niveles. Un encaje que
lea orden y nivel llevaría el rombo a ℤ^(ι) (no_encaje_de_rombo).

## 2. Caracterización correcta

Todo retículo graduado modular sin extremos, con pasos de a uno y las
condiciones de orden de Ax3 (con δ(A ⊔ B) + δ(A ⊓ B) = δA + δB) es un
modelo del sistema completo en el que toda pareja tiene m
(sistema_sin_paralelas). En él ≅ es la igualdad, u es el orden, m = δ(A
⊓ B), M = δ(A ⊔ B), A ↑ C = A ⊔ C y B ↓ D = B ⊓ D.

Recíprocamente, en un modelo sin paralelas el cociente por ≅ es un
retículo graduado por δ (Ax2O da supremo e ínfimo) y modular por Ax4.
Esta dirección viene de las notas del proyecto y no se reprobó en Lean
en esta tarea.

> Modelos sin paralelas = retículos ℤ‑graduados modulares (con las
> condiciones de Ax3), no «modelos de exponentes». La distributividad de
> los exponentes no se deduce de los axiomas.

## 3. Al permitir paralelas

- Con parejas sin m, el cociente deja de ser un retículo: falta el
  ínfimo de esas parejas. La comparación natural pasa a ser «subconjunto
  de un ℤ^(ι) con el orden heredado», como LibreP (los números 2s, 3s,
  6s de ℚ₊).

- La obstrucción del rombo no usa m: no_encaje_de_rombo vale en
  cualquier conglomerado. Todo modelo con paralelas que contenga un
  rombo tampoco encaja en exponentes.

- Ax5 deja de ser automático: con m siempre se cumple solo; con
  paralelas hay que verificar la parte sin m, que es donde falla
  Bloques.

## Verificación y abiertos

Lean 4 con Mathlib: compilación de 18475 pasos, sin sorry, solo los
axiomas estándar propext, Classical.choice y Quot.sound.

Conjetura en papel, sin Lean: aun exigiendo distributividad parece no
bastar. Los conjuntos hacia abajo de ℤ² que difieren en finitos puntos
de {p + q \< 0} forman un retículo distributivo graduado cuyo intervalo
de altura 4 tiene niveles de tamaño 1, 1, 2, 1, 1, que no es el perfil
de ninguna caja de ℤ^(ι). Falta comprobar que cumpla Ax3O.

# Base mínima: un solo axioma de existencia

El sistema de la opción 1 se apoya en una sola condición de existencia,
el Axioma D, y en los cinco axiomas Ax1–Ax5. Las condiciones D0, D1 y D2
dejan de ser axiomas: D0 es una forma normal de t, y D1 y D2 son
teoremas.

## Preestructura y Axioma D

Una **preestructura** es un conjunto no vacío C con un nivel δ : C → ℤ y
una relación t ⊆ C × C, sin ninguna otra condición. Las nociones ≺, ≅,
u, u\*, u\_\*, M, m, ≍ (no secantes) y d, y los enunciados Ax1–Ax5, se
definen con el mismo texto que sobre una Estructura de Conglomerado.

- **Axioma D (no trivialidad):** existen A y B con δA ≠ δB.

- **Base mínima:** Axioma D, Ax1, Ax2, Ax3.a, Ax3.b, Ax4 y Ax5. No
  incluye D0, D1 ni D2.

## D0 es una forma normal

La **normalizada** de (C, δ, t) es (C, δ, t̂), donde A t̂ B si y solo si A
t B y δB = δA + 1.

- t̂ cumple D0, y normalizar dos veces no cambia nada.

- t y t̂ dan los mismos ≺, ≅ y u, y por lo tanto los mismos u\*, u\_\*,
  M, m, ≍ y d. D1, D2 y Ax1–Ax5 valen para t si y solo si valen para t̂.

- La razón: ninguna noción mira t fuera de niveles consecutivos. Las
  cadenas que definen A u B suben de a un nivel, y Ax1 solo compara con
  el nivel siguiente.

D0 no restringe ni a δ ni a u: elige, entre las relaciones que dan la
misma estructura, la que no tiene pares superfluos.

## D1, D2 y todos los niveles son teoremas

**Teorema (base mínima).** Una preestructura cumple la base mínima si y
solo si su normalizada es una Estructura de Conglomerado (D0, D1, D2)
que cumple el sistema mínimo, con los mismos ≺, ≅, u, M, m, ≍ y d. Todos
los resultados de este Doc valen, entonces, para las preestructuras con
la base mínima.

**Corolario.** Con la base mínima, t̂ cumple D1 y D2, y todo entero,
positivo, cero o negativo, es nivel de algún objeto.

Ideas de las pruebas:

1.  **Todos los niveles:** si δA ≠ δB, Ax2 da una cota superior común E;
    el de nivel menor, P, cumple P u E con δP \< δE. Ax3.a aplicado a P
    u E da objetos en todo nivel z \< δE, y Ax3.b en todo nivel w \> δP.
    Entre los dos cubren ℤ.

2.  **D1 hacia arriba (Ax1, Ax2):** dado A, se toma X de nivel mayor y
    una cota superior común E. La cadena que define A u E empieza en un
    D ≅ A con D t D′ y δD′ = δA + 1; como A ≺ D, Ax1 da A t D′.

3.  **D1 hacia abajo (Ax5):** si ningún objeto de nivel δA − 1 estuviera
    debajo de A, A y un Y de nivel menor no tendrían cota inferior
    común. Ax5 daría C u A y D u Y no secantes, del mismo nivel,
    imposible porque δC = δA \> δY ≥ δD.

4.  **D2 (Ax3):** D1 dos veces da A t A₁ t B. Ax3.a con z = δA + 1 da C
    tal que toda cota superior común de A y C está sobre B. Si fuera A t
    C, C sería esa cota y B u C con δB \> δC, absurdo. Hacia abajo es
    dual, con Ax3.b.

**Formas equivalentes del Axioma D** (con Ax1–Ax5): hay dos niveles
distintos; t̂ no es vacía; todo entero es nivel de algún objeto; hay A y
B con A ≇ B.

## Independencia de los siete enunciados

Los siete enunciados D, Ax1, Ax2, Ax3.a, Ax3.b, Ax4 y Ax5 son
independientes: cada modelo de la tabla falla uno y cumple los otros
seis.

| Falla    | Modelo separador                                         |
|----------|----------------------------------------------------------|
| Axioma D | un solo objeto de nivel d, por ejemplo d = −3, con t = ∅ |
| Ax1      | Duplicado del 0 en ℤ^(ℕ)                                 |
| Ax2      | Corbata × ℤ^(ℕ)                                          |
| Ax3.a    | Caja≥                                                    |
| Ax3.b    | Caja≤                                                    |
| Ax4      | Hexágono × ℤ^(ℕ)                                         |
| Ax5      | Gancho × ℤ^(ℕ)                                           |
| ninguno  | ℤ^(ℕ), los exponentes de ℚ₊                              |

- **Un solo nivel d = −3:** ≅ y u relacionan todo par, M = m = d, y Ax1,
  Ax3 y Ax5 no tienen casos. Cumple incluso D0. Sin el Axioma D no hay
  objetos de nivel d + 1 sobre un fondo de nivel d: ni puntos, ni
  rectas, ni planos. El Axioma D cumple el papel de los axiomas de
  existencia del grupo I de Hilbert.

- **D0:** no se deduce de la base mínima y tampoco le agrega nada. En
  todo modelo, t′ = t ∪ {(A, B) : δB ≠ δA + 1} rompe D0, cumple la base
  mínima y su normalizada es t.

Los separadores de Ax1–Ax5 se definen en la pestaña «Catálogo de
modelos».

## En los modelos

Todo modelo del sistema mínimo cumple la base mínima, su t ya es
normalizada y tiene objetos en todos los niveles de ℤ. Está verificado
uno por uno en ℚ₊ y ℤ^(ℕ), DFU, el monoidal de Canedo, LibreP, Lin ℝ,
Lin ℚ, Af ℚ y DosH ℚ.

Verificación: Lean 4 con Mathlib, sin sorry, con solo los axiomas
estándar propext, Classical.choice y Quot.sound.

# Paralelas por dirección y postulado de Playfair

Dos objetos son paralelos cuando tienen la misma dirección común con
todo objeto. Con esa definición la transitividad del paralelismo y la
unicidad de Playfair son teoremas del sistema mínimo, sin ningún axioma
nuevo. La existencia de Playfair queda sin decidir.

## Vocabulario: no secantes y paralelas

- **No secantes, C ≍ D:** δC = δD y, o bien C ≅ D, o bien no existe
  m(C, D) y M(C, D) = δC + 1. No tienen nada debajo en común y juntos
  suben un solo nivel. Es la relación que antes se llamaba «paralelas».

- **Dirección común:** Dir(A, B) es el conjunto de niveles δC de pares C
  u A, D u B con C ≍ D; d(A, B) es su máximo. Ax5 garantiza que d existe
  para todo par. Si existe m(A, B), d(A, B) = m(A, B).

- **Paralelas, C ∥ D:** δC = δD y d(C, X) = d(D, X) para todo objeto X.

- **Dirección contenida, A ⪯ B:** δA ≤ δB y d(A, X) ≤ d(B, X) para
  todo X. Es el paralelismo entre niveles distintos, como una recta
  paralela a un plano.

En el plano euclídeo, no secantes y paralelas coinciden. En una
geometría de tipo hiperbólico dos rectas pueden no cortarse sin tener la
misma dirección; por eso el nombre «paralelas» se reserva para la misma
dirección.

## Propiedades (teoremas del sistema mínimo)

1.  ∥ es una relación de equivalencia y ⪯ es reflexiva y transitiva.
    **El paralelismo es transitivo**, en el mismo nivel y en cadena: A ⪯
    B y B ⪯ C dan A ⪯ C.

2.  C ∥ D si y solo si C ⪯ D y D ⪯ C.

3.  d(C, C) = δC. Por eso C ∥ D implica C ≍ D, y A ⪯ B implica d(A, B) =
    mín{δA, δB}.

4.  Si todo par tiene m, C ∥ D equivale a C ≅ D: no hay paralelas
    distintas.

Idea: las dos definiciones son igualdades y desigualdades entre los
números d(·, X), una por cada X, así que heredan la reflexividad y la
transitividad de = y ≤. Para 3 se toma X = C.

La recíproca de 3 falla: ser no secantes no implica ser paralelas, y ≍
no es transitiva (modelo DosH, más abajo).

## Postulado de Playfair en niveles enteros

Sobre un fondo o de nivel d, cualquiera en ℤ, un **punto** es un objeto
de nivel d + 1 encima de o, una **recta** uno de nivel d + 2 y un
**plano** uno de nivel d + 3. Sean Π un plano, ℓ u Π una recta y P u Π
un punto que no está debajo de ℓ.

- **Existencia:** hay una recta ℓ′ con P u ℓ′, ℓ′ u Π y ℓ′ ∥ ℓ.

- **Unicidad:** si P u ℓ′, P u ℓ″, ℓ′ ∥ ℓ y ℓ″ ∥ ℓ, entonces ℓ′ ≅ ℓ″.

**Teorema (unicidad).** En todo modelo del sistema mínimo, para objetos
de cualquier nivel: si P u C, P u C′, C ∥ D y C′ ∥ D, entonces C ≅ C′.

Prueba: por simetría y transitividad, C ∥ C′; luego C ≍ C′. Como P está
debajo de las dos, existe m(C, C′), y dos objetos no secantes con m son
congruentes.

La existencia depende del modelo:

| Modelo                        | Existencia  | Unicidad | Paralelas a ℓ por P              |
|-------------------------------|-------------|----------|----------------------------------|
| Af K                          | sí          | sí       | exactamente una (geometría afín) |
| LibreP                        | no          | sí       | ninguna, para algunos P y ℓ      |
| Lin K, ℚ₊, ortantes, monoidal | no          | sí       | ninguna (geometría proyectiva)   |
| cualquier modelo              | sin decidir | sí       | nunca dos o más                  |

## El paralelismo en los modelos

- **ℚ₊, ℚ^×, monoidal, Lin K:** todo par tiene m, así que C ∥ D, C ≍ D y
  C ≅ D son lo mismo.

- **Af K:** d(C, X) = δ(C ∩ X ∩ H) + 1, calculado en Lin K: la dirección
  de un subespacio afín es su traza en el hiperplano H. Dos no secantes
  distintos tienen la misma traza, así que ∥ y ≍ coinciden y dan el
  paralelismo afín usual.

- **LibreP:** también ∥ y ≍ coinciden. Por P = 2·5/(7²·11^k), de nivel
  −k, no pasa ninguna paralela a 2/11^k, de nivel 1 − k, para todo k ∈
  ℕ: las únicas paralelas a 2/11^k en su nivel son ella misma y 3/11^k,
  y ninguna está sobre P por el exponente de 5.

- **DosH K:** ∥ es estrictamente más fina que ≍.

En un orden graduado afín (Af K, LibreP, DosH K) vale d(A, B) = μ(A,
B) + ε, donde μ es el ínfimo ideal y ε = 0 si hay cota inferior común, ε
= 1 si no.

## DosH: no secantes no es paralelismo

**Modelo DosH K.** Objetos: los subespacios W de Lin K que no están
contenidos en H₀ = {f : f(0) = 0} ni en H₁ = {f : f(1) = 0}; equivale a
que W tenga un vector f con f(0) ≠ 0 y f(1) ≠ 0. Nivel, t y orden: los
de Lin K restringidos (dimensión relativa, inclusión). Dos objetos
tienen cota inferior común si y solo si W ∩ W′ tiene un vector con las
coordenadas 0 y 1 no nulas. Es el espacio proyectivo sin dos
hiperplanos; Af K es el espacio sin uno. Cumple el sistema mínimo y el
grupo I de Hilbert generalizado en todo nivel.

**Teorema.** En DosH K, para todo nivel k ∈ ℤ hay ℓ₁, ℓ₂, ℓ₃ de nivel k
dentro de un Π de nivel k + 1 con ℓ₁ ≍ ℓ₂, ℓ₂ ≍ ℓ₃ y ℓ₁ no ≍ ℓ₃. Además
ℓ₁ ≍ ℓ₂ pero ℓ₁ no ∥ ℓ₂.

**Ejemplo en niveles negativos.** Fondo o = S₋₄ + ⟨e₀ + e₁ + e₂⟩, de
nivel −3. Punto P = S₋₃ + ⟨e₀ + e₁ + e₂⟩ (nivel −2), plano Π = S₋₃ +
⟨e₀, e₁, e₂⟩ (nivel 0) y rectas de nivel −1:

- ℓ = S₋₃ + ⟨e₀, e₁⟩, ℓ′ = S₋₃ + ⟨e₁, e₀ + e₂⟩, ℓ″ = S₋₃ + ⟨e₀, e₁ +
  e₂⟩.

- P no está en ℓ (la coordenada 2 de ℓ es nula), y P está en ℓ′ y en ℓ″.

- ℓ′ ≍ ℓ y ℓ″ ≍ ℓ: los vectores comunes tienen nulas las coordenadas 0 y
  2, o 1 y 2, así que ningún objeto está debajo de ambos, y cada par
  genera Π.

- ℓ′ ≠ ℓ″, porque e₀ está en ℓ″ y no en ℓ′.

Por P pasan dos rectas distintas no secantes con ℓ, como en el plano
hiperbólico. A lo sumo una de ellas es paralela, y de hecho ℓ′ no es
paralela a ℓ: d(ℓ, ℓ″) = −1 porque son no secantes, mientras que d(ℓ′,
ℓ″) = −2 porque tienen m de nivel −2. La definición por dirección separa
lo que la de no secantes confunde.

## Qué decide el sistema mínimo

| Propiedad              | Estado      | Vale en             | Falla en      |
|------------------------|-------------|---------------------|---------------|
| Transitividad de ∥     | teorema     | todos               | ninguno       |
| Unicidad de Playfair   | teorema     | todos               | ninguno       |
| Existencia de Playfair | sin decidir | Af K                | LibreP, Lin K |
| Transitividad de ≍     | sin decidir | Af K, LibreP, Lin K | DosH K        |

Verificación: Lean 4 con Mathlib, sin sorry, con solo los axiomas
estándar.

# Orden por separación y grupo II de Hilbert

El orden de la recta no se deduce del sistema mínimo ni se puede definir
a partir de u. Se trata como un dato adicional, una relación de
separación con dos condiciones (AxO1 y AxO2), igual que el orden de la
recta real se agrega a la incidencia en la geometría clásica. Con ese
dato valen II.1–II.4 de Hilbert en toda carta afín, sobre fondos de
cualquier nivel entero. No se agrega ningún axioma al sistema.

## Por qué separación y no «estar entre»

**Proposición.** Sobre un fondo o de nivel d, si ℓ ≠ ℓ′ son rectas de un
plano π, entonces ℓ ↓ ℓ′ es un punto.

Idea: o es cota inferior común, así que existe m(ℓ, ℓ′); ℓ ↑ ℓ′ = π, y
Ax4 da δ(ℓ ↓ ℓ′) = 2(d + 2) − (d + 3) = d + 1.

La geometría sobre cada fondo es, entonces, **proyectiva**. En una recta
proyectiva no hay una relación «B está entre A y C» con sentido propio,
porque la recta es cerrada. Lo que tiene sentido es la separación
cuaternaria AB // CD: «C y D separan a A y B». La relación «entre»
aparece al quitar una recta, en cada carta afín.

## Separación compatible

Una **separación** sobre los puntos L de una recta es una relación AB //
CD que cumple, para A, B, C, D, E en L:

- **S1:** si AB // CD, los cuatro puntos son distintos.

- **S2:** si AB // CD, entonces BA // CD y CD // AB.

- **S3:** si AB // CD, no vale AC // BD.

- **S4:** si los cuatro son distintos, vale AB // CD, AC // BD o AD //
  BC.

- **S5:** si AB // CD y AC // BE, entonces AB // DE.

- **S6:** si A, B, C son distintos, hay D con AB // CD.

Son los axiomas de separación de la recta proyectiva real (Coxeter). En
ℚ o ℝ los cumple el signo de la razón doble: AB // CD si y solo si (C −
A)(C − B)(D − A)(D − B) \< 0.

Una **separación compatible** con el conglomerado cumple:

- **AxO1:** sobre todo fondo, de cualquier nivel, y sobre toda recta de
  ese fondo, la restricción a sus puntos es una separación.

- **AxO2 (perspectividad):** si ℓ, ℓ′ son rectas de un plano π y Z es un
  punto de π fuera de ambas, la proyección X ↦ (Z ↑ X) ↓ ℓ′ lleva
  separaciones de ℓ a separaciones de ℓ′.

## Carta afín y grupo II

Sea π un plano sobre o y h una recta de π, la recta impropia. Los puntos
afines son los de π fuera de h. Para puntos afines A ≠ C sea X∞ = (A ↑
C) ↓ h. Se define: **B está entre A y C** si B está en A ↑ C y AC // B
X∞.

**Teorema.** Con una separación compatible, en toda carta afín de todo
plano sobre todo fondo de nivel entero:

1.  **II.1:** si B está entre A y C, los tres son puntos distintos de
    una recta y B está entre C y A.

2.  **II.2:** dados A ≠ C, hay B con C entre A y B, y hay un punto entre
    A y C.

3.  **II.3:** de tres puntos distintos de una recta, exactamente uno
    está entre los otros dos.

4.  **II.4 (Pasch):** si A, B, C no son colineales y una recta afín ℓ
    que no pasa por ellos contiene un punto entre A y B, contiene un
    punto entre A y C o uno entre B y C.

II.1–II.3 usan solo AxO1; II.4 usa AxO1 y AxO2. Idea de II.4: se
proyecta desde el punto impropio Z = ℓ ↓ h, que no está en A ↑ B, y se
usa el paso unidimensional (si FX // PR y Q es otro punto, FX // PQ o FX
// QR), en tres casos según dónde caiga Z.

## Dónde hay orden

**Teorema.** Sobre todo fondo, tres puntos distintos de una recta tienen
defecto de distributividad D = 1. Si D = 0 en los puntos de una recta,
la recta tiene a lo sumo dos puntos y la separación vacía es compatible.

Una separación no vacía solo existe donde hay rombos y el defecto es
positivo.

| Modelo                        | Puntos por recta | Separación compatible                    |
|-------------------------------|------------------|------------------------------------------|
| ℚ₊, ℤ^(ℕ), ortantes, monoidal | 2                | solo la vacía; no hay orden que estudiar |
| Lin ℚ, Lin ℝ                  | infinitos        | la razón doble, no vacía en todo nivel   |
| Lin 𝔽₃                        | 4                | ninguna                                  |

## Lin ℚ en todo nivel

En Lin ℚ, sobre un fondo o, cada punto es o + ⟨x⟩. Se define AB // CD si
hay a ∈ A y b ∈ B independientes módulo o, con c ≡ αa + βb y d ≡ γa +
δ′b (módulo o) para c ∈ C, d ∈ D, y αβγδ′ \< 0. En coordenadas
homogéneas es el signo de la razón doble.

**Teorema.** Esta relación es una separación compatible en Lin ℚ sobre
todo fondo. Lin ℚ cumple II.1–II.4 en toda carta, y sobre el fondo Sₙ,
para todo n ∈ ℤ, hay tres puntos afines con uno entre los otros dos.

Idea: AxO1 sale de la relación de Plücker det(a, b) det(c, d) = det(a,
c) det(b, d) − det(a, d) det(b, c). Para AxO2, cada vector de ℓ se
escribe y + tz módulo o, con y ∈ ℓ′ y z en el centro Z, y la proyección
conserva los coeficientes α, β, γ, δ′.

**Ejemplo en el nivel −4.** En Lin ℝ, con fondo o = S₋₅, plano π = S₋₂ y
recta impropia h = S₋₃ = S₋₅ + ⟨e₋₅, e₋₄⟩, los puntos afines son S₋₅ +
⟨x e₋₅ + y e₋₄ + e₋₃⟩ con x, y ∈ ℝ, de nivel −4, y «estar entre» es la
relación usual entre los pares (x, y) del plano afín ℝ².

## La separación no se deduce

**Teorema.** Una recta con tres puntos y a lo sumo cuatro no admite
separación. En Lin 𝔽₃, que cumple el sistema mínimo, la recta Sₙ₊₂ sobre
el fondo Sₙ tiene exactamente cuatro puntos, para todo n ∈ ℤ. Por lo
tanto Lin 𝔽₃ no tiene ninguna separación compatible.

Idea: con A, B, C distintos, S6 da D con AB // CD y D′ con AC // BD′;
los dos tienen que ser el cuarto punto, y S3 impide ambas separaciones a
la vez.

Por eso el orden no es un axioma más: los modelos que no lo admiten,
como Lin 𝔽₃, siguen siendo modelos del sistema mínimo.

Pregunta abierta: si AxO2 se deduce de AxO1 junto con el sistema mínimo.

Verificación: Lean 4 con Mathlib, sin sorry, con solo los axiomas
estándar.

# Retículo, familias finitas y distributividad mínima

Sobre toda cota inferior L, los objetos encima de L forman un retículo
modular con δ como valuación. La distributividad no es un axioma: falla
exactamente donde hay rombos (recíproco de Dedekind), y la condición
mínima para las leyes de familias finitas es D = 0 en el subretículo que
la familia genera. Todo vale en cualquier nivel entero.

## El retículo sobre una cota

Se trabaja en el cociente por ≅, donde u es un orden parcial, ↑ es el
supremo y ↓ el ínfimo cuando existe. Arriba(L) = {X : L u X}.

**Teorema.** Para todo L, Arriba(L) con ↑ y ↓ es un retículo, y δ es una
valuación modular entera: δ(X ↑ Y) + δ(X ↓ Y) = δX + δY. En particular
es modular: si X u Z, entonces X ↑ (Y ↓ Z) ≅ (X ↑ Y) ↓ Z.

Idea: L es cota inferior común, así que el ínfimo existe y queda sobre
L; la valuación es Ax4; los dos lados de la ley modular son comparables
y tienen el mismo nivel.

## Familias finitas

Para A₀, …, Aₙ (niveles xᵢ ∈ ℤ cualesquiera): supremo iterado S₀ = A₀,
Sₖ₊₁ = Sₖ ↑ Aₖ₊₁, e ínfimo iterado I₀ = A₀, Iₖ₊₁ = Iₖ ↓ Aₖ₊₁.

- **Asociatividad:** ↑ es asociativo siempre, y Sₙ es el supremo de la
  familia con cualquier forma de poner paréntesis.

- **Condición para ↓:** los ínfimos parciales existen si y solo si la
  familia tiene una cota inferior común. No hace falta pedirla par por
  par.

- **Fórmula de cadena sin hipótesis:** con el ínfimo ideal μ (μ = d − ε,
  donde ε = 0 si hay m y ε = 1 si no),

$$\delta(S_{n}) = \sum_{i = 0}^{n}x_{i} - \sum_{k = 0}^{n - 1}\mu(S_{k},A_{k + 1})$$

- **Con cota común:** δ(Sₙ) = Σxᵢ − Σδ(Sₖ ↓ Aₖ₊₁) y δ(Iₙ) = Σxᵢ − Σδ(Iₖ
  ↑ Aₖ₊₁). Es el análogo de dim(U₀ + … + Uₙ) = Σdim Uᵢ − Σdim((U₀ + … +
  Uₖ) ∩ Uₖ₊₁), sin distributividad.

- **Teorema de incidencia:** con cota común, δ(Sₙ) − δ(Iₙ) = Σₖ \[δ(Iₖ ↑
  Aₖ₊₁) − δ(Sₖ ↓ Aₖ₊₁)\].

**Ejemplo en niveles negativos.** Dos objetos de nivel −4 sin cota
inferior común y con dirección común en el nivel −5 tienen μ = −6, como
dos rectas que se cruzan en el espacio. Generan un objeto de nivel −4 −
4 + 6 = −2.

## Defecto de distributividad

Para A, B, C con cota inferior común:

$$D(A,B,C) = \delta(A \uparrow B) + \delta(A \uparrow C) + \delta(B \uparrow C) - \delta A - \delta B - \delta C - \delta(A \uparrow B \uparrow C) + \delta(A \downarrow B \downarrow C)$$

**Teorema.**

1.  D es simétrico y D ≥ 0.

2.  δ(A ↑ B ↑ C) = IE₃(A, B, C) − D, donde IE₃ es el valor de
    inclusión–exclusión con los ínfimos.

3.  δ(A ↓ (B ↑ C)) − δ((A ↓ B) ↑ (A ↓ C)) = D = δ((A ↑ B) ↓ (A ↑ C)) −
    δ(A ↑ (B ↓ C)).

4.  Son equivalentes: D = 0; cada una de las dos leyes distributivas
    para la terna; δ(A ↑ B ↑ C) = IE₃.

D = 0 si dos de los tres son comparables, o si C ↓ (A ↑ B) u A.

## Rombos y recíproco de Dedekind

Un **rombo** son cinco objetos P, X, Y, Z, T con cota inferior común,
donde los tres ínfimos de pares de X, Y, Z son P, los tres supremos son
T, y P ≇ T. No se pide altura 2.

- En un rombo, δX = δY = δZ, 2δX = δP + δT, y D(X, Y, Z) = δX − δP \> 0.
  La terna no es distributiva.

- **Ejemplo en cualquier nivel:** en Lin K, para n ∈ ℤ (por ejemplo n =
  −5), X = Sₙ + ⟨eₙ⟩, Y = Sₙ + ⟨eₙ₊₁⟩, Z = Sₙ + ⟨eₙ + eₙ₊₁⟩ forman con
  Sₙ y Sₙ₊₂ el rombo M₃, con D = 1: tres rectas por un punto en un
  plano.

**Construcción de Dedekind.** P = (A ↓ B) ↑ (B ↓ C) ↑ (C ↓ A), T = (A ↑
B) ↓ (B ↑ C) ↓ (C ↑ A), y A′ = (A ↓ T) ↑ P, B′, C′ igual.

**Teorema.** Con D = D(A, B, C): A′, B′, C′ están entre P y T, con nivel
δP + D, y δT = δP + 2D; sus ínfimos de pares son P y sus supremos T. Si
D ≠ 0, (P, A′, B′, C′, T) es un rombo de altura exactamente 2D, dentro
del subretículo que A, B, C generan.

**Corolario (recíproco de Dedekind).** Un subretículo de Arriba(L)
cumple D = 0 en todas sus ternas si y solo si no contiene rombos. Es el
resultado clásico de Dedekind para retículos modulares; aquí sale de Ax4
y da además la altura: el defecto es la mitad de la distancia entre piso
y techo.

## Condición mínima para familias finitas

**Teorema.** Sea 𝓛 un subretículo sin rombos y (Aᵢ) una familia finita
en 𝓛. Entonces δ(↑ᵢAᵢ) es la inclusión–exclusión de los ínfimos, y P ↑
↓ᵢAᵢ ≅ ↓ᵢ(P ↑ Aᵢ), P ↓ ↑ᵢAᵢ ≅ ↑ᵢ(P ↓ Aᵢ) para todo P ∈ 𝓛. La hipótesis
es mínima: basta que la fórmula valga para toda terna.

**Forma estructural.** Para una familia con cota común, las leyes valen
para toda subfamilia del subretículo generado si y solo si ese
subretículo no tiene rombos.

**Mirar las ternas de la familia no basta.** En Lin K, sobre el fondo Sₙ
(n ∈ ℤ cualquiera), los puntos a = Sₙ + ⟨eₙ⟩, b = Sₙ + ⟨eₙ₊₁⟩, c = Sₙ +
⟨eₙ₊₂⟩, d = Sₙ + ⟨eₙ + eₙ₊₁ + eₙ₊₂⟩ tienen D = 0 en sus cuatro ternas,
pero la inclusión–exclusión da n + 4 y el supremo Sₙ₊₃ tiene nivel n +
3. El rombo aparece en el subretículo generado: p = (a ↑ b) ↓ (c ↑ d) es
un punto distinto de a y de b, y (Sₙ, a, b, p, a ↑ b) es un rombo de
altura 2.

## Dónde vale

| Modelo                        | Distributividad                                                                                        |
|-------------------------------|--------------------------------------------------------------------------------------------------------|
| ℚ₊, ℤ^(ℕ), ortantes, monoidal | en todo el modelo, en todos los niveles                                                                |
| LibreP                        | sobre toda cota L, de cualquier nivel; sin cota común, cada ley vale cuando existen los ↓ que menciona |
| Lin K                         | solo localmente, por ejemplo en los subespacios coordenados Sₙ + ⟨eᵢ : i ∈ J⟩                          |
| cualquier modelo              | falla exactamente en los subretículos con rombos                                                       |

En LibreP, ↓ existe si y solo si hay cota común, y es el mínimo de
exponentes. Por ejemplo, 2 y 3 no tienen cota inferior común, pero 6 ↓
(2 ↑ 3) = 6 = (6 ↓ 2) ↑ (6 ↓ 3).

Pregunta abierta: describir los subretículos sin rombos de Af K y DosH
K.

Verificación: Lean 4 con Mathlib, sin sorry, con solo los axiomas
estándar.

# Congruencia, regularidad pivotal y estructura del cociente

Las secciones 9 a 19 del paper, adaptadas a la opción 1, quedan como
teoremas del sistema mínimo, sin axiomas nuevos y con ejemplos en
niveles negativos. Esta pestaña reúne los enunciados principales.

## Propiedad fundamental de la congruencia

La congruencia A ≅ B se define mirando un solo nivel (t\_\*(A) =
t\_\*(B)). Con Ax2 y Ax3 basta mirar cualquier otro nivel, arriba o
abajo.

**Teorema.** Para A, B de nivel x ∈ ℤ, con Ax1, Ax2 y Ax3, son
equivalentes: A ≅ B; t^\*(A) = t^\*(B); u^\*(A) y u^\*(B) coinciden en
todo nivel z \> x, o en algún nivel z \> x; u\_\*(A) y u\_\*(B)
coinciden en todo nivel w \< x, o en algún nivel w \< x; M(A, B) = x;
existe m(A, B) y vale x. Solo la equivalencia con t^\*(A) = t^\*(B) usa
Ax1.

Idea de la vuelta clave: si u\_\*(A) y u\_\*(B) coinciden en el nivel w,
se toma D de nivel w debajo de A; Ax3.a da C de nivel w con A ≅ D ↑ C. C
y D están debajo de B, así que A u B en el mismo nivel, y A ≅ B.

**Ejemplo en el nivel −3.** En ℚ^×, 1/30 y −1/30 son distintos y
congruentes: tienen los mismos predecesores salvo asociados, y por el
teorema las mismas cotas en todo nivel. En cambio 1/30 y 1/42 comparten
el sucesor 1/6 pero no el sucesor 1/10, y no son congruentes.

## Regularidad pivotal

(A, R) es un **par pivotal** si δR = δA + 1, existe m(A, R) y δ(R ↑ A) =
δR + 1. Pivote derecho: \[A; R⟩ = {B : B u R, δB = δA, δ(A ↑ B) = δR}.
Pivote izquierdo: ⟨A; R\] = {S : A u S, δS = δR, δ(R ↓ S) = δA}.

**Teorema.**

1.  A no está debajo de R y δ(R ↓ A) = δA − 1.

2.  B ↦ A ↑ B es una biyección de \[A; R⟩ en ⟨A; R\], con inversa S ↦ R
    ↓ S.

3.  Dos elementos no congruentes del pivote derecho tienen supremo R;
    dos del izquierdo tienen ínfimo A.

4.  Si B ≇ C están en \[A; R⟩, entonces (C, A ↑ B) es pivotal; con B ≅ C
    nunca lo es.

5.  Todo objeto es el izquierdo de un par pivotal y el derecho de otro.

**Ejemplo en niveles negativos.** En ℤ^(ℕ) (exponentes de 2, 3, 5), A =
1/15 (nivel −2) y R = 1/2 (nivel −1) forman un par pivotal: A ↓ R = 1/30
y A ↑ R = 1, de nivel 0. El pivote derecho es {1/10, 1/6} y el izquierdo
{1/5, 1/3}; la biyección lleva 1/10 a 1/5 y 1/6 a 1/3.

## Versión conjuntista de los axiomas

Para A, B y un nivel z se definen w\_\*(A, B) en z = {C de nivel z : A ≅
B ↑ C} y w^\*(A, B) en z = {C de nivel z : existe m(B, C) y A ≅ B ↓ C}.
Entonces:

- **Ax1** equivale a: t\_\*(A) ⊆ t\_\*(B) implica t^\*(B) ⊆ t^\*(A). La
  implicación con la segunda inclusión al revés no equivale a Ax1: ℤ ×
  {a, b, c} cumple Ax1 y no la cumple.

- **Ax2** equivale a: para todos A, B hay E de nivel M(A, B) con
  u^\*(A, B) = u^\*(E).

- **Ax3** equivale a: si A u B y δA \< δB, entonces w\_\*(B, A) tiene
  elementos en todo nivel z \< δB, y w^\*(A, B) tiene elementos en todo
  nivel w \> δA.

- A ≅ B si y solo si w\_\*(A, B) = u\_\*(A), y si y solo si w^\*(A, B) =
  u^\*(A).

## Clases (A)\_C y separaciones

Para C fijo y A, B del mismo nivel, A e_C B si A ↑ C ≅ B ↑ C; (A)\_C es
la clase de A.

**Teorema (tamaño de (A)\_C).** En todo modelo del sistema mínimo,
(A)\_C contiene algún B ≇ A si y solo si C no está debajo de A. Si C u
A, (A)\_C es la clase de congruencia de A.

**Separación.** Si B t A, en cada nivel x vale u\_\*(A) = u\_\*(B) ⊔
w\_\*(A, B), y el nivel \[x\] es la unión disjunta de u\_\*(B), w\_\*(A,
B) y el complemento de u\_\*(A), todo restringido al nivel x. Cada parte
se divide según p(B), los objetos sin m con B.

**Ejemplo en LibreP.** Con A = 2/7³ (nivel −2), B = 2/(5·7³) (nivel −3,
B t A) y C = 3/7³ (nivel −2): no existe m(B, C), así que C está en p(B)
y en la parte complementaria de u\_\*(A).

## Subestructuras y funciones

- Una subestructura es un subconjunto con δ y t restringidos que cumple
  D0–D2; es un subconglomerado de incidencia si cumple el sistema mínimo
  con las nociones calculadas dentro de él.

- Ejemplo: en ℚ₊ los números 2^a3^b forman una subestructura (ℤ²) que
  cumple Ax1, Ax2, Ax4 y Ax5 pero no Ax3.

- Una función sobreyectiva φ con A t B ⇔ φA t′ φB preserva ≅, u, ↑ y ↓.

## Cardinalidad, lema de corte y espectro de M

- **Cada nivel es infinito:** para todo x ∈ ℤ hay infinitos objetos de
  nivel x no congruentes entre sí.

- **Predecesores:** en todo modelo del sistema mínimo, t\_\*(A) tiene
  infinitos objetos no congruentes entre sí, haya o no pares sin m. No
  usa Ax1.

- **Lema de corte:** si L u A y δL \< δA, hay B en t\_\*(A) tal que L no
  está debajo de B y existe m(L, B). En LibreP, con A = 6 y L = 2, el
  predecesor 3 no sirve (no tiene m con 2), pero 6/5 sí: 2 ↓ (6/5) =
  2/5.

- **Espectro de M:** para todo A, {M(A, B) : δB = δA} = {y ∈ ℤ : y ≥
  δA}. Ningún nivel tiene M constante sobre los pares no congruentes, y
  con Ax4 tampoco m.

## Conjuntos linealizables

Un conjunto σ es linealizable con rayos r si Y ∈ r(X) implica r(Y) ⊆
r(X), e Y ∉ r(X) implica r(X) ⊊ r(Y). Vale la tricotomía (exactamente
trece configuraciones para tres elementos), y los rayos son exactamente
los segmentos iniciales de un preorden total. Esta sección no usa los
axiomas de conglomerado.

Verificación: Lean 4 con Mathlib, sin sorry, con solo los axiomas
estándar. Queda sin formalizar la proposición sobre el operador p, que
tiene prueba escrita.

# Catálogo de modelos

Todos los modelos tienen objetos en todos los niveles de ℤ. Para cada
uno se dan los objetos, el nivel δ, la relación t, el orden u y la
congruencia, cómo son sus objetos de nivel negativo y qué axiomas
cumple.

| Modelo             | Sistema mínimo               | Pares sin m | Distributivo    | Rasgo                             |
|--------------------|------------------------------|-------------|-----------------|-----------------------------------|
| ℚ₊, ℤ^(ℕ)          | sí                           | no          | sí              | base aritmética                   |
| ℚ^×, DFU           | sí                           | no          | sí              | ≅ distinta de =                   |
| Monoidal de Canedo | sí                           | no          | sí              | no es de exponentes               |
| Ortantes           | sí, si U⁻ y U⁺ son infinitos | no          | sí              | contiene a los dos anteriores     |
| Lin K, Lin ℝ       | sí                           | no          | no              | ℝⁿ en todo nivel                  |
| Lin 𝔽₃             | sí                           | no          | no              | sin separación compatible         |
| Af K               | sí                           | sí          | no              | paralelas afines                  |
| DosH K             | sí                           | sí          | no              | no secantes distinto de paralelas |
| LibreP             | sí                           | sí          | sobre toda cota | falla la existencia de Playfair   |
| Bloques            | falla Ax5                    | sí          | no aplica       | ≍ no transitiva                   |
| Separadores        | fallan uno cada uno          | varía       | no aplica       | independencia                     |

## Receta general

Casi todos los modelos salen de un orden parcial (P, ≤) con un rango r :
P → ℤ que cumple: (mono) a \< b implica r(a) \< r(b); (sin huecos) entre
a \< b hay un c con r(c) = r(a) + 1; (sin bordes) todo a tiene, en los
niveles r(a) ± 1, un objeto comparable y uno no comparable; (sep) si
r(a) = r(a′) y todo c ≤ a de nivel r(a) − 1 está debajo de a′, entonces
a ≤ a′.

**Teorema.** Con δ = r y a t b si a ≤ b y r(b) = r(a) + 1, se obtiene
una Estructura de Conglomerado que cumple Ax1; ≅ es la igualdad, u es ≤,
y ↑, ↓ son el supremo y el ínfimo. La condición (sin bordes) es la que
obliga a tener todos los niveles enteros.

## Modelos del sistema mínimo

**ℚ₊ y ℤ^(ℕ) (modelo aritmético).** Objetos: los racionales positivos q
= ∏ pᵢ^vᵢ, o sus vectores de exponentes v de soporte finito. Nivel: δ(q)
= Σvᵢ (primos del numerador menos primos del denominador, con
multiplicidad). t: multiplicar por un primo. u: q′/q entero; ↑ = mcm y ↓
= mcd. Niveles negativos: 1/30 tiene nivel −3, 5/49 nivel −1, y 2^k
nivel k. Multiplicar por un racional s traslada todos los niveles en
δ(s).

**ℚ^× y los dominios de factorización única.** Objetos: los elementos no
nulos del cuerpo de fracciones de un DFU. Nivel: irreducibles del
numerador menos los del denominador. t: multiplicar por un irreducible.
≅ es ser asociados, así que en ℚ^× se tiene q ≅ −q con q ≠ −q. Niveles
negativos: −1/6 tiene nivel −2.

**Monoidal de Canedo.** Sea X = X₊ ⊔ X₋ con X₊ y X₋ infinitos. Objetos:
sumas formales finitas α = Σ α(x)·x con coeficientes en ℕ. Nivel: δ(α) =
Σ α(x) en X₊ menos Σ α(x) en X₋. t: agregar un generador de X₊ o quitar
uno de X₋. u: el vector con signo (α(x) en X₊, −α(x) en X₋) crece
coordenada a coordenada. Niveles negativos: n·x con x ∈ X₋ tiene nivel
−n; con x₁, …, x₄ ∈ X₋, el fondo o = x₁ + x₂ + x₃ + x₄ (nivel −4) y Ω =
0 dan un espacio de Hilbert cuyos puntos son o − xᵢ (nivel −3). Si X₋ es
finito falla Ax3.a, y si X₊ es finito falla Ax3.b. Todo par tiene m, no
tiene rombos y no es de exponentes en ninguna base.

**Familia de ortantes.** Cada coordenada i ∈ I tiene un tipo: entera,
positiva o negativa. Objetos: los v : I → ℤ de soporte finito con vᵢ ≥ 0
en las positivas y vᵢ ≤ 0 en las negativas. Nivel: Σvᵢ. t: sumar un
vector canónico. u: orden coordenada a coordenada. Sean U⁻ las
coordenadas sin cota inferior (no positivas) y U⁺ las sin cota superior
(no negativas).

- Cumple el sistema mínimo si y solo si U⁻ y U⁺ son infinitos. Si U⁻ es
  finito falla Ax3.a: al bajar a niveles negativos no quedan coordenadas
  nuevas.

- Con U⁻ y U⁺ infinitos vale el grupo I de Hilbert generalizado en todo
  nivel; es distributivo y sin pares sin m.

- Es de exponentes si y solo si todas las coordenadas son enteras.
  Contiene a ℤ^(ℕ) (todas enteras) y al monoidal (positivas en X₊,
  negativas en X₋).

**Lin K (subespacios conmensurables; con K = ℝ, los conglomerados en
ℝⁿ).** Sea V = K^(ℤ), con base (eᵢ), y la cola Sₙ = ⟨eᵢ : i \< n⟩.
Objetos: los subespacios W con S_a ⊆ W ⊆ S_b para algunos enteros a ≤ b.
Nivel: δ(W) = a + dim(W/S_a), así que δ(Sₙ) = n. u: inclusión; ↑ = suma,
↓ = intersección; Ax4 es la fórmula de Grassmann relativa. Niveles
negativos: S₋₃ tiene nivel −3 y S₋₃ + ⟨e₅⟩ nivel −2. La ventana entre
S_a y S\_(a+n) es el retículo de subespacios de Kⁿ, así que cada ℝⁿ
aparece en todas las alturas de ℤ. Es modular pero no distributivo
(rombo M₃). Con K = 𝔽₃ cada recta sobre un fondo tiene cuatro puntos y
no hay separación compatible.

**Af K (modelo afín).** Objetos: los W de Lin K no contenidos en el
hiperplano H = {f : f(0) = 0}. Lo demás, restringido de Lin K. Dos
objetos tienen cota inferior común si y solo si W ∩ W′ no está contenido
en H. Lectura: W corresponde al subespacio afín W ∩ {f(0) = 1}. Niveles
negativos: para a ≤ 0, S_a + ⟨e₀⟩ tiene nivel a + 1. Los no secantes son
las paralelas afines usuales.

**DosH K.** Objetos: los W de Lin K no contenidos en H₀ = {f(0) = 0} ni
en H₁ = {f(1) = 0}. Niveles negativos: para a ≤ 0, S_a + ⟨e₀ + e₁⟩ tiene
nivel a + 1. Es el espacio proyectivo sin dos hiperplanos: el corte de
dos rectas puede caer en H₀ o en H₁, y ≍ deja de ser transitiva, como en
una geometría hiperbólica. Cumple el sistema mínimo y el grupo I de
Hilbert en todo nivel.

**LibreP.** Objetos: los racionales 2s, 3s o 6s con s ∈ ℚ₊ sin factores
2 ni 3; en exponentes, v₀, v₁ ∈ {0, 1} no ambos nulos. Nivel, t y orden:
los de ℚ₊ restringidos. Pares sin m: 2s y 3s′. Por ejemplo 2/7 ≍ 3/7
(nivel 0), con M = δ(6/7) = 1 y d = 0. Niveles negativos: 2/5^k tiene
nivel 1 − k. Detalle en la pestaña «Modelo LibreP (con paralelas)».

## Modelos que fallan algún axioma

- **Bloques:** vectores de soporte finito sobre dos bloques infinitos de
  coordenadas, con todas las coordenadas negativas en un mismo bloque.
  Cumple Ax1–Ax4 y falla Ax5. Con P₀ = −e(0,0), P₁ = −e(1,0), P₂ =
  −e(0,1), de nivel −1: P₀ ≍ P₁ ≍ P₂ y P₀ no ≍ P₂.

- **Duplicado del 0:** ℤ^(ℕ) más un objeto nuevo a′ de nivel 0 con los
  mismos predecesores que 0 y un solo sucesor e₀. Falla Ax1: a′ ≅ 0, 0 t
  e₁ y no a′ t e₁.

- **Productos con ℤ^(ℕ):** F × ℤ^(ℕ) con F finito y δ = rango de F + Σv.
  Corbata (dos cotas superiores minimales incomparables): falla Ax2.
  Hexágono (no modular, M = 3 ≠ 1 + 1 − 0): falla Ax4. Gancho (pares sin
  cota inferior sin no secantes debajo): falla Ax5.

- **Cajas:** Caja≥ = {v : vᵢ ≥ 0 para i ≥ 2} y Caja≤ = {v : vᵢ ≤ 0 para
  i ≥ 2}. Las coordenadas 0 y 1 son libres, así que k·e₀ tiene nivel k ∈
  ℤ. Caja≥ falla Ax3.a y Caja≤ falla Ax3.b.

- **Un solo nivel:** un objeto de nivel d = −3 con t = ∅. Cumple D0 y
  Ax1–Ax5; falla solo el Axioma D.

- **ℤ × ℤ y ℤ × {0, 1}:** el primero cumple Ax1, Ax2, Ax4 y Ax5 pero no
  Ax3 (solo dos direcciones); el segundo falla Ax2.

Verificación: Lean 4 con Mathlib, sin sorry, con solo los axiomas
estándar.

# Estado de la hipótesis opción 1

Al 20 de diciembre de 2026 el sistema de la opción 1 es la base mínima:
el Axioma D y Ax1–Ax5, siete enunciados independientes. Nada de lo que
sigue agrega axiomas, y todo vale en niveles negativos. La fuente es el
documento consolidado (66 páginas) y su proyecto Lean (441 resultados
sin sorry, con solo los axiomas estándar).

## Qué es teorema

| Resultado                                                                   | Pestaña                                              |
|-----------------------------------------------------------------------------|------------------------------------------------------|
| D1, D2 y objetos en todos los niveles de ℤ                                  | [Base mínima: el Axioma D](#_Ref000000002)           |
| Independencia de D, Ax1, Ax2, Ax3.a, Ax3.b, Ax4, Ax5                        | [Base mínima: el Axioma D](#_Ref000000002)           |
| Transitividad del paralelismo por dirección                                 | [Paralelas por dirección y Playfair](#_Ref000000001) |
| Unicidad de Playfair                                                        | [Paralelas por dirección y Playfair](#_Ref000000001) |
| II.1–II.4 de Hilbert, dada una separación compatible                        | [Orden por separación (grupo II)](#_Ref000000003)    |
| Retículo modular sobre toda cota, fórmulas de cadena, teorema de incidencia | [Retículo y distributividad mínima](#_Ref000000004)  |
| Recíproco de Dedekind y condición mínima de distributividad                 | [Retículo y distributividad mínima](#_Ref000000004)  |
| Propiedad fundamental de la congruencia, regularidad pivotal, lema de corte | [Congruencia, pivotes y cociente](#_Ref000000005)    |

## Qué no decide el sistema mínimo

| Propiedad                                        | Vale en                                        | Falla en                           |
|--------------------------------------------------|------------------------------------------------|------------------------------------|
| Existencia de Playfair                           | Af K                                           | LibreP, Lin K                      |
| Transitividad de ≍ (no secantes)                 | Af K, LibreP, Lin K                            | DosH K                             |
| Distributividad                                  | ℚ₊, ortantes, monoidal; LibreP sobre toda cota | Lin K (rombos)                     |
| Existencia de una separación compatible no vacía | Lin ℚ, Lin ℝ                                   | Lin 𝔽₃ y los modelos distributivos |

Los modelos están definidos en [Catálogo de modelos](#_Ref000000006).

## Vocabulario

- **Paralelas (∥):** mismo nivel y la misma dirección común con todo
  objeto. Es transitiva.

- **No secantes (≍):** mismo nivel, sin cota inferior común y supremo un
  nivel más arriba (o congruentes). Es la relación que las pestañas
  anteriores llaman «paralelas»; no es transitiva en general.

- En las pestañas «Modelo LibreP (con paralelas)», «Consecuencias de Ax4
  y Ax5» y «Modelos sin paralelas», «paralelas» se lee como «no
  secantes». En los modelos donde todo par tiene m, y también en LibreP
  y Af K, las dos nociones coinciden.

## Preguntas abiertas

1.  Describir los subretículos sin rombos de Af K y DosH K.

2.  Si la condición AxO2 de una separación compatible se deduce de AxO1
    junto con el sistema mínimo.

3.  Formalizar en Lean la proposición sobre el operador p, que tiene
    prueba escrita.

Hay trabajos en curso sobre el orden, los grupos III–V de Hilbert y
modelos no euclidianos; se sumarán a este Doc cuando estén terminados.
