# Grupo I de Hilbert generalizado (ℝⁿ y niveles negativos) con la opción 1

Objetivo: los 8 axiomas del grupo I deben cumplirse, extendidos a ℝⁿ y a
dimensiones negativas, con la relación t y Ax3 intactos. Los enunciados pueden cambiar.

## Obstrucción (ya probada en la primera ronda)
Si "punto" es cualquier objeto de nivel 0, I1 clásico es falso: por Ax3.a, bajo un plano Ω y
para un punto A < Ω hay otro objeto C de nivel 0 con A ⇧ C = Ω (`no_hilbert_I1`). Dos objetos
de nivel 0 generan M(A,B), de nivel −m(A,B), y eso es 1 solo cuando m = −1. Por eso los
enunciados se relativizan a un fondo común.

## Formulación generalizada (GI)
Fondo o de cualquier nivel d (también negativo). Sobre o:
- punto: o ≤ p, δp = d+1 (con Ax1: equivale a t(o,p), `punto_iff_t`);
- recta: d+2; plano: d+3; espacio de dimensión n: o ≤ Ω, δΩ = d+n+1.
- Ventana generada (`Separa o Ω`): todo y de [o,Ω] distinto de Ω deja fuera un punto de [o,Ω].
Con d = −1 y n = 3 es la lectura clásica.

| Axioma | Enunciado generalizado | Estado | Lean |
|---|---|---|---|
| GI1 | dos puntos distintos sobre o están en la recta p ⇧ q | teorema, todo fondo | `GI1` |
| GI2 | esa recta es única | teorema, todo fondo | `GI2` |
| GI3 | tres puntos no colineales están en el plano p ⇧ q ⇧ s | teorema, todo fondo | `GI3` |
| GI4 | ese plano es único | teorema, todo fondo | `GI4` |
| GI5 | recta con dos puntos en un plano está en el plano | teorema, todo fondo | `GI5` |
| GI6 | dos planos de un espacio de dim. 3 con un punto común comparten una recta / otro punto | recta: todo espacio (`GI6_recta`); punto: espacio generado (`GI6`) |
| GI7 | toda recta tiene 2 puntos, todo plano 3 no colineales | teorema en espacio generado | `GI7_recta`, `GI7_plano` |
| GI8 | hay 4 puntos no coplanares | teorema en espacio generado | `GI8` |
| Existencia | sobre todo fondo, de todo nivel, hay espacio generado de cada dimensión n (ℝⁿ) | teorema, por Ax3.b | `existe_espacio`, `espacio_hilbert_en_todo_nivel` |

Herencia: subventanas de una generada son generadas (`sep_hered`, usa Ax4).
Ax usados: Ax2O (cota, a, b), Ax3O (a y b), Ax4 (ModularO). Ax5 y Ax1 no se usan (Ax1 solo
para leer "punto" como t).

## Puente con dimz
`Puente.lean`: para todo conglomerado 𝒞 de dimz con Ax2O y Ax3O, el cociente 𝒞/≅ es una
EstructuraO (`Puente.estructuraO`), y ModularO de dimz da el ModularO abstracto
(`Puente.modularO`). Todo lo anterior vale entonces en cualquier conglomerado de la opción 1.
Archivos de dimz usados sin cambios: Seccion1–4, OpcionBase, ModeloLibreP (de hipotesis-op1/lean),
RedModular, Conmensurables, Lineal (de hipotesis-op1/repr/lean). Compilan con mathlib master.

## Modelos
- Canedo / exponentes (ℚ₊): grupo I generalizado en todo nivel (`canedo_hilbert`); la ventana
  [o, o+4e₁] no es generada (`degenerada_no_generada`).
- LibreP (con paralelas, vía puente): grupo I generalizado en todo nivel (`libreP_hilbert`).
- Lin K (con K = ℝ contiene los ℝⁿ): TODA ventana es generada (`lin_separa`), así que GI1–GI8
  valen en cualquier ventana de altura 4 (`lin_hilbert`).

## Decisión abierta
- A. Ventanas generadas: sin axioma nuevo; GI6 (punto), GI7, GI8 se enuncian dentro de espacios
  generados, cuya existencia sobre todo fondo da Ax3.b. Canedo, LibreP y Lin ℝ cumplen.
- B. Axioma nuevo de complementos relativos (toda ventana generada): GI1–GI8 en toda ventana.
  Lin ℝ lo cumple (`lin_complementos`); Canedo no (`canedo_no_complementos`), así que se pierde
  ℚ₊ como modelo (y con él los modelos de exponentes).

Abierto: lectura afín con paralelas dentro de una ventana (quitar un hiperplano al infinito pide
rectas con ≥ 3 puntos; el tetraedro de Canedo tiene 2 por recta).

Build: 18490 jobs, sin sorry; #print axioms de 25 resultados nuevos: solo propext,
Classical.choice, Quot.sound (axiomas2.log).

## Decisión (18-12-2026)
Se eligió la alternativa A, ventanas generadas: GI6–GI8 se enuncian en espacios generados, sin axioma nuevo.
