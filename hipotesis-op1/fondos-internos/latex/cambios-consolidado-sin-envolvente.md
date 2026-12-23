# Cambios para el consolidado (vueltas 4 y 5: haz y modelo sin envolvente)

Reemplaza a cambios-consolidado-haz.md (la sección del haz se revisó). Probado en una copia de
consolidado/latex/partes del 2026-12-22 (con el Apéndice C de 1 ítem además del nuestro):
principal.tex compila con 0 errores, 0 referencias indefinidas, 0 cajas desbordadas, 120 páginas
(prueba-insertada-sin-envolvente.pdf).

1. partes/04c-noeuclidiana.tex, antes de `\subsection{Resumen}\label{NE.S resumen}`: insertar
   seccion-haz.tex y, a continuación, seccion-sin-envolvente.tex.
   Etiquetas nuevas: FI.D haz, FI.T haz, FI.O haz, FI.D bloques, FI.T bloques, FI.E witt, FI.T witt,
   FI.T config, FI.P libre, FI.C sin envolvente.
2. partes/04c-noeuclidiana.tex, párrafo después del Corolario FI.C triangulo: reemplazar
   «La pregunta que queda (Apéndice~\ref{ap.abiertos}) es si todo modelo del sistema mínimo tiene una
   envolvente modular, es decir, si los ínfimos que faltan pueden agregarse siempre como objetos ocultos.»
   por
   «No todo modelo del sistema mínimo tiene una envolvente modular: los ínfimos que faltan no siempre
   pueden agregarse como objetos ocultos (Teorema~\ref{FI.T witt}).»
3. partes/04c-noeuclidiana.tex, párrafo después de FI.T falla: reemplazar
   «No se encontró ningún modelo así. Un contraejemplo no puede tener envolvente modular ni ser un modelo
   en que todo par tiene $m$.»
   por
   «Esa configuración aparece en modelos del sistema completo (Teorema~\ref{FI.T config} y
   Proposición~\ref{FI.P libre}); un modelo así no puede tener envolvente modular ni ser un modelo en que
   todo par tiene $m$.»
4. partes/11-abiertos.tex: quitar el ítem «Fondos ideales: envolvente modular y triángulos totalmente
   ideales» (problema cerrado en negativo). Si la presentación cuenta los abiertos, bajar la cuenta en uno.
5. partes/10-lean.tex: después de la fila de Teorema~\ref{FI.T falla}, agregar las filas de
   apendice-lean-filas-haz.tex y de apendice-lean-filas-sin-envolvente.tex.
6. Lean: fondos-internos/lean/FondosInternos/{PropiedadHaz,ProductoLocal,Bloques,Witt,TrianguloFalla}.lean
   (sin sorry); axiomas.log: 80 resultados, solo propext, Classical.choice, Quot.sound.

Probado en Lean: FI.T haz; FI.T bloques; FI.E witt (por cálculo dentro de Lean); FI.T witt (falla del haz
en todo nivel y sin envolvente modular); FI.T config (la propiedad del triángulo falla en toda geometría
de bloques con la configuración de cinco rectas).
En papel, no formalizado: FI.P libre (existencia de la geometría por completación libre), y por eso la
parte b) de FI.C sin envolvente. Citado: FI.O haz (Kahn 1980, Kantor 1974). Cálculo fuera de Lean: que en
W22 la propiedad del triángulo vale para todo triángulo de rectas de una capa.
