# Índice de `dimz/paper/Propuesta_6.1_utf8.tex` (Ver 6.1)

Fuente: proyecto dimz-inicio, solo lectura; extraído el 2026-12-20. Tamaño 399 671 bytes.

## Convenciones de numeración del documento

- Todas las secciones y subsecciones son `\section*` / `\subsection*` (sin número automático); el número aparece escrito a mano en el título (p. ej. "9. Propiedad fundamental...").
- `\newtheorem{teo}{Teorema}` y `\newtheorem{defi}[teo]{Definición}`: Definiciones (y Teoremas, aunque no se usa el entorno `teo`) comparten un contador **global**, sin reinicio por sección.
- `\newtheorem{prop}{Proposición}`: contador **global**. El "Teorema de Incidencia" es un entorno `prop` (Proposición 65). No se usan los entornos `teo`, `lema` ni `coro`.
- `\newtheorem{ejem}{Ejemplo}`: contador global. `\newtheorem{axiom}{Axioma}`: contador global (Ax1=1, Ax2=2, Ax3=3); algunos "Axiomas" de la Sec. 11 (Ax1c, Ax2c, Ax3c) son entornos `prop`.
- Observaciones: el entorno `obs` es **sin número** (`\newtheorem*`); además hay listas `description` con rótulos manuales "Obs x.y". Se listan ambos.
- Los números de abajo son los que imprime LaTeX al compilar (contados en orden de aparición de los entornos).

## Resumen por sección

| Sección | Definiciones | Proposiciones | Ejemplos | Axiomas | Obs (rótulos manuales) | entornos `obs` sin número |
|---|---|---|---|---|---|---|
| Abstract (sin número) | — | — | — | — | — | — |
| Introducción (sin número) | — | — | — | — | — | — |
| Conceptos a Generalizar (sin número) | — | — | — | — | — | — |
| 1. Estructura de Conglomerado | 1–7 | 1–8 | 1 | — | 0.1-0.5, 1.1-1.9, 1.11-1.16 | — |
| 2. Congruencia y Axioma de Coherencia | 8–9 | 9–12 | — | 1 | 2.1-2.8 | — |
| 3. Relación $u$ y operadores $u^*, u_*$ | 10–12 | 13–16 | — | — | 3.1-3.4, 3.5-3.14 | — |
| 4. Axiomas de Incidencia | 13–14 | 17–28 | 2 | 2 | 4.1-4.10 | 4 |
| 5. Operadores $\uparrow$ y $\downarrow$ | 15 | 29–40 | — | — | 5.1-5.8 | — |
| 6. Axiomas de construcción | — | 41–43 | — | 3 | 6.1-6.6 | — |
| 7. Ejemplo de aplicación | — | — | 3–10 | — | — | — |
| 8. Operador $p$ | 16 | 44–47 | — | — | 8.1-8.8 | — |
| 9. Propiedad fundamental de $\cong$ en $\Z$-espacios | — | 48–55 | — | — | — | — |
| 10. Generalización de $M$, $m$, $\uparrow$ y $\downarrow$ | 17–21 | 56–65 | — | — | 10.0.1-10.0.7, 10.1-10.4, 10.5-10.10 | 4 |
| 11. Versión conjuntista de la Axiomática | 22–24 | 66–71 | 11 | — | 11.1-11.6, 11.7-11.12 | — |
| 12. Relaciones y resultados complementarios | 25–32 | 72–85 | — | — | 12.1-12.5, 12.6-12.12, 12.13-12.22, 12.23-12.29, 12.30-12.31, 12.32-12.33, 12.34 | 6 |
| 13. Subconjuntos de Conglomerados | 33–35 | — | — | — | 13.1-13.3, 13.4-13.6, 13.7-13.10 | — |
| 14. Relaciones entre Conglomerados | 36–42 | 86–93 | — | — | 14.1-14.5 | 2 |
| 15. Regularidad pivotal | 43–46 | 94–98 | — | — | 15.1-15.2 | 1 |
| 16. Modularidad y Distributividad de $\uparrow$ y $\downarrow$ | 47 | 99–108 | — | — | 16.1-16.3 (más un ítem rotulado "10.4") | — |
| 17. Cardinalidad de los $\Z-$espacios y subconjuntos | 48 | 109–113 | — | — | 17.1-17.4 | — |
| 18. Conglomerados $m(x,k), M(x,k)$ | 49 | 114 | — | — | 18.1-18.3 | — |
| 19. Conjuntos linealizables | 50–53 | 115–118 | — | — | 19.1-19.6 | 2 |
| Resumen de la Axiomática planteada (sin número; solo reenuncia Ax1, Ax2, Ax3, sin pruebas) | — | — | — | — | — | — |
| Agradecimiento final y Bibliografía (thebibliography, 11 entradas) | — | — | — | — | — | — |

## Detalle: secciones, subsecciones y entornos numerados (con su `\label`)

### Abstract (sin número)

### Introducción (sin número)

### Conceptos a Generalizar (sin número)

### 1. Estructura de Conglomerado
Subsecciones: Conglomerado y su Estructura · Relación $t$ · Observaciones y Comentarios · Propiedades · Operadores $t_*$ y $t^*$
- Definición 1: `1.D.Conglomerado`
- Proposición 1: `1.P.Delta no vacia`
- Definición 2: `1.D.Relacion equiv`
- Proposición 2: `1.P.Equiv es de equivalencia`
- Definición 3: `1.D.Conglomerado barra`
- Definición 4: `1.D.Brackets`
- Proposición 3: `1.P.Brackets independiente del rep de clase`
- Definición 5: `1.D.Definicion t`
- Ejemplo 1: `(Canedo Q+)`
- Proposición 4: `1.P.Delta sobreyectiva`
- Proposición 5: `1.P.Brackets es inyectiva`
- Definición 6: `1.D Z-espacio`
- Proposición 6: `1.P.Elementos diferentes`
- Proposición 7: `1.P.Escala hacia arriba`
- Proposición 8: `1.P.Escala hacia abajo`
- Definición 7: `1.D.Operadores t*`

### 2. Congruencia y Axioma de Coherencia
Subsecciones: Observaciones y Comentarios · Propiedades
- Definición 8: `2.D.Semicongruencia`
- Definición 9: `2.D.Congruencia`
- Axioma 1: `Ax1 coherencia`
- Proposición 9: `2.P.Prop Ini Congruencia`
- Proposición 10: `2.P.Cong de eq`
- Proposición 11: `2.P.Semicong de orden`
- Proposición 12: `2.P. Cong es compatible con t`

### 3. Relación $u$ y operadores $u^*, u_*$
Subsecciones: Observaciones y Comentarios · Propiedades · Operadores $u^*$ y $u_*$
- Definición 10: `3.D.Definicion u`
- Proposición 13: `3.P Prop Basicas de u`
- Proposición 14: `3.P Compatibilidad de u con cong`
- Proposición 15: `3.P Rel u de orden`
- Proposición 16: `3.P Existencias para u`
- Definición 11: `3.D.Definicion u*`
- Definición 12: `3.D Orbitas`

### 4. Axiomas de Incidencia
Subsecciones: Definiciones de m y M · Observaciones y Comentarios · Propiedades
- Definición 13: `4.D Definicion de dim de un conjunto`
- Proposición 17: `4.P Restricciones de delta de u`
- Proposición 18: `4.P. Existencia de m`
- Ejemplo 2: ``
- Definición 14: `4.D Definicion M y m`
- Proposición 19: `4.P existe m ssi u* no vacio`
- Proposición 20: `4.P Ecuaciones fundamentales con M y m`
- Axioma 2: `Ax2 incidencia`
- Proposición 21: `4.P Prop fundamental de m y M (antes def)`
- Proposición 22: `4.P.Prop basicas de M y m`
- Proposición 23: `4.P.A y B en x implican congruentes`
- Proposición 24: `4.P.Desigualdades con m y M`
- Proposición 25: `4.P.Congruencia implica igualdad de m y M con un tercero`
- Proposición 26: `4.P Propiedad de m y M para unicidad`
- Proposición 27: `4.P.Unicidades para flechas`
- Proposición 28: `4.P u* subconj u* grande`

### 5. Operadores $\uparrow$ y $\downarrow$
Subsecciones: Observaciones y Comentarios · Propiedades
- Definición 15: `5.D.Definiciones de flechas`
- Proposición 29: `5.P.Proposiciones basicas de flecha arriba`
- Proposición 30: `5.P.Propiedades basicas de flecha abajo`
- Proposición 31: `5.P.Congruencia implica congruencia de flechas`
- Proposición 32: `5.P Congruencia implica igualdad de M y m`
- Proposición 33: `5.P. Operadores u* de flecha arriba y abajo`
- Proposición 34: `5.P Propiedad de flechas con u`
- Proposición 35: `5.P u se preserva en flechas con otro objeto`
- Proposición 36: `5.P Flechas compatibles con u`
- Proposición 37: `5.P u cumple D2`
- Proposición 38: `5.P Escalabilidad de flechas`
- Proposición 39: `5.P Propiedad fundamental de Flechas`
- Proposición 40: `5.P Ecuaciones de delta de flecha arriba`

### 6. Axiomas de construcción
Subsecciones: Observaciones · Propiedades
- Axioma 3: `Ax3 construcción`
- Proposición 41: `6.P.Existencia no congruente`
- Proposición 42: `6.P.Existe B en y tal que existe m`
- Proposición 43: `5.P Existen B y C que son flechabajo de A`

### 7. Ejemplo de aplicación
Subsecciones: Axiomas de Incidencia de Hilbert · Nociones previas · Demostración de los Axiomas de Incidencia de Hilbert
- Ejemplo 3: `Axioma 1 de Hilbert`
- Ejemplo 4: `Axioma 2 de Hilbert`
- Ejemplo 5: `Axioma 3 de Hilbert`
- Ejemplo 6: `Axioma 4 de Hilbert`
- Ejemplo 7: `Axioma 5 de Hilbert`
- Ejemplo 8: `Axioma 6 de Hilbert`
- Ejemplo 9: `Axioma 7 de Hilbert`
- Ejemplo 10: `Axioma 8 de Hilbert`

### 8. Operador $p$
Subsecciones: Observaciones y Comentarios · Propiedades de p
- Definición 16: `8.D. Definicion de operador p`
- Proposición 44: `8.P Relacion de p con u`
- Proposición 45: `8.P.Congruencia compatible con p`
- Proposición 46: `8.P Cong implica igualdad de p`
- Proposición 47: `8.P p de flechas`

### 9. Propiedad fundamental de $\cong$ en $\Z$-espacios
Subsecciones: Propiedades de $M$ y $m$ relacionados con $\cong$ · Propiedades de $\uparrow$ y $\downarrow$ relacionadas con $\cong$ · Propiedad fundamental de $\cong$ (solo en toc, sin \subsection*)
- Proposición 48: `9.P.M es x si y solo si cong`
- Proposición 49: `9.P.m es x si y solo si cong`
- Proposición 50: `9.P.Cong ssi t*arriba iguales`
- Proposición 51: `9.P.Cong ssi para todo u*arriba iguales`
- Proposición 52: `9.P.Cong ssi para todo u*abajo iguales`
- Proposición 53: `9.P.Cong ssi existe u*abajo iguales`
- Proposición 54: `9.P.Cong ssi existe u*arriba iguales`
- Proposición 55: `9.P.Propiedad fundamental de Cong`

### 10. Generalización de $M$, $m$, $\uparrow$ y $\downarrow$
Subsecciones: Observaciones y comentarios · Definiciones generalizadas · Observaciones Adicionales · Órbitas Generalizadas · Teorema de Incidencia
- Proposición 56: `10.P Asociatividad de flecha arriba`
- Proposición 57: `10.P Asociatividad general de flecha arriba`
- Proposición 58: `10.P Asociatividad de flecha abajo`
- Proposición 59: `10.P Condicion de flecha abajo`
- Definición 17: `10.D Condicion de asociatividad general`
- Proposición 60: `10.P Asociatividad general de flecha abajo`
- Proposición 61: `10.P Condicion General de flecha abajo`
- Definición 18: `10.D M y m para n-objetos`
- Definición 19: `10.D Flechas para n-objetos`
- Proposición 62: `10.P u* para flechas generalizadas`
- Definición 20: `10.D Orbitas generalizadas`
- Proposición 63: `10.P.M de flecha arriba generalizada`
- Proposición 64: `10.P.m de flecha abajo generalizada`
- Definición 21: `10.D.M y m de conjuntos finitos`
- Proposición 65: `10.T Teorema de Incidencia`

### 11. Versión conjuntista de la Axiomática
Subsecciones: Relación $w$ · Axiomas alternativos
- Definición 22: `11.D w*`
- Proposición 66: `11.P w conmutados iguales implica congruencia`
- Proposición 67: `11.P Congruencia ssi igualdad w y u`
- Definición 23: `11.D w generalizado`
- Proposición 68: `11.P Congruencia ssi w igual u`
- Proposición 69: `11.Ax1c`
- Proposición 70: `11.Ax2c`
- Proposición 71: `11.Ax3c`
- Definición 24: `11.D Conglomerado de Incidencia`
- Ejemplo 11: `(Canedo20a, Cuerpo de fracciones de DFU)`

### 12. Relaciones y resultados complementarios
Subsecciones: Relación $e_{\mathcal{C}}$ · Separación de $u_*$ · Separación de $[x]$ y $t_*$ · Separación de $\mathcal{C}$
- Definición 25: `12.D.eC`
- Proposición 72: `12.P.eC de equivalencia`
- Definición 26: `12.D.Clases de eC`
- Proposición 73: `12.P Existen dos objetos en (A)C`
- Proposición 74: `12.P Propiedades de clases de eC`
- Proposición 75: `12.P Congruencias en objetos de clases eC en [x]`
- Proposición 76: `12.P Separacion de u*_x`
- Definición 27: `12.D Definicion de up* y un*`
- Proposición 77: `12.P Propiedades de up* y un*`
- Definición 28: `12.D Definicion de cp* y cn*`
- Proposición 78: `12.P Propiedades de cp* y cn*`
- Definición 29: `12.D Definicion de wp* y wn*`
- Proposición 79: `12.P Propiedades de wp* y wn*`
- Proposición 80: `12.P Separacion de [x]`
- Definición 30: `12.D definicion de wp y wn`
- Proposición 81: `12.P Propiedades de wp y wn`
- Definición 31: `12.D definicion de up y un`
- Proposición 82: `12.P Propiedades de up y un`
- Definición 32: `12.D definicion de cp y cn`
- Proposición 83: `12.P Propiedades de cp y cn`
- Proposición 84: `12.P Separacion de u* general`
- Proposición 85: `12.P Separacion de conglomerado`

### 13. Subconjuntos de Conglomerados
Subsecciones: SubConglomerado · Subestructura de Conglomerado · SubConglomerado de Incidencia
- Definición 33: `13.D SubConglomerado`
- Definición 34: `13.D Subestructura de Conglomerado`
- Definición 35: `13.D SubConglomerado de Incidencia`

### 14. Relaciones entre Conglomerados
Subsecciones: Relaciones p-dim · Relaciones t-dim · Relaciones-T · Funciones de Conglomerado o c-Funciones · Congruencia en relaciones
- Definición 36: `14.D p-dim`
- Proposición 86: `14.P identidad es pdim`
- Proposición 87: `14.P inversa de pdim`
- Proposición 88: `14.P composicion de pdim`
- Definición 37: `14.D t-dim`
- Proposición 89: `14.P pdim es tdim`
- Definición 38: `14.D Relacion-T`
- Proposición 90: `14.P Propiedades de Relacion-T`
- Proposición 91: `14.P Propiedades de Relacion-T inversa y sobreyectiva`
- Definición 39: `14.D Funciones de Conglomerado`
- Definición 40: `14.D Tipos de c-Funciones`
- Definición 41: `14.D c-Funciones inyectivas, sobreyectivas y biyectivas`
- Proposición 92: `14.P Funcion-C biyectiva es invertible`
- Definición 42: `14.D Congruencia en relaciones`
- Proposición 93: `14.P Congruencia en relaciones es de equivalencia`

### 15. Regularidad pivotal
- Definición 43: `15.D Par 1-pivotal`
- Proposición 94: `15.P Propiedades de objetos pivotales`
- Proposición 95: `15.P Lema de C-Regularidad`
- Definición 44: `15.D 1-Pivotes`
- Proposición 96: `15.P Propiedades de 1-Pivotes`
- Proposición 97: `15.P Biyeccion entre Pivotes`
- Definición 45: `15.D Pares de pivotes`
- Definición 46: `15.D Funciones 1-pivotales`
- Proposición 98: `15.P Extension de pares pivotales`

### 16. Modularidad y Distributividad de $\uparrow$ y $\downarrow$
Subsecciones: Modularidad simple · Distributividad simple · Distributividad múltiple
- Proposición 99: `16.P Modularidad de C`
- Proposición 100: `16.P Semi distributividad de flechas`
- Proposición 101: `16.P Equivalencia de la Distributividad de flechas`
- Proposición 102: `16.P Distributividad de flechas`
- Proposición 103: `16.P Igualdad larga de dimensiones con flechas`
- Proposición 104: `16.P Lema de Distributividad`
- Definición 47: `16.D Condiciones de Distributividad General`
- Proposición 105: `16.P Propiedades de flechas generalizadas`
- Proposición 106: `16.P Semidistributividad general`
- Proposición 107: `16.P Distributividad General de flechas`
- Proposición 108: `16.P Simetria de distributividad General`

### 17. Cardinalidad de los $\Z-$espacios y subconjuntos
- Definición 48: `17.D c-Cardinalidad`
- Proposición 109: `17.P c-cardinalidad de conjuntos anidados`
- Proposición 110: `17.P c-cardinalidad es menor o igual a cardinalidad`
- Proposición 111: `17.P Funciones de conglomerados biyectivas preservan c-cardinalidad`
- Proposición 112: `17.P [x] al menos numerable`
- Proposición 113: `17.P t* al menos numerable`

### 18. Conglomerados $m(x,k), M(x,k)$
- Definición 49: `18.D Conglomerados m(x,k), M(x,k)`
- Proposición 114: `18.P M en un conglomerado m(x,k)`

### 19. Conjuntos linealizables
Subsecciones: Definiciones iniciales · Propiedades generales · Relación $\oe$
- Definición 50: `19.D Definicion de conj. linealizable y rayo`
- Proposición 115: `19.P Propiedades basicas de Rayos`
- Definición 51: `19.D Relaciones de orden en linealizables`
- Proposición 116: `19.P Relaciones basicas de las relaciones de orden`
- Proposición 117: `19.P Tricomia de las relaciones de orden`
- Proposición 118: `19.P Relaciones de orden con tres objetos`
- Definición 52: `19.D Relacion oe y esta ent`
- Definición 53: `19.D esta entre e intervalos`

### Resumen de la Axiomática planteada (sin número; solo reenuncia Ax1, Ax2, Ax3, sin pruebas)

### Agradecimiento final y Bibliografía (thebibliography, 11 entradas)

## Totales

Definiciones: 53 · Proposiciones: 118 · Ejemplos: 11 · Axiomas (entorno `axiom`): 3

Después de la Sección 19 no hay secciones 20+ ni apéndices con resultados: solo una sección sin número "Resumen de la Axiomática planteada" (reenuncia Ax1–Ax3, sin pruebas), una página de agradecimiento y la bibliografía.
