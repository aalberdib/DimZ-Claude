# Pasch en todas las cartas ⟹ AxO2 (pregunta abierta del Apéndice C, ítem 2)

Resultado: **sí**. Con (O1), II.4 en todas las cartas equivale a (O2). Es local: (O1) y Pasch en
todas las cartas de un plano π sobre un fondo o (de cualquier nivel d ∈ ℤ) dan (O2) en π.
No se agrega ningún axioma.

Idea de la prueba:
1. Proyección paralela (Teorema PA.T paralela): en la carta de recta impropia h, con el centro Z en h,
   la proyección X ↦ (Z↑X)↓m conserva «entre». Dos usos de Pasch con la recta Z↑B: triángulo A C C'
   y luego triángulo A C' A'. Los casos «el punto está en Z↑C (o Z↑A)» son imposibles porque dos
   rectas por Z solo comparten Z, que no es afín. Casos degenerados: A = A' (punto común de ℓ y m) se
   resuelve en el primer paso; C = C' por simetría.
2. Para (O2) con AB // CD en ℓ y centro Z: se usa la carta h = Z↑D. Ahí D es el punto impropio de ℓ,
   AB // CD dice «C entre A y B», la proyección es paralela, y la imagen de D es el punto impropio de m.
3. Corolario: en Lin ℂ (y todo K con raíces cuadradas), en cada nivel n, toda relación con (O1) en el
   plano S_{n+3} sobre S_n falla Pasch en alguna carta de ese plano. Responde también la segunda parte
   de la pregunta («¿falla II.4 en Lin ℂ para toda relación con (O1)?»).

Entregables:
- latex/seccion-pasch-axo2.tex: sección «Pasch y perspectividad» (\label{sec.paschaxo2}), rótulos PA.*.
  Va **justo después de la sección «Orden: existencia, independencia y modelos» (sec.ordenfinal),
  inmediatamente antes de \parte{Parte III}**, precedida de \newpage.
- latex/apendice-lean-filas.tex: 3 filas para la tabla «Correspondencia con Lean», después de la fila de
  OF.T cuadrados / OF.T sin orden.
- latex/prueba-consolidado-con-seccion.pdf: copia del consolidado del 20-12 23:32 con la sección
  insertada; 86 p., pdflatex 3 pasadas, sin errores ni referencias indefinidas ni cajas sobrellenas.
- lean/: proyecto Lake (copia de orden-final/lean + biblioteca PaschAxO2: Equivalencia, LinC,
  Resumen). Sin sorry; 10 #print axioms solo estándar (axiomas_pasch.log). Compilado con
  lake build PaschAxO2.Equivalencia PaschAxO2.LinC.

Cambios sugeridos al resto del consolidado :
- Tabla de modelos de sec.ordenfinal, fila Lin ℂ: «II.4 abierto» → «II.1–II.3 valen con (O1); II.4
  falla en alguna carta de cada plano, en todo nivel (Corolario PA.C LinC)».
- «Preguntas abiertas» de sec.ordenfinal: quitar el primer ítem (II.4 ⟹ (O2)) o remitir a sec.paschaxo2.
- Apéndice C (Problemas abiertos): quitar el ítem 2 «Orden: II.4 y (O2)» (queda resuelto).
- Teorema O.T hilbert II: se puede añadir «y recíprocamente, con (O1), II.4 en todas las cartas da (O2)
  (Teorema PA.T equivalencia)».
- Observación OF.O clasico: queda formalizada la equivalencia entre Pasch en las cartas y la invariancia
  por perspectividades (no la caracterización por cuerpos ordenables, que sigue abierta).
- Correspondencia con Lean: añadir la biblioteca PaschAxO2 a la lista inicial.
- Af ℂ y DosH ℂ: el corolario se transporta igual que en OF.T local (en el texto, sin Lean propio).
