# Orden sobre el sistema final (sección para el consolidado)

Entregables:
- latex/seccion-orden-final.tex: sección «Orden: existencia, independencia y modelos», va justo después de «Orden y grupo II de Hilbert» (antes de \parte{Parte III}). Usa macros y rótulos del consolidado; rótulos propios OF.*.
- latex/apendice-lean-filas.tex: filas para la tabla de correspondencia con Lean.
- latex/prueba-consolidado-con-seccion.pdf: el consolidado del 20-12 con la sección insertada (74 p.), pdflatex 3 pasadas, sin errores ni referencias indefinidas (la única caja sobrellena es del texto existente).
- lean/: proyecto Lake (copia de lean_publico + biblioteca OrdenFinal). lake build OK, sin sorry; 51 #print axioms estándar en axiomas_ordenfinal.log.

Resultados: rectas finitas sin separación, infinitas con separación, caracterización de AxO1; multiplicación por b como proyectividad (todo nivel); cuadrados del lado de 1; Lin ℂ sin orden compatible en todo nivel; independencia: AxO1 no sale del sistema (Lin F_q), ni del sistema + AxO2 (relación vacía), AxO2 no sale del sistema + AxO1 (Lin ℂ); Lin K ordenado cumple AxO1+AxO2 (Lin ℝ); D ≡ 0 ⇒ orden trivial (ℚ₊, LibreP en Lean); Af/DosH: conjuntos superiores = Lin K (Lean) + transporte por isos (Lean).
Abiertos: II.4 en cartas ⇒ AxO2?; caso general Lin K ⇔ K ordenable (clásico); independencia de Ax1 con orden; coherencia entre fondos.
