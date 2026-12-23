# Cambios para el consolidado (espacio igual a Kⁿ)

1. Integrar antes `seccion-planos-pequenos.tex` y `seccion-plano-K2.tex` (sin los ocho puntos), porque
   esta sección cita `H.T plano K2`. Conviene integrar también `hilbert-III-V/latex/seccion-anillo-LinK.tex`,
   que prueba que el anillo de `Lin K` es `K` (lo usa la prueba de `H.P lin Kn`).
2. Agregar `seccion-espacio-Kn.tex` después de «El plano es $K^2$». Etiquetas nuevas: `H.S espacio Kn`,
   `H.L prisma`, `H.T sin plano`, `H.T espacio Kn`, `H.T anillo unico`, `H.T vy completo`, `H.P Rn`,
   `H.P lin Kn`. Cita `H.T vy`, `H.T nodes` y `H.T plano K2`.
3. En la presentación, donde dice «(parte geométrica de Veblen--Young)»: el teorema ya está completo,
   también la mitad algebraica y el recíproco.
4. En la subsección «Desargues en todo plano de un espacio», frase final: la otra mitad está en
   `H.S anillo` y `H.S espacio Kn`.
5. Tabla del Apéndice Lean, fila nueva: `EspAf.prisma`, `EspAf.T_indep`, `EspAf.mul_indep`,
   `EspAf.sumaE_asoc`, `EspAf.espacio_Kn`, `EspAf.anillo_unico`, `EspAf.isoTotal`, `veblen_young`,
   `espacio_Rn`, `lin_espacio_Kn`.
6. `seccion-plano-K2.tex` escribe el supremo con `\vee`; el consolidado usa `\Up`. Conviene unificarlo al integrar.
7. En `lean_publico`: agregar la carpeta `EspacioKn` (8 archivos). Importa `HilbertIIIV.Pequenos`,
   `HilbertIIIV.ContinuidadAnillo` y `HilbertIIIV.PequenosLin` en sus versiones de `planos-pequenos`, y
   `HilbertIIIV.AnilloLin` de `hilbert-III-V`.
