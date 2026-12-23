# Cambios para integrar «Orden entre fondos» en el consolidado

Los aplica la tarea del consolidado; `inserta-en-copia.py consolidado.tex salida.tex` los hace todos sobre una copia
(probado con la versión de 103 p. del 22-12, resultado en `prueba-consolidado-con-seccion.pdf`).

1. Sección nueva `seccion-orden-fondos.tex` (rótulos `EF.*`, `sec.ordenfondos`), después de «Pasch y perspectividad», al final de la Parte II.
2. Apéndice C: el ítem «Orden entre fondos» queda resuelto. Se reemplaza por `abiertos-item.tex` (una pregunta más chica, que aparece en la Observación `EF.O balance` e)). Si se prefiere no listar esa pregunta, quitar el ítem y el punto e).
3. Apéndice B: filas de `apendice-lean-filas.tex` y `\texttt{OrdenFondos}` en la lista de bibliotecas.
4. Presentación: la Parte II llega hasta `sec.ordenfondos`, con una frase sobre el orden entre fondos.
5. Sección de orden: una frase tras la Definición `O.D compatible` que remite a la sección nueva.
6. Teorema `OF.T local`: la composición por el cociente de Af K y DosH K, para K ordenado, ya está en Lean (`afin_mixta`, `dosH_mixta`).
7. Lean: copiar `lean/OrdenFondos/` a `lean_publico` y agregar al `lakefile.toml`:

       [[lean_lib]]
       name = "OrdenFondos"
       globs = ["OrdenFondos.+"]

   y `"OrdenFondos"` a `defaultTargets`. `OrdenFondos/Resumen.lean` imprime los axiomas (`lean/axiomas.log`).
