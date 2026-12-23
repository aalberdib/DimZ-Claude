# Cambios para el consolidado (planos pequeños)

1. Reemplazar completa la subsección «Coordenadas: el anillo de división de un plano desarguesiano»
   por `seccion-planos-pequenos.tex`. Conserva las etiquetas `H.T grupo`, `H.T anillo` y
   `H.T anillo ventana`; agrega `H.T finitos`, `H.T orden2` y `H.T pequenos`.
2. En la introducción, donde dice «el anillo de división de coordenadas de un plano desarguesiano con
   al menos ocho puntos por recta», quitar «con al menos ocho puntos por recta».
3. En la tabla del Apéndice Lean, fila de esos teoremas: agregar `T_conm`, `tercera_paralela`,
   `anillo_en_ventana_tres`, `conm_de_finita`, `orden_potencia_primo`, `desPl_orden2`, `lin_card`,
   `planos_en_todo_nivel`; quitar `libre_de_puntos`, `anillo_en_ventana`, `anillo_en_ventana_inf`.
4. Al integrar `hilbert-III-V/latex/seccion-plano-K2.tex`: en el Teorema `H.T plano K2` borrar «cuyas
   rectas tengan al menos ocho puntos» y citar en Lean `plano_K2_en_ventana_tres`.
5. En `lean_publico/HilbertIIIV`: reemplazar `Traslaciones`, `Homotecias` y `Anillo` por los de
   `planos-pequenos/lean/HilbertIIIV`, y agregar `Plano`, `Pequenos`, `PequenosLin` y
   `AxiomasPequenos`. `OrdenAnillo`, `Continuidad` y `ContinuidadAnillo` compilan sin cambios sobre
   los nuevos. `Libre` no cambia. `PequenosLin` importa `Dimz.Lineal`, que ya está en `lean_publico`.
6. La observación final anterior decía que falta identificar el plano con D². Ya está en la sección
   de K²; por eso aquí no aparece.
