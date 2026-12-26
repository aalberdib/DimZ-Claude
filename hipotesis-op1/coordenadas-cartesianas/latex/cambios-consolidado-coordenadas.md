# Cambios para el consolidado: ejes y coordenadas en todo nivel

La vista previa `vista-previa-coordenadas.pdf` (8 páginas) se compiló sobre una copia del consolidado, sin referencias rotas.
El consolidado no se tocó.

1. **Sección nueva** «Sistemas de ejes y coordenadas en todo nivel» (`sec.coordenadas`): copiar `seccion-coordenadas.tex`
   como `partes/06b-coordenadas.tex` y agregar `\input{06b-coordenadas}` en `principal.tex` después de
   `\input{06-reticulo}`. Etiquetas nuevas con prefijo `CC.`. No define macros nuevas.
2. **`lean_publico`**: agregar la carpeta `CoordCart` (`Bloques`, `Prolonga`, `Completo`, `Ejes`, `Puente`, `Modelos`,
   `Axiomas`) y, en `lakefile.toml`, `"CoordCart"` en `defaultTargets` y
   ```toml
   [[lean_lib]]
   name = "CoordCart"
   globs = ["CoordCart.+"]
   ```
   Usa módulos que ya están: `Resto.Valuacion`, `Congruencia.Familias`, `Hilbert.Puente`, `Ax3Debil`, `SinRombos.Modelos`.
   No cambia ningún otro módulo.
3. **`10-lean.tex`**: en la lista de bibliotecas, después de `SinRombos`:
   `\texttt{CoordCart} (sistemas de ejes y coordenadas en todo nivel)`. En la tabla, después de la fila de
   `R.T afin dosH`:
   ```latex
   Teoremas~\ref{CC.T un eje mas}, \ref{CC.T equivale}, \ref{CC.T baja}, Proposiciones~\ref{CC.P independencia}, \ref{CC.P baja iff} & \lean{paso\_en\_conglomerado}, \lean{prolonga\_arriba\_iff\_ax3b}, \lean{baja}, \lean{indep\_iff\_pasos}, \lean{prolonga\_abajo\_iff\_ax3a}, \lean{ram\_no\_baja}, \lean{caja\_no\_prolonga} \\ \hline
   Teoremas~\ref{CC.T completo}, \ref{CC.T coordenadas}, \ref{CC.T segmentaria}, Corolarios~\ref{CC.C ejes}, \ref{CC.C Kn} & \lean{sistema\_completo\_minimo}, \lean{Marco.coordenadas}, \lean{Marco.segmentaria}, \lean{coordenadas\_minimo}, \lean{Marco.coordenadasK} \\ \hline
   ```
4. **`03-hilbert.tex`**, opcional: al final de la Observación que sigue a `H.P lin Kn`, una frase: «Las coordenadas de un
   punto existen antes que el anillo, solo con Ax2 y Ax4: Teorema~\ref{CC.T coordenadas}».
5. **Abiertos:** no se agrega ninguno.

## Qué está en Lean y qué solo escrito

* **En Lean (41 resultados, sin `sorry`, axiomas estándar):** todos los teoremas, proposiciones y corolarios de la sección, y los
  Ejemplos `CC.E tres rectas` (los tres objetos), `CC.E diagonales` y la unicidad en `CC.E triviales`.
* **Solo escrito:** que sin rombos no falla la independencia (`CC.E tres rectas`); los números de `CC.E Q`, `CC.E Lin`,
  `CC.E Af`, `CC.E triviales` y `CC.E dos anillos`; la relación con las componentes de `H.T espacio Kn`, el hexágono y
  Klein (`CC.O que usa`, `CC.O playfair`).
