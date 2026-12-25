# Anillos de ventanas bajo un mismo techo

Pregunta (tercer problema del Apéndice C del consolidado de 145 páginas): dos ventanas `[o₁, Ω]` y `[o₂, Ω]`, de altura al menos 3, con un
hiperplano común, ¿tienen el mismo anillo aunque sus fondos no tengan cota inferior común y haya rectas con solo dos puntos?

## Respuesta

- **Sí, si alguna de las alturas es 4 o más**, o si los dos son planos y `δ(o₁ ↑ o₂) = δo₁ + 2`.
- **No, en un solo caso:** dos planos (altura 3) con `o₁` y `o₂` sin `m` y `δ(o₁ ↑ o₂) = δo₁ + 1`. Ahí los anillos tienen
  el mismo cardinal y nada más: para todo par `D₁`, `D₂` del mismo cardinal y todo nivel, también negativo, hay un modelo del sistema
  mínimo. Si son finitos, son isomorfos.

No queda ningún caso abierto de esta pregunta, y no se agrega ningún axioma.

## Ideas

- El Ax5 da un sucesor `o₂'` de `o₂`, debajo de `o₁ ↑ o₂`, que sí tiene `m` con `o₁` (`sucesor_con_m`). Subir ese paso cuesta un nivel de
  altura: por eso con altura 4 alcanza y con altura 3 no siempre.
- Si los dos son planos y `o₁ ↑ o₂` está dos niveles arriba, `[o₁ ↓ o₂', Ω]` tiene altura 4 y el mismo anillo que `[o₁, Ω]`.
- Contraejemplo: se pegan los subespacios de `D₁³` y de `D₂³` a lo largo del haz de rectas de un punto. Los dos mínimos quedan sin `m`,
  con supremo un nivel más arriba, y eso es justo el Ax5.
- Además: con alturas 4 o más basta que un hiperplano de cada ventana estén en un haz con un tercero (`techo_enlazados`).

La conjetura que sugería el texto (que el caso difícil fuera el de parte común de altura 1) no era correcta: con altura 1 en común los
anillos coinciden siempre. El único caso malo tiene parte común de altura 2.
