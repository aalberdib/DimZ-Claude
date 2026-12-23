#!/bin/bash
# Compila en orden, archivo por archivo (tras `lake exe cache get`).
set -e
export LEAN_PATH=$(for p in .lake/packages/*; do echo -n $p/.lake/build/lib/lean:; done)$PWD/.lake/build/lib/lean
for m in Resto/Valuacion Orden/Separacion Orden/Pasch HilbertIIIV/{Coordenadas,DesarguesPlano,Libre,Traslaciones,Homotecias,Anillo,Plano,OrdenAnillo,Continuidad,ContinuidadAnillo,Pequenos} Dimz/Seccion1 Dimz/Seccion2 Dimz/Seccion3 Dimz/Seccion4 Dimz/Seccion5 Dimz/Ejemplos Dimz/Modelos34 Dimz/Ax2Debil Dimz/OrdenAlt Dimz/Cociente Dimz/Seccion6 Dimz/Obs65 Dimz/ModeloLibre Dimz/Paralelismo Dimz/Opcion1 Dimz/Direccion Dimz/RedModular Dimz/Negativos Dimz/SistemaOpcion1 Dimz/RedGraduada Dimz/ModeloAfin Dimz/Lineal HilbertIIIV/PequenosLin HilbertIIIV/AnilloLin EspacioKn/{Espacio,Modulo,Objetos,Total,Unico,Real,Modelos,Axiomas}; do
  mkdir -p .lake/build/lib/lean/$(dirname $m)
  lean -DrelaxedAutoImplicit=false -o .lake/build/lib/lean/$m.olean $m.lean
done
