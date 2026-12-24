#!/bin/bash
# Uso: compila.sh CARPETA, donde CARPETA es una copia de consolidado/lean_publico ya compilada
# (lake exe cache get; lake build EspacioKn CongruenciaIII OrdenFinal OrdenFondos).
# Copia la biblioteca OrdenCongruenciaKn ahí y la compila en orden.
set -e
AQUI=$(cd "$(dirname "$0")" && pwd)
cd "$1"
cp -r "$AQUI/OrdenCongruenciaKn" .
export LEAN_PATH=$(for p in .lake/packages/*; do echo -n $PWD/$p/.lake/build/lib/lean:; done)$PWD/.lake/build/lib/lean
mkdir -p .lake/build/lib/lean/OrdenCongruenciaKn
for m in Orden Lados Definicion Metrica Representa Existe Orto Espacio Dato Fondos Unica Separacion Modelos Axiomas; do
  echo "== $m"
  lean -DrelaxedAutoImplicit=false -DmaxSynthPendingDepth=3 \
    -o .lake/build/lib/lean/OrdenCongruenciaKn/$m.olean OrdenCongruenciaKn/$m.lean
done
