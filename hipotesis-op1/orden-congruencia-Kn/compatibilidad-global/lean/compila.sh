#!/bin/bash
# Uso: compila.sh CARPETA, donde CARPETA es una copia de consolidado/lean_publico ya compilada
# (lake exe cache get; lake build AnillosFondos OrdenCongruenciaKn OrdenFinal).
# Copia la biblioteca CongruenciaGlobal ahí y la compila en orden.
set -e
AQUI=$(cd "$(dirname "$0")" && pwd)
cd "$1"
cp -r "$AQUI/CongruenciaGlobal" .
export LEAN_PATH=$(for p in .lake/packages/*; do echo -n $PWD/$p/.lake/build/lib/lean:; done)$PWD/.lake/build/lib/lean
mkdir -p .lake/build/lib/lean/CongruenciaGlobal
for m in Semilineal Forma Marco Paso Punto Sistema Dual Igualdad Modelos Contraejemplo Axiomas; do
  echo "== $m"
  lean -DrelaxedAutoImplicit=false -DmaxSynthPendingDepth=3 \
    -o .lake/build/lib/lean/CongruenciaGlobal/$m.olean CongruenciaGlobal/$m.lean
done
