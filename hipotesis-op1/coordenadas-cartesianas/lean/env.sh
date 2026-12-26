# poner el bin de Lean 4.37.0 en el PATH
# ejecutar desde la raíz del proyecto
export LEAN_PATH=$(for p in .lake/packages/*; do echo -n $PWD/$p/.lake/build/lib/lean:; done)$PWD/.lake/build/lib/lean
c() { mkdir -p .lake/build/lib/lean/$(dirname $1); lean -DrelaxedAutoImplicit=false -o .lake/build/lib/lean/$1.olean $1.lean 2>&1 | cut -c1-600; }
