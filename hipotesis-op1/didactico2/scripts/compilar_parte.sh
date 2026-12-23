#!/bin/bash
# Uso: compilar_parte.sh archivo.tex   (archivo dentro de latex/partes/)
# Compila el preámbulo + esa parte sola en un directorio temporal y muestra errores.
set -u
P=hipotesis-op1/didactico2/latex/partes
f=$(basename "$1" .tex)
D=$(mktemp -d /tmp/prueba_${f}_XXXX)
cp "$P"/*.tex "$D"/
cd "$D"
{ echo '\input{00-preambulo}'; echo '\begin{document}'; echo "\\input{$f}"; echo '\end{document}'; } > prueba.tex
pdflatex -interaction=nonstopmode -halt-on-error prueba.tex >/dev/null 2>&1
pdflatex -interaction=nonstopmode prueba.tex >/dev/null 2>&1
grep -n -A3 '^!' prueba.log | head -40
echo "--- referencias indefinidas (normal si apuntan a otras partes):"
grep -o "Reference \`[^']*' on page" prueba.log | sort -u | head -40
echo "--- cajas sobrellenas:"; grep -c 'Overfull' prueba.log
echo "--- páginas:"; pdfinfo prueba.pdf 2>/dev/null | grep Pages
echo "PDF de prueba: $D/prueba.pdf"
