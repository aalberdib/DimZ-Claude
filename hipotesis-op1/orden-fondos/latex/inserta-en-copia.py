"""Uso: python3 -I inserta-en-copia.py consolidado.tex salida.tex (no toca el original)."""
import sys,os
base,out=sys.argv[1],sys.argv[2]
D=os.path.dirname(os.path.abspath(__file__))+'/'
s=open(base).read()
def rep(a,b):
    global s
    assert s.count(a)==1,(s.count(a),a)
    s=s.replace(a,b)
# 1. sección nueva, después de «Pasch y perspectividad» (al final de la Parte II)
i=s.index('\\label{sec.paschaxo2}'); j=s.index('\\newpage',i)
k=s.find('\\parte{',i)
if k!=-1 and k<j: j=k
s=s[:j]+open(D+'seccion-orden-fondos.tex').read()+'\n'+s[j:]
# 2. problemas abiertos: se reemplaza el ítem «Orden entre fondos»
a=s.index('\\item \\textit{Orden entre fondos.}'); b=s.index('\\item \\textit{Fondos ideales: envolvente modular.}',a)
s=s[:a]+open(D+'abiertos-item.tex').read()+s[b:]
# 3. tabla Lean y lista de bibliotecas
a=s.index('Corolario~\\ref{PA.C LinC} & '); a=s.index('\\hline\n',a)+len('\\hline\n')
s=s[:a]+open(D+'apendice-lean-filas.tex').read().split('\n',1)[1]+s[a:]
rep('\\texttt{PaschAxO2} (Pasch en las cartas equivale a (O2)),','\\texttt{PaschAxO2} (Pasch en las cartas equivale a (O2)), \\texttt{OrdenFondos} (orden entre fondos y coherencia entre niveles),')
# 4. presentación
rep('\\ref{sec.hilbert}--\\ref{sec.paschaxo2}','\\ref{sec.hilbert}--\\ref{sec.ordenfondos}')
rep('en todas las cartas y la invariancia por perspectividades, y cuándo existe ese orden en cada modelo.','en todas las cartas y la invariancia por perspectividades, cuándo existe ese orden en cada modelo, y la\nindependencia del orden entre fondos distintos, con la coherencia entre niveles como propiedad definida.')
# 5. aviso tras la definición de separación compatible
rep('una recta del plano y corta a $\\ell\'$ en un punto (\\lean{proy\\_fija}, \\lean{proy\\_recta}).','una recta del plano y corta a $\\ell\'$ en un punto (\\lean{proy\\_fija}, \\lean{proy\\_recta}). Ninguna de las dos\ncondiciones relaciona fondos distintos (Sección~\\ref{sec.ordenfondos}).')
# 6. OF.T local: la composición ya está en Lean
rep('\\noindent Lean verifica a) y b); la composición de ambos a través del cociente de $\\Af\\K$ y\n$\\Dos\\,\\K$ está en el texto.','\\noindent Lean verifica a) y b), y para $\\K$ ordenado también (O1) y (O2) en el cociente de $\\Af\\K$ y\n$\\Dos\\,\\K$ (Teorema~\\ref{EF.T afin}); para los otros cuerpos la composición está en el texto.')
open(out,'w').write(s)
