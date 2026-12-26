"""Uso: python3 -I inserta-en-copia.py consolidado.tex salida.tex (no toca el original)."""
import sys,os
base,out=sys.argv[1],sys.argv[2]
D=os.path.dirname(os.path.abspath(__file__))+'/'
s=open(base).read()
def rep(a,b):
    global s
    assert s.count(a)==1,(s.count(a),a)
    s=s.replace(a,b)
# 1. subsección nueva, antes de la Observación «Qué queda para el orden»
rep('\\begin{obs}[Qué queda para el orden]',open(D+'subseccion-sin-coherente.tex').read()+'\\subsection{Balance}\n\n\\begin{obs}[Qué queda para el orden]')
# 2. punto e) de esa observación
a=s.index('\\item[e)] \\textit{Qué no se decide.}'); b=s.index('\\end{itemize}',a)
s=s[:a]+open(D+'balance-item-e.tex').read()+s[b:]
# 3. introducción de la sección
rep('ninguna restricción; por lo tanto, la respuesta a la segunda es no. Todo vale','ninguna restricción; por lo tanto, la respuesta a la segunda es no. Además hay modelos con separación compatible\ndonde ninguna es coherente entre niveles (Corolario~\\ref{EF.C sin coherente}). Todo vale')
# 4. problemas abiertos: se quita «Coherencia entre niveles»
a=s.index('\\item \\textit{Coherencia entre niveles.}'); b=s.index('\\item \\textit{',a+10)
s=s[:a]+s[b:]
# 5. tabla de Lean
a=s.index('Ejemplo~\\ref{EF.E q2}, Corolario~\\ref{EF.C independencia} & '); a=s.index('\\hline\n',a)+len('\\hline\n')
s=s[:a]+open(D+'apendice-lean-filas.tex').read()+s[a:]
# 6. presentación
rep('con la coherencia entre niveles como propiedad definida.','con la coherencia entre niveles como propiedad\ndefinida y un modelo donde ninguna separación compatible la cumple.')
# 7. modelos
rep('(Proposición~\\ref{FI.P libre}).\n\\textit{Cumple:} el sistema completo, Ax1--Ax5 (Teorema~\\ref{FI.T bloques})','(Proposición~\\ref{FI.P libre}); o una geometría local racional con un giro (Proposición~\\ref{EF.P existe}).\n\\textit{Cumple:} el sistema completo, Ax1--Ax5 (Teorema~\\ref{FI.T bloques})')
rep('(Teorema~\\ref{FI.T config}, Corolario~\\ref{FI.C sin envolvente}).\n\\end{modelo}','(Teorema~\\ref{FI.T config}, Corolario~\\ref{FI.C sin envolvente}); con la geometría local racional, hay separación\ncompatible y ninguna es coherente entre niveles (Corolario~\\ref{EF.C sin coherente}).\n\\end{modelo}')
rep('Completación libre $\\times\\Lin\\Q$ & sí & sí & no & -- & falla el triángulo \\\\ \\hline\n','Completación libre $\\times\\Lin\\Q$ & sí & sí & no & -- & falla el triángulo \\\\ \\hline\nGeom.\\ local racional $\\times\\Lin\\Q$ & sí & sí & no & -- & (O1), (O2) sin coherencia \\\\ \\hline\n')
open(out,'w').write(s)
