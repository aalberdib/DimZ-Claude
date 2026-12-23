import re,sys
base,out=sys.argv[1],sys.argv[2]
s=open(base).read()
D='hipotesis-op1/ax1-orden/latex/'
sec=open(D+'seccion-ax1-orden.tex').read()
rows=open(D+'apendice-lean-filas.tex').read().split('\n',1)[1]
i=s.index('\\label{OF.O sistema}'); j=s.index('\\subsection{El orden en cada modelo}',i)
s=s[:j]+sec+'\n'+s[j:]
m=re.search(r'Para Ax1 la respuesta depende\s+de dónde se lea el orden\..*?sin teorema Lean propio\.',s,re.S)
s=s[:m.start()]+'Para Ax1 la independencia también se mantiene, con el orden leído en el cociente, como en todo\nel texto (Observación~\\ref{AO.O lectura} y Teorema~\\ref{AO.T independencia}).'+s[m.end():]
a=s.index('\\item \\textit{Ax1 con orden.}'); b=s.index('\\item',a+5)
s=s[:a]+s[b:]
k=s.index('\\lean{tabla\\_consistencia}'); k=s.index('\\end{center}',k)+len('\\end{center}')
s=s[:k]+'\n\n\\noindent Con una separación compatible la independencia de Ax1 se mantiene: el duplicado de $S_n$ en\n$\\Lin\\R$, para cualquier $n\\in\\Z$, falla Ax1 y tiene un orden no vacío en todo nivel\n(Teorema~\\ref{AO.T independencia}).\n'+s[k:]
k=s.index('Teorema~\\ref{O.T D} & \\lean{D\\_tres\\_puntos}')
s=s[:k]+rows+s[k:]
s=s.replace('\\texttt{Orden} y \\texttt{OrdenFinal} (separación, grupo II y orden en cada modelo),','\\texttt{Orden} y \\texttt{OrdenFinal} (separación, grupo II y orden en cada modelo), \\texttt{Ax1Orden} (Ax1 con orden),')
open(out,'w').write(s)
