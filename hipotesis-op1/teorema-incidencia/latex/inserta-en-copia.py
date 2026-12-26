#!/usr/bin/env python3
"""Aplica los cambios sobre una COPIA de la carpeta latex/partes. Uso: inserta-en-copia.py partes_origen carpeta_nueva"""
import sys, shutil, pathlib
aqui = pathlib.Path(__file__).parent
origen, destino = map(pathlib.Path, sys.argv[1:3])
if destino.exists(): sys.exit("La carpeta de salida ya existe")
shutil.copytree(origen, destino)

def cambia(archivo, viejo, nuevo):
    p = destino / archivo
    s = p.read_text(encoding="utf-8")
    if s.count(viejo) != 1: sys.exit(f"{archivo}: el punto de inserción aparece {s.count(viejo)} veces: {viejo[:50]!r}")
    p.write_text(s.replace(viejo, nuevo), encoding="utf-8")

def lee(n): return (aqui / n).read_text(encoding="utf-8")
sec = lee("seccion-incidencia-general.tex")
corte = "% =====================================================================\n% Bloque B"
a, b = sec.split(corte)
a = a.split("\n", 2)[2]
b = b.split("\n", 2)[2]
raya = "% =====================================================================\n"
cambia("06-reticulo.tex", raya + "\\section{Defecto de distributividad}", a.strip() + "\n\n" + raya + "\\section{Defecto de distributividad}")
cambia("06-reticulo.tex", "\\subsection{Dónde vale}\n", b.strip() + "\n\n\\subsection{Dónde vale}\n")
fila = "Teorema~\\ref{R.T libreP} & "
cambia("10-lean.tex", fila, lee("apendice-lean-filas.tex") + fila)
cambia("10-lean.tex", "\\texttt{SinRombos} (subretículos sin rombos)", "\\texttt{SinRombos} (subretículos sin rombos), \\texttt{Incidencia} (teorema de incidencia para toda familia finita, error de la inclusión-exclusión y suma de capas)")
cambia("11-abiertos.tex", "\\end{enumerate}", lee("abierto-nuevo.tex") + "\\end{enumerate}")
cambia("01-presentacion.tex", "familias finitas y teorema de incidencia;", "familias finitas y teorema de incidencia, con o sin cota inferior común; qué falla en la inclusión-exclusión y qué usar en su lugar;")
print("Copia lista en", destino)
