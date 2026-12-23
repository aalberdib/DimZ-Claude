"""Paralelas por dirección y existencia de Playfair en análogos finitos de Lin K, Af K, DosH, TresH.

Espacio F_2^n. Objetos del modelo con k hiperplanos quitados (H_i = {x_i = 0}, i < k): subespacios
W != 0 con un vector que tiene las coordenadas 0..k-1 todas no nulas (para k = 0: todo W != 0).
Nivel = dimensión. Hay cota inferior común si y solo si A ∩ B es objeto.
Dirección común (fórmula del consolidado para órdenes graduados afines):
    d(A, B) = dim(A ∩ B) + ε,  ε = 0 si A ∩ B es objeto, 1 si no.
Paralelas: mismo nivel y d(C, X) = d(D, X) para todo objeto X.
Es un análogo finito (niveles acotados): sirve para ver el patrón, no es una prueba.
"""
import itertools, sys

def span(vs):
    s = {0}
    for v in vs:
        s |= {x ^ v for x in s}
    return frozenset(s)

def subespacios(n):
    todos = {frozenset({0})}
    frontera = [frozenset({0})]
    while frontera:
        nuevo = []
        for W in frontera:
            for v in range(1, 2 ** n):
                if v not in W:
                    U = span(list(W) + [v])
                    if U not in todos:
                        todos.add(U); nuevo.append(U)
        frontera = nuevo
    return list(todos)

def dim(W):
    return len(W).bit_length() - 1

def es_objeto(W, k):
    if len(W) == 1:
        return k == 0   # en Lin K todo par tiene cota inferior común (las colas)
    mask = (1 << k) - 1
    return any((v & mask) == mask for v in W)

def analizar(n, k):
    subs = subespacios(n)
    objs = [W for W in subs if es_objeto(W, k)]
    def d(A, B):
        I = A & B
        return dim(I) + (0 if es_objeto(I, k) else 1)
    firma = {W: tuple(d(W, X) for X in objs) for W in objs}
    paral = lambda C, D: dim(C) == dim(D) and firma[C] == firma[D]
    # Versión corregida: ℓ de dimensión j, Π ⊇ ℓ de dimensión j+1, P ≤ Π de dimensión j-1,
    # P no debajo de ℓ y SIN cota inferior común con ℓ (P en p(ℓ)), sin fondo común.
    fallos2 = exitos2 = vacios = 0
    for j in (2, 3):
        for l in [W for W in objs if dim(W) == j]:
            for Pi in [W for W in objs if dim(W) == j + 1 and l <= W]:
                for P in [W for W in objs if dim(W) == j - 1 and W <= Pi and not W <= l]:
                    if es_objeto(P & l, k):
                        continue
                    cand = [W for W in objs if dim(W) == j and P <= W and W <= Pi and paral(W, l)]
                    if cand: exitos2 += 1
                    else: fallos2 += 1
    # Versión del consolidado (Def. 8.D): fondos de dimensión 1
    fallos = exitos = 0
    for o in objs:
        if dim(o) != 1:
            continue
        sobre = [W for W in objs if o <= W]
        ptos = [W for W in sobre if dim(W) == 2]
        recs = [W for W in sobre if dim(W) == 3]
        plas = [W for W in sobre if dim(W) == 4]
        for Pi in plas:
            for l in [r for r in recs if r <= Pi]:
                for P in [p for p in ptos if p <= Pi and not p <= l]:
                    cand = [W for W in objs if dim(W) == 3 and P <= W and W <= Pi and paral(W, l)]
                    if cand:
                        exitos += 1
                    else:
                        fallos += 1
    # ¿paralelas = mismas trazas en los hiperplanos quitados?
    H = [frozenset(v for v in range(2 ** n) if not (v >> i) & 1) for i in range(k)]
    lineas = [W for W in objs if dim(W) == 3]
    coinc = difs = 0
    for C, D in itertools.combinations(lineas, 2):
        a = paral(C, D)
        b = all((C & h) == (D & h) for h in H) if k > 0 else False
        if a == b: coinc += 1
        else: difs += 1
    return len(objs), exitos, fallos, coinc, difs, exitos2, fallos2

if __name__ == "__main__":
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 6
    for k in range(0, 4):
        nobj, ex, fa, co, di, ex2, fa2 = analizar(n, k)
        print(f"n={n} k={k}: objetos={nobj}")
        print(f"   Def. 8.D (P y ℓ sobre un fondo común): existe en {ex}, falla en {fa}")
        print(f"   corregida (P sin cota inferior común con ℓ): existe en {ex2}, falla en {fa2}")
        print(f"   paralelas = mismas trazas en los H_i (rectas): {co} pares coinciden, {di} no")
