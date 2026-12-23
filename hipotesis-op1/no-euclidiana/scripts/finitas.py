"""Geometrías finitas de la familia LinΩ sobre F_q, vistas sobre un fondo ideal (plano PG(2,q)).

Para cada región Ω (conjunto de puntos visibles del plano proyectivo), las rectas-objeto son las
rectas proyectivas con al menos un punto visible. Dos rectas-objeto son no secantes si su punto de
corte proyectivo no es visible. Se cuenta, para cada punto visible P y recta-objeto l que no pasa
por P, cuántas rectas-objeto por P son no secantes con l. También se verifica GI7 (toda recta-objeto
tiene al menos dos puntos visibles).
"""
import itertools, collections, sys

def puntos(q):
    pts = []
    for v in itertools.product(range(q), repeat=3):
        if v == (0, 0, 0):
            continue
        # normalizar: primera coordenada no nula = 1
        i = next(k for k in range(3) if v[k])
        inv = pow(v[i], q - 2, q)
        w = tuple(x * inv % q for x in v)
        if w not in pts:
            pts.append(w)
    return pts

def en(p, l, q):
    return sum(a * b for a, b in zip(p, l)) % q == 0

def analiza(q, nombre, visible):
    pts = puntos(q)
    lineas = pts  # dualidad: la recta l es {p : l·p = 0}
    vis = [p for p in pts if visible(p)]
    obj = [l for l in lineas if any(en(p, l, q) for p in vis)]
    gi7 = all(sum(1 for p in vis if en(p, l, q)) >= 2 for l in obj)
    dist = collections.Counter()
    for P in vis:
        porP = [m for m in obj if en(P, m, q)]
        for l in obj:
            if en(P, l, q):
                continue
            ns = 0
            for m in porP:
                corte = [x for x in pts if en(x, m, q) and en(x, l, q)]
                if not visible(corte[0]):
                    ns += 1
            dist[ns] += 1
    print(f"q={q} {nombre}: puntos visibles={len(vis)}, rectas-objeto={len(obj)}, GI7={gi7}, "
          f"no secantes por P (cantidad: casos)={dict(sorted(dist.items()))}")

for q in (3, 5, 7, 11):
    analiza(q, "proyectivo (Lin)", lambda p: True)
    analiza(q, "afín (x0≠0)", lambda p: p[0] != 0)
    if q % 2 == 1:
        def interior(p, q=q):
            # cónica x1²+x2²−x0²=0; interior = fuera de la cónica y en ninguna tangente
            Q = lambda x: (x[1] ** 2 + x[2] ** 2 - x[0] ** 2) % q
            if Q(p) == 0:
                return False
            pts = puntos(q)
            con = [x for x in pts if Q(x) == 0]
            # recta por p y c: tangente si corta a la cónica en un solo punto
            for c in con:
                l = ((p[1]*c[2]-p[2]*c[1]) % q, (p[2]*c[0]-p[0]*c[2]) % q, (p[0]*c[1]-p[1]*c[0]) % q)
                if sum(1 for x in con if en(x, l, q)) == 1:
                    return False
            return True
        analiza(q, "Klein finito (interior de una cónica)", interior)
