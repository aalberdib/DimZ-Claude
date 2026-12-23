"""Fuerza bruta en ventanas finitas: axioma modular y AxDireccion (i), (ii), (iii)
para variantes del modelo de exponentes (u = orden coordenada a coordenada, ≅ = igualdad,
δ = suma de exponentes, M por el orden = grado del supremo).

Modelos:
  LibreP : coordenadas libres en ℤ y dos coordenadas especiales p, q con exponente 0 o 1,
           al menos una igual a 1 (en ℚ₊: 2s, 3s, 6s con s coprimo con 6).
  Bloques: (de dimz-inicio) negativos en un solo bloque.
  CajaH  : coordenadas especiales en ℤ (sin caja) y al menos una > 0 (muestra por qué hace falta la caja).
Uso: python3 -I variante_exponentes.py
"""
import itertools, sys

def check(name, elems):
    S = set(elems)
    le = lambda a, b: all(x <= y for x, y in zip(a, b))
    deg = sum
    inf = lambda a, b: tuple(min(x, y) for x, y in zip(a, b))
    sup = lambda a, b: tuple(max(x, y) for x, y in zip(a, b))
    E = list(S)
    below = {a: [c for c in E if le(c, a)] for a in E}
    def mex(a, b):
        return any(le(c, b) for c in below[a])
    def mval(a, b):
        return max(deg(c) for c in below[a] if le(c, b))
    def Mval(a, b):
        s = sup(a, b)
        assert s in S
        return deg(s)
    def par(c, d):
        return deg(c) == deg(d) and (c == d or (not mex(c, d) and Mval(c, d) == deg(c) + 1))
    fallos = {"modular": 0, "existe": 0, "con_m": 0, "sin_m": 0}
    sin_m = 0
    for a, b in itertools.combinations_with_replacement(E, 2):
        hm = mex(a, b)
        if hm and Mval(a, b) != deg(a) + deg(b) - mval(a, b):
            fallos["modular"] += 1
        ds = [deg(c) for c in below[a] for d in below[b] if par(c, d)]
        if not ds:
            fallos["existe"] += 1
            if not hm: sin_m += 1
            continue
        d = max(ds)
        if hm:
            if d != mval(a, b): fallos["con_m"] += 1
        else:
            sin_m += 1
            if Mval(a, b) != deg(a) + deg(b) - d + 1: fallos["sin_m"] += 1
    print(f"{name}: {len(E)} objetos, {sin_m} parejas sin m, fallos {fallos}")

R = range(-1, 2)
# LibreP: dos libres en [-1,1], especiales p,q en {0,1} no ambas 0
libreP = [v + s for v in itertools.product(R, R) for s in [(1, 0), (0, 1), (1, 1)]]
check("LibreP (2 libres)", libreP)
libreP3 = [v + s for v in itertools.product(R, R, R) for s in [(1, 0), (0, 1), (1, 1)]]
check("LibreP (3 libres)", libreP3)
# Bloques: coordenadas (f0, f1, t0, t1) en [-1,1], negativos en un solo bloque
blo = [v for v in itertools.product(R, repeat=4)
       if not (min(v[0], v[1]) < 0 and min(v[2], v[3]) < 0)]
check("Bloques (2+2)", blo)
# Sin caja: especiales en [-1,1] con al menos una > 0
caja = [v + s for v in itertools.product(R, R) for s in itertools.product(range(-1, 3), repeat=2)
        if max(s) > 0]
check("Especiales sin caja", caja)
