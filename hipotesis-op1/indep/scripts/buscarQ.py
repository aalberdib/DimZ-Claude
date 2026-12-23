# Busca órdenes graduados finitos Q (niveles 0..h, cubrimientos entre niveles consecutivos)
# y calcula las condiciones que gobiernan los axiomas en el modelo producto Q x Libre.
import itertools, sys
from functools import lru_cache

def perfiles(nmax, hmax):
    for h in range(0, hmax+1):
        for sizes in itertools.product(range(1, nmax+1), repeat=h+1):
            if sum(sizes) <= nmax:
                yield sizes

def analiza(sizes, covers):
    # elementos: (nivel, i)
    elems = [(k, i) for k, s in enumerate(sizes) for i in range(s)]
    idx = {e: n for n, e in enumerate(elems)}
    N = len(elems)
    r = [e[0] for e in elems]
    le = [[False]*N for _ in range(N)]
    for a in range(N): le[a][a] = True
    # covers: set of (a,b) indices with r b = r a + 1
    for (a, b) in covers: le[a][b] = True
    for k in range(N):
        for i in range(N):
            if le[i][k]:
                for j in range(N):
                    if le[k][j]: le[i][j] = True
    def ups(a, b): return [c for c in range(N) if le[a][c] and le[b][c]]
    def los(a, b): return [c for c in range(N) if le[c][a] and le[c][b]]
    res = {}
    lub = True; cota = True; glb = True; mod = True
    for a in range(N):
        for b in range(N):
            U = ups(a, b); L = los(a, b)
            if not U: cota = False; lub = False
            else:
                mins = [c for c in U if all(le[c][d] for d in U)]
                if not mins: lub = False
            if L:
                maxs = [c for c in L if all(le[d][c] for d in L)]
                if not maxs: glb = False
                if U:
                    if min(r[c] for c in U) + max(r[c] for c in L) != r[a] + r[b]: mod = False
    res['cota'] = cota; res['lub'] = lub; res['glb'] = glb; res['mod'] = mod
    def M(a, b):
        U = ups(a, b); return min(r[c] for c in U) if U else None
    def par(c, d):
        return r[c] == r[d] and not los(c, d) and M(c, d) == r[c] + 1
    ex = True; conm = True; sinm = True
    for a in range(N):
        for b in range(N):
            S = [r[c] for c in los(a, b)]
            S += [r[c] for c in range(N) for d in range(N) if le[c][a] and le[d][b] and par(c, d)]
            L = los(a, b)
            if L:
                if max(S) != max(r[c] for c in L): conm = False
            else:
                if not S: ex = False
                else:
                    if M(a, b) is None or M(a, b) != r[a] + r[b] - max(S) + 1: sinm = False
    res['ex'] = ex; res['conm'] = conm; res['sinm'] = sinm
    return res, elems, le

def genera(sizes):
    pares = []
    off = [sum(sizes[:k]) for k in range(len(sizes))]
    for k in range(len(sizes)-1):
        for i in range(sizes[k]):
            for j in range(sizes[k+1]):
                pares.append((off[k]+i, off[k+1]+j))
    for mask in range(1 << len(pares)):
        yield [p for n, p in enumerate(pares) if mask >> n & 1]

objetivo = sys.argv[1]
nmax = int(sys.argv[2]); hmax = int(sys.argv[3])
claves = ['cota','lub','glb','mod','ex','conm','sinm']
want = dict(x.split('=') for x in objetivo.split(','))
for sizes in perfiles(nmax, hmax):
    for cov in genera(sizes):
        res, elems, le = analiza(sizes, cov)
        if all(str(int(res[k])) == v for k, v in want.items()):
            print(sizes, cov, {k:int(res[k]) for k in claves}); sys.exit(0)
print('nada')
