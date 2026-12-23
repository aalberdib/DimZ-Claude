import random, sys
sys.setrecursionlimit(10000)
from buscarQ_lib import analiza
want = dict(x.split('=') for x in sys.argv[1].split(','))
random.seed(int(sys.argv[2]))
for it in range(int(sys.argv[3])):
    h = random.randint(2, 5)
    sizes = [random.randint(1, 3) for _ in range(h+1)]
    if sum(sizes) > 12: continue
    off = [sum(sizes[:k]) for k in range(len(sizes))]
    p = random.random()
    cov = [(off[k]+i, off[k+1]+j) for k in range(h) for i in range(sizes[k]) for j in range(sizes[k+1]) if random.random() < p]
    res, e, le = analiza(sizes, cov)
    if all(str(int(res[k])) == v for k, v in want.items()):
        print(sizes, cov, {k:int(v) for k,v in res.items()}); break
else: print('nada')
