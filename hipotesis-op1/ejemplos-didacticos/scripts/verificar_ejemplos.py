"""Comprueba las cuentas de los ejemplos de la muestra (Q+, Q^x, LibreP, Z^2, Af R, Lin R)."""
from fractions import Fraction as F
from itertools import permutations, combinations, product
from math import gcd
import numpy as np
P=[2,3,5,7,11,13,17,19,23]
def ex(q):
    q=abs(F(q)); v=[]
    n,d=q.numerator,q.denominator
    for p in P:
        k=0
        while n%p==0: n//=p;k+=1
        while d%p==0: d//=p;k-=1
        v.append(k)
    assert n==1 and d==1,q
    return tuple(v)
def val(v):
    r=F(1)
    for p,k in zip(P,v): r*=F(p)**k
    return r
lv=lambda q:sum(ex(q))
u=lambda a,b:all(x<=y for x,y in zip(ex(a),ex(b)))
sup=lambda a,b:val(tuple(map(max,ex(a),ex(b))))
inf=lambda a,b:val(tuple(map(min,ex(a),ex(b))))
t=lambda a,b:u(a,b) and lv(b)==lv(a)+1
def ok(c,msg): assert c,msg; print('ok  ',msg)
# cubo [1/30,1]
o=F(1,30); C=[o*x for x in (1,2,3,5,6,10,15,30)]
ok(sorted(map(lv,C))==[-3,-2,-2,-2,-1,-1,-1,0],'cubo: niveles -3..0 con 1,3,3,1 objetos')
ok(sum(t(a,b) for a in C for b in C)==12,'cubo: 12 pasos t = 12 aristas')
ok(not u(F(1,15),F(1,2)),'1/15 no está debajo de 1/2 (niveles -2 y -1)')
rutas=[r for r in permutations((2,3,5))]
ok(len({tuple(o*np.prod(r[:i]) if i else o for i in range(4)) for r in rutas})==6,'seis rutas de 1/30 a 1, de tres pasos')
G={'1/30':-3,'1/42':-3,'1/15':-2,'1/6':-2,'1/21':-2,'1/5':-1,'1/2':-1,'5/21':-1,'1':0,'5/7':0,'3':1,'15/7':1}
ok(all(lv(F(k))==n for k,n in G.items()),'gradería: niveles de los doce lugares')
E='1/30 1/15,1/30 1/6,1/42 1/6,1/42 1/21,1/15 1/5,1/6 1/2,1/21 5/21,1/5 1,1/2 1,5/21 5/7,1 3,5/7 15/7'
ok(all(t(*map(F,e.split())) for e in E.split(',')),'gradería: los doce pasos dibujados son de t')
# congruencia
prd=lambda q:{abs(q)/p for p in P}
ok(prd(F(1,30))==prd(F(-1,30)) and prd(F(1,30))!=prd(F(1,42)),'1/30 y -1/30 con los mismos predecesores; 1/42 no')
ok(prd(F(1,30))&prd(F(1,42))=={F(1,210)},'1/30 y 1/42 solo comparten el predecesor 1/210')
# m, M
A,B=F(1,385),F(1,6)
ok((lv(A),lv(B),inf(A,B),lv(inf(A,B)),sup(A,B),lv(sup(A,B)))==(-3,-2,F(1,2310),-5,1,0),'A=1/385, B=1/6: m=-5, M=0')
ok(lv(sup(A,B))==lv(A)+lv(B)-lv(inf(A,B)),'Ax4: 0=-3-2+5')
# Ax3
A,B,Cc,D=F(1,15),F(1,5),F(1,35),F(7,15)
ok(t(Cc,B) and not u(A,Cc) and t(A,D) and not u(D,B) and t(A,B),'Ax3: C=1/35 y D=7/15 para A=1/15, B=1/5')
ok(sup(A,F(1,5005))==B and lv(F(1,5005))==-4,'Ax3+: 1/15 y 1/5005 (nivel -4) generan 1/5')
a,b=(-2,-1),(-1,0); pre=[(b[0]-1,b[1]),(b[0],b[1]-1)]
ok(all(a[0]<=p[0] and a[1]<=p[1] for p in pre) and sum(a)==-3 and sum(b)==-1,'Z^2: los dos predecesores de (-1,0) están sobre (-2,-1)')
suc=[(a[0]+1,a[1]),(a[0],a[1]+1)]
ok(all(s[0]<=b[0] and s[1]<=b[1] for s in suc),'Z^2: los dos sucesores de (-2,-1) están debajo de (-1,0)')
# LibreP
def enP(q): v=ex(q); return v[0] in(0,1) and v[1] in(0,1) and v[0]+v[1]>0
N=11*13*17; A,B=F(10,49*N),F(3,7*N); C1,D1=F(2,49*N),F(3,49*N)
ok(all(map(enP,(A,B,C1,D1,sup(A,B),sup(C1,D1)))),'LibreP: los seis objetos están en el modelo')
ok((lv(A),lv(B),lv(C1),lv(D1),lv(sup(C1,D1)),lv(sup(A,B)))==(-3,-3,-4,-4,-3,-1),'niveles -3,-3,-4,-4,-3,-1')
ok(sup(A,B)==F(30,7*N) and sup(C1,D1)==F(6,49*N) and u(C1,A) and u(D1,B),'supremos y pares debajo')
ok(not enP(inf(A,B)) and not enP(inf(C1,D1)),'sin cota inferior común (el mcd pierde el 2 y el 3)')
def noSec(x,y): return lv(x)==lv(y) and x!=y and not enP(inf(x,y)) and lv(sup(x,y))==lv(x)+1
ok(noSec(C1,D1) and not noSec(A,B),'C y D no secantes; A y B no')
# d por busqueda en los divisores de A y B acotados
def bajo(q,h):
    v=ex(q); out=[]
    for w in product(range(h+1),repeat=7):
        if sum(w)<=h:
            x=tuple(a-b for a,b in zip(v,w+(0,0))); y=val(x)
            if enP(y): out.append(y)
    return out
ba,bb=bajo(A,2),bajo(B,2)
d=max(lv(x) for x in ba for y in bb if noSec(x,y))
ok(d==-4 and lv(sup(A,B))==lv(A)+lv(B)-d+1,'d=-4 y M=-1=-3-3+4+1')
# doble alabeo
def dimafin(pts,dirs):
    M=[np.subtract(p,pts[0]) for p in pts[1:]]+list(dirs); return np.linalg.matrix_rank(np.array(M,float))
ok(dimafin([(0,0,0),(0,0,1)],[(1,0,0),(0,1,0)])==3,'(x,0,0) y (0,y,1) generan dimensión 3')
ok(dimafin([(0,0,0,0),(0,0,1,1)],[(1,0,0,0),(0,1,0,0)])==3,'(x,0,0,0) y (0,y,1,1) generan dimensión 3, no 4')
ok(dimafin([(0,)*5,(0,0,0,0,1)],np.eye(5)[:4])==5,'(x,y,0,0,0) y (0,0,z,w,1) generan dimensión 5')
o=F(1,2*3*5*7*11*13*17); A,B=o*30,o*1001
ok((lv(A),lv(B),lv(inf(A,B)),lv(sup(A,B)),sup(A,B))==(-4,-4,-7,-1,F(1,17)),'A=1/17017, B=1/510: niveles -4,-4, m=-7, M=-1')
ok((A,B)==(F(1,17017),F(1,510)),'valores de A y B')
# rombo en Lin R
e=np.eye(2); X,Y,Z=e[0:1],e[1:2],e[0:1]+e[1:2]
r=lambda *m:np.linalg.matrix_rank(np.vstack(m))
ok(all(r(a,b)==2 for a,b in combinations((X,Y,Z),2)),'rombo: dos cualesquiera generan S_{-3} y se cortan en S_{-5} (1+1-2=0)')
ok(sup(sup(F(1,15),F(1,10)),F(1,6))==1 and len({sup(F(1,15),F(1,10)),sup(F(1,15),F(1,6)),sup(F(1,10),F(1,6))})==3,'en Q+ los tres pares llegan a tres descansos distintos')
# rieles: ojo q, rectas l1,l2; los planos q+l1, q+l2 se cortan en una recta por q
def corte(q,p1,v1,p2,v2):
    n1=np.cross(np.subtract(p1,q),v1); n2=np.cross(np.subtract(p2,q),v2); return np.cross(n1,n2)
rng=np.random.default_rng(1)
for _ in range(200):
    q,p1,p2,v,w=rng.integers(-9,10,(5,3)).astype(float)
    c=corte(q,p1,v,p2,v)
    if np.any(c): assert np.allclose(np.cross(c,v),0)
    c=corte(q,p1,v,p2,w)
    if np.any(c) and np.any(np.cross(c,v)): assert abs(np.linalg.det([c,v,p1-q]))<1e-6*(1+np.abs(c).max()*200)
print('ok   rieles: con paralelas, la recta común por el ojo es paralela a las dos (200 casos)')
print('TODO CORRECTO')
