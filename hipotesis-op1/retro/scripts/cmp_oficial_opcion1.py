"""Compara mecánicamente las declaraciones oficiales (Seccion4/5/6) con las de OrdenAlt (sufijo O).
Uso: python3 -I cmp_oficial_opcion1.py <dir Dimz>"""
import re, sys, os
D = sys.argv[1]
KW = r'^(?:@\[[^\]]*\]\s*)?(?:noncomputable |private |protected )*(theorem|lemma|def|class|structure|abbrev|instance)\s+(\S+)'
def decls(path):
    txt = open(path, encoding='utf-8').read()
    # quitar comentarios de doc y de línea para comparar
    lines = txt.split('\n')
    out, cur, name = {}, [], None
    for ln in lines:
        m = re.match(KW, ln)
        if m or re.match(r'^(end |namespace |section|/-|--)', ln):
            if name: out[name] = '\n'.join(cur)
            name, cur = (m.group(2) if m else None), ([ln] if m else [])
        elif name is not None:
            cur.append(ln)
    if name: out[name] = '\n'.join(cur)
    return out
def norm(s):
    s = re.sub(r'--[^\n]*', '', s)
    s = re.sub(r'/-.*?-/', '', s, flags=re.S)
    return re.sub(r'\s+', ' ', s).strip()
def split(s):
    s = norm(s)
    i = s.find(':=')
    return (s[:i], s[i:]) if i >= 0 else (s, '')
ofi = {}
for f in ['Seccion4', 'Seccion5', 'Seccion6']:
    for k, v in decls(os.path.join(D, f + '.lean')).items(): ofi[k] = (f, v)
alt = decls(os.path.join(D, 'OrdenAlt.lean'))
_ren = [('MVal', 'MValO'), ('Ax2', 'Ax2O'), ('Ax3', 'Ax3O'), ('↟', '⇧'), ('↡', '⇩')]
def toO(s, names):
    for n in sorted(names, key=len, reverse=True):
        s = re.sub(r'(?<![\w.])' + re.escape(n) + r'(?![\w])', n + 'O', s)
    s = s.replace('↟', '⇧').replace('↡', '⇩')
    return s
names = [n for n in ofi if n + 'O' in alt] + ['MVal', 'Ax2', 'Ax3']
res = {'igual': [], 'prueba': [], 'enunciado': [], 'retirada': []}
for n, (f, v) in ofi.items():
    a = alt.get(n + 'O')
    if a is None:
        res['retirada'].append((f, n)); continue
    so, po = split(toO(v, names)); sa, pa = split(a)
    so = so.replace(n + 'O', n + 'O', 1)
    if so != sa: res['enunciado'].append((f, n))
    elif po != pa: res['prueba'].append((f, n))
    else: res['igual'].append((f, n))
nuevos = [k for k in alt if not (k.endswith('O') and k[:-1] in ofi)]
for k, v in res.items():
    print(f'## {k} ({len(v)})'); print(' '.join(f'{f[-1]}:{n}' for f, n in v))
print(f'## nuevas en OrdenAlt ({len(nuevos)})'); print(' '.join(nuevos))
