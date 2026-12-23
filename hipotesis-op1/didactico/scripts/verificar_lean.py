import re,os,glob,sys
D='hipotesis-op1/didactico/latex'; L='hipotesis-op1/consolidado/lean'
decl={}
for f in glob.glob(L+'/**/*.lean',recursive=True):
    if '.lake' in f: continue
    rel=os.path.relpath(f,L)
    for m in re.finditer(r'^(?:@\[[^\]]*\]\s*)?(?:noncomputable |private |protected )*(?:theorem|lemma|def|class|structure|instance|abbrev|inductive)\s+(?:\(priority := \d+\)\s+)?(\S+)',open(f,encoding='utf-8').read(),re.M):
        n=m.group(1)
        decl.setdefault(n,set()).add(rel)
        decl.setdefault(n.split('.')[-1],set()).add(rel)
bad=0;tot=0
for f in sorted(glob.glob(D+'/*.tex')):
    s='\n'.join(l for l in open(f,encoding='utf-8').read().splitlines() if not l.lstrip().startswith('%'))
    for m in re.finditer(r'\\Lean\{([^}]*)\}\{([^}]*)\}',s):
        if '#' in m.group(1) or '#' in m.group(2): continue
        files=[x.strip() for x in m.group(1).split(',')]
        for n in m.group(2).split(','):
            n=n.strip().replace('\\_','_')
            n=re.sub(r'^(class|instance) ','',n)
            if not n: continue
            tot+=1
            key=n.split('.')[-1]
            if key not in decl:
                print('NO EXISTE',os.path.basename(f),n); bad+=1
            elif not (decl[key] & set(files)):
                print('ARCHIVO',os.path.basename(f),n,'en',sorted(decl[key]),'citado',files); bad+=1
print('total',tot,'problemas',bad)
