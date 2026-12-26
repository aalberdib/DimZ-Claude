import sys,re,os,subprocess,concurrent.futures as cf
roots=sys.argv[1:]
deps={}
def imp(m):
    if m in deps: return
    p=m.replace('.','/')+'.lean'
    if not os.path.exists(p): return
    d=[x for x in re.findall(r'^import (\S+)',open(p).read(),re.M) if os.path.exists(x.replace('.','/')+'.lean')]
    deps[m]=d
    for x in d: imp(x)
for r in roots: imp(r)
B='.lake/build/lib/lean/'
done={m for m in deps if os.path.exists(B+m.replace('.','/')+'.olean')}
def comp(m):
    f=m.replace('.','/'); os.makedirs(os.path.dirname(B+f),exist_ok=True)
    r=subprocess.run(['lean','-DrelaxedAutoImplicit=false','-o',B+f+'.olean',f+'.lean'],capture_output=True,text=True)
    return m,r.returncode,r.stdout
todo=set(deps)-done
with cf.ThreadPoolExecutor(3) as ex:
    fut={}
    while todo or fut:
        for m in list(todo):
            if all(d in done for d in deps[m]): fut[ex.submit(comp,m)]=m; todo.remove(m)
        if not fut: print('stuck',todo); break
        dn,_=cf.wait(fut,return_when=cf.FIRST_COMPLETED)
        for f in dn:
            m,rc,out=f.result(); del fut[f]
            if rc: print('FAIL',m,out[:1500]); 
            else: done.add(m)
print(len(done),'ok')
