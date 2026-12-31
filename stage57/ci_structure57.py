"""Compile genuine original Lean source DAG against the installed Mathlib cache.
Unlike a generic Lake build, asks only for the .olean files of the exact
transitive imports needed by Descenso850, not native library targets."""
import os,sys,subprocess,pathlib,time,re,concurrent.futures,heapq,shutil
ROOT=pathlib.Path(__file__).resolve().parent.parent;SRC=ROOT/'Residuo15_850';OUT=SRC/'.lake/build/lib/lean';LOG=ROOT/'stage57/logs'
LOG.mkdir(parents=True,exist_ok=True)
LEAN=shutil.which('lean') or ROOT/'leanbin/lean-4.24.0-linux/bin/lean'
BASE=os.environ.get('MATHLIB_LEAN_PATH') or (ROOT/'stage55/mathlib_path55.txt').read_text().strip()
env=os.environ.copy();env['LEAN_PATH']=str(OUT)+':'+BASE;env['LEAN_NUM_THREADS']='1'
nodes={}
def dfs(m):
    p=SRC/(m.replace('.','/')+'.lean')
    if m in nodes or not p.exists():return
    imp=[]
    for l in p.read_text().splitlines():
        if l.startswith('import '):
            for i in l.split()[1:]:
                if (SRC/(i.replace('.','/')+'.lean')).exists():imp.append(i)
    nodes[m]=set(imp)
    for i in imp:dfs(i)
dfs('Descenso850')
# Ensure all  local module objects from earlier genuine runs are present.
# Option --fresh deliberately rechecks every local module, not Mathlib.
fresh='--fresh' in sys.argv
pending=set(nodes)
done=set()
if not fresh:
    # Only use a local object when all its dependencies are available.
    changed=True
    while changed:
        changed=False
        for m in list(pending):
            if (OUT/(m.replace('.','/')+'.olean')).exists() and nodes[m]<=done:
                done.add(m);pending.remove(m);changed=True
n=int(sys.argv[1]) if len(sys.argv)>1 and sys.argv[1].isdigit() else 3
print('target Descenso850',len(nodes),'local modules; existing usable',len(done),'workers',n,flush=True)
def build(m):
    start=time.monotonic();p=SRC/(m.replace('.','/')+'.lean');out=OUT/(m.replace('.','/')+'.olean');out.parent.mkdir(parents=True,exist_ok=True)
    logfile=LOG/f'original_{m.replace(".","_")}.log'
    with logfile.open('w') as log:
        proc=subprocess.run([str(LEAN),'-o',str(out),str(p.relative_to(SRC))],cwd=SRC,env=env,stdout=log,stderr=subprocess.STDOUT)
    rc=proc.returncode
    t=time.monotonic()-start
    text=logfile.read_text(errors='replace')
    if rc==0 and ('sorryAx' in text or "declaration uses 'sorry'" in text or 'error:' in text):rc=97
    if rc:print('MODULE FAILURE '+m+'\n'+text[-14000:],flush=True)
    if rc and out.exists():out.unlink()
    return m,rc,round(t,1)
# Priority to modules supporting most downstream modules.
support={m:0 for m in nodes}
for m in nodes:
    seen=set();st=list(nodes[m])
    while st:
        k=st.pop()
        if k not in seen:seen.add(k);st.extend(nodes[k])
    for k in seen:support[k]+=1
running={};fail=[]
with concurrent.futures.ThreadPoolExecutor(max_workers=n) as pool:
    while pending or running:
        ready=sorted([m for m in pending if nodes[m]<=done],key=lambda m:(-support[m],m))
        for m in ready[:n-len(running)]:
            pending.remove(m);running[pool.submit(build,m)]=m
        if not running:
            print('remaining blocked',len(pending),'failed',fail,flush=True);break
        fs,_=concurrent.futures.wait(running,return_when=concurrent.futures.FIRST_COMPLETED)
        for f in fs:
            m=running.pop(f);r=f.result();print('\t'.join(map(str,r)),flush=True)
            with (ROOT/'stage57/structure_progress57.tsv').open('a') as log:log.write('\t'.join(map(str,r))+'\n')
            if r[1]:fail.append(r)
            else:done.add(m)
if 'Descenso850' not in done:sys.exit(1)
print('COMPLETE: original Descenso850 compiled from source.',flush=True)
