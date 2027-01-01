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
allnodes=dict(nodes)
scratch=ROOT/'stage57/structural_shards'
scratch.mkdir(exist_ok=True)
prefixes=('Scan','Region','Serie','RamaBaja','Grupo23','Mil23','MasB','CentrosCert','Verificados','CheckB')
# Spread the expensive independent modules by category. Large scans are
# assigned first across 20 workers; remaining categories are balanced.
groups=[[] for _ in range(20)]
for prefix in prefixes:
    ms=sorted(m for m in allnodes if m.startswith(prefix))
    for m in ms:
        key=lambda j:(sum(60 if x.startswith('Scan') else 25 if x.startswith(('Serie','Region')) else 7 for x in groups[j]),j)
        groups[min(range(20),key=key)].append(m)
selected=[]
last=groups[19][4::6]
assert last
if '--list-last-targets' in sys.argv:
    import json
    print(json.dumps(list(range(len(last)))))
    sys.exit(0)
import hashlib,json,tarfile
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
d=ROOT/'stage57/downloads/structural-shards'
parts=6
seen=set()
def seed(f, expected):
    with tarfile.open(f) as tar:
        rows=json.load(tar.extractfile('manifest.json'))
        assert {r['module'] for r in rows}==set(expected),f
        assert len(rows)==len(expected),f
        for r in rows:
            m=r['module'];p=SRC/(m.replace('.','/')+'.lean');o=OUT/(m.replace('.','/')+'.olean')
            assert sha(p)==r['source_sha256'],m
            b=tar.extractfile(m.replace('.','/')+'.olean').read()
            assert hashlib.sha256(b).hexdigest()==r['object_sha256'],m
            assert m not in seen;seen.add(m)
            o.parent.mkdir(parents=True,exist_ok=True);o.write_bytes(b)
for j in range(19):
    seed(d/f'structural-part-{j}'/f'part-{j}.tar.gz',groups[j])
# Retain the five finished recovery shards; only old part 4 is missing.
for j in (0,1,2,3,5):
    seed(d/f'recovery-part-{j}'/f'part-recover-{j}.tar.gz',groups[19][j::parts])

def closure(m):
    st=[m]; out=set()
    while st:
        v=st.pop()
        if v not in out:
            out.add(v);st.extend(allnodes[v])
    return out

def seed_target(f,target):
    # Every additional object must be in the exact original import closure.
    # Duplicated dependencies from different successful workers are allowed,
    # but every source hash and every object hash is checked independently.
    allowed=closure(target)
    with tarfile.open(f) as tar:
        rows=json.load(tar.extractfile('manifest.json'))
        mods={r['module'] for r in rows}
        assert target in mods and len(rows)==len(mods) and mods<=allowed,f
        for r in rows:
            m=r['module'];p=SRC/(m.replace('.','/')+'.lean')
            o=OUT/(m.replace('.','/')+'.olean')
            assert sha(p)==r['source_sha256'],m
            binary=tar.extractfile(m.replace('.','/')+'.olean').read()
            assert hashlib.sha256(binary).hexdigest()==r['object_sha256'],m
            if m not in seen:
                seen.add(m)
                o.parent.mkdir(parents=True,exist_ok=True);o.write_bytes(binary)

if '--recover-target' in sys.argv:
    j=int(sys.argv[sys.argv.index('--recover-target')+1])
    assert 0<=j<len(last)
    shard=f'recover-last-{j}'
    selected=[last[j]]
    nodes.clear()
    dfs(last[j])
    print('Exact missing target',last[j], 'closure',len(nodes),flush=True)
elif '--recover-combine' in sys.argv:
    for j,target in enumerate(last):
        seed_target(d/f'recovery-last-{j}'/f'part-recover-last-{j}.tar.gz',target)
    assert set(sum(groups,[]))<=seen
else:
    raise ValueError('Specify --list-last-targets, --recover-target or --recover-combine')
preseeded=set(seen)
print('Verified and seeded',len(seen),'exact expensive modules',flush=True)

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
            pending.remove(m)
            if not fresh and (OUT/(m.replace('.','/')+'.olean')).exists():
                done.add(m)
                print('Reused verified object',m,flush=True)
            else:running[pool.submit(build,m)]=m
        if not running and pending and any(nodes[m]<=done for m in pending):
            continue
        if not running:
            print('remaining blocked',len(pending),'failed',fail,flush=True);break
        fs,_=concurrent.futures.wait(running,return_when=concurrent.futures.FIRST_COMPLETED)
        for f in fs:
            m=running.pop(f);r=f.result();print('\t'.join(map(str,r)),flush=True)
            with (ROOT/'stage57/structure_progress57.tsv').open('a') as log:log.write('\t'.join(map(str,r))+'\n')
            if r[1]:fail.append(r)
            else:done.add(m)
if pending or fail or done!=set(nodes):sys.exit(1)
if selected:
    import hashlib,json,tarfile
    def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
    rows=[]
    packed=sorted(done-preseeded)
    assert set(selected)<=set(packed)
    for m in packed:
        p=SRC/(m.replace('.','/')+'.lean');o=OUT/(m.replace('.','/')+'.olean')
        rows.append({'module':m,'source_sha256':sha(p),'object_sha256':sha(o)})
    manifest=scratch/'manifest.json';manifest.write_text(json.dumps(rows,indent=2))
    with tarfile.open(scratch/f'part-{shard}.tar.gz','w:gz') as tar:
        tar.add(manifest,arcname='manifest.json')
        for m in packed:tar.add(OUT/(m.replace('.','/')+'.olean'),arcname=m.replace('.','/')+'.olean')
    print('COMPLETE: original shard',shard,len(packed),'targets and compiled dependencies',flush=True)
else:
    assert 'Descenso850' in done
    print('COMPLETE: original Descenso850 compiled from source.',flush=True)

