"""Exact original graph, deterministic balanced matrix, proof-object manifests.
No evaluated result is supplied by hand. Every shard compiles its original
Lean certificate files, with the original Lean-generated plugin.
"""
from pathlib import Path
import concurrent.futures, hashlib, json, os, re, subprocess, sys, tarfile, time
ROOT=Path(__file__).resolve().parent.parent
LOG=ROOT/'stage57/logs';LOG.mkdir(exist_ok=True)
env=os.environ.copy();env['LEAN_PATH']=':'.join(str(ROOT/f'stage{i}') for i in range(49,58));env['LEAN_NUM_THREADS']='1'
PLUGIN=ROOT/'stage53/native/Pure53.so'
src={p.stem:p for k in range(49,55) for p in (ROOT/f'stage{k}').glob('*.lean')}
graph={}
def visit(m):
 if m in graph or m not in src:return
 deps=set()
 for line in src[m].read_text().splitlines():
  if line.startswith('import '):deps.update(x for x in line.split()[1:] if x in src)
 graph[m]=deps
 for d in deps:visit(d)
visit('NormalizedClosure54')
leaf_re=re.compile(r'^(Root\d{2}|Round\d{3}|NativeGroup\d{3}|NativeGrow\d{2}|ParentCert\d{2}|DigitProof\d{2}|Special52|Alt11_\d{3}|Reduced[01]_\d{3}|Round13Batch\d{3})$')
leaves={m for m in graph if leaf_re.fullmatch(m)}
est={}
for f in [*(ROOT/'stage53').glob('*status53.txt'),*(ROOT/'stage54').glob('*status54.txt')]:
 for l in f.read_text().splitlines():
  a=l.split()
  if len(a)>2 and a[1]=='0':
   try:est[Path(a[0]).stem]=float(a[2])
   except ValueError:pass
# deterministic highest estimated work first, exact source graph only.
def shards(n):
 jobs=[[] for _ in range(n)];loads=[0.0]*n
 for m in sorted(leaves,key=lambda m:(-est.get(m,15),m)):
  i=min(range(n),key=lambda j:(loads[j],j));jobs[i].append(m);loads[i]+=est.get(m,15)
 return jobs,loads
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def build(m):
 p=src[m];o=p.with_suffix('.olean');start=time.monotonic()
 f=LOG/f'ci_{m}.log'
 with f.open('w') as log:
  r=subprocess.run(['lean','--plugin='+str(PLUGIN),'-o',o.name,p.name],cwd=p.parent,env=env,stdout=log,stderr=subprocess.STDOUT)
 t=f.read_text(errors='replace')
 # Print the actual per-module audit, never just a green marker.
 print(f'=== {m} elapsed={time.monotonic()-start:.1f}s rc={r.returncode} ===\n{t}',flush=True)
 if r.returncode or 'sorryAx' in t or "declaration uses 'sorry'" in t or 'error:' in t:
  raise RuntimeError(f'{m} did not verify')
 if not o.is_file():raise RuntimeError(f'{m}: missing proof object')
 return {'module':m,'source':str(p.relative_to(ROOT)),'source_sha256':sha(p),'object':str(o.relative_to(ROOT)),'object_sha256':sha(o)}
def shard(i,n,workers):
 jobs,loads=shards(n)
 assert 0<=i<n
 print(f'Exact DAG: {len(graph)} modules, {len(leaves)} certificate leaves; shard {i}/{n}: {len(jobs[i])} leaves estimated {loads[i]}',flush=True)
 # Every computational leaf must import prepared shared objects only.
 for m in jobs[i]:
  assert all(src[d].with_suffix('.olean').is_file() for d in graph[m]),(m,graph[m])
 with concurrent.futures.ThreadPoolExecutor(max_workers=workers) as pool:
  result=list(pool.map(build,jobs[i]))
 out=ROOT/'stage57/artifacts';out.mkdir(exist_ok=True)
 manifest=out/f'finite-{i}.json';manifest.write_text(json.dumps(result,indent=2))
 with tarfile.open(out/f'finite-{i}.tar.gz','w:gz') as tar:
  tar.add(manifest,arcname=f'stage57/manifests/finite-{i}.json')
  for row in result:tar.add(ROOT/row['object'],arcname=row['object'])
 print('SHARD VERIFIED',i,len(result),flush=True)
def aggregate(workers):
 # all leaf objects must come from the matching shard, with source/object hash.
 manifests=list((ROOT/'stage57/manifests').glob('finite-*.json'))
 seen=set()
 for f in manifests:
  for row in json.loads(f.read_text()):
   m=row['module'];assert m in leaves and m not in seen;seen.add(m)
   assert row['source']==str(src[m].relative_to(ROOT))
   assert sha(ROOT/row['source'])==row['source_sha256']
   assert sha(ROOT/row['object'])==row['object_sha256']
 assert seen==leaves,('missing',sorted(leaves-seen),'unexpected',sorted(seen-leaves))
 done=set();pending=set(graph)
 while True:
  good={m for m in pending if src[m].with_suffix('.olean').is_file() and graph[m]<=done}
  if not good:break
  pending-=good;done|=good
 print('verified source/object identity; existing',len(done),'remaining aggregate modules',len(pending),flush=True)
 with concurrent.futures.ThreadPoolExecutor(max_workers=workers) as pool:
  while pending:
   ready=sorted(m for m in pending if graph[m]<=done)
   if not ready:raise RuntimeError(f'blocked {pending}')
   for row in pool.map(build,ready):done.add(row['module']);pending.remove(row['module'])
 assert 'NormalizedClosure54' in done
 print('ALL ORIGINAL FINITE CERTIFICATES AND NORMALIZED CLOSURE VERIFIED',flush=True)
if sys.argv[1]=='shard':shard(int(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4]))
elif sys.argv[1]=='aggregate':aggregate(int(sys.argv[2]))
else:raise ValueError(sys.argv)
