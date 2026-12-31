"""Rebuild exact prior certificate modules, using genuine Lean native_decide
and the compiled checker plugin. Resumable: successful existing proof objects
are retained; no data-only snapshot directory occurs on the import path."""
import os, subprocess, time, sys, concurrent.futures, pathlib
ROOT=pathlib.Path(__file__).resolve().parent.parent
LOG=ROOT/'stage57/logs';LOG.mkdir(exist_ok=True)
LEAN=ROOT/'leanbin/lean-4.24.0-linux/bin/lean'
PLUGIN=ROOT/'stage53/native/Pure53.so'
PATHS=':'.join(str(ROOT/f'stage{i}') for i in range(49,58))
env=os.environ.copy();env['LEAN_PATH']=PATHS;env['LEAN_NUM_THREADS']='1'
def compile_one(folder,f,plugin=True):
    start=time.monotonic(); path=ROOT/folder/f; obj=path.with_suffix('.olean')
    logfile=LOG/f'{folder}_{path.stem}.log'
    if obj.exists():
        return folder,f,0,0,'existing'
    args=[str(LEAN)]
    if plugin:args+=['--plugin='+str(PLUGIN)]
    args+=['-o',obj.name,path.name]
    with logfile.open('w') as log:
        proc=subprocess.run(args,cwd=path.parent,env=env,stdout=log,stderr=subprocess.STDOUT)
    rc=proc.returncode
    t=time.monotonic()-start
    data=logfile.read_text(errors='replace')
    if rc==0 and ('sorryAx' in data or "declaration uses 'sorry'" in data or 'error:' in data):rc=97
    if rc and obj.exists():obj.unlink()
    return folder,f,rc,round(t,1),'rebuilt'
def report(r):
    print('\t'.join(map(str,r)),flush=True)
    with (ROOT/'stage57/finite_progress57.tsv').open('a') as log:log.write('\t'.join(map(str,r))+'\n')
def rows(folder,files):
    d={}
    for file in files:
        for l in file.read_text().splitlines():
            p=l.split()
            if len(p)>=2 and p[1]=='0':
                d[p[0]]=float(p[2]) if len(p)>2 else 1
    return [(folder,f,t) for f,t in d.items()]
# Three independent groups, all old source untouched.
g1=rows('stage53',list((ROOT/'stage53').glob('native_*status53.txt')))
g2=rows('stage51',[ROOT/'stage53/root_status53.txt',ROOT/'stage53/root_old_status53.txt',ROOT/'stage54/round11_status54.txt'])
g3=rows('stage54',[ROOT/'stage54/round13_status54.txt',ROOT/'stage54/reduced_status54.txt',ROOT/'stage54/alt11_status54.txt'])
jobs=sorted(g1+g2+g3,key=lambda x:x[2],reverse=True)
print('target count',len(jobs),'already present',sum((ROOT/folder/f).with_suffix('.olean').exists() for folder,f,_ in jobs),flush=True)
n=int(sys.argv[1]) if len(sys.argv)>1 else 5
errors=[]
with concurrent.futures.ThreadPoolExecutor(max_workers=n) as pool:
    fs=[pool.submit(compile_one,folder,f) for folder,f,_ in jobs]
    for f in concurrent.futures.as_completed(fs):
        r=f.result();report(r)
        if r[2]:errors.append(r)
print('certificate errors',errors,flush=True)
if errors:sys.exit(1)
def runfolder(folder,files):
    for f in files:
        r=compile_one(folder,f);report(r)
        if r[2]:raise RuntimeError(r)
# actual aggregate modules (prior checks already rebuilt)
runfolder('stage53',[p.name for p in sorted((ROOT/'stage53').glob('Certified29Part*.lean'))])
runfolder('stage53',['Certified19_53.lean','Certified23_53.lean','Certified29_53.lean','PlanAudit53.lean','MainClosure53.lean',
'RootCoverage53.lean','Initial53.lean','InitialClosure53.lean'])
runfolder('stage54',[p.name for p in sorted((ROOT/'stage54').glob('Alt11DirectPart*.lean'))]+[p.name for p in sorted((ROOT/'stage54').glob('Alt11Part*_54.lean'))]+[p.name for p in sorted((ROOT/'stage54').glob('ReducedPart*_54.lean'))])
runfolder('stage54',['Direct11_54.lean','Direct13_54.lean','Combined11_54.lean','Combined13_54.lean','PlanRegistry54.lean','AllTables54.lean','NormalizedClosure54.lean'])
print('COMPLETE: original finite certificates and normalized closure compiled.',flush=True)
