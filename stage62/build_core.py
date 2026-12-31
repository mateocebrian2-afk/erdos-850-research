"""Reproduce the unchanged dependency closure of Ternaria21's two lemmas."""
from pathlib import Path
import subprocess, os, sys, re
src=Path(sys.argv[1]).resolve(); stage=Path(__file__).resolve().parent
env=os.environ.copy()
env['LEAN_PATH']=str(stage)+':'+str(src)+':'+env.get('LEAN_PATH','')
seen=set(); order=[]; external=set()
def visit(n):
 if n in seen:return
 p=(stage if n in ('TernaryCore62','TransferSalto62') else src)/(n+'.lean')
 if not p.exists():external.add(n);return
 seen.add(n)
 for line in p.read_text().splitlines():
  if line.startswith('import '):
   for j in line.split()[1:]:visit(j)
 order.append(p)
visit('TernaryCore62')
if '--imports' in sys.argv:
 print(' '.join(sorted(external)));sys.exit()
for p in order:
 o=p.with_suffix('.olean')
 if o.exists():continue
 print('Compiling',p.name,flush=True)
 with open(stage/('core_'+p.stem+'.log'),'w') as f:
  r=subprocess.run(['lean','-o',str(o),p.name],cwd=p.parent,env=env,stdout=f,stderr=subprocess.STDOUT)
 if r.returncode:
  print((stage/('core_'+p.stem+'.log')).read_text()[-5000:]);sys.exit(r.returncode)
print('SUCCESS',len(order),'modules',flush=True)
