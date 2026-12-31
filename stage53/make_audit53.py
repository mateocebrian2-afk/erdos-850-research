from pathlib import Path
import csv
G=list(csv.DictReader(open('../stage52/groups52.csv')))
R=[r for r in csv.DictReader(open('../stage52/grouped52.csv'))if r['M']==r['n']]
ids=set();gids=set()
for f in Path('.').glob('native_*status53.txt'):
 for l in f.read_text().splitlines():
  p,c,*_=l.split()
  if c!='0':continue
  if p.startswith('NativeGrow'):gids.add(int(p.split('.')[0][-2:]))
  else:ids.add(int(p.split('.')[0][-3:]))
rows=[(f'NativeGroup{i:03d}',G[i])for i in sorted(ids)]+[(f'NativeGrow{i:02d}',R[i])for i in sorted(gids)]
with open('PlanAudit53.lean','w')as f:
 f.write('import Grouped52\n')
 for name,r in rows:f.write(f'import {name}\n')
 f.write('namespace Stage53\nopen Stage51 Stage52\nset_option maxHeartbeats 0\nset_option maxRecDepth 1000000\n')
 f.write('''def specAudit (q : Stage50.Chart) (s : Specs) (c : Case) : Bool :=
  let (m,ok) := s.foldl (fun (n,b) (k,ls) =>
    (n*k,b && k>0 && ls.all (fun (l,g) => l>3 && l<100000000 && g>1 && g<l &&
      (n*k)%(l-1)==0 && n%(l-1)!=0))) (1,true)
  ok && m==Stage50.m q && m%c.A==0 &&
   c.u==Stage50.u q && c.A==Stage50.A q && c.S%(m/c.A)==Stage50.z q && validCase c
def auditRows : List (Stage50.Chart × Specs × Case) := [
''')
 f.write(',\n'.join('  (('+','.join(r[x]for x in ['u','M','A','z'])+f'),{name}.spec0,{name}.c0)'for name,r in rows)+']\n')
 f.write(f'theorem auditCount : auditRows.length={len(rows)} := by native_decide\n')
 f.write('theorem allPlanAudits : auditRows.all (fun (q,s,c) => specAudit q s c)=true := by native_decide\n')
 f.write('#print axioms auditCount\n#print axioms allPlanAudits\nend Stage53\n')
print('audit inputs',len(rows))
