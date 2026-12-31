from pathlib import Path
import csv,collections,math
from functools import lru_cache
src=Path('../stage52/make_hybrid52.py').read_text().split('R=[r for t in (6,12)')[0]
exec(src.replace('D=Path(__file__).parent','D=Path(".")').replace('gcd(m,64)','gcd(m,8)'))
plan=lru_cache(None)(plan)
rows=[r for r in csv.DictReader(open('round13_labels54.csv'))if r['survives']=='0']
assert len(rows)==len({key(r)for r in rows})==5500
G=collections.defaultdict(list)
for r in rows:
 u,M,A,z=key(r);k=M//A
 S=next(x for x in range(z,M,k) if math.gcd(A,x)==1)
 G[A].append((u,M,A,z,S,pow(S,-1,A)))
with open('Round13_54.csv','w')as f:
 w=csv.writer(f);w.writerow(['batch','u','M','A','z','S','inv'])
 j=0
 for A,rs in sorted(G.items()):
  spec=plan(A,8648640)
  specstr='['+','.join('('+str(k)+','+le(ls)+')'for k,ls in spec)+']'
  for i in range(0,len(rs),60):
   subset=rs[i:i+60];name=f'Round13Batch{j:03d}';j+=1
   for r in subset:w.writerow([name,*r])
   with open(name+'.lean','w')as out:
    out.write('import Dense53\nimport Plans51\nnamespace Stage54.'+name+'\nopen Stage51 Stage52\nset_option maxHeartbeats 0\nset_option maxRecDepth 1000000\n')
    out.write('def spec : Specs := '+specstr+'\n')
    out.write('def raw : RawPlan := buildRaw spec\n')
    out.write('def cases : List Case := Stage51.parse ("'+';'.join(','.join(map(str,(u,a,S,inv)))for u,m,a,z,S,inv in subset)+'")\n')
    out.write(f'theorem count : cases.length={len(subset)} := by native_decide\n')
    out.write('theorem checked : cases.all (excludedDense raw 8 128)=true := by native_decide\n#print axioms checked\nend Stage54.'+name+'\n')
print(j,'batches; 5500 exclusions')
