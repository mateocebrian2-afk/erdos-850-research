from pathlib import Path
import csv,collections,math,sys
from functools import lru_cache
src=Path('../stage52/make_hybrid52.py').read_text().split('R=[r for t in (6,12)')[0]
exec(src.replace('D=Path(__file__).parent','D=Path(".")').replace('gcd(m,64)','gcd(m,8)'))
plan=lru_cache(None)(plan)
wave=int(sys.argv[1]);fallback=(len(sys.argv)>2 and sys.argv[2]=='fallback')
K=lambda r:tuple(map(int,(r['u'],r['M'],r['A'],r['z'])))
R=list(csv.DictReader(open('Round13_54.csv')));D={l.split()[0].removesuffix('.lean')for l in open('round13_status54.txt')if l.split()[1]=='0'}
original={K(r):r for r in R}
covered={K(r) for r in R if r['batch']in D}
old_targets={}
for w in range(wave):
 p=Path(f'chosen{w}_54.csv')
 if p.exists():
  for r in csv.DictReader(open(p)):
   covered.add(K(r));old_targets[tuple(map(int,(r['u'],r['n'],r['Ap'],r['zp'])))]=r
todo=set(original)-covered
ex={};links=collections.defaultdict(dict)
for t in [72,48,36,24,12,6,3,2]:
 files=[f'reduce{t}_54.csv'] if t not in [6,3,2] else (['reduce6pilot54.csv','reduce6remaining54.csv']if t==6 else [f'reduce{t}remaining54.csv'])
 for file in files:
  try:
   for r in csv.DictReader(open(file)):
    if r['result']=='EXCLUDED':ex[K(r)]=int(r['nodes'])
  except FileNotFoundError:pass
 for r in csv.DictReader(open(f'map_reduce{t}_54.csv')):
  p=K(r);q=tuple(map(int,(r['u'],r['n'],r['Ap'],r['zp'])))
  if p in todo and (q in ex or q in old_targets):links[q][p]=r
selected=[];assigned=[]
while todo:
 if not links:break
 q=max(links,key=lambda q:(len(todo&links[q].keys())/(ex.get(q,0)+20000),len(todo&links[q].keys()),-ex.get(q,0)))
 hit=todo&links[q].keys()
 if not hit:break
 if q not in old_targets:selected.append((q,links[q][next(iter(hit))],ex.get(q,0)))
 for p in sorted(hit):assigned.append(links[q][p])
 todo-=hit;del links[q]
if fallback:
 for p in sorted(todo):
  r=original[p];u,M,A,z=p;S=int(r['S'])
  q=p;rr={'u':u,'M':M,'A':A,'z':z,'S':S,'n':M,'Ap':A,'zp':z,'Sp':S}
  if q not in old_targets:selected.append((q,rr,0))
  assigned.append(rr)
 todo.clear()
with open(f'chosen{wave}_54.csv','w')as f:
 w=csv.DictWriter(f,fieldnames=['u','M','A','z','S','n','Ap','zp','Sp']);w.writeheader();w.writerows(assigned)
G=collections.defaultdict(list)
for q,r,nodes in selected:
 u,n,A,z=q;S=int(r['Sp']);G[n,A].append((u,n,A,z,S,pow(S,-1,A),nodes))
with open(f'reducedCases{wave}_54.csv','w')as f:
 w=csv.writer(f);w.writerow(['batch','u','M','A','z','S','inv','nodes'])
 j=0
 for (n,A),rs in sorted(G.items(),key=lambda x:(x[0][0],x[0][1])):
  spec=plan(A,n);specstr='['+','.join('('+str(k)+','+le(ls)+')'for k,ls in spec)+']'
  # Up to 40 cases share one period and one test plan.
  for i in range(0,len(rs),40):
   subset=rs[i:i+40];name=f'Reduced{wave}_{j:03d}';j+=1
   for r in subset:w.writerow([name,*r])
   with open(name+'.lean','w')as out:
    out.write('import ReducedCore54\nnamespace Stage54.'+name+'\nopen Stage51 Stage52\nset_option maxHeartbeats 0\nset_option maxRecDepth 1000000\n')
    out.write('def spec : Specs := '+specstr+'\n')
    out.write('def raw : RawPlan := buildRaw spec\n')
    out.write('def cases : List Case := Stage51.parse ("'+';'.join(','.join(map(str,(u,a,S,inv)))for u,m,a,z,S,inv,_ in subset)+'")\n')
    out.write(f'def bundle : ReducedBundle54 := ⟨{n},spec,cases⟩\n')
    out.write(f'theorem count : cases.length={len(subset)} := by native_decide\n')
    out.write('theorem checked : cases.all (checkAny54 raw)=true := by native_decide\n')
    out.write('theorem checkedBundle : reducedChecked54 bundle=true := checked\n#print axioms checkedBundle\nend Stage54.'+name+'\n')
print('wave',wave,'new links',len(assigned),'new target charts',len(selected),'batches',j,'uncovered originals',len(todo))
