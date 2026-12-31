from pathlib import Path
import csv,collections,re
from functools import lru_cache
src=Path('../stage52/make_hybrid52.py').read_text().split('R=[r for t in (6,12)')[0]
exec(src.replace('D=Path(__file__).parent','D=Path(".")').replace('gcd(m,64)','gcd(m,8)'))
plan=lru_cache(None)(plan)
D={l.split()[0] for l in open('round11_status54.txt')if l.split()[1]=='0'}
Path('round11_direct_snapshot54.txt').write_text('\n'.join(sorted(D))+'\n')
original={}
for p in sorted(Path('../stage51').glob('Round[0-9][0-9][0-9].lean')):
 if p.name not in D:
  s=''.join(re.findall(r'"([^"]*)"',p.read_text().split('theorem count')[0]))
  for u,A,S,inv in (tuple(map(int,x.split(',')))for x in s.split(';')if x):
   q=(u,665280,A,S%(665280//A));original[q]=S
K=lambda r:tuple(map(int,(r['u'],r['M'],r['A'],r['z'])))
todo=set(original);ex={};links=collections.defaultdict(dict)
for t in [24,12,6,3,2]:
 for r in csv.DictReader(open(f'reduce11_{t}_54.csv')):
  if r['result']=='EXCLUDED':ex[K(r)]=int(r['nodes'])
 for r in csv.DictReader(open(f'map11_reduce{t}_54.csv')):
  p=K(r);q=tuple(map(int,(r['u'],r['n'],r['Ap'],r['zp'])))
  if p in todo and q in ex:links[q][p]=r
selected=[];assigned=[]
while todo and links:
 q=max(links,key=lambda q:(len(todo&links[q].keys())/(ex[q]+20000),len(todo&links[q].keys()),-ex[q]))
 hit=todo&links[q].keys()
 if not hit:break
 selected.append((q,links[q][next(iter(hit))],ex[q]))
 for p in sorted(hit):assigned.append(links[q][p])
 todo-=hit;del links[q]
for p in sorted(todo):
 u,M,A,z=p;S=original[p];r={'u':u,'M':M,'A':A,'z':z,'S':S,'n':M,'Ap':A,'zp':z,'Sp':S}
 selected.append((p,r,0));assigned.append(r)
with open('alt11_links54.csv','w')as f:
 w=csv.DictWriter(f,fieldnames=['u','M','A','z','S','n','Ap','zp','Sp']);w.writeheader();w.writerows(assigned)
G=collections.defaultdict(list)
for q,r,nodes in selected:
 u,n,A,z=q;S=int(r['Sp']);G[n,A].append((u,n,A,z,S,pow(S,-1,A),nodes))
import sympy as s
with open('alt11_cases54.csv','w')as f:
 w=csv.writer(f);w.writerow(['batch','u','M','A','z','S','inv','nodes'])
 j=0
 for (n,A),rs in sorted(G.items(),key=lambda x:(x[0][0],x[0][1])):
  spec=plan(A,n);specstr='['+','.join('('+str(k)+','+le(ls)+')'for k,ls in spec)+']'
  for i in range(0,len(rs),25):
   subset=rs[i:i+25];name=f'Alt11_{j:03d}';j+=1
   for r in subset:w.writerow([name,*r])
   with open(name+'.lean','w')as out:
    out.write('import ReducedCore54\nnamespace Stage54.'+name+'\nopen Stage51 Stage52\nset_option maxHeartbeats 0\nset_option maxRecDepth 1000000\n')
    out.write('def spec : Specs := '+specstr+'\n')
    out.write('def raw : RawPlan := buildRaw spec\n')
    out.write('def cases : List Case := Stage51.parse ("'+';'.join(','.join(map(str,(u,a,S,inv)))for u,m,a,z,S,inv,_ in subset)+'")\n')
    out.write(f'def bundle : ReducedBundle54 := ⟨{n},spec,cases⟩\n')
    out.write('theorem checked : cases.all (checkAny54 raw)=true := by native_decide\n')
    out.write('theorem checkedBundle : reducedChecked54 bundle=true := checked\n#print axioms checkedBundle\nend Stage54.'+name+'\n')
print('direct batches',len(D),'remaining originals',len(original),'alternate targets',len(selected),'identity targets',len(todo),'batches',j)
