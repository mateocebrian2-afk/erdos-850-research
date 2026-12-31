"""Check every registered refinement and recover the heterogeneous frontier.
EXCLUDED and CAP are distinct: CAP uses the imported bound B<10^12.
LIMIT means computationally unresolved; WITNESS is a modular pair, not a solution.
"""
from pathlib import Path
from collections import defaultdict, Counter
from math import gcd
import csv
p=Path(__file__).parent

def rows(pattern):return [r for f in sorted(p.glob(pattern)) for r in csv.DictReader(open(f))]
def key(r):return tuple(map(int,(r['u'],r['M'],r['A'],r['z'])))
def children(u,m,A,z,k):
 r=m//A
 return {(u,m*k,A,z+i*r) for i in range(k)}|{(u,m*k,A*k,k*z%r)}
roots={key(r):r for r in rows('full_?_*.csv') if r['result']!='EXCLUDED'}
assert len(roots)==3536
levels=[rows('round11_final.csv'),rows('adapt13_*.csv'),rows('deep_*.csv')+rows('deeprest_*.csv'),rows('deep2_*.csv'),rows('tail_*.csv')]
links=defaultdict(list); bykey=dict(roots)
for i,L in enumerate(levels):
 for r in L:
  cu,cm,ca,cz=key(r);assert key(r) not in bykey;bykey[key(r)]=r
  if i==0:
   m=60480;A=ca;z=cz
   if A%11==0:A//=11;rr=m//A;z=z*pow(11,-1,rr)%rr if rr>1 else 0
   else:z%=m//A
   parent=(cu,m,A,z)
  elif i==1: parent=(cu,665280,int(r['A1']),int(r['z1']))
  elif i==2: parent=(cu,8648640,int(r['A2']),int(r['z2']))
  elif i==3: parent=(cu,147026880,int(r['A3']),int(r['z3']))
  else: parent=(cu,int(r['parentM']),int(r['parentA']),int(r['parentz']))
  links[parent].append(key(r))
for pkey,cs in links.items():
 assert pkey in bykey and len(set(cs))==len(cs)
 k=cs[0][1]//pkey[1];assert all(c[1]==pkey[1]*k for c in cs)
 assert set(cs)==children(*pkey,k), (pkey,len(cs),len(children(*pkey,k)))

def leaves(node):
 if node in links:return [x for c in links[node] for x in leaves(c)]
 return [] if bykey[node]['result'] in ('EXCLUDED','CAP') else [node]
frontier=[];rootrows=[]
for r in sorted(roots):
 f=leaves(r)
 if f:
  c=Counter(bykey[x]['result'] for x in f);rootrows.append([r[0],r[2],r[3],c['LIMIT'],c['WITNESS'],len(f)])
  frontier.extend((r,x) for x in f)
with open(p/'RAICES_PENDIENTES.csv','w') as f:w=csv.writer(f);w.writerow(['u','A','z','LIMIT','WITNESS','TOTAL']);w.writerows(rootrows)
with open(p/'FRONTERA_PENDIENTE.csv','w') as f:
 w=csv.writer(f);w.writerow(['u','rootA','rootz','M','A','z','S','result','J','E','complete','pairs']);
 for rt,k in frontier:
  r=bykey[k];w.writerow([rt[0],rt[2],rt[3],k[1],k[2],k[3],r['S'],r['result'],r.get('J',''),r.get('E',''),r.get('complete',''),r.get('pairs','')])
for u in (5,7):print('roots remaining',u,sum(r[0]==u for r in rootrows),'of',sum(k[0]==u for k in roots))
print('frontier counts',Counter((k[0],bykey[k]['result']) for _,k in frontier))
print('leaf count',len(frontier),'remaining original chart/exponent combinations',len(rootrows))
for i,L in enumerate(levels):print('refinement',i+1,len(L),Counter(r['result'] for r in L))
