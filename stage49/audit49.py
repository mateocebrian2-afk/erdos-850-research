from pathlib import Path
from collections import defaultdict,Counter
from math import gcd,prod
import csv
root=Path(__file__).parent
def read(p):return list(csv.DictReader(open(p)))
def load(p):return [r for f in root.glob(p) for r in read(f)]
def key(r):return tuple(map(int,(r['u'],r['M'],r['A'],r['z'])))
def parent(r):return tuple(map(int,(r['u'],r['parentM'],r['parentA'],r['parentz'])))
def children(p,k):
 u,m,A,z=p;R=m//A
 return {(u,m*k,A,z+i*R) for i in range(k)}|{(u,m*k,A*k,(k*z)%R)}
base=load('base_*.csv');initial=read(root/'../stage46/FRONTERA46.csv')
assert len(base)==len(initial)==105 and set(map(key,base))==set(map(key,initial))
assert all(r['result'] in ('EXCLUDED','WITNESS') for r in base)
W={key(r) for r in base if r['result']=='WITNESS'}
E={key(r) for r in base if r['result']=='EXCLUDED'}
ind=load('direct_*.csv')
assert len(ind)==len(E) and set(map(key,ind))==E and all(r['result']=='EXCLUDED' and r['complete']=='1' for r in ind)
print('Base:',Counter(r['result'] for r in base),'; independent direct traversal reproduces all',len(E),'exclusions.')
def checkProjection(rows,parents,k):
 selected=[r for r in rows if int(r['k'])==k]
 expected={c for p in parents for c in children(p,k)}
 assert len(selected)==len(expected) and set(map(key,selected))==expected, (k,len(selected),len(expected))
 assert all(r['result'] in ('EXCLUDED','WITNESS') and r['complete']=='1' for r in selected)
 assert all(int(r['A'])==k*int(r['parentA']) for r in selected if r['result']=='WITNESS')
 assert all(key(r) in children(parent(r),k) for r in selected)
 active={parent(r) for r in selected if r['result']=='WITNESS'}
 print('k=',k,Counter(r['result'] for r in selected),'all WITNESS children growing;',len(active),'original roots not fully eliminated.')
 return active
R=checkProjection(load('ref17_*.csv'),W,17)
R19=checkProjection(load('proj_*.csv'),R,19)
R23=checkProjection(load('proj_*.csv'),R,23)
R29=checkProjection(load('ref29_*.csv'),R,29)
remaining=R & R19 & R23 & R29
print('Common surviving roots of independent projections:',len(remaining))
L=prod((17,19,23,29))
assert min(p[2]*L for p in R)==465817912560
for p in sorted(remaining):
 assert p[2]*L>=420000000000 and gcd(p[2],L)==1
 print('root',p,'mandatory product',p[2]*L,'> tightened cap')
print('CONDITIONAL CLOSURE: every root excluded or forces B>=465817912560; B<420000000000.')
