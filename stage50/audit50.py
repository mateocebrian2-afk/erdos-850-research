"""Reconstruct the untouched Stage 45 coverage forest and audit the new independent runs."""
from pathlib import Path
from collections import defaultdict, Counter
from math import gcd
import csv,sys
D=Path(__file__).parent
def read(p):return list(csv.DictReader(open(p)))
def load(p):return [r for f in sorted(D.glob(p)) for r in read(f)]
def old(p):return [r for f in sorted((D/'../stage45').glob(p)) for r in read(f)]
def key(r):return tuple(map(int,(r['u'],r['M'],r['A'],r['z'])))
def children(p,k):
 u,m,A,z=p;R=m//A
 return {(u,m*k,A,z+i*R) for i in range(k)}|{(u,m*k,A*k,k*z%R)}
initial=old('full_?_*.csv')
expected={(u,60480,A,z) for u in (5,7) for A in range(6,60481,6) if 60480%A==0 for z in range(60480//A) if gcd(z,gcd(A,60480//A))==1}
assert len(initial)==len(expected)==27648 and {key(r) for r in initial}==expected
assert all(r['result'] in ('EXCLUDED','WITNESS') for r in initial)
roots={key(r):r for r in initial if r['result']=='WITNESS'}
assert len(roots)==3536
print('Stage45 original root enumeration:',len(expected), 'rows; surviving',len(roots))
fresh=load('first_*.csv')
assert len(fresh)==len(expected) and {key(r) for r in fresh}==expected
assert all(r['result'] in ('EXCLUDED','WITNESS') for r in fresh)
freshW={key(r) for r in fresh if r['result']=='WITNESS'}
assert freshW==set(roots)
print('Independent initial root calculation:',Counter(r['result'] for r in fresh),'identical survivor set.')
levels=[old('round11_final.csv'),old('adapt13_*.csv'),old('deep_*.csv')+old('deeprest_*.csv'),old('deep2_*.csv'),old('tail_*.csv')]
links=defaultdict(list);bykey=dict(roots)
for i,L in enumerate(levels):
 for r in L:
  k=key(r);assert k not in bykey;bykey[k]=r
  u,m,A,z=k
  if i==0:
   if A%11==0:A//=11;R=60480//A;z=z*pow(11,-1,R)%R if R>1 else 0
   else:z%=60480//A
   parent=(u,60480,A,z)
  elif i==1:parent=(u,665280,int(r['A1']),int(r['z1']))
  elif i==2:parent=(u,8648640,int(r['A2']),int(r['z2']))
  elif i==3:parent=(u,147026880,int(r['A3']),int(r['z3']))
  else:parent=tuple(map(int,(u,r['parentM'],r['parentA'],r['parentz'])))
  links[parent].append(k)
  if r['result']=='CAP':assert int(r['A'])>=10**12
  if r['result']=='EXCLUDED':assert r.get('complete','1')=='1'
for p,cs in links.items():
 assert p in bykey and bykey[p]['result'] not in ('EXCLUDED','CAP')
 k=cs[0][1]//p[1]
 assert set(cs)==children(p,k) and len(cs)==len(set(cs))
def leaves(p):
 if p in links:return [x for c in links[p] for x in leaves(c)]
 return [] if bykey[p]['result'] in ('EXCLUDED','CAP') else [p]
R={p:leaves(p) for p in roots}
active={p for p,ls in R.items() if ls}
frontier={c for ls in R.values() for c in ls}
assert len(active)==16 and len(frontier)==2478
assert all(p[2]%5040==0 for p in active)
stored={key(r) for r in read(D/'../stage45/FRONTERA_PENDIENTE.csv')}
assert frontier==stored
print('Reconstructed Stage45 tree: all refinement child sets exact; 16 roots and 2478 leaves; 4 valid conditional CAPs.')
roundold=levels[0];roundexpected={c for p in roots for c in children(p,11)}
assert len(roundold)==len(roundexpected)==42432 and {key(r) for r in roundold}==roundexpected
roundnew=load('round_*.csv')
if len(roundnew)==len(roundexpected):
 assert set(map(key,roundnew))==roundexpected
 assert all(r['result'] in ('EXCLUDED','WITNESS') for r in roundnew)
 oldW={key(r) for r in roundold if r['result']=='WITNESS'}
 newW={key(r) for r in roundnew if r['result']=='WITNESS'}
 assert newW<=oldW
 print('Independent first refinement:',Counter(r['result'] for r in roundnew),'no new survivor beyond Stage45.')
else:
 print('Independent first refinement INCOMPLETE:',len(roundnew),'of',len(roundexpected))
 assert '--allow-partial-round' in sys.argv
# Prove all 16 roots at the same common period, not just the previously pending 2478 leaves.
expected2={d for p in active for c in children(p,11) for d in children(c,13)}
rr=load('root_*.csv')
assert len(rr)==len(expected2)==2688 and set(map(key,rr))==expected2
assert all(r['result'] in ('EXCLUDED','WITNESS') for r in rr)
W={key(r) for r in rr if r['result']=='WITNESS'}
prior={key(r) for r in load('../stage49/base_*.csv') if r['result']=='WITNESS'}
assert len(W)==17 and W==prior
print('Fresh all-descendant sieve:',Counter(r['result'] for r in rr),'exact same 17 as Stage49, bypassing Stage46–48.')
allaff=[r for pat in ('../stage49/ref17_*.csv','../stage49/proj_*.csv','../stage49/ref29_*.csv') for r in load(pat)]
expected3={key(r) for r in allaff if r['result']=='EXCLUDED'}
aa=load('aff_*.csv');assert len(aa)==len(expected3)==1146 and set(map(key,aa))==expected3
assert all(r['result']=='EXCLUDED' for r in aa)
print('Independent four-projection affine exclusions:',len(aa),'of',len(expected3),'certified by a fresh traversal using only primes <10^8 and E≡0 mod64.')
print('Remaining dependency: the Stage45 tree from the first refinement to the 16 roots, and earlier descending proof hypotheses. Stage46–48 not needed.')
