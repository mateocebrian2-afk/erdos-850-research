"""Coverage audit for Stage 46, against the saved Stage 45 frontier.
No row classified LIMIT or missing is removed. All exclusions are partial research.
"""
from pathlib import Path
import csv
from collections import Counter
from math import gcd
p=Path(__file__).parent

def rows(glob):return [r for f in p.glob(glob) for r in csv.DictReader(open(f))]
def key(r):return tuple(int(r[x]) for x in ('u','A','z'))
base=rows('INPUT_FRONTIER45.csv'); B={key(r):r for r in base}; assert len(base)==len(B)==2478
r=rows('mask_*.csv'); assert len(r)==len({key(x) for x in r}); D={key(x):x for x in r}; assert set(D)<=set(B)
for x in rows('exception.csv'):
 k=key(x); assert k in D and D[k]['result']=='LIMIT';D[k]=x
C={k:dict(B[k]) for k in B}
for k in C:
 if k in D:
  x=D[k];C[k]['result']=x['result']; C[k]['complete']=x['complete'];C[k]['J']=x['J'];C[k]['E']=x['E']; C[k]['pairs']=x['pairs']
 else:C[k]['result']='UNPROCESSED'
P={k:x for k,x in C.items() if x['result']!='EXCLUDED'}
assert all(x[1]%65520==0 or x[1]%332640==0 for x in P)
small=rows('small_[0-3].csv'); direct=rows('small_direct.csv'); nodet=rows('small_nodet.csv')
for L in [small,direct,nodet]:assert all(x['result']=='EXCLUDED' for x in L)
sets=[{(key(x),int(x['a'])) for x in L} for L in [small,direct,nodet]];assert sets[0]==sets[1]==sets[2] and len(sets[0])==90
required={(k,a) for k in P for a in (11,13) if gcd(k[1],a)==1};assert required<=sets[0]
with open(p/'FRONTERA46.csv','w') as f:w=csv.DictWriter(f,fieldnames=list(base[0]));w.writeheader();w.writerows(P.values())
print('Input:',len(B));print('Stage 46:',Counter(x['result'] for x in C.values())); print('Per u:',Counter((k[0],x['result']) for k,x in C.items()))
print('All retained A multiples of 65520 or 332640; roots remaining:',len({(x['u'],x['rootA'],x['rootz']) for x in P.values()}))
print('Small-a audited:',len(sets[0]),'required for current frontier:',len(required),'all EXCLUDED in three exact runs.')
print('All remaining a cannot be 11 or13: conditional on Stage 45 coverage and local sieve soundness, a>=17, 32768|(t-u).')
