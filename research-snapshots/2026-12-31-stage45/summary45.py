"""Audit the set coverage and statuses of all completed runs. Does not verify each exclusion.
Run from anywhere; uses only the saved CSVs in this directory.
"""
from pathlib import Path
from collections import Counter, defaultdict
from math import gcd
import csv
p=Path(__file__).parent

def rows(glob): return [r for f in sorted(p.glob(glob)) for r in csv.DictReader(open(f))]
def key(r):return tuple(map(int,(r['u'],r['A'],r['z'])))
def children(u,A,z,m,k):
 r=m//A
 return {(u,A,z+i*r) for i in range(k)}|{(u,A*k,k*z%r)}
base=rows('full_?_*.csv'); root_expected={(u,A,z) for u in (5,7) for A in range(6,60481,6) if 60480%A==0 for z in range(60480//A) if gcd(z,gcd(A,60480//A))==1}
assert len(base)==len(root_expected)==27648 and {key(r) for r in base}==root_expected
r0={key(r) for r in base if r['result']!='EXCLUDED'}; assert len(r0)==3536
print('M0:',Counter((r['u'],r['result']) for r in base))
r1=rows('round11_final.csv'); want1=set().union(*(children(*a,60480,11) for a in r0));assert len(r1)==len(want1)==42432 and {key(r) for r in r1}==want1
remain1={key(r) for r in r1 if r['result']!='EXCLUDED'};assert len(remain1)==543
print('M1:',Counter((r['u'],r['result']) for r in r1))
r2=rows('adapt13_*.csv');want2=set().union(*(children(*a,665280,13) for a in remain1)); assert len(r2)==len(want2)==7602 and {key(r) for r in r2}==want2
print('M2:',Counter((r['u'],r['result']) for r in r2))
for u in (5,7):
 groups=defaultdict(list)
 for r in r2:
  if int(r['u'])==u:groups[(r['A1'],r['z1'])].append(r['result'])
 print('M1 parent status after M2',u,Counter('CLOSED' if all(x=='EXCLUDED' for x in v) else 'PENDING' for v in groups.values()))
remaining=[r for r in r2 if r['result']!='EXCLUDED'];
with open(p/'PENDIENTES_M2.csv','w') as f:w=csv.DictWriter(f,fieldnames=list(r2[0]));w.writeheader();w.writerows(remaining)
print('Pending M2:',len(remaining))
# Key checks for the special closed A=1890 family.
for u in (5,7):
 raw=rows(f'fast1890_{u}.csv'); ext=[r for r in rows('extra665280.csv') if int(r['u'])==u]; last=[r for r in rows('refine13.csv') if int(r['u'])==u]; assert len(raw)==192
 assert {key(r) for r in ext}=={key(r) for r in raw if r['result']!='EXCLUDED'}
 pending={key(r) for r in ext if r['result']!='EXCLUDED'}; expected=set().union(*(children(*k,665280,13) for k in pending)); assert {key(r) for r in last}==expected and all(r['result']=='EXCLUDED' for r in last)
 print('A=1890 closed coverage:',u,len(raw),Counter(r['result'] for r in raw),Counter(r['result'] for r in ext),len(last))
