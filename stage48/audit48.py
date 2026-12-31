from pathlib import Path
from collections import Counter,defaultdict
from math import gcd
import csv
root=Path(__file__).parent
def read(p): return list(csv.DictReader(open(p)))
def key(r):return tuple(int(r[k]) for k in ('u','a','M','A','z'))
def parent(r):return tuple(int(r[k]) for k in ('u','a','parentM','parentA','parentz'))
fixed=[r for f in (root/'../stage47').glob('fixed_*.csv') for r in read(f)]
tails=[r for f in root.glob('tail_*.csv') for r in read(f)]
bykey={key(r):r for r in tails};assert len(bykey)==len(tails)
links=defaultdict(list)
for r in tails:links[parent(r)].append(key(r))
for a in (37,41,43,47):
  initial=read(root/f'../stage47/further_{a}.csv')
  W=[r for r in fixed if int(r['a'])==a and r['result']=='WITNESS']
  expected={(int(x['u']),a,8648640*a,int(x['A']),int(x['z'])+i*(8648640//int(x['A']))) for x in W for i in range(a)}
  assert len(initial)==len(expected) and set(map(key,initial))==expected
  assert all(r['result'] in ('EXCLUDED','WITNESS') and r['complete']=='1' for r in initial)
  w=[key(r) for r in initial if r['result']=='WITNESS']
  assert {key(r) for r in tails if int(r['a'])==a and int(r['parentM'])==8648640}==set(w)
  def visit(k):
   r=bykey[k]
   assert r['complete']=='1'
   if r['result']=='WITNESS':
    u,a,m,A,z=k; kids=links[k]; assert kids
    k0=kids[0][2]//m; R=m//A
    ex={(u,a,m*k0,A,z+i*R) for i in range(k0)}|{(u,a,m*k0,A*k0,k0*z%R)}
    assert len(kids)==len(ex) and set(kids)==ex
    for v in kids:visit(v)
   else:assert r['result']=='EXCLUDED',r
  for k in w:visit(k)
  print('a=',a,'initial',Counter(r['result'] for r in initial),'tail',Counter(r['result'] for r in tails if int(r['a'])==a),'terminal witnesses 0')
print('All four fixed-a cases excluded, conditional on prior coverage and correctness of local computations.')
for file in root.glob('tail_*.csv'):
 assert file.read_bytes()==(root/file.name.replace('tail_','pairs_')).read_bytes()
print('Repeat runs exporting the full witness pair lists agree byte-for-byte.')
