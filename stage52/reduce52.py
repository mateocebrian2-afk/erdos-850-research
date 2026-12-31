from pathlib import Path
import csv,glob,math,sys
D=Path(__file__).parent
rows=[r for f in D.glob('../stage50/aff_*.csv')for r in csv.DictReader(open(f))]
K=lambda r:tuple(map(int,(r['u'],r['M'],r['A'],r['z'])))
assert len(rows)==len(set(map(K,rows)))==1146
def reduction(r,t):
 u,M,A,z,S=map(int,(r['u'],r['M'],r['A'],r['z'],r['S']))
 assert M%t==0
 n=M//t;Ap=math.gcd(A,n);rr=n//Ap
 z1=S*pow(A//Ap,-1,rr)%rr if rr>1 else 0
 S1=next(s for s in range(z1,n,rr)if math.gcd(Ap,s)==1)
 return (u,n,Ap,z1,S1)
def readcov():
 covered=set()
 for mp in D.glob('map_*.csv'):
  tag=mp.stem.split('_')[1]
  rs=[r for f in D.glob(f'res_{tag}_*.csv')for r in csv.DictReader(open(f))]
  ex={K(r) for r in rs if r['result']=='EXCLUDED'}
  for r in csv.DictReader(open(mp)):
   c=tuple(int(r[k])for k in ('u','n','Ap','zp'))
   if c in ex:covered.add(tuple(int(r[k])for k in ('u','M','A','z')))
 return covered
t=int(sys.argv[1]);covered=set() if "--all" in sys.argv else readcov();todo=[r for r in rows if K(r) not in covered]
mapping={K(r):reduction(r,t) for r in todo}
keys=sorted(set(mapping.values()),key=lambda x:(x[1],x[2],x[0],x[3]))
with open(D/f'map_{t}.csv','w')as f:
 w=csv.writer(f);w.writerow(['u','M','A','z','n','Ap','zp','Sp'])
 for p,c in mapping.items():w.writerow((*p,*c[1:]))
for i in range(8):
 (D/f'task_{t}_{i}.txt').write_text(''.join(' '.join(map(str,row))+'\n'for row in keys[i::8]))
print('t',t,'uncovered originals',len(todo),'distinct reduced charts',len(keys),'already covered',len(covered))
