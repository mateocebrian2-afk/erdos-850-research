from pathlib import Path
from math import gcd,log,exp,prod
import csv,glob,sympy as s
D=Path(__file__).parent
def read(p):return list(csv.DictReader(open(p)))
def load(p):return [r for f in D.glob(p) for r in read(f)]
def key(r):return tuple(map(int,(r['u'],r['M'],r['A'],r['z'])))
def plan(A,M):
 ps=[d+1 for d in s.divisors(M) if d>=4 and d+1<100000000 and s.isprime(d+1)]
 fs=list(s.factorint(M));ds=s.divisors(M);cost={1:0};pred={}
 for m in ds[1:]:
  w=2*log(m)-log(gcd(m,64))
  for l in ps:
   if m%(l-1)==0:
    n=(l-1)//gcd(A,l-1)
    w+=log(1-1/l if n==1 else 1-(1-1/n)**n)
  width=exp(w);opts=[]
  for k in fs:
   if m%k==0:
    n=m//k
    work=1+sum(.025*min(20,(l-1)//gcd(A,l-1))for l in ps if m%(l-1)==0 and n%(l-1)!=0)
    opts.append((cost[n]+width*work,n))
  cost[m],pred[m]=min(opts)
 m=M;steps=[]
 while m>1:steps.append(m//pred[m]);m=pred[m]
 steps.reverse();p=1;out=[]
 for k in steps:
  n=p*k
  ls=sorted((l for l in ps if n%(l-1)==0 and p%(l-1)!=0),key=lambda l:((l-1)//gcd(A,l-1)==1,l>100000,(l-1)//gcd(A,l-1),l))
  out.append((k,[(l,int(s.primitive_root(l)))for l in ls]));p=n
 assert p==M;return out
def le(xs):return '['+','.join(str(x).replace(' ','')for x in xs)+']'
def write(name,rows):
 # same A,M group or individual plans; definitions share raw field tables
 plans={}
 for r in rows:
  A,M=int(r['A']),int(r['M'])
  if (A,M) not in plans:plans[A,M]=plan(A,M)
 with open(D/(name+'.lean'),'w')as f:
  f.write('import Hybrid52\nnamespace Stage52\nopen Stage51\nset_option maxHeartbeats 0\nset_option maxRecDepth 1000000\n')
  for i,((A,M),p)in enumerate(plans.items()):
   f.write(f'def spec{i} : Specs := ['+','.join('('+str(k)+','+le(ls)+')'for k,ls in p)+']\n')
   f.write(f'def raw{i} : RawPlan := buildRaw spec{i}\n')
  for i,r in enumerate(rows):
   u,M,A,S=map(int,(r['u'],r['M'],r['A'],r['S']))
   pidx=list(plans).index((A,M))
   f.write(f'def c{i} : Case := ⟨{u},{A},{S},{pow(S,-1,A)}⟩\n')
   f.write(f'theorem check{i} : excludedMemo raw{pidx} 64 c{i}=true := by native_decide\n#print axioms check{i}\n')
  f.write('end Stage52\n')
R=[r for t in (6,12)for r in load(f'res_{t}_*.csv')if r['result']=='EXCLUDED']
R.sort(key=lambda r:int(r['nodes']))
write('HybridSample52',R[:3])
print([(key(r),r['nodes'])for r in R[:3]])
