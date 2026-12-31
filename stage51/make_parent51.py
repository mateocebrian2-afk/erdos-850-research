from pathlib import Path
from math import gcd,log,exp,prod
import csv,glob,sympy as s
D=Path(__file__).parent
M=8648640;k=17;N=M*k
P=[tuple(map(int,l.split())) for l in open('../stage50/new17parents.txt')]
assert len(P)==13
small=[d+1 for d in s.divisors(M) if d>=4 and d+1<=100000 and s.isprime(d+1)]
large=[d+1 for d in s.divisors(M) if d>=4 and d+1>100000 and s.isprime(d+1)]
new=[d+1 for d in s.divisors(N) if d>=4 and M%d!=0 and s.isprime(d+1)]
gen={l:int(s.primitive_root(l)) for l in small+large+new}
def le(xs):return '['+','.join(str(x).replace(' ','') for x in xs)+']'
def plan(A):
 ds=s.divisors(M);cost={1:0};pred={}
 fs=list(s.factorint(M))
 for m in ds[1:]:
  w=2*log(m)-log(gcd(m,64))
  for l in small:
   if m%(l-1)==0:
    n=(l-1)//gcd(A,l-1)
    w+=log(1-1/l if n==1 else 1-(1-1/n)**n)
  width=exp(w);opts=[]
  for k in fs:
   if m%k==0:
    n=m//k
    work=1+sum(.025*min(20,(l-1)//gcd(A,l-1))for l in small if m%(l-1)==0 and n%(l-1)!=0)
    opts.append((cost[n]+width*work,n))
  cost[m],pred[m]=min(opts)
 m=M;steps=[]
 while m>1:steps.append(m//pred[m]);m=pred[m]
 steps.reverse();p=1;out=[]
 for k in steps:
  n=p*k
  ls=sorted((l for l in small if n%(l-1)==0 and p%(l-1)!=0),key=lambda l:((l-1)//gcd(A,l-1)==1,(l-1)//gcd(A,l-1),l))
  out.append((k,[(l,gen[l])for l in ls]));p=n
 assert p==M;return out
PC={}
for f in D.glob('collectfull_*.log'):
 for line in open(f):
  if line.startswith('PAIR '):
   u,m,A,z,S,j,e=map(int,line.split()[1:]);PC.setdefault((u,m,A,z),[]).append((j,e))
assert set(PC)==set(P)
rows=[r for f in D.glob('collectfull_*.csv')for r in csv.DictReader(open(f))]
assert len(rows)==13 and all(r['complete']=='1' for r in rows) and all(len(PC[tuple(int(r[k])for k in ('u','M','A','z'))])==int(r['pairs']) for r in rows)
def children(p):
 u,m,A,z=p;r=m//A
 return [(u,m*17,A,z+i*r)for i in range(17)]+[(u,m*17,A*17,17*z%r)]
def rep(m,A,z):return next(s for s in range(z,m,m//A)if gcd(s,A)==1)
def cs(u,A,S):return '⟨'+','.join(map(str,(u,A,S,pow(S,-1,A))))+'⟩'
def eg(a,b):
 if not b:return(a,1,0)
 g,x,y=eg(b,a%b);return(g,y,x-a//b*y)
all17=[r for f in glob.glob('../stage50/new17_*.csv')for r in csv.DictReader(open(f))]
keys={tuple(map(int,(r['u'],r['M'],r['A'],r['z'])))for r in all17}
assert len(keys)==234 and all(r['result']=='EXCLUDED' for r in all17)
assert keys=={c for p in P for c in children(p)}
with open(D/'ParentData51.lean','w') as f:
 f.write('import Lift51\nnamespace Stage51\nset_option maxHeartbeats 0\nset_option maxRecDepth 1000000\n')
 for A in sorted({p[2] for p in P}):
  p=plan(A);f.write('def plan'+str(A)+' : Specs := ['+','.join('('+str(k)+','+le(ls)+')'for k,ls in p)+']\n')
 f.write('def bigParent : List (Nat × Nat) := '+le([(l,gen[l])for l in large])+'\n')
 for B in sorted({q[2] for p in P for q in children(p)}):
  nps=sorted(new,key=lambda l:((l-1)//gcd(B,l-1),l))
  f.write(f'def newTests{B} : List (Nat × Nat) := '+le([(l,gen[l]) for l in nps])+'\n')
 for i,p in enumerate(P):
  u,m,A,z=p;S=rep(m,A,z);pairs=PC[p]
  f.write(f'def par{i:02} : Case := {cs(u,A,S)}\n')
  f.write(f'def parPairs{i:02} : List (Nat × Nat) := {le(pairs)}\n')
  f.write(f'def parSpec{i:02} : Specs := plan{A}\n')
  vals=[]
  for q in children(p):
   _,n,B,w=q;S2=rep(n,B,w);_,x,y=eg(A,S);lam=(x*B+y*S2)%m
   assert gcd(lam,m)==1 and (lam*A-B)%m==0 and (lam*S-S2)%m==0
   # Direct-prime order grouped by orbit size, not by the C++ traversal.
   ls=sorted(new,key=lambda l:((l-1)//gcd(B,l-1),l))
   vals.append(f'(newTests{B},⟨{cs(u,B,S2)},{A},{S},{M},17,{lam},parPairs{i:02}⟩)')
  f.write(f'def lifts{i:02} : List (List (Nat × Nat) × Lift) := [\n'+',\n'.join(vals)+']\n')
 f.write('end Stage51\n')
 # Parent-data validation: small field arrays do not use big prime arrays.
with open(D/'ParentFieldsCert51.lean','w')as f:
 f.write('import ParentData51\nnamespace Stage51\nset_option maxHeartbeats 0\nset_option maxRecDepth 1000000\n')
 for A in sorted({p[2] for p in P}):
  f.write(f'theorem smallFields{A} : (makeFields plan{A}).all (fun (_,ls) => ls.all fieldOK)=true := by native_decide\n#print axioms smallFields{A}\n')
 f.write('end Stage51\n')
for i,p in enumerate(P):
 with open(D/f'ParentCert{i:02}.lean','w')as f:
  f.write(f'import ParentData51\nnamespace Stage51\nset_option maxHeartbeats 0\nset_option maxRecDepth 1000000\ntheorem parentCert{i:02} : samePairs (parentPairs (makeFields parSpec{i:02}) bigParent par{i:02}) parPairs{i:02}=true := by native_decide\n#print axioms parentCert{i:02}\nend Stage51\n')
 with open(D/f'LiftCert{i:02}.lean','w')as f:
  f.write(f'import ParentData51\nnamespace Stage51\nset_option maxHeartbeats 0\nset_option maxRecDepth 1000000\ntheorem liftCert{i:02} : lifts{i:02}.all (fun (ls,t) => liftExcluded ls t)=true := by native_decide\n#print axioms liftCert{i:02}\nend Stage51\n')
print(len(P),'parents',sum(map(len,PC.values())),'full parent pairs',len(keys),'lift children',len(new),'new primes')
