from pathlib import Path
from collections import defaultdict,Counter
from math import gcd
import csv,sympy as s
d=Path(__file__).parent
P=defaultdict(list);S={}
for f in d.glob('pairs_*.log'):
 for line in open(f):
  if line.startswith('PAIR '):
   u,a,m,A,z,ss,j,e=map(int,line.split()[1:])
   P[(u,a,m,A,z)].append((j,e));S[(u,a,m,A,z)]=ss
rows=[r for f in d.glob('pairs_*.csv') for r in csv.DictReader(open(f))]
def key(r):return tuple(int(r[k]) for k in ('u','a','M','A','z'))
def parent(r):return tuple(int(r[k]) for k in ('u','a','parentM','parentA','parentz'))
def eg(a,b):
 if not b:return(a,1,0)
 g,x,y=eg(b,a%b);return(g,y,x-a//b*y)
primes=list(s.primerange(5,100001));gen={}
def tab(l,A,S,a,u):
 if l not in gen:gen[l]=int(s.primitive_root(l))
 step=pow(gen[l],A,l);x=pow(2,a,l);xs=[]
 for _ in range((l-1)//gcd(l-1,A)):
  if x!=l-1:xs.append((pow(x,S,l),pow(x+1,u,l)))
  x=x*step%l
 return xs
def ok(l,A,X,J,E):
 w=pow(2,J,l);v=pow(3,E,l)
 return any(y!=0 and pow(y,A,l)==w*x%l for x,z in X if (y:=(v*z-1)%l)!=0)
n=0; cnt=Counter()
for r in rows:
 k=key(r);p=parent(r)
 if p[2]==8648640:continue
 u,a,M,A,z=k;_,_,m,Ap,zp=p;ss=int(r['S']);mult=int(r['k'])
 g,x,y=eg(Ap,S[p]);assert g==1
 lam=(x*A+y*ss)%m
 assert gcd(lam,m)==1 and (lam*Ap-A)%m==0 and (lam*S[p]-ss)%m==0
 ls=sorted((l for l in primes if M%(l-1)==0 and m%(l-1)!=0),key=lambda l:((l-1)//gcd(A,l-1),l))
 ts=[(l,tab(l,A,ss,a,u)) for l in ls]
 got=[]
 for j,e in P[p]:
  j0=lam*j%m
  for i in range(mult):
   J=j0+i*m
   if (J+ss*a)%A or gcd(J,gcd(M,A))!=1 or gcd(J,gcd(M,ss))!=1:continue
   for h in range(mult):
    E=e+h*m
    if gcd(E,gcd(M,u))!=1:continue
    if all(ok(l,A,X,J,E) for l,X in ts):got.append((J,E))
 assert got==P[k],(k,got,P[k])
 cnt[a]+=1;n+=1
 if n%50==0:print(n,'checked',flush=True)
print(n,'direct exponentiation checks agree exactly:',dict(cnt),flush=True)
