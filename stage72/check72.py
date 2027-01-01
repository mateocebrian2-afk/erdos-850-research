from math import factorial, prod, gcd
from fractions import Fraction
from pathlib import Path
import csv
root=Path(__file__).parent
def mul(a,b,k=6):
 r=[0]*k
 for i,x in enumerate(a):
  for j,y in enumerate(b):
   if i+j<k:r[i+j]+=x*y
 return r
def powtrunc(a,n):
 r=[1,0,0,0,0,0]
 for _ in range(n):r=mul(r,a)
 return r
maxcoef=0
for m in range(1,28):
 M=m**5*120
 for u in range(3,16,2):
  a=[]
  for j in range(6):
   value=Fraction(M*prod(u+m*i for i in range(j)),m**j*factorial(j))
   assert value.denominator==1 and value>0
   num=int(value)
   assert 2*num<970000000000000
   maxcoef=max(maxcoef,2*num)
   a.append((-1)**j*num)
  assert mul(powtrunc([1,1],u),powtrunc(a,m))==[M**m,0,0,0,0,0]
print('All 189 truncated polynomial identities verified independently; max doubled coefficient',maxcoef)
rows=list(csv.DictReader((root/'../stage71/survivors71.csv').open()))
pairs=[]
for row in rows:
 u,d=int(row['u']),int(row['d'])
 for m in (1,2,3,4):
  e=1 if m<=3 else 2
  if gcd(m,u)!=1 or 36*m>=d-6*u+e:continue
  for n in (1,5,7,11,13):
   if gcd(n,6*d)!=1 or (n>1 and 17*n>=d):continue
   pairs.append((u,d,m,n))
assert len(rows)==168 and len(pairs)==1180
with (root/'paired72.csv').open('w',newline='') as f:
 w=csv.writer(f,lineterminator='\n');w.writerow(['b','u','d','m_p','m_q']);w.writerows((6,*r) for r in pairs)
forced=[]
for row in rows:
 u,d=int(row['u']),int(row['d'])
 z=[(m,n) for U,D,m,n in pairs if (U,D)==(u,d)]
 assert z
 forced.append((u,d,int(all(m==1 for m,n in z)),int(all(n==1 for m,n in z))))
assert sum(p for u,d,p,q in forced)==12
assert sum(q for u,d,p,q in forced)==8
assert sum(p*q for u,d,p,q in forced)==2
with (root/'forced72.csv').open('w',newline='') as f:
 w=csv.writer(f,lineterminator='\n');w.writerow(['b','u','d','forced_p','forced_q']);w.writerows((6,*r) for r in forced)
print('1180 admissible multiplier pairs on 168 charts; p forced=12, q forced=8, both=2')
print('Both forced:',[(u,d) for u,d,p,q in forced if p*q])
