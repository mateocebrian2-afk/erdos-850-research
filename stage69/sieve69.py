from itertools import product
from math import gcd
from collections import Counter
import csv,sys
charts=[tuple(map(int,(r['b'],r['u'],r['d']))) for r in csv.DictReader(open('../stage68/frontier68.csv')) if r['bennett_coprime']=='1']
def local(b,u,d,l):
 n=l-1
 mask=set()
 tw=[pow(2,a,l) for a in range(n)]
 th=[pow(3,a,l) for a in range(n)]
 inv3=pow(3,-1,l)
 for a in range(n):
  if gcd(a,gcd(b,n))>1: continue
  for p in range(1,l):
   q=(tw[a]*pow(p,b,l)+1)*inv3%l
   if q==0:continue
   one=pow(p,d,l); qu=pow(q,u,l)
   for c in range(n):
    if gcd(c,gcd(d,n))>1:continue
    rhs=(tw[c]*one+1)%l
    if not rhs:continue
    for t in range(n):
     if t%2!=1 or gcd(t,gcd(u,n))>1:continue
     if th[t]*qu%l==rhs:mask.add((a,c,t))
 return mask
for n,ls in [(12,[5,7,13]),(24,[5,7,13]),(36,[5,7,13,19,37]),(60,[5,7,11,13,31,61])]:
 cache={}
 surv=[]; count=0; hist=Counter()
 for b,u,d in charts:
  key=(b,u,d%n)
  masks=[]
  for l in ls:
   m=l-1
   k=(b%m,u%m,d%m,l)
   if k not in cache:cache[k]=local(b,u,d,l)
   masks.append(cache[k])
  # enumerate a,c,t with t==u mod2; enforce if c>=3 (T even)
  found=False
  for a in range(n):
   if gcd(a,b)>1:continue
   for c in range(n):
    if gcd(c,gcd(d,n))>1:continue
    for t in range(1,n,2):
     if gcd(t,gcd(u,n))>1:continue
     # 2-adic T restriction. c_min is least positive c>=3 in class; use exact min.
     cmin=c if c>=3 else c+n
     if (t-u)%gcd(2**(cmin-2),n):continue
     if all((a%(l-1),c%(l-1),t%(l-1)) in m for l,m in zip(ls,masks)):
      found=True;break
    if found:break
   if found:break
  if found:surv.append((b,u,d))
 print(n,ls,'survive',len(surv),'deleted',len(charts)-len(surv), flush=True)
 print('deleted', [x for x in charts if x not in surv][:50],flush=True)
