import json,itertools,math,collections
from functools import lru_cache
from pathlib import Path
P=Path(__file__).with_name('certificates.jsonl')
def prime(n):
 return n>1 and all(n%d for d in range(2,math.isqrt(n)+1))
def pf(n):
 return {p:valuation(n,p) for p in range(2,n+1) if n%p==0 and prime(p)}
def valuation(n,p):
 j=0
 while n%p==0: n//=p;j+=1
 return j
def partitions(g,mul):
 d=pf(mul-g);e=pf(mul*2+g)
 result=set()
 for B in itertools.product((0,1),repeat=len(d)):
  b=tuple(p for p,z in zip(d,B) if z)
  if not any(d[p]%2==0 and (g!=2 or p!=2) for p in b):continue
  t=set(e)-set(b)
  for sides in itertools.product((0,1,2),repeat=len(t)):
   a=tuple(sorted(p for p,s in zip(sorted(t),sides) if s==1))
   c=tuple(sorted(p for p,s in zip(sorted(t),sides) if s==2))
   if a and c:result.add((a,b,c))
 return result
def eligible(g,M,B):
 D=M-g
 for p in B:
  b=valuation(D,p)
  if b%2 or p==2 and g==2:continue
  modulus=8 if p==2 else p
  if any((M*t*t-D//p**b)%modulus==0 for t in range(1,modulus) if math.gcd(t,p)==1):return True
 return False
@lru_cache(None)
def direct_group(M,S,q):
 if M and any(math.gcd(p,M)!=1 for p in S):return frozenset()
 if q in S:return frozenset([0])
 mod=(M or 1)
 # Pair BFS, not coset relation/ord method
 seen={(1%mod,1)}
 dq=collections.deque(seen)
 while dq:
  a,b=dq.popleft()
  for p in S:
   v=a*p%mod,b*p%q
   if v not in seen:seen.add(v);dq.append(v)
 return frozenset(b for a,b in seen if a==1%mod)
def no_solution(g,M,A,B,C,q,mode):
 if mode=='composite':
  assert not prime(q) and math.gcd(g,q)==1 and all(math.gcd(p,q)==1 for S in (A,B,C) for p in S)
 else:
  assert prime(q)
 sets=[direct_group(M if mode!='simple' else None,S,q) for S in (A,B,C)]
 for m in range(2*q): # covers q=2/parity and q odd, denominator divides each numerator
  if (m+g)%2!=1:continue
  vals=[1+M*m*(m+1)//g,1+M*(m*m-1)//g,1+M*m*(m-1)//g]
  if all(v%q in group and (v%q or (m-1+i)%q==0) for i,(v,group) in enumerate(zip(vals,sets))):return False
 return True
def order(n,M):
 if math.gcd(n,M)!=1:return None
 for k in range(1,M+1):
  if pow(n,k,M)==1:return k
 raise Exception('order')
rows={(r['M'],r['g']):r for line in open(P) if (r:=json.loads(line))['M']<=1000}
assert len(rows)==2*(1000-301+1)
counts=collections.Counter()
for M in range(301,1001):
 for g in (1,2):
  r=rows[M,g];expected=partitions(g,M);seen=set()
  for a,b,c,*z in r['certificates']:
   p=tuple(map(tuple,(a,b,c)))
   assert p not in seen,(M,g,p)
   seen.add(p)
   if z[0]=='valuation':
    assert not eligible(g,M,b),(M,g,p)
    counts['valuation']+=1
   elif z[0]=='power':
    assert len(a)==len(c)==1
    oa,oc=order(a[0],M),order(c[0],M);k=math.gcd(oa,oc)
    assert k>=3
    ub=(54*g+8*M-1)//(27*g);c2upper=1+M*ub*(ub-1)//g
    assert c2upper < pow(c[0],oc),(M,g,p)
    counts['power']+=1
   else:
    mode,q=z if len(z)==2 else ('simple',z[0])
    # strengthen 'order' only conditions singleton sets by M, but using true stronger condition is fine: independently
    # zero solutions suffice, and validity of the enlarged search also independently established if required
    assert no_solution(g,M,*p,q,mode),(M,g,p,mode,q)
    counts[mode]+=1
    if mode=='composite':print('composite verified',M,g,p,q,flush=True)
  assert not r['survivors'], (M,g,r['survivors'])
  for a,b,c in r['survivors']:
   p=tuple(map(tuple,(a,b,c)));assert p not in seen;seen.add(p)
   assert len(a)==len(c)==1
   oa,oc=order(a[0],M),order(c[0],M);k=math.gcd(oa,oc)
   assert k>=3
   # m < 2+8M/(27g)
   ub=(54*g+8*M-1)//(27*g);c2upper=1+M*ub*(ub-1)//g
   assert c2upper < pow(c[0],oc),(M,g,p)
   print('power exclusion',M,g,p,oa,oc,k,'m<=',ub,'c2<=',c2upper,'c2 at least',c[0],'^',oc,flush=True)
   counts['power']+=1
  assert expected==seen,(M,g,expected-seen,seen-expected)
print('SUCCESS independent direct subgroup verification',counts,flush=True)
