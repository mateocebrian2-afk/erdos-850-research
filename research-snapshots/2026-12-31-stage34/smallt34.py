"""Find a simple finite factor-product certificate for t below a cutoff."""
import sympy as S, math,time
X=S.Symbol('x')
B=10**8
limit=B**5
for t in range(183,800,8):
 if math.gcd(t,15)!=1: continue
 n=t-15
 factors=[]
 for m in S.divisors(n):
    v=int(S.cyclotomic_poly(m,X).subs(X,3))
    if v>=limit:
      f=S.factorint(v,limit=100000)
      for q,e in f.items(): factors.append(int(q)**e)
    else: factors.append(v)
 # combine factors that share gcd >= B; small shared gcd can be safely ignored
 bad=[v for v in factors if v>=limit]
 if bad:
   print('FAIL',t,n,'max digits',len(str(max(bad))), 'bad',bad,flush=True)
   break
 print('PASS',t,n,'max digits',len(str(max(factors))), 'factors',len(factors),flush=True)
