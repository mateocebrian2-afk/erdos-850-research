"""Small full comparison with direct continued fractions for every coefficient."""
from math import isqrt,prod,gcd
import pair_radicals as p
from crosscheck import direct
import verify_smaller as v

p.N=1000
p.spf=v.sieve(p.N)
p.primes=[i for i in range(2,p.N+1) if p.spf[i]==i]
_,_,_,rows=p.block((2,p.N))
expected=set()
tests=0
for R in range(2,p.N+1):
    P=list(v.distinct_factors(R))
    if prod(P)!=R:continue
    for C in range(1,R):
        if R%C:continue
        X,Z=direct(R*C)
        tests+=1
        while gcd(Z,R)>1:Z//=gcd(Z,R)
        if Z==1:expected.add((X,R))
assert set(rows)==expected
print('Direct coefficient comparisons',tests,'centers',len(expected))
for X in range(2,100001):
    R=prod(set(v.distinct_factors(X-1))|set(v.distinct_factors(X+1)))
    if R<=p.N:assert (X,R) in expected
print('Checked centers through 100000 with radical bound',p.N)
print('Third-coordinate mismatches',p.test_third(p.signatures(rows)))
