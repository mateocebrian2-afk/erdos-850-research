"""Exact arithmetic audit for eliminated-base logarithm transfer.
This does not test the external Matveev or Corvaja--Zannier theorems.
"""
from math import gcd,isqrt
from fractions import Fraction
from random import Random

def vp(n,p):
    assert n
    n=abs(n);e=0
    while n%p==0:n//=p;e+=1
    return e

def local_order_valuation(base,p):
    k=1
    while pow(base,p-1,p**k)==1:k+=1
    return k-1

def factor(n):
    p=2
    while p*p<=n:
        if n%p==0:
            e=0
            while n%p==0:n//=p;e+=1
            yield p,e
        p=3 if p==2 else p+2
    if n>1:yield n,1

def audit():
    # Matveev coefficient, elementary logarithmic cutoff, p>det threshold.
    assert 14*30**6*3**4*2<2*10**12
    assert 8**43>16*10**17*3**43
    assert 8**64>32*10**17*128**3*3**64
    assert 10**18>6*10**12*(43*54+4*54**2)
    rng=Random(285)
    for _ in range(1000):
        u,v,c,d,b,bp=[rng.randrange(1,100) for _ in range(6)]
        Delta=u*d-v*c
        F=u*bp-v*b;G=c*bp-d*b
        assert F*c-G*u==b*Delta
        if Delta:assert F or G
    # Check exact determinant and valuation transfer on genuine S-units,
    # regardless of whether they share their complete support.
    pairs=checks=high=0
    data=[(u,c,2**u*3**c) for u in range(3,16) for c in range(1,16,2)]
    for i,(u,c,X) in enumerate(data):
        for v,d,Y in data[i+1:]:
            if (u-v)%2==0:continue
            for shift in (0,1):
                W=X*2**shift;Z=Y*2**shift
                Delta=(u+shift)*d-(v+shift)*c
                assert Delta%2
                pairs+=1
                for p,e in factor(gcd(W-1,Z-1)):
                    assert p not in (2,3)
                    assert pow(2,abs(Delta),p**e)==1
                    assert pow(3,abs(Delta),p**e)==1
                    w=min(local_order_valuation(2,p),local_order_valuation(3,p))
                    assert e<=vp(Delta,p)+w
                    if p>abs(Delta) and e>=2:
                        assert w>=2;high+=1
                    checks+=1
    print("EXACT AUDIT: determinant identities 1000, shifted pairs",pairs,
          "local prime valuations",checks,"high simultaneous Wieferich",high,flush=True)
    # Exact dominance lemma over integer masses, independent of logarithms.
    count=0
    for x in range(12):
      for y in range(12):
       for z in range(12):
        for w in range(12):
         for e in range(6):
          if min(x,z)+min(y,w)<=e<x+y and e<z+w:
            assert (z<=e and y<=e) or (x<=e and w<=e)
            count+=1
    print("MASS DOMINANCE AUDITS",count,flush=True)
if __name__=="__main__":audit()
