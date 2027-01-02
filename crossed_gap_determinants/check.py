"""Certified bounded-loss sieve in the crossed-exponent C=3 branch.

The proof of X<2^216 when X/gcd(X,Y)<=81 is in README.md.
No finite candidate is removed by a timeout or a probable-prime test.
"""
from pathlib import Path
import sys
from collections import Counter
from functools import lru_cache
from math import gcd

import importlib.util
spec=importlib.util.spec_from_file_location("prior850check",Path(__file__).resolve().parents[1]/"odd_order_determinant_cutoff"/"check.py")
prior=importlib.util.module_from_spec(spec)
spec.loader.exec_module(prior)
primes,good,possible_prime,gp_factor=prior.primes,prior.good,prior.possible_prime,prior.gp_factor

DROPS=((2,1),(2,3),(2,5),(3,2),(3,4))

def detmax(m,n,X):
    # Same determinant bootstrap as PR282, with the actual gcd exponents.
    t=X.bit_length()
    bound=4*10**17*t**4
    s,L=60,2**m*3
    assert 3**s>bound
    while True:
        k=L.bit_length()-1
        z=0
        while 3**(z+1)*k*k<bound:z+=1
        if z>=s:return s,L
        s,L=z,2**m*3**max(1,n-z)

def sieve(limit=200000):
    data=[]
    for u in range(3,216):
        for c in range(1,216,2):
            X=2**u*3**c
            if X>=2**216:break
            if X%5 not in (2,4):continue
            for base,k in DROPS:
                m=u-(k if base==2 else 0)
                n=c-(k if base==3 else 0)
                if m<3 or n<1:continue
                s,L=detmax(m,n,X)
                if (L-1)**2>X-1:continue
                data.append([u,c,base,k,L,X-1,2*X-1,[],[]])
    counts=Counter((z[2],z[3]) for z in data)
    assert counts=={(2,1):803,(2,3):849,(2,5):896,(3,2):853,(3,4):928}
    print("CUTOFF",len(data),dict(counts),flush=True)
    for p in primes(limit):
        if p in (2,3):continue
        ok=good(p)
        new=[]
        for z in data:
            u,c,base,k,L,U,N,F,G=z
            if U%p==0:
                if not ok or not possible_prime(p,L):continue
                e=0
                while U%p==0:U//=p;e+=1
                F.append((p,e))
                if len(F)>2 or (len(F)==2 and U!=1) or (len(F)==1 and U<L-1):continue
            if N%p==0:
                if not ok:continue
                e=0
                while N%p==0:N//=p;e+=1
                G.append((p,e))
                if len(G)>2 or (len(G)==2 and N!=1) or (len(G)==1 and N==1):continue
            z[5:]=[U,N,F,G]
            new.append(z)
        data=new
    counts=Counter((z[2],z[3]) for z in data)
    if limit==200000:
        assert counts=={(2,1):55,(2,3):57,(2,5):58,(3,2):55,(3,4):59}
        assert len({(z[0],z[1]) for z in data})==66
    print("AFTER SIEVE",len(data),dict(counts),flush=True)
    return data

@lru_cache(maxsize=None)
def factor(n):
    return gp_factor(n,timeout=8)

def reason_for(z):
    u,c,base,k,L,U,N,F,G=z
    for name,val,known,modulus in (("U",U,F,L),("N",N,G,1)):
        f=factor(val)
        assert all(gcd(p,q)==1 for p,e,b in f for q,_ in known)
        bad=[p for p,e,b in f if b and not possible_prime(p,modulus)]
        known_count=len(known)+sum(b for p,e,b in f)
        if bad:
            return f"forbidden {name} divisor",known,f
        if known_count>2 or (all(b for p,e,b in f) and known_count!=2):
            return f"wrong {name} support count",known,f
        if known_count==2 and any(not b for p,e,b in f):
            return f"extra {name} cofactor",known,f
    return None

def certify(data):
    remaining=[];reasons=Counter()
    for z in data:
        r=reason_for(z)
        if r is None:remaining.append(tuple(z[:4]))
        else:
            reasons[r[0]]+=1
            print("EXCLUDE",tuple(z[:4]),"modulus",z[4],r,flush=True)
    print("REASONS",dict(reasons),flush=True)
    print("RESIDUAL",len(remaining),remaining,flush=True)
    assert not remaining,"unresolved bounded-loss cases; do not claim closure"

def audit():
    assert 8**72 > 81*8*10**17*144**4*3**72
    assert 8**44 > 64*128**8*3**44
    assert 2**5<=81 and 3**4<=81 and 2**7>81 and 3**6>81
    # Arithmetic geometry: verify joint gap estimate from divisibility in
    # artificial signed-lift instances; these are not solutions of #850.
    from random import Random
    rng=Random(283)
    tested=0
    for _ in range(1000):
        m,n=rng.randrange(3,12),rng.randrange(1,11)
        G=2**m*3**n
        J=3**rng.randrange(0,5)*(2*rng.randrange(0,20)+1)
        K=2**rng.randrange(0,5)*3**rng.randrange(0,5)*(6*rng.randrange(0,20)+1)
        def vp(x,p):
            e=0
            while x%p==0:x//=p;e+=1
            return e
        L=2**m*3**max(1,n-vp(J,3))
        C=2**max(3,m+1-vp(K,2))*3**max(1,n-vp(K,3))
        assert L*J>=G and C*K>=2*G
        # Here p_i are arbitrary positive signed-lift integers; gap is
        # constructed as the product, not assumed to be a genuine example.
        A,B=[rng.randrange(1,10)*L+rng.choice((-1,1)) for i in range(2)]
        D,E=[rng.randrange(1,10)*C+rng.choice((-1,1)) for i in range(2)]
        gap=G*A*B*D*E
        assert G**5<=4*gap*J**2*K**2
        tested+=1
    print("EXACT JOINT LIFT AUDITS",tested,flush=True)

if __name__=="__main__":
    audit()
    data=sieve()
    if "--gp" in sys.argv:certify(data)
    print("PASS")
