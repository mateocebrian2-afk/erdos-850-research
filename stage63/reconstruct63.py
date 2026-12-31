"""Exact rational reconstruction of the inverse shift.

No floating-point arithmetic and no assertion of a counterexample.
Input p is assumed prime. Large actual p can require large factoring work.
"""
from math import gcd

def convergents(n, d):
    """Convergents of n/d, including 0/1 when appropriate."""
    p0, p1, q0, q1 = 0, 1, 1, 0
    while d:
        a, rem = divmod(n, d)
        p0, p1 = p1, a*p1+p0
        q0, q1 = q1, a*q1+q0
        yield p1, q1
        n, d = d, rem

def reconstruct(P, r, numer_bound, denom_bound):
    """Return all positive reduced u/k with u<numer_bound, k<denom_bound,
    u ≡ r*k (mod P). Requires 2*numer_bound*denom_bound ≤ P.
    Legendre's continued fraction criterion proves coverage."""
    assert 0 <= r < P
    assert 2*numer_bound*denom_bound <= P
    result = []
    for m, k in convergents(r,P):
        if not 0 < k < denom_bound:
            continue
        u = r*k-m*P
        if 0 < u < numer_bound and gcd(u,k)==1:
            result.append((k,u))
    return sorted(set(result))

def prime_divisors(n):
    k = 2
    while k*k <= n:
        if n%k == 0:
            yield k
            while n%k == 0:
                n//=k
        k = 3 if k==2 else k+2
    if n>1:
        yield n

def order_prime3(p):
    """Exact order assuming p is a prime ≥5, by factoring p−1."""
    h=p-1
    for r in prime_divisors(p-1):
        while h%r==0 and pow(3,h//r,p)==1:
            h//=r
    return h

def shift_candidate(p,a,b):
    """At most one (t,u). Conditions include p∤(t-u), gcd(t,u)=1."""
    assert p>=5 and p%2==1 and b>=6 and a>=3
    P=p**b
    h=order_prime3(p)
    x=pow(3,h,P*P)
    # If T=k*h and p∤T, LTE implies v_p(3^T-1)=v_p(3^h-1).
    if x%P!=1:
        return None
    A=(x-1)//P
    r=(-A*pow(pow(2,a,P),-1,P))%P
    pairs=reconstruct(P,r,p,2*p)
    assert len(pairs)<=1
    for k,u in pairs:
        T=h*k
        t=T+u
        if u<3 or u%2!=1 or not 2*u<t<2*p or T%p==0 or gcd(t,u)!=1:
            continue
        # q fixed by the left equation. Only modular tests here.
        X=pow(2,a)*P
        if (X+1)%3:
            continue
        q=(X+1)//3
        # d>(u+2)b≥5b. This test is necessary, not sufficient.
        modulus=P**5
        if pow(3,t,modulus)*pow(q,u,modulus)%modulus!=1:
            continue
        return t,u
    return None

def exact_completion(p,a,b,t,u):
    """Potentially infeasible for large u,t. Exact final extraction.
    Does not test primality or all original Family850 hypotheses."""
    X=2**a*p**b
    if (X+1)%3:
        return None
    q=(X+1)//3
    n=3**t*q**u-1
    if n<=0:
        return None
    d=0
    while n%p==0:
        n//=p
        d+=1
    if n&(n-1):
        return None
    c=n.bit_length()-1
    if not (3<=c<a and (u+2)*b<d):
        return None
    return q,c,d

def audit():
    # Exhaustive synthetic residue maps, independent of the continued fraction routine.
    # These are rational reconstruction tests, not actual solutions of the diophantine equations.
    checks=pairs_count=0
    for p in (5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79):
        for b in (6,7):
            P=p**b
            lookup={}
            for k in range(1,2*p):
                if gcd(k,P)!=1:
                    continue
                for u in range(1,p):
                    if gcd(k,u)!=1:
                        continue
                    r=(u*pow(k,-1,P))%P
                    assert r not in lookup
                    lookup[r]=(k,u)
                    pairs_count+=1
            for r,pair in lookup.items():
                assert reconstruct(P,r,p,2*p)==[pair]
                checks+=1
            import random
            rng=random.Random(63+p*100+b)
            for _ in range(300):
                r=rng.randrange(P)
                expected=[lookup[r]] if r in lookup else []
                assert reconstruct(P,r,p,2*p)==expected
                checks+=1
    print(f"PASS: {pairs_count} exhaustive reduced synthetic pairs, {checks} residue checks.")
    print("No actual p range or original Erdős solutions asserted.")

if __name__=="__main__":
    audit()
