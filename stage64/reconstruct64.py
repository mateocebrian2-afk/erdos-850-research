"""Modular reconstruction of 2^a at a chosen p-adic depth.

All calculations are exact integers. For original inverse equations the
depth m must satisfy b+m<=d. The guaranteed m=(u+1)b is sufficient,
but may be astronomically expensive. Use a smaller m if it already
exceeds the proven height of 2^a.
"""
from math import gcd
import random

def recover_coefficient(p,b,m,C,u):
    """Given C≡1 mod p^b and gcd(u,p)=1, return U mod p^m
    such that C(1+p^b U)^u=1 mod p^(b+m)."""
    assert p>1 and b>=1 and m>=1 and u>0 and gcd(u,p)==1
    P=p**b
    M=p**m
    N=P*M
    assert C%P==1
    v=pow(u,-1,M)
    z=pow(C,-v,N)
    assert z%P==1
    U=(z-1)//P
    assert 0<=U<M
    assert C*pow(1+P*U,u,N)%N==1
    return U

def original_residue(p,b,m,T,u,amax=None):
    """No primality or existence assertion. If a valid upper bound on a
    is supplied, use the actual representative once p^m>2^amax.
    Without such a bound the result is only a residue."""
    P=p**b
    N=p**(b+m)
    C=pow(3,T,N)
    if C%P!=1:
        return {"status":"excluded_order"}
    U=recover_coefficient(p,b,m,C,u)
    M=p**m
    if amax is None or amax>=M.bit_length():
        return {"status":"residue_only","U":U,"modulus":M}
    # p is odd (actual p>=5); hence M is not a power of two.
    assert p%2==1
    if U==0 or U&(U-1):
        return {"status":"excluded_not_power_of_two","U":U,"modulus":M}
    a=U.bit_length()-1
    return {"status":"candidate" if a<=amax else "excluded_height","a":a}

def audit():
    rng=random.Random(64)
    roots=pairs=low=high=0
    for p in (5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79):
        for b in (6,7,8):
            P=p**b
            for m in (1,2,3,7,12):
                M=p**m; N=P*M
                for _ in range(50):
                    U=rng.randrange(M); u=rng.randrange(1,p)
                    C=pow(1+P*U,-u,N)
                    assert recover_coefficient(p,b,m,C,u)==U
                    roots+=1
            N=P**3
            # Construct exact cross-congruence examples by independently
            # taking a B-th principal-unit root. A,B are small and p-units.
            for _ in range(500):
                A=rng.randrange(1,2*p*p)
                B=rng.randrange(1,2*p*p)
                if _%10==0:B=A
                if A%p==0 or B%p==0:continue
                U=rng.randrange(1,P)
                if U%p==0:continue
                # X1^A = X2^B (mod P^3).
                X1=1+P*U
                X2=pow(X1,A*pow(B,-1,P**2),N)
                assert X2%P==1
                V=(X2-1)//P
                R=V*pow(U,-1,P**2)%P**2
                if R<=1:R+=P**2
                assert R%p
                assert pow(X1,A,N)==pow(1+P*R*U,B,N)
                assert (A-B*R)%P==0
                for m in (0,1,2):
                    if (R-1)%p**m==0:
                        assert (A-B*R)%p**(b+m)==0
                        if (R-1)%p**3:
                            assert p**(b+m)<2*p*p*R
                            low+=1
                if (R-1)%p**3==0:
                    assert A==B
                    assert (R-1)%P**2==0
                    high+=1
                pairs+=1
    print(f"PASS: {roots} exact synthetic root reconstructions.")
    print(f"PASS: {pairs} constructed exact cross-congruences, {low} low-depth gap checks, {high} high-depth checks.")
    print("Synthetic validation only; not a search of the original inverse family.")

if __name__=="__main__":
    audit()

def ceil_cube(n):
    lo,hi=0,1
    while hi**3<n:hi*=2
    while hi-lo>1:
        mid=(hi+lo)//2
        if mid**3<n:lo=mid
        else:hi=mid
    return hi

def order2(q):
    """Assume q odd prime; exact factorization of q-1 by trial division.
    Illustrative only: this can be expensive for actual large q."""
    n=q-1; h=n; r=2
    while r*r<=n:
        if n%r==0:
            while n%r==0:n//=r
            while h%r==0 and pow(2,h//r,q)==1:h//=r
        r=3 if r==2 else r+2
    if n>1:
        while h%n==0 and pow(2,h//n,q)==1:h//=n
    return h

def cf_pairs(r,q,nb,db):
    a0,a1,b0,b1=0,1,1,0
    n,d=r,q
    while d:
        k,rem=divmod(n,d)
        a0,a1=a1,k*a1+a0
        b0,b1=b1,k*b1+b0
        v=r*b1-a1*q
        if 0<b1<db and 0<v<nb and gcd(b1,v)==1:
            yield b1,v
        n,d=d,rem

def project_q(q):
    """Unique normalized pair (J,D) passing the narrow cubic strip,
    coprimality and the q^2 congruence, or None. No primality test."""
    assert q>=11 and q%2
    h=order2(q)
    N=ceil_cube(q)
    if h>=2*N:return None
    A=(pow(2,h,q*q)-1)//q
    r=(-A*pow(6,-1,q))%q
    if 4*N*N<=q:
        pairs=cf_pairs(r,q,N,2*N)
    else:
        pairs=((k,(r*k)%q) for k in range(1,2*N))
    result=[]
    for ell,D in pairs:
        if not (0<D<N and D%2 and h*ell%2==0):continue
        J=h*ell//2
        if not (0<J<N and gcd(D,2*J)==1):continue
        if pow(2,J,q*q)==pow(3*q-1,D,q*q):
            result.append((J,D))
    result=sorted(set(result))
    assert len(result)<=1
    return result[0] if result else None

def audit_dual():
    limit=20000
    is_prime=bytearray(b'\x01')*(limit+1)
    is_prime[:2]=b'\x00\x00'
    for k in range(2,int(limit**0.5)+1):
        if is_prime[k]:
            is_prime[k*k:limit+1:k]=b'\x00'*(((limit-k*k)//k)+1)
    total=hits=0
    for q in range(11,limit+1):
        if not is_prime[q]:continue
        N=ceil_cube(q)
        pairs=[]
        for J in range(1,N):
            x=pow(2,J,q*q)
            for D in range(1,N,2):
                if gcd(D,2*J)==1 and x==pow(3*q-1,D,q*q):
                    pairs.append((J,D))
        assert len(pairs)<=1
        assert project_q(q)==(pairs[0] if pairs else None)
        total+=1
        hits+=bool(pairs)
    print(f"PASS: exact dual projector against exhaustive cubic-strip scan for {total} primes <= {limit}; {hits} local hits.")
    print("Local artificial range only, not authentic Family850 candidates.")

if __name__=="__main__":
    audit_dual()
