"""Recompute the two sieves. Standard library, Python >=3.9."""
from array import array
from collections import Counter
from math import isqrt, comb
from bisect import bisect_right
from functools import lru_cache

if not __debug__:
    raise RuntimeError("Enable assertions")

N = 100_000_000

def v(n):
    return (n & -n).bit_length()-1

def u(n):
    return v(n*n-1)-1

# Largest small prime divisor, with zero for odd primes > 1.
table = array('H',[0])*(N+1)
for i in range(3,isqrt(2*N+1)+1,2):
    if not table[i//2]:
        start = i*i//2
        table[start::i] = array('H',[i])*((len(table)-start+i-1)//i)
primes = [x for x in range(3,N+1,2) if not table[x//2]]
small = primes[:bisect_right(primes,499)]

def factors(n):
    n >>= v(n)
    while n>1:
        z = table[n//2] or n
        while n%z==0:
            n //= z
        yield z

@lru_cache(maxsize=16384)
def oddpowers(x,L):
    return {pow(x,i,L) for i in range(1,2*L,2)}

def allowed(pool,start,L):
    S = {start}
    for p in pool:
        if p == L:
            S.add(0)
        else:
            S = {x*y%L for x in S for y in oddpowers_all(p%L,L)}
    return S

@lru_cache(maxsize=16384)
def oddpowers_all(x,L):
    return {pow(x,i,L) for i in range(L-1)}

def try_moduli(p,q,P,D,T,C,E,base,ratio,mode):
    for L in small:
        if p==L or q==L:
            continue
        left = allowed(C,base,L)
        right = allowed(E,3-base,L)
        ys = (oddpowers_all if mode=='gain' else oddpowers)(pow(p,2**T,L),L)
        for z in oddpowers(pow(q,2**D,L),L):
            m = P*z%L
            k = P if mode=='fixed' else m*pow(ratio,1 if mode=='gain' else -1,L)%L
            # Integer expressions from the original definition of the gap.
            m += L if m%2==0 else 0
            c = (1+k*((m+1)//2))%L
            e = (1+k*((m-1)//2))%L
            n = (m+k*((m*m-1)//2))%L
            if c not in left or e not in right:
                continue
            if mode!='fixed' and ((not c and (m-1)%L) or (not e and (m+1)%L)):
                continue
            if n*pow(m if mode=='gain' else k,-1,L)%L in ys:
                break
        else:
            return L
    raise AssertionError((mode,p,q,P,D,T,ratio))

def test_Q(p,a,q,r,Q,gain):
    P = p**a
    D = u(P)-u(q)
    if D<0 or (not gain and (p%8 not in (1,7) or q%8 not in (1,3) or D>=v(r))):
        return -1
    base = 2 if P*pow(q,2**D,4)%4==1 else 1
    C,E = set(),set()
    for z in factors(Q+1):
        for i in range(1 if D==0 else 2,2*r+1,2):
            m = P*pow(q,i,z)%z
            if m==1:
                C.add(z)
            if m==z-1:
                E.add(z)
    even,odd = (C,E) if base==2 else (E,C)
    if not odd:
        return -2
    if Q%4==3:
        even.add(2)
    if not even:
        return -3
    T = v(a)+(1 if gain else v(r)-D)
    return try_moduli(p,q,P,D,T,C,E,base,Q,'gain' if gain else 'loss')

def check_Q():
    # Generate candidates from p^2 progressions instead of factoring Q-2 or 2Q-1.
    high = {}
    for q in primes[:bisect_right(primes,isqrt(N))]:
        Q,r = q*q,2
        while Q<=N:
            high[Q] = q,r
            Q,r = Q*q,r+1
    for gain in [True,False]:
        cnt = Counter()
        for p in primes[:bisect_right(primes,isqrt(2*N))]:
            if gain:
                seq = range(p*p+2,N+1,2*p*p)
            else:
                seq = (Q for Q,(q,r) in high.items() if r%2==0 and (2*Q-1)%(p*p)==0)
            for Q in seq:
                if table[Q//2] and Q not in high:
                    continue
                q,r = high.get(Q,(Q,1))
                n = (Q-2 if gain else 2*Q-1)//(p*p)
                a = 1
                while n%(p*p)==0:
                    n //= p*p
                    a += 1
                if n%p:
                    cnt[test_Q(p,a,q,r,Q,gain)] += 1
        report("gain Q" if gain else "loss Q",cnt)

def test_K(p,a,q,b,k):
    if p%8 not in (1,7) or q%8 not in (1,3):
        return -1
    U = u(p**a)
    if u(q**b)!=U:
        return -2
    s = u(k)-U
    assert s>=1
    R,T = v(b)+s,v(a)+s
    def candidates(t):
        for z in factors(t):
            e = (z-1)>>v(z-1)
            if pow(p,e<<T,z)==pow(q,e<<R,z)==z-1:
                yield z
    C,E = list(candidates(k+1)),list(candidates(k-1))
    if not C or not E:
        return -3
    return try_moduli(p,q,k,R,T,C,E,2 if k%4==1 else 1,0,'fixed')

def check_K():
    # Loop over the smaller prime and then the larger prime, all exponents inside.
    cnt = Counter()
    for i,p in enumerate(primes):
        if p*p>N:
            break
        for q in primes[i+1:bisect_right(primes,N//p)]:
            k0,a = p*q,1
            while k0<=N:
                k,b = k0,1
                while k<=N:
                    cnt[test_K(p,a,q,b,k)] += 1
                    cnt[test_K(q,b,p,a,k)] += 1
                    k,b = k*q,b+1
                k0,a = k0*p,a+1
    report("loss K",cnt)

def report(label,cnt):
    print(label,sum(cnt.values()),sorted(cnt.items()),flush=True)
    lines = open('two_odd_powers.log',encoding='utf-8').read().splitlines()
    ref = {}
    for row in lines[lines.index(label)+1:]:
        if row.startswith('total'):
            break
        key,value = map(int,row.split())
        ref[key] = value
    assert cnt==ref

def series():
    # Verify the polynomial identity and odd leading numerator after removing 2-parts.
    for j in range(2,18):
        c = [comb(2*i,i)//(i+1) for i in range(j)]
        M = 2**(3*j-1)
        coeff = [M]+[-c[i]*8**(j-i-1) for i in range(j)]
        assert v(coeff[-1]) < min(v(x) for x in coeff[:-1])
        assert max(c)<=35357670 and 2*M < 10000**(j-1)
        for i in range(j+1):
            value = sum(coeff[h]*coeff[i-h] for h in range(i+1))
            assert value==[M*M,-M*M//2,*([0]*(j-1))][i]
    print("Square-root polynomials 2..17 verified",flush=True)

if __name__=="__main__":
    series()
    check_Q()
    check_K()
