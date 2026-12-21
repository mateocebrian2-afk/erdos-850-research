"""Independent small-instance comparisons for verify_smaller.py. Run without -O."""
from itertools import product
from math import gcd, isqrt, lcm, prod
import verify_smaller as v

def fac(n):
    return [p for p in range(2,n+1) if n%p==0 and
            all(p%q for q in range(2,isqrt(p)+1))]

def divisors(S):
    return [prod(t) for t in product(*[(1,p) for p in S])]

def brute(x,S):
    options=[]
    for i in range(3):
        L=[]
        for f in divisors(S[i]):
            z=(x+i)*f
            if any(pow(z,(q-1)//2,q)!=1 for j in range(3) if j!=i
                   for q in S[j] if q!=2):
                continue
            L.append(f)
        options.append(L)
    for F in product(*options):
        z=[(x+i)*F[i] for i in range(3)]
        if any(isqrt(a*b)**2==a*b for a,b in ((z[0],z[1]),(z[0],z[2]),(z[1],z[2]))):
            continue
        for p,m in [(2,32),(5,5),(7,7),(13,13),(17,17)]:
            squares={k*k%m for k in range(m)}
            if not any(all(((t+i)%p==0)==(p in S[i]) and
                           (t+i)%m in {f*s%m for s in squares}
                           for i,f in enumerate(F)) for t in range(m)):
                break
        else:
            yield F

def direct(d):
    # Test the norm of every convergent without the complete-denominator shortcut.
    m=0
    q=1
    a=isqrt(d)
    u,w=1,0
    v,z=0,1
    for _ in range(10000):
        u,w=a*u+w,u
        v,z=a*v+z,v
        if u*u-d*v*v==1:
            return u,v
        m=a*q-m
        q=(d-m*m)//q
        a=(isqrt(d)+m)//q
    raise AssertionError(d)

def run():
    T=[tuple(fac(i)) for i in range(10003)]
    spf=v.sieve(10002)
    count=tuples=0
    for x in range(1,10001):
        S=T[x:x+3]
        assert S==[v.support(x+i,spf) for i in range(3)]
        if min(map(len,S))<2:
            continue
        fs=set(brute(x,S))
        assert set(v.candidates(x,S,spf))==fs
        count+=1
        tuples+=len(fs)
    print("Eligible starts through 10000:",count,"candidate triples:",tuples)
    pairs=0
    for D in range(2,81):
        if prod(fac(D))!=D:continue
        A,B=direct(D)
        assert v.fundamental(D,10000)==(A,B)
        for C in range(1,26):
            if prod(fac(C))!=C or gcd(C,D)!=1:continue
            k=lcm(*(v.rank_p(A,B,D,p) for p in fac(C)))
            X,Z=direct(D*C*C)
            assert v.unit_power(A,B,D,k)==(X,C*Z)
            pairs+=1
    print("Direct Pell comparisons:",pairs)
    for y in range(1,10001):
        F=tuple(next(d for d in divisors(T[i]) if isqrt(i//d)**2==i//d)
                for i in range(y,y+3))
        assert v.eliminate(T[y:y+3],F,5000)=='budget'
    print("Realizable triples retained:",10000)
    print("Cross-checks passed.")

if __name__=="__main__":
    run()
