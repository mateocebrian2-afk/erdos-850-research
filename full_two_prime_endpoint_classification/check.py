"""Exact exceptional table for the analytic two-prime endpoint theorem.
The finite classification is proved in README.md; the interval scan is
an independent regression only, not a proof of completeness.
"""
from math import gcd,isqrt
from itertools import combinations
from array import array

# (A,B,center,a,b,f,g) in N-1=2^a*A^b, N+1=2^f*B^g.
ROWS=(
 (3,5,19,1,2,2,1),
 (3,5,49,4,1,1,2),
 (3,7,13,2,1,1,1),
 (3,7,55,1,3,3,1),
 (3,7,97,5,1,1,2),
 (5,3,11,1,1,2,1),
 (5,3,161,5,1,1,4),
 (11,3,23,1,1,3,1),
 (11,3,485,2,2,1,5),
)
# NOTE: exponents in table are independently verified; any typo is a test failure.

def prime(p):return p>1 and all(p%d for d in range(2,isqrt(p)+1))
def order(a,p):
    assert prime(p) and a%p
    x=1
    for d in range(1,p):
        x=x*a%p
        if x==1:return d
    raise AssertionError
def audit():
    groups={}
    for A,B,N,a,b,f,g in ROWS:
        assert prime(A) and prime(B) and A!=B and min(a,b,f,g)>0
        assert N-1==2**a*A**b,(A,B,N,a,b)
        assert N+1==2**f*B**g,(A,B,N,f,g)
        assert (a==1) != (f==1)
        if a==1:assert order(A,B)==2*b
        if f==1:
            if (A,B,g)==(3,7,2):assert order(B,A)==1
            else:assert order(B,A)==g
        groups.setdefault((A,B),[]).append(N)
    actual=[]
    for (A,B),ns in groups.items():
        for N,M in combinations(ns,2):
            assert gcd(N,M)==1
            actual.append((A,B,N,M))
    assert len(groups)==4 and len(actual)==6
    print("EXACT CLASSIFICATION TABLE",groups,flush=True)
    print("ALL PAIRS COPRIME",sorted(actual),flush=True)
    # Exceptional Fermat-prime cases g=2.
    for t,b,h_expected in ((2,2,1),(4,8,None)):
        B=2**t+1
        assert prime(B) and order(3,B)==2*b
        x=(3**b+1)//2;h=0
        while x%B==0:x//=B;h+=1
        assert (h if x==1 else None)==h_expected
    assert (3**8+1)==2*17*193 and 193%17!=0
    assert (3**5-1)//2==11**2
    print("FERMAT/LJUNGGREN EXCEPTIONS PASS",flush=True)
    return groups

def scan(groups,limit=2000000):
    # Independent factor sieve. Only centers with exactly two endpoint
    # primes are relevant. No inference is made beyond this interval.
    spf=array('I',[0])*(limit+2)
    for p in range(2,limit+2):
        if spf[p]:continue
        spf[p]=p
        if p*p<=limit+1:
            for j in range(p*p,limit+2,p):
                if not spf[j]:spf[j]=p
    def odd_support(n):
        while n%2==0:n//=2
        if n==1:return None
        p=spf[n]
        while n%p==0:n//=p
        return p if n==1 else None
    seen={};coll={}
    for n in range(3,limit+1,2):
        A=odd_support(n-1);B=odd_support(n+1)
        if A is None or B is None:continue
        key=(A,B)
        if key in seen:coll.setdefault(key,[seen[key]]).append(n)
        else:seen[key]=n
    assert coll==groups
    print("SCAN",limit,"supports",len(seen),"collision groups",coll,flush=True)

if __name__=="__main__":
    groups=audit();scan(groups)
    print("PASS")
