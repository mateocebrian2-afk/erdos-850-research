"""Independent checks for the primitive-order budget and square descent.
The named external theorems are used in the written argument, not replaced
by a bounded search.
"""
from itertools import product
from math import gcd,isqrt
from array import array
def support(n):
    S=[]
    for p in (2, *range(3,isqrt(n)+1,2)):
        if p*p>n:break
        if n%p==0:
            S.append(p)
            while n%p==0:n//=p
    if n>1:S.append(n)
    return S
def prime(p):return p>1 and not any(p%d==0 for d in range(2,isqrt(p)+1))
def order(a,p):
    x=1
    for d in range(1,p):
        x=x*a%p
        if x==1:return d
    raise AssertionError
def pow2(n):return n>0 and n&(n-1)==0
def divisors(n):return [d for d in range(1,n+1) if n%d==0]
def oddpart(n):
    while n%2==0:n//=2
    return n
def budget(a,n,plus):
    if plus:
        return len(divisors(oddpart(n)))-int(n%2==1 and pow2(a+1))
    return len(divisors(n))-1-int(n%2==0 and pow2(a+1))+int(not pow2(a-1))
def audit_budgets():
    num=0;small=0
    # Compare primitive divisor budget with exact factorization.
    for a in range(3,30,2):
        if not prime(a):continue
        for n in range(1,7):
            for plus in (False,True):
                S=[p for p in support(a**n+(1 if plus else -1)) if p!=2]
                assert len(S)>=budget(a,n,plus)
                if len(S)<=2:small+=1
                num+=1
    # For even shifted bases W>=6, no Bang--Zsigmondy exceptions.
    for W,n in product(range(6,32,2),range(1,6)):
        for plus in (False,True):
            S=support(W**n+(1 if plus else -1))
            need=len(divisors(oddpart(n) if plus else n))
            assert len(S)>=need
            num+=1
    print("PRIMITIVE BUDGET AUDIT",num,"two-odd-prime singleton examples",small,flush=True)
def audit_swapped_square():
    # Finite check of the Legendre / parity terminal obstruction.
    # Only odd residues mod 8 are relevant.
    for D,E in product((1,3,5,7),repeat=2):
        for d,e,dp,ep in product((0,1),repeat=4):
            # upper powers have even exponent by order at common C
            if e or dp:continue
            if (pow(D,d,8)+2)%8!=pow(E,e,8):continue
            if (pow(E,ep,8)+2)%8!=pow(D,dp,8):continue
            assert (D,E,d,ep)==(7,7,1,1)
    # (-2/p)=-1 for p=7 mod 8, QR product=-1 for two primes 3 mod4.
    n=0
    primes=[p for p in range(7,200) if p%8==7 and prime(p)]
    for D,E in product(primes,repeat=2):
        if D==E:continue
        assert pow(-2,(D-1)//2,D)==D-1
        assert pow(-2,(E-1)//2,E)==E-1
        x=1 if pow(D,(E-1)//2,E)==1 else -1
        y=1 if pow(E,(D-1)//2,D)==1 else -1
        assert x*y==-1
        n+=1
    print("SQUARE SWAP TERMINAL",n,"reciprocity checks",flush=True)
def scan(limit=2000000):
    spf=array('I',[0])*(limit+2)
    for p in range(2,limit+2):
        if spf[p]:continue
        spf[p]=p
        if p*p<=limit+1:
            for j in range(p*p,limit+2,p):
                if not spf[j]:spf[j]=p
    def fact(x):
        out=[]
        while x>1:
            p=spf[x];e=0
            while x%p==0:x//=p;e+=1
            out.append((p,e))
        return out
    seen={};coll=[];counts={}
    for N in range(3,limit+1,2):
        L,R=fact(N-1),fact(N+1)
        if sorted((len(L),len(R)))!=[2,3]:continue
        key=(tuple(p for p,e in L),tuple(p for p,e in R))
        for M,LL,RR in seen.get(key,[]):
            i=0 if len(L)==2 else 1
            P=(LL,RR)[i];Q=(L,R)[i]
            typ=("L" if i==0 else "R")+":" + ("S" if P[0][1]==1 else "M")+("S" if Q[0][1]==1 else "M")
            counts[typ]=counts.get(typ,0)+1
            if typ.endswith("SS"):assert gcd(N,M)==1
            if typ.endswith("MM"):
                assert (P[0][1]-1)*Q[1][1]!=(Q[0][1]-1)*P[1][1]
            coll.append((M,N,key,gcd(M,N)))
        seen.setdefault(key,[]).append((N,L,R))
    assert len(coll)==9 and all(c[-1]==1 for c in coll)
    print("SCAN",limit,"supports",len(seen),"collisions",len(coll),"orientation counts",counts,flush=True)
    # Separate square-right scan with two-prime centers, independent
    # of the other endpoint support.
    sq={}
    for W in range(2,isqrt(limit+1)+1):
        S=fact(W);N=W*W-1;D=fact(N)
        if len(D)>2:continue
        key=(tuple(p for p,e in S),tuple(p for p,e in D))
        assert key not in sq
        sq[key]=N
    assert support(3**2-1)==[2] and support(9**2-1)==[2,5]
    print("SQUARE DESCENT SCAN BOTH PARITIES",len(sq),"distinct right/center supports",flush=True)
if __name__=="__main__":
    audit_budgets();audit_swapped_square();scan()
    print("PASS")
