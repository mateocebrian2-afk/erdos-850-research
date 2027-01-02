"""Exact checks for the mixed squareclass-two high-singleton theorem.

The unbounded reductions use classical Bang--Zsigmondy and the square
descent of PR280; finite arithmetic checks do not replace them.
"""
from math import gcd,isqrt
from itertools import product
from array import array
def prime(p):return p>1 and all(p%d for d in range(2,isqrt(p)+1))
def support(n):
    S=[]
    for p in (2,*range(3,isqrt(n)+1,2)):
        if p*p>n:break
        if n%p==0:
            S.append(p)
            while n%p==0:n//=p
    if n>1:S.append(n)
    return S
def audit():
    # If 2 is QR at every non-singleton odd prime, their residues are 1/7 mod 8.
    # This forces the 2-adic valuation f of the singleton endpoint to be >=4.
    for sign,f,C in product((-1,1),(2,3),range(1,8,2)):
        x=2**(f-1)*C
        N=(2*x+sign)%8;U=(x+sign)%8
        assert N not in (1,7) or U not in (1,7)
    for W in range(0,8,2):
        if (W-1)%8 in (1,7) and (W+1)%8 in (1,7):
            assert W==0
    print("MOD8 ROOT AND VALUATION AUDIT PASS",flush=True)
    # The only square upper factors allowed by the primitive-order argument.
    values=((5,24),(7,48),(17,288))
    for B,W in values:
        assert B*B-1==W and prime(B) and support(W)==[2,3]
    assert support(288-1)==[7,41]
    assert support(24**2-1)==[5,23]
    N=2*48**2-1
    assert N==4607 and support(N)==[17,271] and prime(17) and prime(271)
    assert support(18)==[2,3] and 18%8!=0
    assert support(272)==[2,17]
    assert 48**2//2-1==1151 and prime(1151)
    print("RIGHT ROOT EXCEPTIONS",values,"all excluded",flush=True)
    # Left mixed: the Catalan (3^2,2^3) exception gives W=12, only 17 central.
    assert 3**2-2**3==1 and 2*12**2+1==17**2 and prime(17)
    assert support(2*12**2+1)==[17]
    print("LEFT CATALAN TERMINAL PASS",flush=True)
    # Local residue conditions when 5 is absent.
    for sign in (-1,1):
        a,b=set(),set()
        for w in range(1,5):
            n=(2*w*w+sign)%5
            m=(w*w+sign)%5
            if n in (2,3):a.add(n)
            if m in (2,3):b.add(m)
        assert a==({2} if sign==-1 else {3})
        assert b==({3} if sign==-1 else {2})
    # For 2*3^c unit pattern, (2/p)=1 and (3/p)=1 or (-1/p).
    residues=[1,5,7,11,13,17,19,23]
    def two(p):return 1 if p%8 in (1,7) else -1
    def three(p):return 1 if p%12 in (1,11) else -1
    def neg(p):return 1 if p%4==1 else -1
    assert [r for r in residues if two(r)==1 and three(r)==1]==[1,23]
    assert [r for r in residues if two(r)==1 and three(r)==neg(r)]==[1,7]
    print("MOD5 AND MOD24 TERMINALS PASS",flush=True)
    # Absolute parity logic for 2x2 cross Legendre matrices over F2.
    count=0;bad=0
    for a,b,c,d in product(range(2),repeat=4):
        M=((a,b),(c,d))
        ker=[(x,y) for x,y in product(range(2),repeat=2) if (a*x+b*y)%2==(c*x+d*y)%2==0 and (x or y)]
        kert=[(x,y) for x,y in product(range(2),repeat=2) if (a*x+c*y)%2==(b*x+d*y)%2==0 and (x or y)]
        for u,w,v,z in product(kert,kert,ker,ker):
            if u!=w or v!=z:
                assert a==b==c==d==0
                count+=1
    print("CROSS KERNEL AUDIT",count,"nontrivial pairs exclusively zero matrix",flush=True)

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
    seen={};pairs=[]
    for N in range(3,limit+1,2):
        L,R=fact(N-1),fact(N+1)
        if sorted((len(L),len(R)))!=[2,3]:continue
        i=0 if len(L)==2 else 1;S=(L,R)[i]
        if S[0][1]<2:continue
        key=(tuple(p for p,e in L),tuple(p for p,e in R))
        for M,T in seen.get(key,[]):
            d=(S[0][1]-T[0][1])%2,(S[1][1]-T[1][1])%2
            if d==(1,0):assert S[1][0]==3
            if i==1 and S[1][1]%2==T[1][1]%2==0:
                assert tuple(p for p,e in fact(N))!=tuple(p for p,e in fact(M))
            pairs.append((M,N,i,d))
        seen.setdefault(key,[]).append((N,S))
    print("HIGH-HIGH SCAN",limit,"pairs",pairs,flush=True)
    assert len(pairs)==3
if __name__=="__main__":
    audit();scan()
    print("PASS")
