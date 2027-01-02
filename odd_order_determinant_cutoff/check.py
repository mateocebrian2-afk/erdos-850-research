"""Exact cutoff and finite necessary sieve for the comparable subcase.
No assertion that unresolved finite candidates are actual counterexamples.
Optional PARI stage only accepts certified primes and exact factors.
"""
from math import gcd,isqrt
from collections import Counter
import subprocess,sys,json

def primes(N):
    s=bytearray(b'\x01')*(N+1);s[:2]=b'\0\0'
    for p in range(2,isqrt(N)+1):
        if s[p]:s[p*p::p]=b'\0'*(((N-p*p)//p)+1)
    return [p for p in range(2,N+1) if s[p]]
def oddpart(n):
    while n%2==0:n//=2
    return n
def good(p):
    t=oddpart(p-1)
    return pow(2,t,p)==pow(3,t,p)==1
def determinant_smax(u,c,X):
    # If log(X)=T, then T < X.bit_length(). The bound
    # |Gamma| < 4*10^17*T^4/log_2(L)^2 (with integer lower bit bound)
    # is iterated using L=2^u*3^max(1,c-smax).
    t=X.bit_length();bound=4*10**17*t**4
    s=60;L=2**u*3
    assert 3**s>bound
    while True:
        k=L.bit_length()-1
        z=0
        while 3**(z+1)*k*k<bound:z+=1
        if z>=s:return s,L
        s=z
        L=2**u*3**max(1,c-s)
def possible_prime(p,L=1):
    if not good(p):return False
    if L>1:
        # 2 and 3 residues already force p=1 or 23 mod 24.
        eps=1 if p%24==1 else -1
        assert p%24 in (1,23)
        if (p-eps)%L:return False
    return True
def sieve(limit=200000):
    data=[]
    for u in range(3,192):
        for c in range(1,192,2):
            X=2**u*3**c
            if X>=2**192:break
            s,L=determinant_smax(u,c,X)
            if (L-1)**2>X-1:continue
            if X%5 not in (2,4):continue
            data.append([u,c,X,s,L,X-1,2*X-1,[],[]])
    assert len(data)==781
    print("CUTOFF candidates before prime sieve",len(data),flush=True)
    for p in primes(limit):
        if p in (2,3):continue
        ok=good(p);new=[]
        for z in data:
            u,c,X,s,L,U,N,F,G=z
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
            z[5:]=[U,N,F,G];new.append(z)
        data=new
        if p in (97,997,9973,99991,199999,999983):print("sieve",p,len(data),flush=True)
    if limit==200000:assert len(data)==52
    print("RESIDUAL",[(z[0],z[1]) for z in data],flush=True)
    return data

def gp_factor(n,timeout=2):
    if n==1:return []
    # isprime is PARI's certified primality test, not ispseudoprime.
    # factorint flag 1 may return an unresolved cofactor; mark it explicitly.
    script=f'n={n};if(isprime(n),print(n," 1 1"),f=factorint(n,1);for(i=1,matsize(f)[1],print(f[i,1]," ",f[i,2]," ",isprime(f[i,1]))));quit\n'
    try:
        run=subprocess.run(["gp","-q","-f"],input=script,text=True,capture_output=True,timeout=timeout,check=True)
        ff=[tuple(map(int,x.split())) for x in run.stdout.splitlines() if x.strip()]
        assert ff and all(p>1 and e>0 and b in (0,1) for p,e,b in ff)
        assert all(gcd(p,q)==1 for i,(p,_,_) in enumerate(ff) for q,_,_ in ff[i+1:])
        assert __import__('math').prod(p**e for p,e,b in ff)==n
        return ff
    except (subprocess.TimeoutExpired,subprocess.CalledProcessError,ValueError,AssertionError):
        return [(n,1,0)]

def factor_sieve(data):
    remaining=[];known=[];reasons=Counter()
    for u,c,X,s,L,U,N,F,G in data:
        fu=gp_factor(U)
        assert all(gcd(p,q)==1 for p,e,b in fu for q,_ in F)
        bad=[p for p,e,b in fu if b and not possible_prime(p,L)]
        ntrue=len(F)+sum(b for p,e,b in fu)
        reason=None
        if bad:reason="bad U prime"
        elif ntrue>2 or (all(b for p,e,b in fu) and ntrue!=2):reason="wrong U support count"
        elif ntrue==2 and any(not b for p,e,b in fu):reason="extra U cofactor"
        if reason:
            reasons[reason]+=1;print("EXCLUDED",u,c,reason,"U",F,fu,flush=True);continue
        fn=gp_factor(N)
        assert all(gcd(p,q)==1 for p,e,b in fn for q,_ in G)
        bad=[p for p,e,b in fn if b and not good(p)]
        ntrueN=len(G)+sum(b for p,e,b in fn)
        if bad:reason="bad N prime"
        elif ntrueN>2 or (all(b for p,e,b in fn) and ntrueN!=2):reason="wrong N support count"
        elif ntrueN==2 and any(not b for p,e,b in fn):reason="extra N cofactor"
        if reason:
            reasons[reason]+=1;print("EXCLUDED",u,c,reason,"N",G,fn,flush=True);continue
        if all(b for p,e,b in fu+fn):
            ab=sorted(F+[(p,e) for p,e,b in fu])
            de=sorted(G+[(p,e) for p,e,b in fn])
            known.append((u,c,ab,de))
        remaining.append((u,c))
    print("EXCLUSION COUNTS",dict(reasons),flush=True)
    print("CERTIFIED FACTOR SIEVE",len(remaining),remaining,flush=True)
    print("FULLY FACTORED SURVIVORS",known,flush=True)
    assert not remaining, "unresolved finite candidates: cannot claim closure"

def audit():
    # Crude constants in the log cutoff.
    assert 14*30**7*4**4*2 < 10**15
    assert 2*10**14*46 <10**17
    assert 8**64 > 8*10**17*128**4*3**64
    # Verify normalized determinant congruences on elementary synthetic
    # examples, independent of the Diophantine equation.
    import random
    r=random.Random(282);count=0
    for _ in range(200):
        m=r.randrange(3,10);n=r.randrange(1,8);G=2**m*3**n
        A=r.randrange(1,10)*G+1;B=r.randrange(1,10)*G-1
        a,b,d,e=[r.randrange(1,10) for i in range(4)]
        det=a*e-b*d
        U=pow(A,a,G)*pow(B,b,G)%G
        V=pow(A,d,G)*pow(B,e,G)%G
        assert pow(A,det,G)==pow(U,e,G)*pow(pow(V,b,G),-1,G)%G
        count+=1
    print("EXACT CONSTANTS AND DETERMINANT AUDITS",count,flush=True)
if __name__=="__main__":
    audit();data=sieve()
    if "--gp" in sys.argv:factor_sieve(data)
    print("PASS")
