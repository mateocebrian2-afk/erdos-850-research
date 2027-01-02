"""Wider, conservative overlap screens. Each row covers an interval of drops."""
import sys
from collections import Counter
from math import isqrt
from check import detmax,primes,good,possible_prime,certify

CONFIG={
    "medium":(31,20,172,258,(2332,1644),(135,96),146),
    "wide":(63,40,218,327,(4362,2891),(252,157),285),
}

def screen(mode):
    max2,max3,tcut,bits,initial,final,unique=CONFIG[mode]
    B=3**max3
    assert 2**max2<=B<2**(max2+2)
    assert 8**(tcut//2)>B*8*10**17*tcut**4*3**(tcut//2)
    assert 2*bits==3*tcut
    data=[]
    for u in range(3,bits):
        for c in range(1,bits,2):
            X=2**u*3**c
            if X>=2**bits:break
            if X%5 not in (2,4):continue
            for base,k in ((2,max2),(3,max3)):
                if base==2 and u<4 or base==3 and c<3:continue
                m=max(3,u-k) if base==2 else u
                n=max(1,c-k) if base==3 else c
                _,L=detmax(m,n,X)
                if (L-1)**2>X-1:continue
                data.append([u,c,base,k,L,X-1,2*X-1,[],[]])
    ct=Counter(z[2] for z in data)
    assert (ct[2],ct[3])==initial
    print(mode,"CUTOFF",len(data),dict(ct),flush=True)
    for p in primes(200000):
        if p in (2,3):continue
        ok=good(p);new=[]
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
            z[5:]=[U,N,F,G];new.append(z)
        data=new
    ct=Counter(z[2] for z in data)
    assert (ct[2],ct[3])==final
    assert len({(z[0],z[1]) for z in data})==unique
    print(mode,"AFTER SIEVE",len(data),dict(ct),"unique",unique,flush=True)
    # A certified central prime p satisfies 2G<=C*K<=(p+1)*K,
    # and K<T*H<10^17*T^4.  Use only a lower bound for G.
    rem=[]
    for z in data:
        u,c,base,k,L,U,N,F,known=z
        m=max(3,u-k) if base==2 else u
        n=max(1,c-k) if base==3 else c
        G0=2**m*3**n
        t=(2**u*3**c).bit_length()
        bad=[p for p,e in known if 2*G0>=(p+1)*10**17*t**4]
        if bad:
            print("CENTRAL LIFT EXCLUSION",tuple(z[:4]),"prime",bad[0],flush=True)
        else:rem.append(z)
    expected=181 if mode=="medium" else 318
    assert len(rem)==expected
    print(mode,"CENTRAL LIFT REMAINING",len(rem),flush=True)
    # If U<(L−1)^3 then both exponents must be one.  Signed
    # factors L*x+1 and L*y−1 have 1<=x,y<L and opposite signs.
    # Solve y−x mod L and the exact quadratic, without factoring.
    after=[]
    for z in rem:
        u,c,base,k,L,*_=z
        X=2**u*3**c
        U=X-1
        if U>=(L-1)**3:
            after.append(z);continue
        assert X%L==0
        Q=X//L
        possible=[]
        for d in (Q%L,Q%L-L):
            xy=(Q-d)//L
            disc=d*d+4*xy
            if disc<0:continue
            r=isqrt(disc)
            if r*r!=disc or (r-d)%2:continue
            x=(r-d)//2;y=x+d
            if 1<=x<L and 1<=y<L and (L*x+1)*(L*y-1)==U:
                possible.append((x,y))
        if possible:after.append(z)
        else:print("QUADRATIC RECONSTRUCTION EXCLUSION",tuple(z[:4]),flush=True)
    assert len(after)==(101 if mode=="medium" else 178)
    print(mode,"QUADRATIC RECONSTRUCTION REMAINING",len(after),flush=True)
    return after

if __name__=="__main__":
    mode=sys.argv[1]
    result=screen(mode)
    if "--gp" in sys.argv:certify(result)
    print(mode,"PASS",flush=True)
