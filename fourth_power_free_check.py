"""Numerical control for FOURTH_POWER_FREE_THEOREM.md (not part of the proof).

For every n <= LIMIT with n, n+1, n+2 fourth-power-free:
  * R(n)=rad(n(n+1)(n+2)) > n;
  * for even n, with n=2u and the three odd/even pieces (w,u+1,2u+1) or (u,w,2u+1)
    of the proof, K = prod a^2 b >= 2 where m = a b^2 c^3 (a,b,c squarefree, coprime),
    and the exact identity rad(m)^3 = m * a^2 b holds for each piece.
"""
import sys
from math import prod

def factor_table(N):
    spf=list(range(N+1))
    for p in range(2,int(N**.5)+1):
        if spf[p]==p:
            for j in range(p*p,N+1,p):
                if spf[j]==j:spf[j]=p
    return spf

def fac(m,spf):
    f={}
    while m>1:
        p=spf[m];f[p]=f.get(p,0)+1;m//=p
    return f

def main(N):
    spf=factor_table(N+3)
    rad=lambda m:prod(fac(m,spf))
    cls=0;minK=None
    for n in range(1,N+1):
        F=[fac(n+i,spf) for i in range(3)]
        if any(e>=4 for f in F for e in f.values()):continue
        cls+=1
        R=rad(n)*rad(n+1)*rad(n+2)//(1 if n%2 else 2)
        assert R>n,(n,R)
        if n%2==0:
            u=n//2
            if n%8 in (2,4):continue
            pieces=(u//4,u+1,2*u+1) if n%8==0 else (u,(u+1)//4,2*u+1)
            assert (n%8==0 and u%4==0 and (u//4)%2==1) or (n%8==6 and (u+1)%4==0 and ((u+1)//4)%2==1)
            K=1
            for m in pieces:
                f=fac(m,spf)
                a=prod(p for p,e in f.items() if e==1);b=prod(p for p,e in f.items() if e==2)
                assert rad(m)**3==m*a*a*b
                K*=a*a*b
            assert K>=2,(n,pieces)
            assert R==2*rad(pieces[0])*rad(pieces[1])*rad(pieces[2])
            minK=K if minK is None else min(minK,K)
    print("n <=",N,": class A size",cls,"; R(n)>n throughout; min K in cases 0,6 mod 8 =",minK)

if __name__=="__main__":
    assert __debug__
    main(int(sys.argv[1]) if len(sys.argv)>1 else 300000)
