"""Exact coefficient and evaluated-pair gcd diagnostics (not uniform proofs)."""
from math import gcd, comb, log2
from fractions import Fraction

def vals(n,m):
    v=0;z=n
    while z:
        z//=m;v+=z
    return m**(n+v)

def coefficients(n,m,s):
    D=vals(n,m)
    x=Fraction(D)
    C=[]
    for k in range(n+1):
        a=x*comb(2*n-k,n)
        assert a.denominator==1
        C.append(a.numerator)
        x*=Fraction(m*(n-k)+s,m*(k+1))
    return C

def homo(C,R,S):
    ans=0; pwr=1
    for v in C[::-1]:
        ans=ans*R+v*pwr
        pwr*=S
    return ans

def measure(n,m,anchors):
    C=coefficients(n,m,1);E=coefficients(n,m,-1)
    G=gcd(*C,*E);D=vals(n,m)
    print(f'n={n:5} m={m} log2(D)/n={log2(D)/n:.6f} log2(G)/n={log2(G)/n:.6f}')
    for a,b,z in anchors:
        S=a**m;T=z*b**m;R=T-S
        P=a*homo(C,R,S);Q=homo(E,R,S)
        g=gcd(P,Q)
        v=(abs(R)&-abs(R)).bit_length()-1
        # The primitive quotient height alone need not preserve accuracy
        # if g is even: dividing by g loses v_2(g) bits.
        vG=(g&-g).bit_length()-1
        oddg=g>>vG
        V=(max(abs(P),abs(Q))//oddg)
        rate=log2(V)/(v*(2*n+1))
        print(f'  {a}/{b} target={z:3} v={v:2} evalG/n={log2(g)/n:.6f} extraOdd/n={log2(oddg)/n-log2(G)/n:.6f} height/accuracy={rate:.6f} v2(g)={vG}')
if __name__=='__main__':
    for n in (50,100,200,500,1000,2000):
        measure(n,5,[(1,1,-3),(1,1,9),(449,357,-3)])
