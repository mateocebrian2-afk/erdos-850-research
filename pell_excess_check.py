"""Control for PELL_EXCESS_BARRIER.md: Chebyshev factorisations and Proposition 2."""
from math import isqrt,gcd
import quartic_squarefree as q, random
def rad(n):
    r=1;p=2
    while p*p<=n:
        if n%p==0:
            r*=p
            while n%p==0:n//=p
        p+=1
    return r*(n if n>1 else 1)
random.seed(1);worst=0
for _ in range(400):
    d=random.randint(2,3000)
    if isqrt(d)**2==d:continue
    T,U=q.fundamental(d)
    if T>10**7:continue
    for k in range(1,6):
        Tk,Uk=q.unit_power((T,U),k,d)
        y=Tk-1
        if y.bit_length()>40:break
        if k%2:
            H2,r=divmod(y,T-1);G2,s=divmod(y+2,T+1)
            assert r==s==0 and isqrt(H2)**2==H2 and isqrt(G2)**2==G2
            H,G=isqrt(H2),isqrt(G2)
            Xi=(H//rad(H))*(G//rad(G))*(Tk//rad(Tk));bound=y/(2*T)
        else:
            Tm,Um=q.unit_power((T,U),k//2,d)
            assert y==2*d*Um*Um and y+2==2*Tm*Tm
            Xi=(Um//rad(Um))*(Tm//rad(Tm))*(Tk//rad(Tk));bound=y/(2*d**.5)
        R=rad(y*(y+1)*(y+2))
        assert not (R<y and Xi<=bound)
        if k>1 and Xi>bound: print("exceeds",d,k,y,Xi,bound,R)
print("factorisations verified; implication holds in all tested cases")
