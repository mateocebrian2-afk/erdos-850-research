"""Finite compatibility example only. The integer equation fails."""
from math import isqrt

def lift(p,eps):
    # h=T=R=18, a=1, b=37. Choose z=p*u by the normalized polynomial.
    def valid(u,q):
        z=p*u
        return pow(1+z,93,p*p*q)==pow(1-z,37,p*p*q)
    u=next(x for x in range(1,p) if valid(x,p))
    for k in (1,2):
        u=next(x for x in range(u,p**(k+1),p**k) if valid(x,p**(k+1)))
    z=p*u
    mod=p**3
    K=-eps*(1+z)%mod
    Q=(z-1)*pow(1+z,-2,mod)%mod
    Z=-pow(1+z,-1,mod)%mod
    for B in range(1,mod):
        A=K*pow(B,-37,mod)%mod if B%p else 0
        if pow(B,18,mod)==Q and pow(A,18,mod)==Z:
            return A,B
    raise AssertionError

def first_prime(residue,step):
    while any(residue%p==0 for p in range(2,isqrt(residue)+1)):
        residue+=step
    return residue

if not __debug__:
    raise RuntimeError("Enable assertions")
A=B=9
step=64
for p,eps in ((5,1),(13,-1)):
    x,y=lift(p,eps)
    mod=p**3
    A+=step*((x-A)*pow(step,-1,mod)%mod)
    B+=step*((y-B)*pow(step,-1,mod)%mod)
    step*=mod
A,B=first_prime(A,step),first_prime(B,step)
assert A!=B and min(A,B)>1
K=A*B**37
m,n=K*B**18,K*A**18
delta=2*A**18-m*m-2*B**18+1
assert delta%step==0 and delta!=0
print("A",A,"B",B,"modulus",step)
for p,eps in ((5,1),(13,-1)):
    C=1+K*(m+eps)//2
    assert (m-eps)%p==0 and (m-eps)%(p*p)!=0
    assert (n-eps)%(p**3)==0 and C%(p**3)==0
    print("prime",p,"sign",eps,"m mod p",m%p,"n mod p^3",n%(p**3),"quotient mod p^3",C%(p**3))
print("center equation modulo the product",delta%step,"integer equality",delta==0)
