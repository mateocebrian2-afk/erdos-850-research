"""Exact integer checks at the minimal degrees needed by the classical proof.
These checks are illustrative, not the proof for all n."""
from math import comb, factorial
def primes(N):
    a=bytearray(b'\x01')*(N+1)
    a[:2]=b'\x00\x00'
    for p in range(2,int(N**.5)+1):
        if a[p]: a[p*p:N+1:p]=b'\x00'*((N-p*p)//p+1)
    return [p for p in range(N+1) if a[p]]
def v3fact(n):
    v=0
    while n:
        n//=3; v+=n
    return v
def pair(n):
    D=3**(n+v3fact(n))
    G=1
    for p in primes(3*n//2):
        if n<p or (n<2*p and 5*p<=3*n): G*=p
    def ev(sign):
        c=D*comb(2*n,n)//G
        assert c*G==D*comb(2*n,n)
        power=125**n
        zk=1
        Ak=c*power
        for k in range(1,n+1):
            c,rem=divmod(c*(3*n+sign-3*(k-1))*(n-k+1),
                          3*k*(2*n-k+1))
            assert rem==0,(n,k,sign)
            zk*=-128
            power//=125
            Ak+=c*zk*power
        return Ak
    P,Q=5*ev(1),ev(-1)
    assert max(abs(P),abs(Q)).bit_length()<=216*n//25
    return P,Q,G.bit_length()
def cubic_root(C):
    k,x=1,1
    while k<C:
        k=min(C,2*k); mod=2**k
        x=(x-(x**3+3)*pow(3*x*x,-1,mod))%mod
        assert (x**3+3)%mod==0
    return x
old=None
for n in (5583,5584):
    P,Q,g=pair(n)
    C=14*n+7
    R=cubic_root(C)
    assert (P-R*Q)%(2**C)==0
    if old is not None: assert old[0]*Q!=P*old[1]
    old=P,Q
    print(n, "bits P/Q",abs(P).bit_length(),abs(Q).bit_length(),
          "G bits",g,"accuracy bits",C,flush=True)
