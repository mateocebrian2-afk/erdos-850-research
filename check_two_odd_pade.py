"""Small exact checks for Section 5 of TWO_ODD_POWERS.md. No dependencies."""
from fractions import Fraction as F
from math import comb

if not __debug__:
    raise RuntimeError("Enable assertions")

def product(a,b):
    c = [0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[i+j] += x*y
    return c

def binom_scaled(m,j):
    # (-4)^j binom(m-1/2,j)
    c = 1
    for i in range(j):
        c, rem = divmod(c*(-2)*(2*m-1-2*i),i+1)
        assert not rem
    return c

def pair(m,n):
    L = m+n
    # Compute in X = z/4. The coefficients of sqrt(1-4X) are integers.
    b = [binom_scaled(m,j)*comb(L-j,m) for j in range(n+1)]
    f = [1]+[-2*(comb(2*i,i)//(i+1)) for i in range(L)]
    a = product(b,f)
    assert all(x==0 for x in a[m+1:L+1])
    a = a[:m+1]
    assert a[m]==binom_scaled(n+1,m)!=0 and b[-1]
    for poly in (a,b):
        for i,x in enumerate(poly):
            assert abs(x)<=4**i*2**(L+m)
    return a,b

for L in range(18,161):
    n = L//4
    m = L-n
    a,b = pair(m,n)
    c,d = pair(m-1,n+1)
    det = product(a,d)
    for i,x in enumerate(product(c,b)):
        det[i]-=x
    assert len(det)==L+2 and det[-1]!=0 and not any(det[:-1])
    gap = L+1-max(m,n+2+F(L+1,2))
    assert 4*m+L+2 < 26*gap
print("Adjacent approximants, coefficients, determinants and margins checked for 18 <= L <= 160.")

# Separate check using roots modulo prime powers, including primes dividing
# the constant term of one or both denominators.
for q,r in [(3,1),(3,2),(5,1),(7,2),(11,1)]:
    Q = q**r
    for L in range(18,41):
        n = L//4
        mod = Q**(L+1)
        # Lift the root 1 of 2s^2-2+Q by Newton iteration.
        s = 1
        for _ in range((L+1).bit_length()):
            s = (s-(2*s*s-2+Q)*pow(4*s,-1,mod))%mod
        assert (2*s*s-2+Q)%mod==0 and s%q==1
        for j in [n,n+1]:
            a,b = pair(L-j,j)
            def value(poly):
                return sum(x*Q**i*8**(L-j-i) for i,x in enumerate(poly))
            assert (value(a)-s*value(b))%mod==0
print("Both linear forms checked at 115 lifted roots.")
