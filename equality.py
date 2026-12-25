"""Check 4a=15v. Requires SymPy for exact polynomial roots."""
from math import gcd, isqrt
from functools import lru_cache
from sympy import Poly, symbols, ZZ
from quarter_change import primes, test
x = symbols("x")


@lru_cache(maxsize=None)
def square_starts(d,h,c,r):
    squares={k*k % r for k in range(r)}
    return [n for n in range(r) if
            (n*n*d**8 + 4*h*h*(h*h*d**7+c*n))%r in squares]


def admissible(D,h,c,end):
    # Sieve h^2 times the discriminant before any exact square tests.
    step = 1
    residues = [0]
    for r in (64,9,5,7,11):
        choices = square_starts(D%r,h,c,r)
        inv = pow(step,-1,r)
        residues = [x+step*(((y-x)*inv)%r) for x in residues for y in choices]
        step *= r
        if step >= end:
            break
    for start in residues:
        yield from range(start or step,end+1,step)


def small():
    pairs = roots = 0
    for p in primes():
        if p > 16384:
            break
        D = p
        while D <= 16384:
            pairs += 1
            M, Q = D**3, D**4
            for h in (1,2):
                end = 14*D if D > 32 else 8*M*Q//(Q-2)
                for c in (-1,1):
                    for N in admissible(D,h,c,end):
                        gap, rem = divmod(Q*N,h)
                        if rem or N%p==0:
                            continue
                        val=gap*gap+4*(h*h*D**7+c*N)
                        root=isqrt(val)
                        if root*root==val and root>gap:
                            roots += 1
                            test(p,D,M,h,N,c,(root-gap)//2,gap)
            D *= p
    print("small prime powers, positive roots:", pairs,roots,flush=True)


def coefficients(h,c,N,d):
    # (D^3*w+h*c*N^3)*A^2 = (h^7*D^3+w)^2 * h.
    # Substitute w=(h^15*D-d)/N^4 and multiply by N^8.
    L = h**15
    return [
        4*h**9*c*N**11 - h*d*d,
        4*h**5*c*N**13 + 2*h*L*d,
        h*c*N**15 - h*L*L,
        -2*h**8*d*N**4,
        2*h**8*L*N**4 - 4*h**4*d*N**6,
        4*h**4*L*N**6 - d*N**8
    ]


@lru_cache(maxsize=None)
def allowed(h,c,n,m):
    out=set()
    for d in range(m):
        a,b,j,f,g,k=coefficients(h,c,n,d)
        for t in range(m):
            if (((((k*t+g)*t+f)*t+j)*t+b)*t+a)%m==0:
                out.add(d)
                break
    return out


def sieve(h,c,N,d):
    for m in (3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59):
        if d%m not in allowed(h,c,N%m,m):
            return False
    return True


def large():
    total = left = roots = 0
    for N in range(1,2048):
        D0 = max(16385,(N**4+65535)//65536)
        for h in (1,2):
            # Radius rounded up term by term.
            center = 4*h**19//N**2
            rad = 20*h**23//(D0*N**4) + 3*N**7//D0**3 + 2**33//(D0**3*N**8) + 3
            for c in (-1,1):
                for d in range(center-rad,center+rad+2):
                    if d==0:continue
                    total += 1
                    if not sieve(h,c,N,d):continue
                    left += 1
                    poly=Poly.from_list(coefficients(h,c,N,d)[::-1],x,domain=ZZ)
                    for D in poly.ground_roots():
                        if D<D0 or D%1 or gcd(N,D)>1:continue
                        roots+=1
                        print("candidate",h,c,N,d,D)
    print("large delta tests, after sieve, large candidate roots:",total,left,roots)
    assert not roots


if __name__=="__main__":
    small()
    large()
