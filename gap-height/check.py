"""Run with Python 3 and SymPy. Exact algebra only, no floating-point tests."""
from functools import lru_cache
from itertools import permutations
from math import gcd
import sympy as sp

SHIFTS = (-1, 0, 1)


def check(test):
    if not test:
        raise ArithmeticError("consistency check failed")


def symbolic():
    n,m,a,b,R,X,Z = sp.symbols("n m a b R X Z")
    J = 1-R
    z = 2*n-J*m
    conic = (m-n)**2-R*(m+a)*(m+b)
    pn = X**2+R*(a+b)*X-R*J*a*b
    pm = X**2-4*R*a*b
    eq = [
        (n+a)**2-(m+a)*(z+a+R*b)-conic,
        pn.subs(X,z)-J*conic-n*((4-J)*n-2*J*m+2*R*(a+b)),
        pm.subs(X,z)-4*conic-m*(4*(2-J)*n+(J**2-4*J)*m+4*R*(a+b)),
        sp.discriminant(pn,X)-R*(R*(a-b)**2+4*a*b),
        sp.discriminant(pm,X)-16*R*a*b,
        pn.subs(X,-a-R*b)-J*a*a,
        pm.subs(X,-a-R*b)-(a-R*b)**2
    ]
    for item in eq:
        check(sp.expand(item) == 0)
    print("Symbolic identities, discriminants and constant terms:", len(eq))
    W = sp.symbols("W")
    count = 0
    for i,j,k in permutations(SHIFTS):
        d = abs(i-j)
        for pol in (pn,pm):
            q = ((d*Z)**2*pol.subs(X,X/Z-a-R*b)).subs(
                {a:i-k,b:j-k,R:W/(d*Z)})
            q = sp.Poly(sp.cancel(q), X, Z, W, domain=sp.ZZ)
            check(q.total_degree() == 2 and q.coeff_monomial(X**2) == d*d)
            count += 1
    print("Integral polynomial expansions across ordered shifts:", count)


@lru_cache(None)
def radical(n):
    return int(sp.prod(sp.factorint(n).keys()))


def local():
    # The algebraic identities hold without requiring a three-position match.
    # Test the radical inequality only where its needed support conditions hold.
    cases = same = matched_pairs = 0
    for N in range(3, 85):
        for M in range(N+1, 140):
            X = {h:N+h for h in SHIFTS}
            Y = {h:M+h for h in SHIFTS}
            g = {h:gcd(X[h],Y[h]) for h in SHIFTS}
            F = {h:Y[h]//gcd(Y[h],X[h]**2) for h in SHIFTS}
            c = {h:g[h]//gcd(g[h],Y[h]//g[h]) for h in SHIFTS}
            delta = M-N
            Gprod = g[-1]*g[0]*g[1]
            check(2*delta % Gprod == 0)
            T = 2*delta//Gprod
            for i,j,k in permutations(SHIFTS):
                a,b,d = i-k,j-k,abs(i-j)
                Z = F[i]*F[j]
                H = d*Z
                W,rem = divmod(H*delta**2,Y[i]*Y[j])
                check(rem == 0 and 0 < W < H)
                check(d*T*T*g[k]**2*c[i]*c[j] == 4*W)
                A,B = (Z*X[h]**2//Y[h] for h in (i,j))
                check(A == F[j]*c[i]*(X[i]//g[i])**2)
                check(abs(B-A) == H-W)
                zscaled = d*A-H*a-W*b
                check(zscaled == H*2*X[k]-(H-W)*Y[k])
                Qn = zscaled**2+W*(a+b)*zscaled-W*(H-W)*a*b
                Qm = zscaled**2-4*W*H*a*b
                check(Qn % X[k] == Qm % Y[k] == 0)
                if radical(X[k]) == radical(Y[k]):
                    check(radical(X[k]*Y[k]) == radical(g[k]))
                    same += 1
                if all(radical(X[h]) == radical(Y[h]) for h in (i,j)):
                    G = gcd(A,B)
                    rho = radical((A//G)*(B//G)*(abs(A-B)//G))
                    check(rho*T**2*g[k]**2 <= 8*Z**2*radical(Z))
                    matched_pairs += 1
                cases += 1
    print("Ordered common-difference and divisibility tests:", cases)
    print("Single-position support checks:", same)
    print("Two-position support checks of the radical bound:", matched_pairs)
    check(matched_pairs > 0)


def optimize():
    s,u = sp.symbols("s u", real=True)
    lo = sp.integrate(1-u,(u,0,1))
    hi = sp.integrate(2*(s-u),(u,0,2*s-1))+sp.integrate(1-u,(u,2*s-1,1))
    check(lo == sp.Rational(1,2))
    check(sp.expand(hi-lo-(2*s-1)**2/2) == 0)
    f = 3*hi/8+(1-s)**2
    s0 = sp.Rational(11,14)
    check(sp.expand(f-sp.Rational(33,112)-7*(s-s0)**2/4) == 0)
    check((3*lo/8+sp.Rational(1,4)) == sp.Rational(7,16))
    check((1-s0)**2/2 == sp.Rational(9,392))
    print("Minimum on [1/2,1]:", f.subs(s,s0), "at", s0)
    print("Coefficient for log Z:", f.subs(s,s0)/3)


if __name__ == "__main__":
    symbolic()
    local()
    optimize()
    print("All finite checks passed.")
