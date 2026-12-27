"""Exact checks for the coefficient transfer. Python 3 + SymPy."""
from itertools import product
from math import gcd, isqrt

import sympy as sp

Q = sp.Rational


def check(ok, *data):
    if not ok:
        raise AssertionError(data)


def equal(x, y):
    check(sp.simplify(x-y) == 0, x, y)


def coefficients():
    b, z, q, k = sp.symbols("b z q k", positive=True)
    # On the active branch z > 1/2, extended using convexity.
    general = (1-z)**2+b*(1+(2*z-1)**2)/2
    arg = (1+b)/(1+2*b)
    cost = b*(1+b)/(1+2*b)
    equal(general-cost, (1+2*b)*(z-arg)**2)
    squarefree = (1-z)**2/2+b*(1+(2*z-1)**2)/2
    arg2 = (1+2*b)/(1+4*b)
    cost2 = b*(1+2*b)/(1+4*b)
    equal(squarefree-cost2, (1+4*b)*(z-arg2)**2/2)

    # In (10), z is a deficit. The active branch is z < 1/2.
    charged = k*z**2+b*(1+(1-2*z)**2)/2
    opt = b*(k+b)/(k+2*b)
    equal(charged-opt, (k+2*b)*(z-b/(k+2*b))**2)
    opt_q = opt.subs(k, 1+q/4)
    equal(opt_q.diff(q).subs(q, 0), b**2/(4*(1+2*b)**2))
    for beta, ell, s, p, delta, square, simple in [
        (Q(3,8), Q(11,112), Q(11,14), Q(9,392), Q(59,392), Q(13,128), Q(9,784)),
        (Q(3,5), Q(8,55), Q(8,11), Q(9,242), Q(131,605), Q(37,245), Q(9,484))
    ]:
        equal(arg.subs(b, beta), s)
        equal(cost.subs(b, beta), 3*ell)
        equal((1-s)**2/2, p)
        equal(2*ell-2*p, delta)
        equal(opt_q.subs({b: beta, q: 1})/3, square)
        equal(opt_q.diff(q).subs({b: beta, q: 0}), simple)
        print(f"Exponent {1/beta}: ell={ell}, s={s}, P={p}, delta={delta}, "
              f"square bound={square}, log E_h/H >= {simple}")
    equal(cost2.subs(b, Q(3,5))/2, Q(33,170))
    equal(Q(33,170)-Q(59,1568), Q(20857,133280))
    check(Q(20857,133280) > Q(8,55) > Q(11,112))
    print("Fixed old delta: 20857/133280 > 8/55 > 11/112")


def endpoint():
    l, s, v = sp.symbols("l s v")
    for beta, weight, expected, slope in [
        (Q(3,8), Q(9,5)-9*sp.sqrt(39)/65, (72-9*sp.sqrt(39))/100, 3*sp.sqrt(39)/13-1),
        (Q(3,5), Q(45,16)-45*sp.sqrt(21)/112, (45-9*sp.sqrt(21))/16,
         75*sp.sqrt(21)/112-Q(43,16))
    ]:
        A, B, C = l*beta/3, 2-5*l/3, 1-l
        z = (4*A+B+C)/(8*A+B+C)
        base = A*(1+((2*s-1)**2+(s+v-1)**2)/2)+B*(1-s)**2/2+C*(1-v)**2/2
        gain = B*((1-v)**2-(1-s)**2)/8
        for form, derivative in [(base,(B-3*C)*(1-z)/4), (base+gain,-3*C*(1-z)/4)]:
            equal(form.subs({s:z, v:z}), 2*A*z)
            equal(form.diff(v).subs({s:z, v:z}), derivative)
            equal(form.diff(s).subs({s:z, v:z}), -derivative)
        for end in (Q(3,4), 1):
            check((B-3*C).subs(l,end) >= 0)
            check((2*(A+C)-B/2).subs(l,end) >= 0)
        check(Q(3,4) < weight < 1)
        check(z.subs(l,weight) > Q(1,2))
        equal((2*A*z).subs(l,weight), expected)
        equal(B.subs(l,weight), slope)
        print(f"Endpoint exponent {1/beta}: constant={expected}, log T factor={slope}")


def pointwise():
    # Integer scale: 2a=c and w2<a. If w2>=a the gain is immediate.
    D = 10
    total = 0
    for c in range(1, D+1):
        for f, g, h, j in product(range(D+1), repeat=4):
            if 2*j >= c or min(f, g, h)+j < c:
                continue
            check(f+g >= c and h+j >= c)
            for beta in (Q(3,8), Q(3,5)):
                for weight in (Q(3,4), 1):
                    A, B, C = weight*beta/3, 2-5*weight/3, 1-weight
                    check(B*j+A*(f+g+h+j-2*c)+C*(f+g-c) >= B*c/4)
            total += 1
    print("Omitted-count shortfalls checked at both weight endpoints:", total)


def pell():
    # Use theta0 = (2n+1)+2*sqrt(n(n+1)), any norm-one unit of this form.
    # A fundamental-unit assumption is unnecessary for these identities.
    tests = ramified = simple = 0
    for n in range(3, 301):
        D = n*(n+1)
        primes = [p for p, e in sp.factorint(D).items() if p >= 5 and e % 2]
        t0, t1 = 2, 4*n+2
        traces = [t0, t1]
        for r in range(2, 13):
            traces.append(t1*traces[-1]-traces[-2])
        for r in range(1, 13):
            left, right = (traces[r]-2)//4, (traces[r]+2)//4
            check(right-left == 1)
            if r % 2 == 0:
                check(4*right == traces[r//2]**2 and isqrt(right)**2 == right)
            for p in primes:
                check(pow(2*n+1, 2, p) == 1)
                check((traces[r]-2*pow(2*n+1, r, p)) % p == 0)
                ramified += 1
                if r % 2:
                    for Y, sign in ((left,1), (right,-1)):
                        if Y % p == 0 and Y % (p*p):
                            check(r % p and valuation(t1-2*sign, p) == 1)
                            simple += 1
            tests += 1
    print("Pell powers:", tests, "ramified residue tests:", ramified, "simple:", simple)


def valuation(n, p):
    check(n > 0)
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v


def stable(matrix, a, b, d):
    # Columns (a,0), (b,d) are an integral lattice in the p-power HNF test.
    for x, y in ((a, 0), (b, d)):
        u, v = matrix[0]*x+matrix[1]*y, matrix[2]*x+matrix[3]*y
        if v % d or (u-b*(v//d)) % a:
            return False
    return True


def local_lattices():
    # The split model at p includes the idempotent (1+x)/2, x=diag(1,-1).
    # At p=2, x alone would not force an integral splitting.
    total = stable_count = 0
    for p in (2, 3, 5):
        hnf = []
        for i in range(5):
            for j in range(5-i):
                a, d = p**i, p**j
                for b in range(a):
                    if gcd(gcd(a, b), d) == 1:
                        hnf.append((a,b,d))
        for i, j in product(range(4), repeat=2):
            r, s = 2*p**i, 2*p**j
            y = (1, r, s, -1)
            found = []
            for a, b, d in hnf:
                total += 1
                if stable((1,0,0,0), a,b,d) and stable(y, a,b,d):
                    check(b == 0)
                    found.append(valuation(d,p)-valuation(a,p))
            check(sorted(found) == list(range(-valuation(r,p), valuation(s,p)+1)))
            stable_count += len(found)
    print("Local lattice tests at 2,3,5:", total, "stable:", stable_count)


def cm_exponents():
    t = sp.Symbol("eta", positive=True)
    xi, theta = Q(2,3)+t, t/10
    equal(xi*(Q(3,2)-theta)-1-t/2, t*(Q(14,15)-t/10))
    equal((xi*(Q(1,2)+theta)).subs(t,0), Q(1,3))
    equal((1+2*xi*(Q(1,2)+theta)).subs(t,0), Q(5,3))
    print("Orbit count margin, norm exponent 1/3 and product exponent 5/3: OK")


if __name__ == "__main__":
    coefficients()
    endpoint()
    pointwise()
    pell()
    local_lattices()
    cm_exponents()
