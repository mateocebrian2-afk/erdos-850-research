"""Finite checks for the neighboring exponents, orders and endpoint. Python 3 standard library."""
from fractions import Fraction as Q
from functools import lru_cache
from math import gcd, isqrt, prod


def check(ok, *info):
    if not ok:
        raise AssertionError(info)


def pos(t):
    return max(0, t)


def rectangle(a, z):
    # The integral of min(a-u, z) on [0,a] by two decompositions.
    w = min(a, z)
    value = w*(a-w) + w*w/2
    check(value == (a*a-pos(a-z)**2)/2, a, z)
    return value


def symmetric(b, d, z):
    K = 1 + d/2
    a = b/(K+2*b)
    if a > z:
        a = (b-d*z/2)/(1+2*b)
    check(0 < a < Q(1,2))
    check(2*K*a - d*pos(a-z) - 2*b*(1-2*a) == 0)
    return (a*a + d*rectangle(a,z) + b*(1+(1-2*a)**2)/2)/3


def one_sided(b, q, z):
    K = 1 + 2*q
    a = b/(K+2*b)
    if a > z:
        a = (b-q*z/2)/(1+3*q/2+2*b)
    check(0 < a < Q(1,2))
    check(2*K*a - q*pos(a-z) - 2*b*(1-2*a) == 0)
    value = K*a*a - q*pos(a-z)**2/2 + b*(1+(1-2*a)**2)/2
    return a, value/(3+q), 2*(1+q)/(3+q)


def numerical_checks():
    rows = [
        (Q(3,8), Q(11,112), [(Q(5,6), Q(5,48)), (Q(19,22), Q(19,176))],
         [Q(265,392), Q(677,784), Q(103,98)]),
        (Q(3,5), Q(8,55), [(Q(7,9), Q(7,45)), (Q(13,16), Q(13,80))],
         [Q(125,121), Q(1613,1210), Q(988,605)]),
    ]
    tested = 0
    for b, c0, sym, joint in rows:
        s = (1+b)/(1+2*b)
        A = 1-s
        P = A*A/2
        I = (1+(2*s-1)**2)/2
        delta = 2*c0-2*P
        check(c0 == b*(1+b)/(3*(1+2*b)) == (2*P+b*I)/3)
        check(delta > P)
        for j, (xi, bound) in enumerate(sym, 1):
            d = Q(j)
            K = 1+d/2
            check(1-xi == b/(K+2*b))
            check(symmetric(b, d, 1-xi) == bound == b*(K+b)/(3*(K+2*b)))
        for L, coeff in enumerate(joint, 2):
            check(b*(2*I+Q(L, 2))-2*c0 == coeff)
            individual = b*(I+Q(L, 4))-delta-P/2
            check(coeff-2*individual == delta-P)
        print("b =", b, "| base =", c0, "| symmetric (xi, bound):",
              " ".join(f"({xi}, {val})" for xi, val in sym))
        print("  per order P/2 =", P/2, "| joint L = 2, 3, 4:", *joint)
        for j in range(41):
            z = Q(j, 40)
            for k in range(1, 21):
                check(symmetric(b, Q(k), z) >= c0)
                one_sided(b, Q(k, 20), z)
                tested += 2
    print("Stationary points in both branches on rational grids:", tested)
    # Here b = 3/5.
    row = one_sided(b, Q(1,300), Q(1,5))
    check(row == (Q(257,945), Q(88462,608175), Q(602,901)))
    check(row[1]-c0 == Q(2,6689925))
    print("xi = 4/5 | a, H coefficient, T coefficient:", *row, "| gain:", row[1]-c0)
    C = c0-2*P
    D = C-P
    mu2 = A*A-2*D
    check(D == Q(41,1210) and mu2 == 2*(2*A*A-c0) == Q(4,605))
    check(mu2/4 == Q(1,605) and A*A/4+(A*A-mu2)/4 == C/2)
    print("C-P =", D, "| mu_*^2 =", mu2, "| endpoint positive mass per shift =", mu2/4)
    for j in range(101):
        rho = A*Q(j,100)
        check(rectangle(A, A-rho)-D == (mu2-rho*rho)/2)
        for k in range(11):
            gap = (A-rho)*Q(k,10)
            check(rectangle(A-gap, A-rho-gap) == ((A-gap)**2-rho*rho)/2)
    print("Rectangle and truncated-count identities: OK")
    # Endpoint proof in README sections 5 and 6.
    check(A*A-D == Q(49,1210))
    rho2 = mu2/(A*A)
    check(rho2 == Q(4,45) < Q(4,13)**2 < Q(1,3)**2)
    # Hence 2*rho < 1-rho and 13*(1-rho)/9 > 1.
    print("Small-divisor cutoff shift squared =", A*A-D,
          "| rho^2 =", rho2, "| rho < 4/13: OK")


def divisors(n):
    return [d for d in range(1, n+1) if n%d == 0]


def quotient(poly, divisor):
    # Coefficients in ascending powers. Exact division by a monic polynomial.
    rem = list(poly)
    out = [0]*(len(rem)-len(divisor)+1)
    check(divisor[-1] == 1)
    for i in reversed(range(len(out))):
        c = rem[i+len(divisor)-1]
        out[i] = c
        for j, v in enumerate(divisor):
            rem[i+j] -= c*v
    check(not any(rem))
    return tuple(out)


@lru_cache(None)
def cyclo(d):
    poly = tuple([-1]+[0]*(d-1)+[1])
    for e in divisors(d)[:-1]:
        poly = quotient(poly, cyclo(e))
    phi = sum(gcd(k,d) == 1 for k in range(1,d+1))
    check(len(poly) == phi+1 and sum(map(abs,poly)) <= 2**phi)
    if d>1:
        check(poly == poly[::-1])
    return poly


def trace(t, r):
    # Tr(epsilon^r), for Tr(epsilon)=t and norm one.
    a,b = 2,t
    for _ in range(r):
        a,b = b,t*b-a
    return a


def factor(t, sign, d):
    # Work in Z[E]/(E^2-t E+1). A pair (a,b) represents a+b E.
    def mul(u,v):
        a,b = u
        c,f = v
        return (a*c-b*f, a*f+b*c+t*b*f)

    poly = cyclo(d)
    f = (0,0)
    for c in reversed(poly):
        a,b = mul(f, (0, sign))
        f = (a+c,b)
    val = mul(f,f)
    for _ in range(len(poly)-1):
        val = mul(val, (t,-1))
    a,b = val
    check(b == 0 and a>0, t, sign, d)
    if d == 1:
        check(a == t-2*sign)
    else:
        check(isqrt(a)**2 == a)
    return a


def valuation(n,p):
    check(n>0)
    e = 0
    while n%p == 0:
        n //= p
        e += 1
    return e


def residue_order(t, sign, p):
    # For p odd, an element of norm one reduces to 1 precisely when
    # its trace is 2 mod p. This also handles a repeated root (ramification).
    a,b = 2, (sign*t)%p
    for e in range(1, p+2):
        a,b = b, (sign*t*b-a)%p
        if a == 2:
            return e
    raise AssertionError((t, sign, p))


def cyclotomic_checks():
    primes = [p for p in range(5,102)
              if all(p%q for q in range(2,isqrt(p)+1))]
    total = comparisons = base = lifts = high = 0
    examples = set()
    for t in range(6,403,4):
        for sign in (-1,1):
            C = {d:factor(t,sign,d) for d in range(1,46,2)}
            degrees = {d:len(cyclo(d))-1 for d in C}
            orders = {p:residue_order(t,sign,p) for p in primes}
            for p,e in orders.items():
                leg = pow((t*t-4)%p, (p-1)//2, p)
                if leg == p-1:
                    leg = -1
                if leg == 0:
                    check(e in (1,2))
                else:
                    check((p-leg)%e == 0)
            for r in C:
                ds = divisors(r)
                tr = trace(t,r)
                Y4 = tr-2*sign
                check(Y4%4 == 0 and prod(C[d] for d in ds) == Y4)
                total += 1
                # Check that the real ratios in (4) are not one on this grid.
                for j,d in enumerate(ds):
                    for e in ds[:j]:
                        check(C[d]**degrees[e] != C[e]**degrees[d], t, sign, d, e)
                        comparisons += 1
                    for k in (-1,1):
                        check(C[d]**r != (tr+6*k)**degrees[d], t, sign, d, r, k)
                        comparisons += 1
                for p,e in orders.items():
                    heavy = []
                    for d in ds:
                        v = valuation(C[d], p)
                        # d is e times a nonnegative power of p.
                        check((v>0) == (d//p**valuation(d,p) == e), t, sign, d, p)
                        if v == 0:
                            continue
                        if d != e:
                            check(v == 2)
                            lifts += 1
                        else:
                            base += 1
                        if v>2:
                            heavy.append(d)
                            check(d == e)
                            if d>1:
                                check((t*t-4)%p != 0 and valuation(Y4,p)%2 == 0)
                                high += 1
                                examples.add((sign,d))
                    check(len(heavy)<=1)
    check(lifts and high and all(any(s==sg for s,d in examples) for sg in (-1,1)))
    print("Cyclotomic products, 6 <= t <= 402, t = 2 mod 4, odd 1 <= r <= 45:", total)
    print("Unequal ratios:", comparisons, "| order matches:", base, "| p-power lifts:", lifts)
    print("Nontrivial high-order occurrences, multiplicity > 2:", high,
          "| distinct (sign, order) pairs:", len(examples))
    print("All checks use auxiliary integer data. No analytic input or global match certified.")


if __name__ == "__main__":
    numerical_checks()
    cyclotomic_checks()

