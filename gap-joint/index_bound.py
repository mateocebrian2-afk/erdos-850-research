"""Exact interval proof for the lower Pell index. Python 3 standard library."""
from fractions import Fraction
from itertools import product
from math import prod

K = 16384  # common denominator for all boxes


def partitions(n, least=1):
    if n == 0:
        yield ()
    for i in range(least, n+1):
        for rest in partitions(n-i, i):
            yield (i,)+rest


def cost(t, l):
    return 2*t*l + max(0, t-l)**2


def excluded_pattern(m, limit):
    """Cover 0 <= a, m.a <= 1 by closed boxes with strict lower bounds."""
    num, den = limit.numerator, limit.denominator

    def enough(scaled):
        return scaled*den > num*K*K

    if len(m) >= 9:
        # Use the six smallest distinct primes.
        if 64 <= 9*limit:
            raise ValueError("insufficient bound for large support")
        return 0
    choices = sorted((prod(j+1 for j in d), d)
                     for d in product(*(range(v+1) for v in m)))
    choices.reverse()
    nodes = 0

    def prove(lo, hi):
        nonlocal nodes
        nodes += 1
        room = K - sum(v*l for v,l in zip(m,lo))
        if room < 0:
            return
        # Round the simplex constraint outwards.
        hi = [min(h, l+(room+v-1)//v) for h,l,v in zip(hi,lo,m)]
        if len(m) == 2 and m[0] == 1:
            # Prime power alone vs. its refinement by the extra prime.
            v = m[1]
            total = 0
            for j in range(v+1):
                t = max(0, K-(v-max(0,j-1))*hi[1])
                z = max(0, t-hi[0])
                l = j*lo[1]
                total += max(cost(t,l), cost(z,l)+cost(z,l+lo[0]))
            if enough(total):
                return

        for tau, d in choices:
            floor = max(K-sum(j*h for j,h in zip(d,hi)),
                        sum((v-j)*l for v,j,l in zip(m,d,lo)))
            if enough(tau*floor**2):
                return
            # One pair (T,L) per divisor e of the selected divisor d.
            terms = [(floor,0)]
            for a,v,j in zip(lo,m,d):
                if j:
                    terms = [(t+max(0,f-1)*a, l+((f+v-j)*a if f else 0))
                             for t,l in terms for f in range(j+1)]
            if enough(sum(cost(t,l) for t,l in terms)):
                return

        widths = [(h-l)*v if h-l>1 else 0 for l,h,v in zip(lo,hi,m)]
        if not any(widths):
            raise ArithmeticError(("unproved box", m, lo, hi))
        i = widths.index(max(widths))
        mid = (lo[i]+hi[i])//2
        upper, lower = hi.copy(), lo.copy()
        upper[i] = lower[i] = mid
        prove(lo,upper)
        prove(lower,hi)

    prove([0]*len(m), [K]*len(m))
    return nodes


if __name__ == "__main__":
    for n,b in [(10,Fraction(3,5)),(11,Fraction(3,8))]:
        A = b/(1+2*b)
        P = A*A/2
        ell = b*(1+b)/(3*(1+2*b))
        limit = (2*ell-2*P)/P
        print("b =", b, "| Omega tested =", n, "| delta/P =", limit)
        counts = [excluded_pattern(m,limit) for m in partitions(n)]
        print("  patterns", len(counts), "| direct", counts.count(0),
              "| box nodes", sum(counts), "| largest tree", max(counts))
        print("  all excluded, hence Omega <=", n-1, "| small divisor tau <=", int(limit-1))
