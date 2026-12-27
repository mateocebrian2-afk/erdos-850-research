"""Exact finite checks for the four notes. Python 3 and SymPy."""
from fractions import Fraction as F
from math import gcd, isqrt, prod
import sympy as sp


def check(ok, *data):
    if not ok:
        raise AssertionError(data)


def cost(K, b):
    return b*(K+b)/(K+2*b)


def constants():
    v, K, b, t = sp.symbols("v K b t", positive=True)
    opt = (K+b)/(K+2*b)
    f = K*(1-v)**2+b*(1+(2*v-1)**2)/2
    check(sp.cancel(f-cost(K,b)-(K+2*b)*(v-opt)**2) == 0)
    check(sp.expand(sp.integrate(1-t, (t,v,1))-(1-v)**2/2) == 0)
    check(sp.expand(sp.integrate(2*v-2*t, (t,0,2*v-1))
                    +sp.integrate(1-t, (t,2*v-1,1))-(1+(2*v-1)**2)/2) == 0)
    for b, tab, third, tails in [
        (F(3,8), [F(11,112), F(5,48), F(19,176), F(13,128)],
         [F(9,784), F(27,784), F(25,392)], [F(331,1568), F(349,1568)]),
        (F(3,5), [F(8,55), F(7,45), F(13,80), F(37,245)],
         [F(9,484), F(27,484), F(217,2420)], [F(149,484), F(79,242)])]:
        c = cost(1,b)/3
        def bound(d, xi):
            return min(cost(1+d/2,b)/3, c+d*(1-xi)**2/6)
        both = [c, bound(F(1),F(3,4)), bound(F(2),F(2,3)), bound(F(1,2),F(8,11))]
        check(both == tab, both)
        s = (1+b)/(1+2*b)
        P = (1-s)**2/2
        C = c-2*P
        L = 3*b*(1+(2*s-1)**2)/4-P-(c+C)+P/2
        check([L,L+P/2] == tails)
        check([P/2, 3*P/2, c-3*P/2] == third)
        print("b =", b, "| base, d=1, d=2, individual d=1:", *both)
        print("  third:", *third, "| opposite doubled radical:", *tails)
    check(2*(C-P) == F(41,605) and 2*P-C == F(2,605))
    check(F(41,605)<(1-s)**2)
    q = F(1,80)
    first = cost(1+2*q,b)/(3+q)
    second = (cost(1+3*q/2,b)+q*(1-s)**2/2)/(3+q)
    check(first == F(3120,21449) and second == F(3011739,20704310) and second>first)
    check(first-c == F(8,1179695))
    check(2*(1+q)/(3+q) == F(162,241))
    print("One-sided cases:", first, second, "| gain:", first-c)
    # Homogeneous inequality in (12a), after scaling z0-2*pi to 1.
    count = 0
    for b in (F(3,8), F(3,5)):
        for d in range(1,13):
            for i in range(101):
                f = F(i,50)
                check((2+b)*max(0,1-2*f)+d*f >= min(F(d,2),2+b))
                count += 1
    print("Mixed count inequality on rational grid:", count)


def valuations():
    for r in range(1,151):
        for w in range(1,151):
            g = min(r,w)
            c, f = max(0,2*g-w), max(0,w-2*r)
            check(w+c == 2*g+f and min(w,2*r) == 2*g-c)
            check((c+f == 0) == (w == 2*r))
            if r>w:
                check(c == w)
            else:
                check(c+f == abs(w-2*r))
                if w-2*r not in (0,1):
                    check(c >= 1 or f >= 2)
                for d in range(1,7):
                    if abs(w-2*r)>d:
                        check(max(0,c-1)+max(0,f-1)>=d)
            check(w <= (2+abs(w-2*r))*g)
    print("Valuation pairs 1 <= r,w <= 150: 22500 OK")


def identities():
    count = 0
    for N in range(3,101):
        for M in range(N+1,151):
            x = [N-1,N,N+1]
            y = [M-1,M,M+1]
            delta = M-N
            g = [gcd(l,r) for l,r in zip(x,y)]
            c = [u//gcd(u,r//u) for u,r in zip(g,y)]
            f = [r//gcd(r,l*l) for l,r in zip(x,y)]
            T,rem = divmod(2*delta,prod(g))
            check(rem == 0)
            for i,j,k in ((0,1,2),(1,2,0)):
                Z = f[i]*f[j]
                R = F(delta**2, y[i]*y[j])
                W = R.numerator
                check(Z == R.denominator and 4*W == T*T*g[k]**2*c[i]*c[j])
                U,V = [Z*x[h]**2//y[h] for h in (i,j)]
                check(gcd(U,V) == 1 and V-U == Z-W)
                check(U-W == V-Z == (Z+W)*y[i]-2*Z*delta)
                check(U+Z == V+W == (Z+W)*y[j]-2*Z*delta)
                count += 1
    print("Consecutive pairs, both local targets and T integrality:", count)


def valuation(n,p):
    check(n>0)
    e = 0
    while n%p == 0:
        n //= p
        e += 1
    return e


def trace(r,t):
    a,b = 2,t
    for _ in range(r):
        a,b = b,t*b-a
    return a


def fundamental(t):
    for r in range(2,t.bit_length()+1):
        if trace(r,3)>t:
            break
        lo,hi = 3,isqrt(t+2)+1
        while lo<=hi:
            mid = (lo+hi)//2
            val = trace(r,mid)
            if val == t:
                return False
            if val<t:
                lo = mid+1
            else:
                hi = mid-1
    return True


def local():
    data = [(3,-1,1,2),(5,0,2,4),(7,1,3,1),(11,1,1,4),
            (13,0,4,1),(17,-1,4,1),(19,1,1,1)]
    N = 361132225521534938800367341225
    gap = 4*prod(p**min(r,w) for p,h,r,w in data)
    M = N+gap
    check(gap == 96996900)
    check(prod(gcd(N+h,M+h) for h in (-1,0,1)) == 2*gap)
    for p,h,r,w in data:
        check(valuation(N+h,p)==r and valuation(M+h,p)==w)
        for t in (-1,0,1):
            if t!=h:
                check((N+t)*(M+t)%p != 0)
    check(N%23 == 0 and M%23 != 0)
    for a in (N,M):
        for h,d in ((-1,1),(0,1),(-1,2)):
            t = 4*(a+h)//d+2
            check(fundamental(t))
            check(all(isqrt(u)**2 != u for u in (t-2,t+2)))
    print("Finite local example:", N, M, "T = 1, all six indices 1, unmatched at 23")


if __name__ == "__main__":
    constants()
    valuations()
    identities()
    local()
    print("Finite checks only. No analytic estimate or global match certified.")
