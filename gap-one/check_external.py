"""Finite checks for EXTERNAL.md. Python 3 standard library."""
from fractions import Fraction as F
from math import gcd, prod


def check(ok, *data):
    if not ok:
        raise ArithmeticError(data)


def primes(n):
    p = 2
    while p*p <= n:
        if n % p == 0:
            yield p
            while n % p == 0:
                n //= p
        p += 1
    if n > 1:
        yield n


def phi(s):
    return (1-s)**2/2 + F(9,32)*(1 + max(0, 2*s-1)**2)


def main():
    s = F(17,26)
    check(s-1 + F(9,8)*(2*s-1) == 0)
    check(phi(s) == F(153,416))
    v = phi(F(11,14))
    q = v-F(11,112)
    check(v == F(621,1568) and q == F(467,1568))
    print("minimum", phi(s), "at", s, "| Phi(11/14)", v, "| Q_0", q)

    pairs = identities = residues = disjoint = exceptions = 0
    L = 21
    shifts = list(range(-L,-1)) + list(range(2,L+1))
    for N in range(3,53):
        # Every lower prime recurs at the same upper shift. Extra upper
        # primes are allowed here. No solution to #850 is assumed.
        base = prod(primes(N*(N-1)*(N+1)))
        for delta in [base, 2*base, 3*base, 5*base, 7*base]:
            M = N+delta
            G = {h:gcd(N+h, M+h) for h in (-1,0,1)}
            check(2*delta % prod(G.values()) == 0)
            T = 2*delta // prod(G.values())
            for i,j,k in [(-1,0,1), (0,1,-1)]:
                pairs += 1
                S = i+j-2*k
                n,m,g = N+k,M+k,G[k]
                Z = prod((M+h)//gcd((N+h)**2, M+h) for h in (i,j))
                C = prod(G[h]//gcd(G[h], (M+h)//G[h]) for h in (i,j))
                B,W = 4*Z,T*T*g*g*C
                check(B*delta**2 == W*(M+i)*(M+j))
                check(W%4 == 0 and gcd(Z,W//4) == 1)
                A = prod((N+h)//G[h] for h in (i,j))
                check(Z*C*A*A*(M+i)*(M+j) == Z*Z*(N+i)**2*(N+j)**2)
                used = set()
                bad = 0
                for t in shifts:
                    D = 2*A+t*T*g
                    if t == S:
                        check(D*G[i]*G[j] == 2*(n*n+S*m+2))
                    check(4*Z*C*A*A-t*t*Z*W == Z*C*D*(D-2*t*T*g))
                    J = g*T*C*D
                    check(J == (B-W)*m-(B+W)*n+(t-S)*W)
                    z = J-(t-S)*W
                    check((B*z*z-2*W*(B+W)**2) % m == 0)
                    check((z*z-S*W*z-2*W*(B-W)) % n == 0)
                    z0 = -(t-S)*W
                    check(B*z0*z0-2*W*(B+W)**2 == W*((t-S)**2*W*B-2*(B+W)**2))
                    check(z0*z0-S*W*z0-2*W*(B-W) == W*((t*t-S*t+2)*W-2*B))
                    if (t-S)**2*W*B == 2*(B+W)**2 or (t*t-S*t+2)*W == 2*B:
                        bad += 1
                    for h in (i,j):
                        check((J-(t+2*(h-k)-S)*W) % G[h] == 0)
                        residues += 1
                    identities += 1
                    if not D:
                        continue
                    E = {p for p in primes(abs(D)) if 6*T*g*C*t*(t*t-1) % p}
                    check(gcd(prod(E), base) == 1)
                    if t == S:
                        # Omit extra upper primes in m for this further check.
                        check(gcd(prod(p for p in E if m % p), B*B-W*W) == 1)
                    if t > 0:
                        big = {p for p in E if p>L+1}
                        check(not (big & used))
                        used.update(big)
                        disjoint += len(big)
                check(bad <= 4)
                exceptions += bad
    print("auxiliary pairs", pairs, "| shifted identities", identities,
          "| congruences at matched divisors", residues)
    print("large prime occurrences disjoint within each pair", disjoint,
          "| exceptional shifts", exceptions)
    print("Finite arithmetic tests only. No analytic estimate or global match certified.")


if __name__ == "__main__":
    main()
