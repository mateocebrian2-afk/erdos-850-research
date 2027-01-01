"""Cross-check the exact finite interval and the two CRT classes by trial division."""
from math import prod

C = 7_573_500
X0, Y0 = 2**27, 2**54
U = C*36
B, A = 27, 3**16
M = 2**16


def support(k):
    """Distinct prime divisors by exact trial division."""
    p = 2
    while p*p <= k:
        if k % p == 0:
            yield p
            while k % p == 0:
                k //= p
        p = 3 if p == 2 else p+2
    if k > 1:
        yield k


def smooth(primes, limit):
    """All positive integers up to limit with prime support in primes."""
    if not primes:
        if limit:
            yield 1
        return
    p, tail = primes[0], primes[1:]
    power = 1
    while power <= limit:
        for rest in smooth(tail, limit // power):
            yield power * rest
        power *= p


def check():
    count = pairs = 0
    assert (U**2-1)//(M*A) == 26349
    for sign in (-1, 1):
        residue = (sign*pow(A, -1, M)) % M
        print(f"Y = {sign} mod {M}, k = {residue} mod {M}")
        assert residue in (47297, 18239)
        for k in range(residue, (U**2-1)//A+1, M):
            Y = A*k
            if Y < Y0:
                continue
            assert (Y-sign) % M == 0
            count += 1
            ps = list(support(k))[::-1]
            r = prod(ps)
            for z in smooth(ps, C*6**3//(r*B)):
                X = B*r*z
                if X+1 < X0:
                    continue
                pairs += 1
                for d in (-1, 1):
                    if 6*(X+d)**5 % (Y+d) == 0:
                        raise ValueError((X, Y, d))
    print(f"PASS. Centers {count}, cofactor pairs {pairs}, tests {2*pairs}, survivors 0.")


if __name__ == "__main__":
    check()
