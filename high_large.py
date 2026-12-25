"""Enumerate the positive-T cases of HIGH_POWERS.md. Python 3.8+."""
from math import isqrt


def primes(limit):
    possible = bytearray([1])*(limit+1)
    for i in range(2, isqrt(limit)+1):
        if possible[i]:
            possible[i*i::i] = bytes((limit-i*i)//i+1)
    return [i for i in range(2, limit+1) if possible[i]]


def divisors(n, table):
    values = [1]
    for p in table:
        if p*p > n:
            break
        if n % p == 0:
            previous = values[:]
            power = 1
            while n % p == 0:
                n //= p
                power *= p
                values.extend(d*power for d in previous)
    if n > 1:
        values += [d*n for d in values]
    return values


def run():
    table = primes(2_000_000)
    counts = [0]*5
    for h in (1, 2):
        for gamma in (-h, h):
            for t in range(1, 14):
                bound = 7 + 12*h**10//(t*t)
                for V in range(-bound, bound+1):
                    if not V:
                        continue
                    counts[0] += 1
                    C = t**8 + gamma*V**3
                    if C == 0:
                        counts[1] += 1
                        C = 3*h*h*V*gamma*t**4
                    if not 0 < abs(C) < 2_000_000**2:
                        raise ArithmeticError("sieve size")
                    for E in divisors(abs(C), table):
                        counts[2] += 1
                        A = h*h*E
                        Z, rem = divmod(V + gamma*A*A, t)
                        if rem:
                            continue
                        N, rem = divmod(A*t*t-Z*Z, V)
                        if rem or N <= 1000 or 3*N <= E**4:
                            continue
                        counts[3] += 1
                        L, rem = divmod(Z+N*t, A)
                        if rem or L <= 0:
                            continue
                        Q, rem = divmod(t+N*L, A)
                        if rem or Q <= 2**20 or Q % E**6:
                            continue
                        counts[4] += 1
                        if Q*t != L**2-gamma*N:
                            raise ArithmeticError("invariant")
                        print("row",h,gamma,t,V,E,N,L,Q)
    print("tuples zero_constant divisors N_pass Q_pass")
    print(*counts)
    if counts[-1]:
        raise ArithmeticError("large survivor")


if __name__ == "__main__":
    run()
