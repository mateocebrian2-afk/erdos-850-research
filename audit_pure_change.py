"""Audit the prime-power refinement by locating the smaller factor."""
from math import isqrt
from audit_cubic_change import primes_of


def cases():
    for p in range(2, 2**18 + 1):
        if any(p % u == 0 for u in range(2, isqrt(p) + 1)):
            continue
        Q = 1
        for v in range(1, 112):
            Q *= p
            if Q > 2**111:
                break
            M = p**((2*v-1)//3)
            while M > 1 and Q*Q <= (2**18)*M**3:
                if M <= 2**68 and Q <= 144*M*M:
                    yield p, M, Q
                M //= p


def check():
    params = roots = pairs = matches = 0
    for p, M, Q in cases():
        params += 1
        for h in (1, 2):
            cap = 16*M
            if Q > 32*M:
                cap = isqrt(192*M*M // Q)
                if 4*cap**3 < M:
                    cap = min(cap, 16)
            for N in range(1, cap+1):
                gap, rem = divmod(Q*N, h)
                if rem:
                    continue
                for sign in (-1, 1):
                    target = h*h*M*Q + sign*N
                    if target <= 0:
                        continue
                    # Locate the unique possible factor by integer iteration.
                    a = min(target // gap, isqrt(target))
                    while a*(a+gap) > target:
                        a = (a*a+target) // (2*a+gap)
                    if a == 0 or a*(a+gap) != target:
                        continue
                    roots += 1
                    for m, K in ((a, a+gap), (a+gap, a)):
                        if m % p == 0 or K*Q % h:
                            continue
                        delta = sign*h if K > m else -sign*h
                        X = m*Q
                        Y = X*M*Q**3
                        u, rem = divmod(Y-delta, X-delta)
                        if rem:
                            raise ArithmeticError("identity failed")
                        # Check divisibility of a sufficiently high power by u.
                        if pow(X-delta, u.bit_length(), u):
                            continue
                        pairs += 1
                        print("two supports (Xj,Yj,Xi,Yi):", X, Y, X-delta, Y-delta)
                        for j in range(3):
                            if not 0 <= j-delta <= 2 or X <= j:
                                continue
                            z = 3-3*j+delta
                            if primes_of(X+z) == primes_of(Y+z):
                                matches += 1
    print("parameters, roots, two supports, three supports:", params, roots, pairs, matches)
    if matches:
        raise ArithmeticError("unexpected match")


if __name__ == "__main__":
    check()
