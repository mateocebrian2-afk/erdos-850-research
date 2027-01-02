#!/usr/bin/env python3
"""Independent integer checks. No inputs to the Lean proofs."""
from math import gcd, isqrt


def lift(base, coeff, target, p, initial, depth):
    """Solve coeff * base**t == target by adjoining one digit of t."""
    t, step, mod = 0, 1, p**initial
    assert (coeff-target) % mod == 0
    assert (base-1) % mod == 0 and (base-1) % (mod*p) != 0
    while mod < p**depth:
        mod *= p
        a = coeff * pow(base, t, mod) % mod
        r = pow(base, step, mod)
        digits = [i for i in range(p) if (a*pow(r, i, mod)-target) % mod == 0]
        assert len(digits) == 1
        t += step*digits[0]
        step *= p
    return t, step


def crt(*conditions):
    value, period = 0, 1
    for target, modulus in conditions:
        j = (target-value)*pow(period, -1, modulus) % modulus
        value += period*j
        period *= modulus
    return value+period


def sample(level):
    depth = max(10, 3*level+2)
    neutral = (0, 105**depth)
    k = 180*crt(neutral, (21, 23), lift(2**180, 56, 1, 11, 1, depth),
                lift(2**180, 56, -1, 19, 1, depth))
    e = 6*crt(neutral, lift(11**6, 55, -1, 2, 3, depth),
              lift(11**6, 55, -2, 19, 1, depth))
    f = 30*crt(neutral, lift(19**30, 57, 1, 2, 3, depth),
               lift(19**30, 57, 2, 11, 1, depth))
    M = (55*56*57)**level
    # Compute u only modulo R, retaining the noninvertible factor 3135.
    R = M*512*47*13*11**2*19**2
    u, rem = divmod(pow(2, k, 3135*R)-1, 3135)
    assert rem == 0 and u % 512 == 65 and u % 13 == 0
    A, B, C = 3192*u+1, 3135*u+1, 3080*u+1
    assert A % M == pow(11, e, M) and C % M == pow(19, f, M)
    assert B % M == pow(2, k, M)
    assert A+C == 2*(B+u) and A*C == B**2+u*(B+1)
    assert A % 47 == 0 and A % 11**level == 0 and C % 19**level == 0
    assert (A-u*56-1) % 64 == (C+u*56-1) % 64 == 0
    assert A % 16 == C % 16 == 9
    for p in (11, 19):
        assert (2*u+1) % p == 0 and (2*u+1) % (p*p) != 0
        assert (B-1) % p == 0 and (B-1) % (p*p) != 0
        assert ((2+u)*B+u-1) % (p*p) == 0
    assert pow(11, e, 13) != 1 and pow(19, f, 13) != 1
    print(f'level {level:3d}    bit lengths of k,e,f = {k.bit_length()}, {e.bit_length()}, {f.bit_length()}')


def check_join():
    total = hit = missed = boundary = 0
    for d in range(1, 10):
        for u in range(1, 12):
            for H in range(1, 21):
                n = d+u*H
                if gcd(n, d) != 1:
                    continue
                for L in range(1, 17):
                    for z in range(1, 51):
                        Q = L+u*(n+d)*z
                        if gcd(n, Q) != 1:
                            continue
                        total += 1
                        a, b = gcd(n, d*Q-u), gcd(Q, n*n*z-1)
                        err = d*d*z-L*H-1
                        assert a*b == gcd(n*Q, err)
                        enough = a*b >= d*d*z and a*b > L*H
                        assert enough == (err == 0)
                        assert (err == 0) == (a == n and b == Q)
                        hit += enough
                        missed += a*b > 1 and not enough
                        boundary += a*b == L*H and err != 0
    print(f'coprime reconstruction tests {total}, exact {hit}, partial nontrivial failures {missed}')
    print(f'equality at the strict LH boundary with nonzero error {boundary}')


def check_progression():
    # Trial division for the members used here.
    count = 0
    for j in range(1000):
        p, u, m = 60521+146432*j, 332865+805376*j, 5201+12584*j
        if any(p % r == 0 for r in range(2, isqrt(p)+1)):
            continue
        if any(m % (r*r) == 0 for r in range(2, isqrt(m)+1)):
            continue
        D = u-1
        assert D == 64*m and 2*u+1 == 11*p and u % 13 == 0
        assert u % 512 == 65 and m % 8 == 1 and p % 16 == 9
        assert pow(D, 10, 121) == 23
        # The old reverse test can use D**40.
        t = pow(D, 40, 121*u)
        assert t % (11*u) == 1 and t % 121 != 1
        assert ((2+u)*t+u-1) % 121 == 0
        # Lift the same prime to depth 32, then realize the root on D.
        root = 1
        for n in range(2, 33):
            root = (root+3*(root**2+u*(root+1))) % (11**n)
            assert (root**2+u*(root+1)) % (11**n) == 0
        i, step = lift(D**10, 1, root, 11, 1, 32)
        assert pow(D, 10*(i+step), 11**32) == root
        assert pow(D, 10*(i+step), u) == 1
        if count == 0:
            print(f'first subprogression example p={p}, u={u}, m={m}, D**40 mod 121={t%121}')
        count += 1
    print(f'subprogression cases with prime p and squarefree m for 0 <= j < 1000: {count}')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O')
    for level in (1, 2, 3, 6, 12, 24, 48, 96):
        sample(level)
    for i in range(12):
        for j in range(12):
            w = 11**i*19**j
            assert w % 13 != 1 or w % 16 == 1
    print('all 144 mixed exponent classes checked')
    check_join()
    check_progression()
    print('PASS')

