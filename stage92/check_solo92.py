#!/usr/bin/env python3
"""Independent verification of the cofactor search in Solo92.lean."""

from math import prod

C = 7_573_500
EXPECTED = {4: 308_789, 5: 29_666, 6: 2_342, 7: 144, 8: 0}


def prime_supports(limit):
    """Sieve the distinct prime divisors of each positive k up to limit."""
    supports = [[] for _ in range(limit + 1)]
    for p in range(2, limit + 1):
        if not supports[p]:
            for multiple in range(p, limit + 1, p):
                supports[multiple].append(p)
    return supports


def smooth(primes, bound):
    """Yield every positive integer up to bound supported on these primes."""
    if not primes:
        if bound >= 1:
            yield 1
        return
    p, rest = primes[0], primes[1:]
    power = 1
    while power <= bound:
        for n in smooth(rest, bound // power):
            yield power * n
        power *= p


def check_excess(e, supports):
    # For X = e^4 m and Y = e^21 k, require X+1 >= 2^27 and Y+1 >= 2^54.
    m_min = 1 + (2**27 - 2) // e**4
    m_max = C // e
    k_min = 1 + (2**54 - 2) // e**21
    k_max = C**2 // e**15
    pairs = 0

    for k in range(k_min, k_max + 1):
        y = e**21 * k
        primes = supports[k]
        # Include each prime once, then allow any additional multiplicities.
        radical = prod(primes)
        for z in smooth(primes[::-1], m_max // radical):
            m = radical * z
            if m < m_min:
                continue
            x = e**4 * m
            pairs += 1
            for sign in (-1, 1):
                if e * (x + sign) ** 5 % (y + sign) == 0:
                    raise ArithmeticError(
                        f"Surviving neighbor for e={e}, k={k}, m={m}, sign={sign}"
                    )

    if pairs != EXPECTED[e]:
        raise ArithmeticError(f"Expected {EXPECTED[e]} pairs for e={e}, got {pairs}")
    print(
        f"e={e}  k={k_min}..{k_max}  m={m_min}..{m_max}  "
        f"pairs={pairs}  minus={pairs}  plus={pairs}"
    )
    return pairs


def main():
    supports = prime_supports(C**2 // 4**15)
    total = sum(check_excess(e, supports) for e in range(4, 9))
    print(f"PASS  pairs={total}  neighbor tests={2 * total}  survivors=0")


if __name__ == "__main__":
    main()
