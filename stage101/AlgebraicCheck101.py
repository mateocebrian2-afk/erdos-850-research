"""Check the unit case a = 1 for 2 <= u <= 42. Run with Python 3.10+.

This certificate uses only J=B^c. Trial division lists every divisor of
2^u-1, and all later checks use periodic congruences. No input files or
bounds on b,c,d,v are needed. See Algebraic101.md for the proof.
"""
from math import isqrt


def divisors(n):
    for x in range(1, isqrt(n) + 1):
        if n % x == 0:
            yield x
            if x*x != n:
                yield n // x


FERMAT = (3, 5, 17, 257, 65537)


def check():
    for p in FERMAT + (7, 13):
        assert sorted(divisors(p)) == [1, p]
        assert pow(2, 96, p) == 1
        if p in FERMAT:
            assert pow(2, 32, p) == 1
            assert (p-1) & (p-2) == 0

    tested = survivors = 0
    for u in range(2, 43):
        for J in sorted(divisors((1 << u)-1)):
            if J <= 1 or J % 4 != 1:
                continue
            tested += 1
            s = ((J-1) & -(J-1)).bit_length()-1
            e = u-s
            assert e >= s >= 2
            D = 1 << e
            # Odd c and power-of-two p-1 imply J^D=1 iff B^D=1 mod p.
            primes = [p for p in FERMAT if pow(J, D, p) == 1]
            residues = [r for r in range(32)
                        if all((1 << r)*J % p == 1 for p in primes)]
            if not residues:
                continue
            survivors += 1

            # If b=1, the odd index g>=8 would divide a power of two.
            assert u in (4, 8, 16, 32)

            # Otherwise 27 | B^d-1 but 27 does not divide B^D-1.
            # As 3 | B^D-1, its geometric cofactor forces 3D | d.
            assert 3 in primes and pow(J, D, 27) != 1
            # For q=7,13 we have q-1 | 3D. If q divides B then q divides J.
            witness = next(q for q in (7, 13) if J % q != 0 and
                           (3*D) % (q-1) == 0 and
                           all((1 << (r+32*j))*J % q != 1
                               for r in residues for j in range(3)))
            print(f"J={J} u={u} e={e} excluded at q={witness}")
    print(f"Tested {tested} pairs (J,u), {survivors} after Fermat primes, 0 left.")
    assert (tested, survivors) == (688, 9)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so all checks are enabled.")
    check()
    print("PASS")
