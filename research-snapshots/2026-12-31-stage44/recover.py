"""Cap-adaptive chart lifting and rational reconstruction for Erdős #850.
No external packages. The corresponding mathematical proofs are in Lean.
This does not attempt to enumerate all projective classes."""
from math import gcd

H = 10**12
M = 62605927448064000 * 31 * 37 * 41 * 43 * 47

def chart(B, D, m):
    assert 0 < D < B and gcd(B, D) == 1 and m > 0
    A = gcd(B, m)
    r, v = m // A, B // A
    return A, (D * pow(v, -1, r)) % r

def children(A, z, m, k, H=H):
    """At most k+1 candidates, before arithmetic screening.
    k must be prime. A chart whose A>=H is impossible."""
    r = m // A
    assert A * r == m and 0 <= z < r
    for A1, z1 in [(A, z+i*r) for i in range(k)] + [(A*k, (k*z)%r)]:
        r1 = m*k // A1
        if A1 < H and gcd(z1, gcd(A1, r1)) == 1:
            yield A1, z1

def convergents(z, r):
    """Exact Euclidean algorithm."""
    a0, a1, b0, b1 = 0, 1, 1, 0
    while r:
        q, rem = divmod(z, r)
        a0, a1 = a1, q*a1+a0
        b0, b1 = b1, q*b1+b0
        yield a1, b1
        z, r = r, rem

def recover(A, z, m, H=H):
    """Recover the unique primitive slope from a chart, or return None.
    Completeness for 2*H^2<m follows from convergentChart.
    The finite Euclidean implementation is separate from Lean."""
    assert m > 2*H*H
    if not 0 < A < H or m % A:
        return None
    r = m//A
    assert 0 <= z < r
    result = None
    for k, v in convergents(z, r):
        B = A*v
        if B >= H:
            break
        D = v*z-r*k
        if 0 < D < B and gcd(B,D)==1 and gcd(B,m)==A:
            assert chart(B,D,m)==(A,z)
            assert result is None or result==(B,D)
            result = B,D
    return result

def test():
    examples = [(999_999_999_996, 219_523_429_811),
                (20790, 29), (20790, 17), (1002, 1)]
    for B,D in examples:
        assert gcd(B,D)==1, (B,D)
        A,z = chart(B,D,M)
        assert recover(A,z,M)==(B,D)
        print(f"({B},{D}) -> ({A},{z}) -> {recover(A,z,M)}")
        for m,k in [(60480,11),(665280,31),(665280,2)]:
            assert chart(B,D,m*k) in list(children(*chart(B,D,m),m,k))
    assert recover(M,0,M) is None
    print("All reconstruction and chart-lift tests passed.")

if __name__ == "__main__":
    test()
