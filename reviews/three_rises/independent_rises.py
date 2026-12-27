"""Independent check of the certificates in THREE_RISES.md (review, 27 December 2026).

Written for the review without reusing code from check_rises.py or audit_rises.py.
Differences from those programs:

* Taylor expansions at (z,z) use repeated synthetic division (Horner shifts),
  one variable at a time, instead of FLINT composition or binomial sums.
* The size test uses rigorous interval arithmetic (mpmath.iv, 256 bits)
  instead of dyadic rational upper bounds.
* The pair test computes the full bivariate resultant Res_W(P,Q) directly with
  FLINT, so it needs neither the degree bound nor the multiplicity bounds used
  for interpolation. Integer roots are found by factoring over Z. The degree
  and vanishing orders of the full resultant are then compared with the bounds
  the two verifiers use, as an empirical check of that argument.

Run from anywhere with Python 3, python-flint 0.9.0 and mpmath:
    python3 independent_rises.py > independent_rises.out
"""
from fractions import Fraction as Q
from math import ceil, floor
from pathlib import Path
import json
import time

import flint
from mpmath import iv

iv.prec = 256
ROOT = Path(__file__).resolve().parents[2]
CTX = flint.fmpz_mpoly_ctx.get(("z", "w"))
Zg, Wg = CTX.gens()


def taylor_shift_1d(coeffs, z):
    """Coefficients of f(T+z) from those of f(T), by synthetic division."""
    a = list(coeffs)
    n = len(a) - 1
    for i in range(n):
        for j in range(n - 1, i - 1, -1):
            a[j] += z * a[j + 1]
    return a


def shift(terms, z):
    """Coefficient dict of P(Z+z, W+z)."""
    I = max(c for c, d, _ in terms)
    J = max(d for c, d, _ in terms)
    grid = [[0] * (J + 1) for _ in range(I + 1)]
    for c, d, p in terms:
        grid[c][d] = p
    for d in range(J + 1):  # shift Z in every W-column
        col = taylor_shift_1d([grid[c][d] for c in range(I + 1)], z)
        for c in range(I + 1):
            grid[c][d] = col[c]
    for c in range(I + 1):  # shift W in every Z-row
        grid[c] = taylor_shift_1d(grid[c], z)
    return {(c, d): grid[c][d] for c in range(I + 1) for d in range(J + 1) if grid[c][d]}


def ivq(x):
    x = Q(x)
    return iv.mpf(x.numerator) / iv.mpf(x.denominator)


def check_record(rec, L, center, lo, hi):
    n, m, terms = rec
    assert isinstance(n, int) and isinstance(m, int) and n > 0 and m > 0
    keys = [(c, d) for c, d, _ in terms]
    assert len(set(keys)) == len(keys)
    assert all(isinstance(p, int) and p != 0 and c >= 0 and d >= 0 for c, d, p in terms)
    # Origin conditions.
    for c, d, _ in terms:
        assert 5 * c + 2 * d >= n, ("origin weight", c, d)
        assert c + L * d >= m, ("origin second weight", c, d)
    # The two other Taylor points.
    for z in ((1, -1) if center else (1, 2)):
        sh = shift(terms, z)
        assert sh
        for (c, d) in sh:
            assert 5 * c + 2 * d >= n, ("Taylor point", z, c, d)
    # Vertex and the constants of section 3, from the formulas in the note.
    det = 5 * L - 2
    u = (n * L - 2 * m) / det
    v = (5 * m - n) / det
    assert u >= 0 and v >= 0
    assert 5 * u + 2 * v == n and u + L * v == m
    A = u + Q(2 * n, 5)
    C = v
    H = Q(n, 5) if center else max(Q(n, 5), u + v)
    worst = None
    for T in (Q(lo, 10000), Q(hi, 10000)):
        total = iv.mpf(0)
        for c, d, p in terms:
            delta = c - A + T * (d - C) + Q(n, 20000)
            assert delta < 0
            e = 27 * delta + H + (A + C) / 1000
            total += abs(p) * iv.mpf(2) ** ivq(e)
        up = total.b
        assert up < 1, ("size", lo, hi, T)
        worst = up if worst is None or up > worst else worst
    poly = CTX.from_dict({(c, d): p for c, d, p in terms})
    return poly, worst


def remove_allowed(a, b):
    """Remove the factors the note proves nonzero at the centre, exactly."""
    removed = []
    for h in (Zg, Zg - 1, Zg + 1, Zg**4 - 2 * Zg * Wg + Wg**2, Zg**3 - Wg):
        while True:
            qa, qb = a // h, b // h
            if qa * h == a and qb * h == b:
                a, b = qa, qb
                removed.append(str(h))
            else:
                break
    return a, b, removed


def support(p):
    return [(int(c), int(d)) for (c, d) in p.to_dict()]


def degrees_in_w(p):
    return max(d for (c, d) in support(p))


def weight_bound(p, q, slope, extremum):
    """The resultant weight bound of section 5 for Res_W(p,q)."""
    J, T = degrees_in_w(p), degrees_in_w(q)
    bp = extremum(c + slope * d for (c, d) in support(p))
    bq = extremum(c + slope * d for (c, d) in support(q))
    return T * bp + J * bq - slope * J * T


def order_at(poly1, z):
    k = 0
    lin = flint.fmpz_poly([-z, 1])
    while poly1(z) == 0:
        poly1, r = divmod(poly1, lin)
        assert r == 0
        k += 1
    return k


def check_pair(a, b, center, lo):
    removed = []
    if center:
        a, b, removed = remove_allowed(a, b)
    assert a != 0 and b != 0
    if a.is_constant() or b.is_constant():
        return {"removed": removed, "constant": True}
    res = a.resultant(b, "w")
    assert res != 0, "zero resultant"
    d = {(int(c), int(w)): int(p) for (c, w), p in res.to_dict().items()}
    assert all(k[1] == 0 for k in d)
    coeffs = [0] * (1 + max(k[0] for k in d))
    for (c, _), p in d.items():
        coeffs[c] = p
    R = flint.fmpz_poly(coeffs)
    # Integer roots from the factorisation over Z.
    content, facs = R.factor()
    roots = []
    for f, e in facs:
        if f.degree() == 1:
            c0, c1 = int(f[0]), int(f[1])
            if c0 % c1 == 0:
                roots.append(-c0 // c1)
    assert all(abs(x) <= 2 for x in roots), ("integer root", roots)
    # Empirical comparison with the interpolation bounds of section 5.
    pts = (0, 1, -1) if center else (0, 1, 2)
    deg_bound = floor(weight_bound(a, b, Q(lo, 10000), max))
    low = {}
    for z in pts:
        az = a.compose(Zg + z, Wg + z)
        bz = b.compose(Zg + z, Wg + z)
        low[z] = max(0, ceil(weight_bound(az, bz, Q(2, 5), min)))
    orders = {z: order_at(R, z) for z in pts}
    assert R.degree() <= deg_bound
    assert all(orders[z] >= low[z] for z in pts)
    return {"removed": removed, "deg": R.degree(), "deg_bound": deg_bound,
            "orders": orders, "low": low, "roots": sorted(roots)}


def verify(name, L, center):
    rows = json.loads((ROOT / name).read_text())
    end = 10000
    for lo, hi, r, s in rows:
        assert isinstance(lo, int) and isinstance(hi, int) and lo == end < hi
        end = hi
        t0 = time.time()
        a, w1 = check_record(r, L, center, lo, hi)
        if s is None:
            assert a == Zg - Wg
            info = "single Z-W"
            worst = w1
        else:
            b, w2 = check_record(s, L, center, lo, hi)
            worst = max(w1, w2)
            info = check_pair(a, b, center, lo)
        print(f"[{lo},{hi}] size<{float(worst):.6f} {info}", flush=True)
    assert Q(end, 10000) >= L + Q(1, 10000)
    print(name, "rows", len(rows), "cover [1,", Q(end, 10000), "] complete", flush=True)


if __name__ == "__main__":
    assert 2 * (2**27 - 2) ** 1000 > (2**27) ** 1000
    # Section 2: the mod-8 table for the Jacobi argument.
    def jac2(W8):
        return 1 if W8 % 8 in (1, 7) else -1
    def jm1(h):  # (-1/h) for odd positive h
        return 1 if h % 4 == 1 else -1
    ok = [(U, V) for U in (3, 7) for V in (1, 5)
          if jac2(U * V) == -jm1((U - 1) // 2) == jm1((V + 1) // 2)]
    assert ok == [(7, 1)]
    print("section 2 residue table: only (U,V) = (7,1) mod 8 survives")
    verify("rise_center.json", Q(3), True)
    verify("rise_endpoint.json", Q(11, 4), False)
