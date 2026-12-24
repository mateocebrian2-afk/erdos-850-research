"""Independent checks of lattice_reduction.py (LATTICE_REDUCTION.md).

1. Brute force: for small coefficient bounds X0 the lower bound of lattice_reduction.lambda_lower_bound
   must not exceed the true minimum of |sum c_p log p| over nonzero c with |c_p| <= X0.
2. For the final bound X0 of several sets S: check with exact arithmetic that the reduced basis spans
   the same lattice, and recompute the lower bound from Gram-Schmidt lengths in 600-digit floating
   point using min |b*_j| (valid for any basis), without relying on the LLL property.
Usage: python3 lattice_reduction_check.py
"""
import importlib.util
import math
import os
from itertools import product

import mpmath
import numpy as np
from sympy import Matrix

here = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location("lr", os.path.join(here, "lattice_reduction.py"))
lr = importlib.util.module_from_spec(spec)
spec.loader.exec_module(lr)
mpmath.mp.dps = 600

print("1. Brute force against the lattice lower bound (small X0)")
ok = True
for S in ([2, 3, 5], [2, 3, 7], [3, 5, 7], [2, 5, 11]):
    for X0 in (10, 30, 60):
        res = lr.lambda_lower_bound(S, X0)
        rng = np.arange(-X0, X0 + 1, dtype=np.float64)
        lg = [math.log(p) for p in S]
        a = rng[:, None, None] * lg[0] + rng[None, :, None] * lg[1] + rng[None, None, :] * lg[2]
        a = np.abs(a)
        a[X0, X0, X0] = np.inf  # exclude c = 0
        true_min = float(a.min())
        lam = None if res is None else float(res[0])
        good = lam is None or lam <= true_min * (1 + 1e-9)
        ok &= good
        print(f"   S={S}, X0={X0}: lattice bound {lam!s:>24}  true min {true_min:.6e}  {'ok' if good else 'VIOLATED'}")
print("   all lattice bounds below the true minimum:", ok)


def independent_bound(S, X0, k):
    """Recompute the lower bound from the reduced basis without trusting the LLL routine:
    check with exact integer arithmetic that the reduced rows generate the same lattice
    (integer transformation of determinant +-1), then bound the shortest vector by
    min_j |b*_j|, which holds for every basis, with Gram-Schmidt in 600-digit floating point."""
    f = len(S)
    K = (k * X0) ** f
    phi = [int(mpmath.nint(K * mpmath.log(p))) for p in S]
    rows = []
    for i in range(f):
        v = [0] * f
        if i < f - 1:
            v[i] = 1
        v[f - 1] = phi[i]
        rows.append(v)
    red, _ = lr.lll(rows)
    A, R = Matrix(rows), Matrix(red)
    U = R * A.inv()  # red = U * rows
    assert all(x.is_integer for x in U), "reduced rows are not integer combinations"
    assert abs(U.det()) == 1, "transformation is not unimodular"
    bs, gs2 = [], []
    for i in range(f):
        v = [mpmath.mpf(x) for x in red[i]]
        for j in range(i):
            mu = mpmath.fsum(a * c for a, c in zip(red[i], bs[j])) / gs2[j]
            v = [a - mu * c for a, c in zip(v, bs[j])]
        bs.append(v)
        gs2.append(mpmath.fsum(a * a for a in v))
    ell2 = min(gs2)
    T2 = ell2 - (f - 1) * mpmath.mpf(X0) ** 2
    if T2 <= 0:
        return None
    num = mpmath.sqrt(T2) - mpmath.mpf(f * X0) / 2
    return None if num <= 0 else num / K


print("\n2. Independent recomputation from the reduced basis (same lattice, min |b*_j|), final X0 of each set")
for S in ([2, 3, 5], [2, 3, 7], [2, 7, 13], [5, 11, 13], [2, 3, 5, 7], [5, 7, 11, 13]):
    C, hist = lr.reduce_set(S)
    X0 = hist[-1][2]
    lam, k = lr.lambda_lower_bound(S, X0)
    other = independent_bound(S, X0, k)
    print(f"   S={S}: X0={X0:.4e}, K=({k}X0)^{len(S)}: x bound {mpmath.nstr(mpmath.sqrt(1 / lam), 6)} (main)"
          f" vs {mpmath.nstr(mpmath.sqrt(1 / other), 6) if other else None} (independent)")
