# Stage 70 — the two signs of the p-adic square root

2027-01-01. Successor to stage 69 (PR #165).

## Result

The inverse low-height sector of stage 68 has b=6 or 12 and
b²+bu≤d<195+u(b+1). The actual Family850 structural reduction
(positive_core in Finitud850.lean) also gives odd t.
Under these stated hypotheses, the two original equations, prime
p>970000000000000, 3<=u<=15 odd, c<a, and 2^a<=p, the new
square-root theorem proves

    b=6,  d≥6u+59.

**All b=12 charts are excluded**, not merely the 31 in stage 69.
Applying the new bound to the exact stage-69 frontier leaves 188
of 264 (31 b=12 and 45 b=6 eliminated). These remain exponent
charts, not solutions. The broader inverse height region, other u,
other orientations, and the original general problem remain open.

## Mathematical proof

Let P=p^b, U=2^a, T=t-u and Z=3^(T/2). Since t and u are odd,
T is even. The exact shifted equation is

    Z²(1+PU)^u = 1+2^c p^d.

Consequently Z ≡ ±1 (mod p). Let M=4^9=262144. For every odd u
between 3 and 15 and k<=10, the integer polynomial

    S_k(x)=M sum_{j<k} (-1)^j ((u/2)_j / j!) x^j

satisfies (1+x)^u S_k(x)^2≡M² (mod x^k). The seven exact
identities at k=10 are proved in HalfPolynomial70.lean with
integer polynomial witnesses, and every smaller depth follows
by truncation. The maximum doubled coefficient is 4,007,202,600,
below the inherited p threshold.

With x=PU and k<=b, the absolute value of the alternating
truncation is <P^k/2; its sign is (-1)^(k-1). If Z≡+1 mod p,
choose even k. If Z≡−1 mod p, choose odd k. Put epsilon=(-1)^k.
The congruence implies P^k divides (MZ-epsilon S)(MZ+epsilon S).
The second factor is prime to p, being congruent to
2M epsilon modulo p; the first factor is strictly positive.
It follows that P^k<2MZ. Because 2M<p, this gives
p^(bk−1)<Z and hence

    p^(2(bk−1)) < 3^T < p^(d−bu).

The last strict upper bound is the existing shifted-equation
argument (c<a). Consequently d−bu>2(bk−1).
For b=12 choose k=10 (+ sign) or k=9 (− sign); either gives
d−bu>214, contradicting d−bu<195+u<=210.
For b=6 choose k=6 (+ sign) or k=5 (− sign); either gives
d−bu>58. Both depths are admissible since d>=b²+bu.

## Verification and coverage

The independently rebuilt new modules (Lean 4.24.0, Mathlib
v4.24.0) use only the two actual shifted equations and explicit
inherited hypotheses; no determinant proof or arithmetical search
is assumed inside the square-root argument. The stage-68 bound
and odd t are hypotheses that had already been established in the
original source. Frontier70.lean reproduces the exact stage-68/69
finite predicate definitions in a fresh namespace, proves that an
actual element of the prior list must lie in the new list, and
checks the cardinalities. Only the finite counts use native_decide;
the analytic theorems use the standard Lean axioms. The earlier
stage-67 determinant graph was not rebuilt in this separate run.

The exact polynomial generation, independent CSV filtering,
compiler reports and reproduction script are included. No
main-branch changes, no EPaD submission and no general #850 claim.
