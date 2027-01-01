# Stage 76 — one ternary determinant excludes the twelve exponents

See [stage 75](../stage75/README_ETAPA75.md) for the equations and
[stage 77](../stage77/README_ETAPA77.md) for the next bounds.

## Result

`Stage76.cap76` gives d < 89 + S for S = (b+e)u ≤ 30, under
Family850, p > 970000000000000 and 2^a ≤ p^e. This cap needs neither
c < a nor a lower bound on 2^a. In particular b=6, u=3 and e=4 give
**d < 119**. `excludeTwelve76` applies this bound to the entire stage 75
list. In the inverse sector c < a, u ≤ 15, with the same explicit prime
threshold, `inverse76` and `exponent76` now give

    2^a > p^(2b/3)
    75d > (125u + 147)b.

## Proof

For T ≡ 1 modulo 3, each Newton factor T^k−T^i is divisible by 3
and every i ≡ k modulo 3 supplies a multiple of 9. Multiplying the
old row of derivative order f by a further 3^f makes the derivative
term of the recurrence absorb this extra factor. Newton76 proves the
stronger residue-dependent inequality and its uniform consequence

    3^(g + floor(g/3)) divides 3^f col(T,g,k,f).

Weights76 transfers this to the actual determinant with row multiplier
3^(2f). Error columns retain weight t when the modulus is 3^t.
For N=WK≤t, the dual estimate with threshold N−2 and slope 4/3
gives a lower weight sum of at least 5N²/8−2N. After subtracting
the row cost WK(K−1), the normalized lower bound used in the proof is
5W²/8−W−W/k with 1≤k≤K. The real determinant bound is unchanged.

Put w=t log(3)/log(p). If d≥89+S then w>89 in the small ternary
alternative, and the height ratio is at most 1+30/89. Plan76 certifies
W=12, H=8, k=229, F=78 on 89≤w≤150 with L=119/89.
For larger w the previous plans suffice. The other ternary alternative
implies 33d<34S and is incompatible with d≥89+S. The proof uses
no floating-point comparisons.

## Verification

Run `lake env bash /path/to/repo/stage76/verify76.sh /path/to/Residuo15_850`
as in stage 75. The recorded run reused locally built dependencies with
`--reuse`, rebuilt all eight new modules and audited 16 public theorems.
Only the standard axioms occur. This is an exclusion within Family850.
