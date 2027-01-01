# Stage 80 — a stronger ternary determinant and a bound of 324 for b

This continues [stage 79](../stage79/README_ETAPA79.md). The principal
new Lean result is [binary80](Binary80.lean). It gives **b ≤ 324** in
the range specified below. The separate [triangular argument](TRIANGLE80.md)
reduces the list of exponent pairs from 628 to **364**. These are
necessary conditions. They do not exclude the first tuple or resolve
Erdős #850.

## Family and hypotheses

As in Cubic850.Family850, p and q are primes with p ≥ 5 and q ≥ 11.
The exponents are natural numbers with a,c ≥ 3, 6 ∣ b, b > 0, d ≥ 5,
r > 0, odd u ≥ 3 and t > 2u. Assume

    2^a p^b + 1 = 3^r q
    2^c p^d + 1 = 3^t q^u.

Throughout this directory assume **c < a** and **p > 970000000000000**.
There is no upper bound on the binary height 2^a. In particular these
results cover 2^a > p^(2b/3) subject to the given hypotheses. The
archived reduction gives r = 1. Put T = t − u, P = log p and
w = t log(3)/P. All logarithms are natural.

[Range80.lean](Range80.lean) defines the extra input for the finite
bounds as

    scope80 p := p ≤ 3^5000 ∨ Stage78.MatveevQThree78.

Thus the finite bounds need no logarithmic forms hypothesis for primes
up to 3^5000. For unbounded primes the second route uses the explicit
[Matveev premise](../stage78/PrimeMatveev78.lean). An axiom audit
does not verify a theorem premise.

## Lean results without scope80

These results apply even for p > 3^5000, without the Matveev premise.

| Source | Conclusion |
|---|---|
| [growth80](Infinite80.lean) | For w ≥ 1296, exp(√w − 4) P < u log q and exp(√w − 4) + 0.98 w < d |
| [shift80](Shift80.lean) | w < max(1296, (20 + 3.45 log P)²), (750t)² < p and (187 · 2^c)² < p |
| [smallDegree80](Outer80.lean) | d ≤ 68340000 implies w < 784 |
| [binaryFromShift80](Binary80.lean) | b ≤ 324 if u ≤ 21, w ≤ 1000, w ≤ 864 when u = 3 and w ≤ 900 when u = 5 |

The bound of [growth78](../stage78/Growth78.lean) remains available
from w = 784. The two shift constants in stage 79 were 670 and 167.

### Counting a third power of 3

For an integer A congruent to 1 modulo 3, exponents equal modulo 9
give equal powers of A modulo 27. In the Newton expansion of column g
there are at least floor(g/3) factors gaining one extra power of 3,
and at least floor(g/9) gaining another. [Newton80](Newton80.lean)
accounts for differentiation with the extra scale 3^(2f) at order f.
[Weights80](Weights80.lean) scales each original row by 3^(3f).
The ordinary columns have weight

    g + floor(g/3) + floor(g/9).

The error columns retain weight t in this application. For threshold
ρK − 3 with ρK ≤ t, their deficit vanishes. [Energy80](Energy80.lean)
bounds the total deficit using slope 13/9. After deducting the row
scaling cost and dividing by K², the lower bound is

    Wρ − (9/26)ρ² − (3/2)W − 2W/k₀,     1 ≤ k₀ ≤ K.

The determinant comparison in [Close80](Close80.lean) and
[Techo80](Techo80.lean) uses the conditions in [Bounds80](Bounds80.lean).
For a feasible L ≥ 1, [forced80](Transfer80.lean) gives

    (L−1) w P < u log q,     (L−1) w + 0.98 w < d.

There is one uniform construction for large w and 22 finite plans in
[Plans80](Plans80.lean) and [FinePlans80](FinePlans80.lean). Each
finite plan is proved in Lean. The generators only supply the choices
of parameters and the proof scripts.

## Obtaining the finite range

If p ≤ 3^5000, then P ≤ 5500 and t ≤ 5000w. [Local80](Local80.lean)
starts from w < 2700, u < w, log d < 0.83 P and the binary bound

    d < 25 u t max(29, log(d P))².

Iteration gives d < 3 · 10^15. Now w ≥ 1642 contradicts growth80.
With t ≤ 8210000 and u ≤ 1499 the logarithmic factor can first be
bounded by 44.5 and then by 43. [localHeight80](Range80.lean) gives
d < 690000000000000 and d < 396680000000 u.

For the other route, starting80 uses the previous Matveev-based
bounds. Both routes give w < 1642, d < 690000000000000,
d < 460000000000 u and, when u ≤ 15, d < 396680000000 u.
[Split80](Split80.lean) improves the coefficient of u to 73000000000
when t < 1000w and to 7300000000 when t < 100w.

[limits80](Caps80.lean) and [finer80](Finer80.lean) use these upper
bounds with forced80 to obtain the following strict bounds under scope80.

| Condition | Upper bound on w |
|---|---:|
| All u | 1248 |
| u ≤ 279 | 1128 |
| u ≤ 211 | 1110 |
| u ≤ 123 | 1080 |
| u ≤ 61 | 1040 |
| u ≤ 21 | 1000 |
| u ≤ 7 | 940 |
| u ≤ 5 | 900 |
| u = 3 | 864 |
| u ≤ 211 and t < 1000w | 1080 |
| u ≤ 279 and t < 100w | 970 |
| d ≤ 17000000 | 450 |

### Signed interpolation with two terms in each row

If b > 324, then 6 ∣ b gives b ≥ 330. Stage 79 gives bu < 4.65w,
so w < 1248 implies u ≤ 21. [deep80](Cost80.lean) gives d ≥ 1000b.
Write X = 1 + 2^a p^b and choose Z = ±3^(T/2) congruent to 1
modulo p^b. Then R = X^((u+1)/2) Z satisfies

    R ≡ 1 mod p^b,     R² ≡ X mod p^d,     R^u Z ≡ 1 mod p^d.

[Root80](Root80.lean) also gives X, |Z| > p^b, u log X ≤ d P
and 2 log |Z| ≤ t log 3. Set m = floor(ceil(d/b)/2) and K = um + 2.
Keep the nodes uj and uj+2 for j from 0 to m. For the omitted set A put

    c_i = (−1)^(K−i) binom(K,i) ∏_{h∈A} (i−h),
    B = ∑_{j=0}^m (c_{uj} + c_{uj+2} X) Z^(m−j).

Multiplication by R^(um) changes B modulo p^d into the interpolation
polynomial at R. Its order at 1 is at least 2m+1 by
[Moments79](../stage79/Moments79.lean). Since b(2m+1) ≥ d,
[Pair80](Pair80.lean) gives p^d ∣ B.

To handle either sign of Z, [Ratio80](Ratio80.lean) proves for any
two retained indices i,j that |c_i| ≤ K^|i−j| |c_j|.
Here K < d < p, X > 4K² and |Z| > 8K^u. The X term dominates within
each row and the first row dominates the later rows in absolute value.
[Dominant80](Dominant80.lean) proves B ≠ 0. Finally [Cost80](Cost80.lean)
uses the three small-u ceilings and log d < 0.83 P to give

    log |B| ≤ K log 2 + K log K + log X + m log |Z| < d P.

[Obstruction80](Obstruction80.lean) combines the contradiction.
[Binary80](Binary80.lean) supplies the family hypotheses.

## What is proved about the lists

* [outer80](Outer80.lean) gives b ≤ 324, bu ≤ 6834, u ≤ 1139,
  d < 690000000000000, w < 1248, and bu ≤ 5802 when b ≥ 12.
  This theorem uses scope80 and does not require the triangular argument.
  Of the 628 previous pairs, b ≤ 324 alone removes 39 with u = 3
  and the additional pair (330,5).
* [TRIANGLE80.md](TRIANGLE80.md) and [screen80.py](screen80.py)
  give bu ≤ 1110 and six further exclusions by a mathematical
  argument with exact rational checks. This step is **not formalized**.
* [Candidates80](Candidates80.lean) proves the list characterization,
  absence of duplicates, length 364 and u ≤ 185 for list members.
  The theorem candidateFamily80 explicitly takes the product bound and
  six exclusions as hypotheses.
* Write k = T/gcd(T,p−1). For u ≤ 185, [multiplier80](Outer80.lean)
  proves gcd(k,u) = 1 and 2bk < cutoff80(u) under scope80.
  [Triples80](Triples80.lean) proves the list length 10213 and family
  membership given the same two extra hypotheses as candidateFamily80.
  For b = 6 and u = 3 there are 48 choices of k, namely 1 through 71
  excluding multiples of 3. This last count follows directly from
  w < 864 and the multiplier conditions, independently of the triangle.

The CSVs [pairs80](pairs80.csv) and [triples80](triples80.csv) list
the candidates in increasing order of u, then b, then k if applicable.
The Lean lists use increasing b first. Neither list bounds the number
of potential primes or proves that a candidate occurs.

## Reproduction

Use Lean 4.24.0 with Mathlib v4.24.0 and Python 3. Unpack
`research-snapshots/2026-12-30-stage29/Residuo15_850_fuentes.zip`
from this repository and pass the directory containing Finitud850.lean.

    lake env bash /path/to/repo/stage80/verify80.sh /path/to/Residuo15_850

The default rebuilds transitive project sources. The recorded
[run](verification.log) used `--reuse` for precompiled earlier stages.
All 28 current modules are compiled in a fresh directory. The script
compares the two generated Lean files and both CSVs byte for byte,
runs the rational checks and audits the public theorem dependencies.
It allows only propext, Classical.choice and Quot.sound.
