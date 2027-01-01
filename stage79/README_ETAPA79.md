# Stage 79 — a uniform degree gap and uniqueness in intervals

This continues [stage 78](../stage78/README_ETAPA78.md). The proofs in
this directory concern the inverse branch of Cubic850.Family850. There
is no conclusion here about the existence of even one tuple in that
branch. The unrestricted Erdős problem #850 remains beyond this result.

## Scope

Let p and q be primes with p ≥ 5 and q ≥ 11. The natural exponents obey
a,c ≥ 3, 6 ∣ b, b > 0, d ≥ 5, r > 0, odd u ≥ 3 and t > 2u. Assume

    2^a p^b + 1 = 3^r q
    2^c p^d + 1 = 3^t q^u.

The extra hypotheses for our results are **c < a** and
**p > 970000000000000**. The prime cutoff is an input. There is no
upper bound on p and no restriction on the size of 2^a relative to p.
In particular the results apply when 2^a > p^(2b/3).
The archived algebraic reduction gives r = 1. Write T = t − u,
P = log p and w = t log(3)/P, with natural logarithms.

## Results in Lean without Matveev

| Conclusion | Lean source |
|---|---|
| d < 25 u t max(29, log(d P))² | [variableAll79](Variable79.lean) |
| d < p, then log d < 0.83 P | [degree79 and gap79](Degree79.lean) |
| d^100 < p^83 | [power79](Main79.lean) |
| bu < 5.48 w for all b, bu < 4.65 w for b ≥ 12, bu < 4.014 w for b ≥ 500 | [Product79](Product79.lean) |
| 33u < t | [separation79](Gap79.lean) |
| w < (22.8 + 4.23 log P)², (670t)² < p, (167·2^c)² < p | [shift79](Main79.lean) |
| v_p(3^(p−1) − 1) = v_p(3^T − 1) = b | [valuations79](Main79.lean) |
| For k = T/gcd(T,p−1), gcd(k,u) = 1 and 2bk < w | [quotient79](Main79.lean) |
| For given p and a there is at most one tuple | [unique79](Unique79.lean) |
| At fixed p, two tuples with a < a′ require 2^(a′−a) > 2666466000 p^(b−1) | [distance79](Distance79.lean) |

[interval79](Interval79.lean) combines the last two statements into
equality of the entire tuples whenever the two binary heights are
within the specified factor. Both tuples satisfy the inverse hypotheses.
The proof derives equality of b from p alone.

In particular, two different tuples at the same p have **|a′−a| ≥ 281**.
This numerical corollary uses the exact integer comparison
2^280 < 2666466000 · 970000000000000^5, and b ≥ 6.
The separate [minimumGap79](GapExample.lean) checks this integer
comparison in Lean and deduces the bound on the exponent difference.

For example, for b = 6 a second binary height must exceed the first by
a factor greater than 2666466000 p^5. Thus for any fixed p in this
branch there is at most one tuple in the whole range
p^4 < 2^a ≤ 2666466000 p^9 when b = 6. This is a uniqueness result
and does not exclude the first tuple.

## Proof of the degree gap

### Keeping the factor u in the binary determinant

Put L = d P. The binary approximation of the archive gives an integer
0 < R < 3^t with 2^(a−c) dividing p^d − R. By choosing signs, pass to
U ≡ 1 modulo 4 with |U| = p and V with |V| = R, such that U^d ≡ V
modulo 4^h for h = floor((a−c)/2). Use the direct determinant from
BrutoD23 with F = exp(max(29, log L)). This choice covers small L too.

If the claimed bound on d fails, we have 1000 u t ≤ L. From
q < 3^(2t) 2^(a−c) and p^d < 3^t q^u one obtains

    0.99 L ≤ h log(4) u.

This retains u in the denominator of the lower bound for h.
Set W = ceil(2 log F), H = ceil(2.7 W P/log 4), K = floor(h/W).
The opposite of the desired inequality implies

    (log F)² t u P ≤ L/25,
    7.4 W² P (1.1 t) ≤ h (log 4)².

The grid bounds then satisfy the hypotheses of the archived noPlan.
[Variable79](Variable79.lean) verifies this argument, including all
rounding, signs and constants. It needs only P ≥ 34.5 in addition to
family membership and c < a.

### Crossing below the prime

Suppose d ≥ p and set x = log d ≥ P ≥ 34.5.
For w ≥ 784, [growth78](../stage78/Growth78.lean) gives
exp(0.835√w − 3) < d. If w < 784, then √w < 28 directly.
In both regimes √w < 1.31x, so t ≤ 1.6x³ and
max(29, log(d P)) ≤ 1.12x. Even using u ≤ t gives

    d < 25 (1.12 x)² (1.6 x³)² < exp(x) = d.

See [Compare79](Compare79.lean) and [Envelope79](Envelope79.lean).
The last comparison uses a lower bound for exp at 34 followed by
the elementary inequality 1 + z ≤ exp z.

### Rectangular interpolation

Let X = 1 + 2^a p^b, Y = 3^T. Then X^u Y = 1 + 2^c p^d.
The estimate 2^c ≤ 4T < Y gives u log X ≤ d P.
Choose an even width s < u, set m = floor(ceil(d/b)/s), K = um+s−1,
and keep the nodes uj+i with 0 ≤ j ≤ m and 0 ≤ i < s.
The set A of omitted nodes in [0,K] has size (u−s)m.
For each k define the integer coefficient

    c_k = (−1)^(K−k) binom(K,k) ∏_{h∈A} (k−h).

[Moments79](Moments79.lean) proves polynomial divisibility by
(z−1)^(K−|A|) for the sum of c_k z^k, including a version allowing
division of the coefficients by an arbitrary nonzero common factor.
This last version does not require the factor to be coprime to z−1.
[Index79](Index79.lean) proves the count K−|A| = s(m+1)−1 and
the reindexing into rows. Put

    B = ∑_{j=0}^m ∑_{i=0}^{s−1} c_{uj+i} X^i Y^(m−j).

Multiplication by X^(um) turns B modulo p^d into the polynomial
evaluated at X. Since X is a unit modulo p and b(s(m+1)−1) ≥ d,
[Divides79](Divides79.lean) gives p^d ∣ B. The even width puts a
positive sign on the final term of each row. Within a row the absolute
ratio of adjacent coefficients (earlier to later) is at most K.
Using K < d < p < X, adjacent pairs have positive sum.
[Rows79](Rows79.lean) and [Size79](Size79.lean) give

    0 < B ≤ 2^K K^((u−s)m) X^(s−1) Y^m.

One can absorb (u−s)m factors of two into the K term because 2K ≤ d.
The following choices make the upper bound strictly smaller than p^d
if bu ≥ λw. The cases below the indicated u thresholds use 2b ≤ w
and oddness of u.

| Input on log d | Minimum b | Minimum u for the rectangle | s | λ |
|---|---:|---:|---|---:|
| ≤ P | 6 | 11 | 2 floor((29u+50)/100) | 5.87 |
| ≤ 0.83 P | 6 | 11 | 2 floor((14u+25)/50) | 5.48 |
| ≤ 0.83 P | 12 | 9 | 2 floor((109u+200)/400) | 4.65 |
| ≤ 0.83 P | 500 | 9 | 2 floor((u+2)/4) | 4.014 |

The first row proves bu < 5.87w and hence u < w. This is the only row
used to improve the degree bound. Indeed, if x = log d ≥ 0.83 P, then
x ≥ 28.5. The same growth argument now gives
u < w < (1.33x)², t ≤ 2x³ and max(29, log(d P)) ≤ 1.14x. Consequently

    d < 25 (1.14x)² (1.33x)² (2x³) < exp(x) = d.

See [Ratio79](Ratio79.lean). This proves the premise needed for the
remaining three rows. The scalar inequalities are in [Sharp79](Sharp79.lean),
[FinalTest79](FinalTest79.lean) and [Broad79](Broad79.lean).
The proof uses the elementary coefficient bound above. No asymptotic
estimate or enumeration of u is needed.

### Controlling the shift and the spacing

The power saving gives max(29, log(d P)) ≤ P. Since u < w and
t ≤ wP, the direct determinant yields d < 25 w² P³. For w ≥ 784
compare this with the exponential lower bound and majorize log √w
by the tangent at 32. The same final bound holds below 784.
[Budget79](Budget79.lean) also converts this into (670t)² < p.
The exact valuations now follow from the archived exact_p_shift
because neither T nor u is a multiple of p.

For two tuples at the same p, put M = p^b, choose h to be the order
of 3 modulo M, and write T_i = h j_i and 3^h = 1 + MA. The integer h
is at least 180 because 3^h > M ≥ 3^180. The first digit of the two
shifted equations gives

    A j_i + 2^(a_i) u_i ≡ 0 modulo M.

Put C = 180·33·670² = 2666466000. The bounds 33u_i < t_i and
(670t_i)² < p imply C T_i u_j < 180p for either cross product.
Suppose a₂ > a₁ and R = 2^(a₂−a₁) ≤ CM/p. Both j₂u₁ and R j₁u₂
are then less than M. The first digits give their equality.
Coprimality yields u₁ = u₂ and j₂ = R j₁. The second digit modulo M³
forces R ≡ 1 modulo M by [scaleObstruction63](../stage63/Spacing63.lean).
This contradicts 1 < R < M. If a₂ = a₁ the first digits already
determine u and T, and the original equations determine all remaining
parameters. See [Spacing79](Spacing79.lean), [Distance79](Distance79.lean)
and [Unique79](Unique79.lean).

## Conditional numerical bounds

[box79](Box79.lean) takes the additional, explicit input
[MatveevQThree78](../stage78/PrimeMatveev78.lean). It gives

    w < 1642,   b ≤ 588,   bu ≤ 8994,   u ≤ 1499,   d < 690000000000000,
    b ≥ 12  implies  bu ≤ 7632 and u ≤ 635,
    bk ≤ 816,  k = T/gcd(T,p−1).

The w estimate is also exposed as window79. The input about Matveev is
a theorem premise. A report listing just the standard axioms does not
prove that premise. [Close79](Close79.lean) checks three rational plans
and [Bootstrap79](Bootstrap79.lean) bounds the initial range of w.

The stronger conditional **bu ≤ 1674** and the **628 candidate pairs**
from [the paper argument](../stage78/BIVARIATE.md) still depend on its
triangular interpolation and coefficient estimates. The present code
formalizes and improves the rectangular step. The numerical bounds in
this section do not replace the stronger estimates on paper.

## Reproduction

Use Lean 4.24.0 and Mathlib v4.24.0. Unpack
`research-snapshots/2026-12-30-stage29/Residuo15_850_fuentes.zip`
from this repository. Supply the directory containing Finitud850.lean.

    lake env bash /path/to/repo/stage79/verify79.sh /path/to/Residuo15_850

The default rebuilds transitive project imports. The recorded
[run](verification.log) uses `--reuse` for precompiled earlier
dependencies. The 29 modules ending in 79.lean are compiled in a fresh directory.
The verifier audits public theorem dependencies and rejects any axiom
outside propext, Classical.choice and Quot.sound.

The additional [GapExample.lean](GapExample.lean) was run separately
with the same Lean version and precompiled project dependencies. Its
[axiom report](GapExample.log) is separate from the main run. To include
this example in a fresh build, copy it to MinimumGap79.lean in the same
directory and run the verifier. It picks up every module ending in 79.lean.
