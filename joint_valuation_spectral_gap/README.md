# Joint valuation spectral inequalities: forced exponent changes and a power lower bound for changing primes

Continuation of [PR 263](../three_term_spectral_ten_maps/README.md). This uses the equality of the three ordered supports, rather than only the radical of the larger triple. All numerical spectral conclusions below are **conditional on the same generic spectral single-row input**, now also applied to six cross fractions. The elementary gcd identities and transfer from absolute multiplicities to changes are independent of spectral theory.

Let \(2\le M<N\) be the smaller and larger centers, \(X_i=M+i,\ Y_i=N+i\) for \(i=-1,0,1\), with identical supports at each position. Define \(D=N-M,\ T=\log N,\ U=\log M,\ d=\log D,\ L=\log R\) where \(R=\operatorname{rad}(N^3-N)\). Let \(e_i(p)=v_p(Y_i), f_i(p)=v_p(X_i)\), each positive at the matching position. Write \(g_i=\gcd(X_i,Y_i)\), \(G=\sum_i\log g_i\).

## 1. Exact common-excess budget

Every prime of \(R\) divides \(D\). For an odd prime the corresponding position is unique, and \(\min(e_i,f_i)\le v_p(D)\). The only possible duplicate is 2 in the two endpoints when the centers are odd. In each odd-center block one endpoint has valuation exactly 1. Hence at most one of the shared endpoint valuations exceeds 1, and
\[
 \sum_i(\min(e_i(2),f_i(2))-1)_+\le v_2(D)-1.
\]
It follows, prime by prime, that
\[
 Q_{\rm common}:=\prod_{i,p\mid Y_i}p^{\min(e_i,f_i)-1}\ \mid\ D/R.
 \tag{1}
\]
In particular \(L\le d<T\), \(G\ge L\), \(G\le d+\log2\), and the logarithmic common excess \(S=\log Q_{\rm common}\le d-L\). The apparent extra factor 2 in the gcd product vanishes when the radical is counted with its position multiplicity. This is essential for the tail transfer.

Define the truncated **rising exponent changes**
\[
 I_s=\sum_{i,p\mid Y_i}(e_i-f_i-s)_+\log p,\qquad
 J_s=\sum_{i,p\mid X_i}(f_i-e_i-s)_+\log p.
\]
For \(e,f\ge1,\ r\ge1\),
\[
 (e-r)_+\le\min(e,f)-1+(e-f-(r-1))_+.
 \tag{2}
\]
This follows immediately by splitting \(e\le f\) or \(e>f\). If the upper truncation of PR 263 is \(D_r(N)=\sum(e-r)_+\log p\), equations (1)–(2) give
\[
 I_{r-1}\ge D_r(N)-(d-L),
 \qquad J_{r-1}\ge D_r(M)-(d-L).
\]

## 2. Transfer the entire truncation certificate with no loss in the main coefficient

Retain the **actual** radical height \(L\) when summing the PR 263 price certificates (instead of immediately bounding it by \(T\)). Their proof gives
\[
 D_r(N)\ge(\beta_r+\lambda_r)T-\lambda_r L-C_r,
\]
with the following exact constants:

| r | \(\beta_r\) | \(\lambda_r\) | \(C_r\) |
|---:|---:|---:|---:|
| 3 | .91034 | 6.2603 | 620 |
| 6 | .83358 | 8.6087 | 869 |
| 9 | .49258 | 10.1239 | 1078 |
| 13 | .04482 | 13.4363 | 1420 |

The lower triple has the same radical \(R\); the same estimate with \(U\) in place of \(T\) holds provided that the generic small-argument spectral input applies there. Now use (1)–(2):
\[
\begin{aligned}
 I_{r-1}&\ge \beta_r T+\lambda_r(T-d)+(\lambda_r-1)(d-L)-C_r,\\
 J_{r-1}&\ge \beta_r U+\lambda_r(U-d)+(\lambda_r-1)(d-L)-C_r.
\end{aligned}
\]
Since every \(\lambda_r>1\), the common-excess budget cancels, leaving the stronger pair of estimates
\[
 \boxed{ I_{r-1}\ge\beta_r T+\lambda_r(T-d)-C_r,\qquad
 J_{r-1}\ge\beta_r U+\lambda_r(U-d)-C_r. } \tag{3}
\]
In particular for \(T\ge100000\), even discarding the positive term \(T-d\),
\[
 I_2>0.90T,\quad I_5>0.82T,\quad I_8>0.48T,\quad I_{12}>0.03T.
\]
These assert **changes** rather than large absolute valuations. A prime exponent must increase by at least 13 from the smaller to the larger matched term. Even after retaining only the part above a 5-unit rise, the product of those prime powers exceeds \(N^{0.82}\). The earlier single-triple method did not supply this. For very comparable centers (\(U\ge .999T,\ T\ge100000\)) the last lower estimate also gives \(J_{12}>0\), hence some exponent must decrease by at least 13. This is not a contradiction.

### Endpoint rise

Use the positional certificate of PR 263 with \(u_8=u_9=10.3,\ \theta=(.111,0,.111)\). Suppose that both endpoint rises are at most 7. At an endpoint, \(e\le8+(\min(e,f)-1)\). If \(e\le8\) use the old certificate; otherwise monotonicity of the losses gives
\[
 \sum u_j A_{ji}(e)+\theta_i e\le1+\theta_i(\min(e,f)-1).
\]
At the center \(\theta_i=0\) so its old tail bound is unchanged. The ordinary-prime sum costs at most \(L\) plus the common excess. At the small primes the extra endpoint term is bounded by \(8(2\log2+\log3)<24\) plus the same common-excess contribution. Summing and applying (1), the ordinary-price plus weighted upper height is at most \(L+\theta_{\max}(d-L)+24\le d+24\). The old row and height lower bounds are \((1.007272)T-104\). Therefore \((1.007272)T\le d+128\), impossible for \(T\ge20000\). Thus **one endpoint has a prime exponent increasing by at least 8**, conditional on the spectral input.

## 3. Spectral estimates on six genuine two-center cross fractions

Use the generic input from [the four-consecutive paper](https://hexagonmath.org/pdf/2612.04228v2), §§9–16, already described in PR 263, with profile 50. For any primitive rational \(t=a/b,\ b>0,\ |t|\le2^{-72},\ \log b\ge28\), take the explicit premise
\[
 H_0\log b\le5+
 \sum_{p\ge5\mid Z}L_{v_p(Z)}\log p+
 \sum_{p\ge5\mid ab}V_{v_p(ab)}\log p,\qquad Z=b-a,\ H_0=.01906.
 \tag{S'}
\]
This is the generic single-row estimate proposed in PR 263 before turning \(\log b\) into \(\kappa T\). Its extension to the following fractions is explicitly an external hypothesis, not a local re-verification of the independent-orders theorem. The constant 5 already absorbs the small-prime losses and fixed fees. We use both signs below. For \(M\ge2^{80}\), the tiny-argument and denominator conditions both follow from \(|t|<4/(M-1)\) and \(b\ge1/|t|\).

For \(i<j\) use
\[
 B_{ij}=Y_iX_j,\quad Z_{ij}=Y_j X_i,\quad B_{ij}-Z_{ij}=(j-i)D.
\]
Apply (S') to \((B_{ij}-Z_{ij})/B_{ij}\), and to \((Z_{ij}-B_{ij})/Z_{ij}\), each reduced to lowest terms. The reduced gcd is **exactly** \(g_i g_j\). For odd primes there is just one possible position, so this is immediate. At 2 if both terms are endpoints of odd centers, the valuations \(e_i,e_j\) have minimum 1 and \(f_i,f_j\) also have minimum 1. The identity
\[
 \min(e_i+f_j,e_j+f_i)=\min(e_i,f_i)+\min(e_j,f_j)
\]
holds in all four placements of those minima, including the swapped high endpoints. This proves the claimed gcd without a heuristic independence assumption.

Consequently the six logarithmic denominators sum to
\[
 2\sum_i\log Y_i+2\sum_i\log X_i-4G
 >6(T+U)-4G-4. \tag{4}
\]

### Local loss budget over both orientations of all three pairs

At an ordinary prime \(p\ge5\), let \(\delta=v_p(D)\). When p belongs to the support, denote its unique position's exponents by e,f. If \(e\ne f\), then \(\delta=\min(e,f)\), by exact subtraction. In the two pairs containing this position the reduced nonzero valuation is \(|e-f|\): one orientation measures it and the other does not. In the pair not containing this position it appears in the numerator, unmeasured, with exponent \(\delta\). Thus the total price is
\[
 2(L_{|e-f|}+V_{|e-f|})+2V_\delta .
\]

If \(e=f\), the baseline price is at most \(2V_1\) from the pair not containing the position. In the two pairs containing the position, the prime contributes only if \(\delta>e\), giving at most \(4V_1\) extra. Charge this to \(\delta-e\). A prime outside the common support has only numerator valuations, giving price at most \(6V_1\delta\). All additional charges are bounded by \(6V_1\) times the **uncovered gap valuation** \(\delta-\min(e,f)\) at support primes and \(\delta\) elsewhere. Their ordinary-prime logarithmic total is at most \(d-G+\log2\); the \(\log2\) compensates for its duplicated endpoint position.

Write \(C=\log P\), where \(P\) is the squarefree product of ordinary primes whose exponent changes. Then the six ordinary-prime loss sums satisfy
\[
 \mathcal L_{\rm all}\le2V_1 L+2(L_1+V_1)C+6V_1(d-G+\log2).
\]
Directed rational checks using the exact integrals from PR 263 give \(L_1<.0473,V_1<.0469,L_2<.0434,V_2<.0427,L_{13}<.0129,V_{13}=0\). All subsequent constants use those enlarged upper bounds. Combine the inequality with (S') and (4); \(30+4H_0+.2814\log2<31\). We obtain
\[
 .11436(T+U)-.07624G\le31+.0938L+.1884C+.2814(d-G).
\]
Since \(G\ge L\), this yields the cross-price bound
\[
 \boxed{.1884 C\ge .11436(T+U)+.11136L-.2814d-31.} \tag{5}
\]
It is important that the radical of the whole gap is not charged freely six times: only uncovered gap valuations have that cost.

## 4. A power lower bound on the radical of changed primes

The absolute upper triple alone supplies a radical floor. Take rows 7,8,9 of PR 263 with weights 22,10,10. At any positive exponent the ordinary-prime price is at most its exponent-one value; the two types of column have bounds
\[
 22V_1+10(L_2+V_2)<1.893,\quad
 22L_2+20V_1<1.893.
\]
Therefore \(1.60104 T\le210+1.893L\), so \(L>.84T\) for \(T\ge20000\).

Substitute this floor and \(d<T\) into (5):
\[
 .1884 C\ge .11436U-.0734976T-31.
\]
For \(T\ge100000\), if \(M\ge N^{9/10}\) this proves \(C>.15T\), i.e. \(P>N^{3/20}\). Even \(M\ge N^{3/4}\) gives \(P>N^{.06}\). The previously documented [CHANGING_PRIMES](../CHANGING_PRIMES.md) bounds are unconditional super-polylogarithmic; these new power bounds are **conditional on (S') and the single-triple spectral rows**, and apply to the stated relative-height ranges. They do not supersede that unconditional result.

### Large changes must coexist with a large radical of low changes

Let \(C_S\) count log primes with \(1\le |e-f|\le12\), \(C_H\) log primes with \(|e-f|\ge13\), ordinary primes only. Replace \(.1884C\) in (5) with \(.1884C_S+.0258C_H\), because \(V_{13}=0,\ 2L_{13}<.0258\) and losses decrease. The total difference of the exponents satisfies
\[
 13C_H\le\sum_{i,p}|e_i-f_i|\log p
 =\log(N^3-N)+\log(M^3-M)-2G
 <3(T+U)-2L .
\]
In particular \(C_H\le(6-1.68)T/13\). For \(M\ge N^{.9}, T\ge100000\), equation (5) now yields \(C_S>.10T\). Thus in the comparable-center regime, the large required increases from (3) cannot replace a polynomial-sized radical of **low** (1–12 unit) exponent changes. This is a genuine extra coupling of both triples, not a stronger statement about either triple separately.

## 5. Verification and remaining goal

Joint.lean checks the repeated-prime arithmetic, exact cross-minimum identity, pointwise transfer, terminal numerical cutoffs and cross-price implications; arithmetic certificates in check.py independently test synthetic valuations and the directed loss constants. The full spectral input remains external, and the factorization/height instantiation is in the written argument. No finite sweep extension or global solution of #850 is asserted.

Next target: combine the forced high rises, forced endpoint rise and polynomial abundance of low changes with congruences or a genuine joint spectral model that constrains the positions of those low/high changes. The single-center relaxed valuation witness from PR 263 is now substantially constrained, but we have not proved that every joint witness is impossible.

[CI 53316563791](https://github.com/mateocebrian2-afk/erdos-850-research/actions/runs/53316563791) passed all 16 named Lean theorems with only standard axioms (no sorryAx or trustCompiler), and the rational price checks, 3,969 two-adic pattern controls and 64,000 pointwise tail controls. No test establishes the external spectral input.
