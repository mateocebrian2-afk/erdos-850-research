# Three-term radical inequality: all ten rational maps, forced high prime powers, and a barrier

Continuation of [PR 262](../explicit_abc_global_height/README.md). Write \(N=y+1\ge2,\ Y_i=N+i\) for \(i=-1,0,1\), \(T=\log N\), and \(R=\operatorname{rad}(N^3-N)\). A counterexample to #850 requires \(R<N\). The task is to exclude this radical condition, or to exploit actual equality of the two ordered support profiles if that stronger condition cannot be established.

Prior repo PRs [118](https://github.com/mateocebrian2-afk/erdos-850-research/pull/118) and [125](https://github.com/mateocebrian2-afk/erdos-850-research/pull/125) already report computation of the radical inequality through \(4\cdot10^{18}\); we do not repeat or claim to extend that search here. Also see the distinct [three-term height threshold preprint](https://hexagonmath.org/pdf/2612.05329v1). The previously documented finite-height conclusion is a known consequence of abc; the current note concerns stronger structure inside the remaining range.

## 1. Complete classification of the supported rational maps

Suppose \(t=A(X)/B(X)\in\mathbb Q(X)\) is nonconstant, \(t(\infty)=0\), \(A,B\) coprime, and every finite zero or pole of \(t\) and every finite zero of \(1-t\) belongs to \(\{-1,0,1\}\). Put \(C=B-A\). The three polynomials \(A,B,C\) are pairwise coprime, and \(\deg A<\deg B=\deg C\).

In characteristic zero the Wronskian \(A'B-AB'\) is nonzero. At every root of multiplicity \(e\) of any of \(A,B,C\), it vanishes to order at least \(e-1\); for \(C\) use the identical form \(CB'-C'B\). Since there are at most three distinct roots,
\[
 \deg A+2\deg B-3\le\deg(A'B-AB')\le\deg A+\deg B-1,
\]
hence \(\deg B\le 2\). Thus **no higher-degree rational map in this class is missing**.

Degree one: \(A\) is constant and the roots of \(B\) and \(C\) must be distinct. The six possibilities are
\[
 t_{ij}=\frac{j-i}{X+j},\qquad i,j\in\{-1,0,1\},\ i\ne j.
\]
Degree two, constant numerator: the roots of \(B,C\) are disjoint, and the quadratic coefficients agree. Both cannot be squares of linear polynomials at distinct roots because their difference would be nonconstant. So one is a repeated root and the other has the two remaining simple roots. Equality of linear coefficients forces the repeated root to be the midpoint 0. Normalizing the quadratic coefficient gives the two maps \(1/X^2,-1/(X^2-1)\).

Degree two, linear numerator: its zero is one of the three roots, and the two other roots must be the double roots of \(B,C\). Their difference vanishes at their midpoint, again 0. The remaining two maps are \(4X/(X+1)^2,-4X/(X-1)^2\).

These four quadratic maps and six linear maps exhaust the class. In particular the two extra quadratic placements involving \(4N\) make use of \((N+1)^2-(N-1)^2=4N\), not merely \(N^2-(N-1)(N+1)=1\).

## 2. External input, precisely delimited

We use the ordinary-prime loss estimates of [four consecutive integers, Hexagon 2612.04228v2](https://hexagonmath.org/pdf/2612.04228v2), §§9–17, profile \((N_{\rm profile},D_{\rm profile},w,b_*)=(50,25,9/10,72)\). This is separate from the independently checked explicit rational abc input in PR 262.

For a primitive fraction \(t=a/b\) with \(b>0,\ |t|\le2^{-72},\ \log b\ge28\) let \(Z=b-a\). The single-row estimate derived there has coefficient \(H=G-d\), measured losses \(L_e\) at \(p^e\Vert Z,\ p\ge5\), unmeasured losses \(V_e\) at \(p^e\Vert |ab|\):
\[
 m=\frac1{6-w}-\frac1{6+w},\quad
 L_e=\int_{6-w}^{6+w}(1-e|z/6-1|)_+\frac{dz}{z^2},\qquad
 V_e=m(1-e/12)_+.
\]
We take as explicit external input the generic single-row inequality of §16 (including its finite fees, with \(K+J<1\)), extended to each of the ten fractions above. The proof of the local rules in §§9–16 is independent of the particular four original entries; the reader should review this instantiation, especially the small-prime losses; we have not independently derived the underlying independent-orders spectral theorem. In particular the present result is **conditional on this spectral input**, not a claim that the external proof or its extension has been formally checked here.

We compute \(H\) and \(G\) from the frequency-band integrals, not the rounded table, in the rational checker. It gives \(0.019067043\le H\le0.019067044\), \(G<0.415\). Use \(H_0=0.01906\). From the source's measured small-prime table and nonnegative extracted common-factor gains, the losses at 2 and 3 are at most \(3G+m\) and \(3G/2+m/2\), respectively. These also dominate the unmeasured loss bounds \(2m,3m/2\). We deliberately omit special improvements for square-denominator rows. The reductions of the denominator in the ten maps cost at most \(\log16\) relative to \(\kappa T,\ \kappa=1,2\), since only powers of 2 can cancel. All small-argument and height conditions hold for \(T\ge20000\), much more than \(\log(2^{80})\).

Using the relaxed constant 5 per row (larger than \(K+J+(3G+m)\log2+(3G/2+m/2)\log3+H_0\log16\)), the exact hypothesis needed downstream is therefore
\[
 H_0\kappa_j T \le 5+\sum_{i=-1}^1\sum_{p\ge5\mid Y_i} A_{ji}(v_p(Y_i))\log p. \tag{S}
\]
Only (S) is needed; it is not asserted unconditionally.

Number the rows from 0 to 9, as in check.py. For 0–5 take the six ordered pairs \((i,j)\) lexicographically: coefficient \(L_e\) at the measured position \(i\), \(V_e\) at the unmeasured position \(j\), zero elsewhere. For 6–9, all with \(\kappa=2\), the triples of coefficients at exponents \(e\) are:
\[
 (L_e,V_{2e},L_e),\quad (V_e,L_{2e},V_e),\quad
 (L_{2e},V_e,V_{2e}),\quad (V_{2e},V_e,L_{2e}).
\]
Primes \(p\ge5\) appear in at most one position; cancellation at 2 does not affect these rows.

## 3. Exact truncation certificates

Set
\[
 D_r=\sum_{i=-1}^1\sum_{p\mid Y_i}(v_p(Y_i)-r)_+\log p.
\]
Unlike the total radical estimate, \(D_r\) retains actual large multiplicities. It is the logarithm of the product of prime powers *above* threshold r. Use \(R<N\).

For each listed row-weight vector \(u_j\ge0\), and position weights \(0\le\theta_i\le1\), the checker proves
\[
 \sum_j u_j A_{ji}(e)+\theta_i e-(e-r)_+\le \lambda,\qquad e\ge1,\ i=-1,0,1. \tag{P}
\]
Only \(1\le e\le40\) need checking: for \(e\ge40\), all the losses are nonincreasing and \(\theta_i e-(e-r)_+\) is nonincreasing. The computation uses exact rational upper bounds for every loss, obtained by truncating the atanh series for logarithms and bounding its positive tail. This is a finite certificate, not a floating-point LP decision. Solver output was only used to suggest weights.

| r | Nonzero weights \(u_j\) (row:weight) | \(\theta\) | \(\lambda\) | \(\beta=H_0\sum\kappa_j u_j+\sum\theta_i-\lambda\) |
|---:|---|---|---:|---:|
| 3 | 8:61, 9:61 | (1,.52,1) | 6.2603 | .91034 |
| 6 | 1:1, 4:1, 6:66, 8:51, 9:51 | (1,1,1) | 8.6087 | .83358 |
| 9 | 1:6, 4:6, 8:99, 9:99 | (1,.84,1) | 10.1239 | .49258 |
| 13 | 7:140, 8:68, 9:68 | (1,.96,1) | 13.4363 | .04482 |

Sum (S) with weights \(u_j\) and (P) over ordinary primes weighted by \(\log p\). Their radical budget is at most \(T\). The missing small-prime contribution \(\theta_i e-(e-r)_+\) is at most \(r\); 2 occurs in at most two positions, 3 in one, giving an extra cost at most \(3r\) using \(2\log2+\log3<3\). Also
\(\sum_i\theta_i\log Y_i\ge T\sum_i\theta_i-1\) (the left endpoint differs by less than \(\log2<1\)). Consequently
\[
 D_r\ge\beta T-C,\qquad C=5\sum_j u_j+3r+1.
\]
The exact costs are respectively 620, 869, 1078 and 1420. Hence for any putative radical exception with \(T\ge100000\), **conditional on (S)**,
\[
 \boxed{D_3>0.90T,\quad D_6>0.82T,\quad D_9>0.48T,\quad D_{13}>0.03T.}
\]
In particular a prime exponent at least 14 is forced, and the product above threshold 6 exceeds \(N^{0.82}\). This is a much stronger structural constraint than the elementary conclusion that some prime exponent is at least 4. It does not exclude arbitrary high multiplicities.

There is also a positional exclusion. Suppose both endpoints \(N\pm1\) have every exponent at most 8, with the center unrestricted. Take \(u_8=u_9=10.3,\ \theta=(.111,0,.111)\). The pointwise price \(\sum u_j A_{ji}(e)+\theta_i e<1\) holds for the allowed endpoint exponents and all center exponents (monotonic center tail). The exact objective is \(1.007272\); the small-prime/left-endpoint/row costs are at most 128. Therefore \(0.007272\,T\le128\), impossible for \(T\ge20000\). So a hypothetical radical exception in that range has a prime exponent at least 9 **in one of the endpoints**, not merely in the center. This certificate is conditional on the same generic row input.

## 4. A limitation: the present method cannot prove the full inequality merely by taking more combinations

For each of the three positions consider a formal normalized valuation distribution with weight \(997/2997\) at exponent 1 and \(2/2997\) at exponent 1000. These nonnegative weights have per-position radical mass \(1/3\), total radical mass 1, and per-position log-height exactly 1:
\[
 997/2997+1000(2/2997)=1.
\]
The exact checker verifies for **all ten rows and all four profiles** in the source's Table 2 that these masses satisfy the asymptotic row inequalities \(\sum_i\sum_e A_{ji}(e)w_{i,e}\ge H\kappa_j\), even ignoring the nonnegative contribution at exponent 1000. The smallest certified margins are positive (greater than .006 for profile 50). Consequently no nonnegative linear combination of just these row inequalities, normalized radical budget and log-height identities can yield a contradiction. This is a countermodel to that relaxed optimization, **not an integer counterexample** to the radical inequality or #850. By §1, searching for other rational maps with only these three finite roots and \(t(\infty)=0\) cannot remedy this limitation.

This identifies a specific next mathematical objective: either improve the local spectral profiles/layers, or use actual termwise support equality of two distinct centers to constrain the high-exponent tail that survives the relaxation. We recommend the latter in conjunction with the new forced \(D_{13}\) mass and endpoint exponent.

## 5. Verification

`check.py` reproduces the rational logarithm enclosures, every price bound through exponent 40, all the displayed numerical inequalities, the positional price and the feasible relaxation. `Prices.lean` checks the finite weighted sum transfer and the terminal numerical implications; the external spectral input (S), polynomial classification and directed loss calculations are not re-proved in Lean. No claim to solve #850 or to extend the existing numerical radical scan is made.

[CI 53315564763](https://github.com/mateocebrian2-afk/erdos-850-research/actions/runs/53315564763) passed the exact rational checker and all eight named Lean theorems with only the three standard axioms (no sorryAx or trustCompiler). The conditional interface (S) remains external.
