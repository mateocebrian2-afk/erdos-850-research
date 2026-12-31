# Stage 49: tightened weighted Matveev cap

This note rechecks the analytic inequality from Stage 43 and improves its numerical constants. The assumptions are exactly the descending hypotheses used there, not a new unconditional theorem about all solutions of Erdős #850.

Assume p≥101 is prime, u∈{5,7}, a≥2, b≥1, 3≤d<b, u<t<2p, 3^t<q, and
`2^a p^b+1=3q`, `2^c p^d+1=3^t q^u`.
Write X=2^a p^b, T=t−u, e=c−au, M=bu−d. Then
`2^c p^d+1=3^T(1+X)^u`, so e,M>0 and
`0<L=e log 2−T log 3−M log p < u log(1+1/X) ≤ 7/X`.
Indeed 3^T((1+X)^u−X^u)>1.

Since c>a, the identity gives 3^T≡1 (mod 2^a), hence 2^a≤4T<8p≤p² by the elementary 2-adic LTE formula (here a≥53, or a≥3 and T even, as in the earlier descending reductions). Thus log X ≤(b+2)log p. Also T log 3<t log 3<log q≤log X, M≤7b, and L≤1<log p. Consequently

    e log 2 = L+T log 3+M log p ≤(8b+3)log p ≤12b log p.

Consult [Matveev (2000), Theorem 2.1, formulas (1.3), (2.1)–(2.3)](https://www.mathnet.ru/links/11696330cc866d273c92c771a63da235/im314_eng.pdf#page=3), DOI [10.1070/IM2000v064n06ABEH000314](https://doi.org/10.1070/IM2000v064n06ABEH000314). Specialize to n=3, field Q, D=κ=1, α=(2,3,p), b_j=(e,−T,−M), A_j=log α_j. The logarithms are Z-linearly independent because 2,3,p are distinct primes, and −M≠0. The weighted B=max(1,max |b_j|A_j/A_3) is ≤12b. The theorem's constants become

    C=(16/6) exp(1)^3·9·5·16^4·(3 exp(1)/2),
    C0=101/5+(11/2)log 3,
    K=C C0 log 2 log 3.

Thus log L > −K log p log(18 exp(1)b). This uses the weighted parameter of the original theorem, not the unweighted corollary.

## Exact rational estimates

All three estimates below follow by the positive exponential power series:

* exp(1)<272/100, because sum through n=6 plus the geometric bound on the tail from n=7 is 31967/11760<272/100 (successive tail ratios at most 1/8).
* log 2<347/500, since the partial exponential sum through n=4 at 347/500 is 3000289173281/1500000000000>2.
* log 3<11/10, since the partial sum through n=5 at 11/10 is 36015101/12000000>3.

All factors of K are positive. Substituting these rational upper bounds gives, by exact arithmetic, K<13,100,000,000. Also 18 exp(1)<60. The upper bound L≤7/X gives log L≤(1−b)log p, since p≥101. Cancelling log p>0 therefore yields

    b < 1+13,100,000,000 log(60b).

Set N=420,000,000,000. If b≥N, then 60N<2^45, so

    log(60b)=log(60N)+log(b/N)
      <45·(347/500)+(b/N−1) =30.23+b/N,

using log x≤x−1 for positive x. Hence

    b < 1+13,100,000,000(30.23+b/N).

At b=N the right side is 409,113,000,001<N; its slope 13,100,000,000/N is smaller than one. This is impossible for b≥N. Therefore

    b<420,000,000,000, and B=b/gcd(b,d)≤b implies B<420,000,000,000.

TightCap49.lean verifies the rational Taylor comparisons, coefficient arithmetic, integer-scaled tangent contradiction, and the final divisibility contradiction. The standard analytic Taylor/log inequalities and the classical Matveev theorem are stated and applied here; they are not claimed to be reconstructed in standalone Lean. Earlier equations and descending conditions remain inherited. This cap is smaller than 465,817,912,560, the minimum product forced when all four independent auxiliary-prime projections require 17,19,23,29.
