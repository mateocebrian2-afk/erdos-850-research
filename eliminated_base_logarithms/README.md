# Three-log elimination and the small-overlap regime

Continuation of [the crossed-gap determinants](../crossed_gap_determinants/README.md), for the same right-high-high C=3 rank-six chart. The final wide run [53348035356](https://github.com/mateocebrian2-afk/erdos-850-research/actions/runs/53348035356) certified 7253 → 409 → 318 → 178 → 0 interval rows. All drops through 63 for the exponent of 2 or through 40 for the exponent of 3 were excluded; any solution in the chart has |u−v|>=65 and |c−d|>=42. This is separate from the new analytic argument below.

## 1. Eliminate one moving prime from each pair

Keep the notation
```
 X=2^u3^c<Y=2^v3^d, u,v>=3, c,d positive odd, u and v opposite parity,
 U=X−1=A^a B^b, U'=Y−1=A^a' B^b',
 N=2X−1=D^r E^s, M=2Y−1=D^r' E^s'.
 T=log X, H=log Y, G=gcd(X,Y).
```
Recall H<10^17 T^3 from PR282. All four moving primes are distinct and different from 2 and 3. Work either with W=X,Z=Y,P=A,Q=B or W=2X,Z=2Y,P=D,Q=E, and denote the corresponding positive exponent rows by (a,b),(a',b'). Write W=2^j3^c, Z=2^k3^d, with j,k opposite parity. The determinant Δ=j*d−k*c is odd.

The exact cancellation
```
 (W−1)^b' / (Z−1)^b = P^(a*b'−a'*b)
```
gives a linear form with only ONE moving prime,
```
 Λ = 2^(j*b'−k*b) 3^(c*b'−d*b) P^(−a*b'+a'*b) − 1.
```
It is nonzero: if zero, uniqueness of prime factorization gives j*b'−k*b=c*b'−d*b=0. Multiplying the first relation by c and subtracting the second times j gives bΔ=0, impossible. The same cancellation eliminates P instead of Q, giving a form with Q only. In both cases this requires neither bounded exponents nor a bound on either prime.

Put t=log W,h=log Z. Every exponent in the first row is <2t and every exponent in the second row is <2h (log2>1/2), including j,c and k,d respectively. Each of the three integer coefficients is a difference of two nonnegative products, so its absolute value is <4th<16TH. The same is true with the primes interchanged.

On the other side the real logarithm of 1+Λ is exactly
```
 b' log(1+1/(W−1)) − b log(1+1/(Z−1)).
```
Its absolute value is <4h/(W−1)<16H exp(−T)<16*10^17*T^3 exp(−T). For T>=128 the exact comparison 8^64>32*10^17*128^3*3^64, e>8/3 and monotonicity of exp(T/2)/T^3 imply this is <exp(−T/2)/2. Hence |Λ|<exp(−T/2), using |exp(x)−1|<=2|x| for |x|<=1/2.

Apply Theorem 9.4 (real field case) of [Bugeaud, Mignotte and Siksek, Annals of Mathematics 163 (2006), p.989](https://annals.math.princeton.edu/wp-content/uploads/annals-v163-n3-p05.pdf#page=21), the explicit version of Matveev used in PR282. The three-log constant 1.4*30^6*3^4.5 is <2*10^11 (sqrt3<2), degree is one, and the product of modified heights is log2*log3*log P<log P. The real estimate gives
```
 T/2 < 2*10^11 log P (1+log(16TH)).
```
Because H<10^17 T^3 and 8^43>16*10^17*3^43, the final bracket is <44+4log T<14log T for T>=128 (log T>=7log2>14/3). Therefore **every moving prime satisfies the same effective lower bound**
```
 log P > T/(6*10^12*log T)   for P in {A,B,D,E}, T>=128.
```
This improves the previous separate lower bounds from G, and works even when G is tiny. In particular with any one moving prime bounded by a fixed P0, the entire smaller-height range is effectively bounded: T < max(128,(6*10^12*log P0)^2), since log T<=sqrt T for T>=1. H is then effectively bounded by PR282. This does not certify that enormous finite range.

## 2. Exponent and determinant budgets improve

Each exponent in U,N is less than 12*10^12 log T, and each exponent in U',M less than 12*10^12 (H/T) log T, by the bound just proved and log(2X)<2T, log(2Y)<2H. Thus for the two support-prime determinants J and K of PR284 we can replace the earlier TH estimate by
```
 J,K < Q0 := (12*10^12)^2 (H/T) (log T)^2.
 G^5 < 4(Y−X) Q0^4.
```
In particular if H/T is bounded, all eight odd-prime exponents are only logarithmic in T, and both determinants are at most quadratic in log T. The signed lifting proof now loses at most O(log log T) from the logarithm of G in this bounded-ratio regime. These are effective restrictions, independent of the next non-effective result.

## 3. Transfer of genuine gcd bounds for fixed S-units

The external input here is the unconditional [Corvaja–Zannier, *A lower bound for the height of a rational function at S-unit points*, Corollary 1, arXiv:math/0311030v2, p.2](https://arxiv.org/pdf/math/0311030#page=2) (published in Monatshefte für Mathematik 144 (2005), 203–224). For each fixed finite set S and ε>0, multiplicatively independent positive S-unit integers W,Z have log gcd(W−1,Z−1)<ε max(log W,log Z), outside a finite exceptional set. This statement is non-effective; we do not claim a computable threshold.

Both (X,Y) and (2X,2Y) are multiplicatively independent S-unit pairs for the FIXED set S={2,3}, because their respective exponent determinants are odd. No variable support prime is added to S. In any infinite sequence of solutions, T and H tend to infinity (otherwise the height bound leaves only finitely many X,Y). The two applications give
```
 log gcd(U,U')=o(H),  log gcd(N,M)=o(H).
 log(ABDE)=o(H).
```
The second assertion follows since AB and DE divide the respective gcds. Since G<=J(A+1) by the earlier signed lift and log J=O(log T+log H), also log G=o(H).

A useful unconditional implication for the whole chart, even with unbounded H/T, is that the abc triples (1,Y−1,Y) have radical 6AB with log radical=o(H); similarly (1,2Y−1,2Y) has radical 6DE. Thus an infinite family would have unbounded abc quality already among these very special triples. **Any fixed polynomial radical bound for these special four-prime triples would imply finiteness of the chart**, not necessarily absence of finite exceptions. This isolates a weak conditional input; it is not asserted as a theorem.

## 4. Axis segregation and opposite prime-power dominance

Now take any unbounded sequence with H/T bounded, without assuming H/T approaches 1. All the preceding o(H) statements then become o(T). For two nonnegative two-coordinate rows (x,y),(z,w), if min(x,z)+min(y,w) is less than both row sums, the two minima must be on opposite rows. If their sum is <=η, then, after swapping the bases if necessary, z<=η and y<=η. The elementary implication is formalized in Lean.

Apply this first to the singleton masses u log2,c log3,v log2,d log3; their common minimum sum is log G=o(T). After a choice of orientation, one singleton half is asymptotically dominated by its 2-power and the other by its 3-power:
```
 u log2~T, c log3=o(T), v log2=o(T), d log3~H,
```
or the interchanged orientation. This is a stronger asymptotic overlap obstruction than the one-sixth threshold in PR284; it covers every fixed positive fraction of T at bounded H/T.

Apply it also to a log A,b log B,a' log A,b' log B. The two minima sum to log gcd(U,U')=o(T). After independently relabelling A,B, we must have
```
 a log A~T, b log B=o(T),
 a' log A=o(T), b' log B~H.
```
Likewise for D,E and the central exponent rows. All four log primes are o(T), but bounded below by T/(6*10^12 log T). Consequently the four dominant prime exponents each tend to infinity, are O(log T), and the ratio of each smaller exponent to its corresponding dominant exponent tends to zero. This also proves non-effective finiteness, in bounded H/T families, whenever the maximum exponent of at least one moving prime remains bounded. The conclusion is not that all eight exponents grow.

## 5. Exact multiplicity cap and simultaneous Wieferich obstruction

Let P be a common prime of W−1 and Z−1, and e=min(v_P(W−1),v_P(Z−1)). The determinant elimination of the bases 2 and 3 gives P^e dividing both 2^|Δ|−1 and 3^|Δ|−1. For a base q in {2,3}, its order modulo P divides both Δ and P−1. LTE gives exactly
```
 v_P(q^|Δ|−1)=v_P(q^(P−1)−1)+v_P(Δ).
```
Thus with w(P)=min(v_P(2^(P−1)−1),v_P(3^(P−1)−1)),
```
 e <= w(P)+v_P(Δ).
```
Use the shifted determinant for D,E. This exact local cap is valid at every prime in the chart, not only for fixed-size primes.

For T>=10^18, the three-log prime bound implies P>16TH> |Δ|: indeed T/(6*10^12 log T)>43+4log T at T=10^18 by log(10^18)<54 and the checked integer inequality 10^18>6*10^12*(43*54+4*54^2); the inequality persists because T/(log T)^2 increases. Therefore v_P(Δ)=0. If the common multiplicity is >=2, then P must be a simultaneous Wieferich prime to bases 2 and 3; if its common multiplicity is >=k, then both Fermat congruences must hold modulo P^k. Existence of such huge primes is not excluded by the present proof.

In particular on a hypothetical bounded-ratio infinite sequence without simultaneous Wieferich primes among the moving supports, every minimum multiplicity is one eventually. The crossed dominance then gives the exact forms U=A^a B, U'=A B^b and N=D^r E,M=D E^s, with all four large exponents tending to infinity but O(log T). This is an explicit new structural target rather than a bounded enumeration. The general simultaneous-Wieferich branch remains open.

## Verification scope

Run `python3 eliminated_base_logarithms/check.py` for the integer constants, 1000 coefficient-elimination checks, exact local p-adic valuation cap audits on small genuine S-unit pairs and the dominance checks. `Transfer.lean` checks the algebraic coefficient elimination, real product inequalities, constants, crossed mass lemma and conditional radical implication. Matveev, Corvaja–Zannier, LTE and the passage to limits remain external/written mathematical arguments; no claim that these theorems are fully formalized. Neither this chart nor #850 is globally resolved.

## 6. Weighted Matveev upgrade: non-effective finiteness at EVERY bounded height ratio

The coarse three-log estimate above still loses log T. The weighted version of Matveev removes that loss, which is decisive when combined with Corvaja–Zannier.

Use Matveev's original weighted additive estimate, [Matveev (2000), Izvestiya: Mathematics 64, 1217–1269, DOI 10.1070/IM2000v064n06ABEH000314](https://doi.org/10.1070/IM2000v064n06ABEH000314), in the explicit formulation of [Odjoumani–Ziegler, *On prime powers in linear recurrence sequences*, Lemma 1, p.354](https://link.springer.com/content/pdf/10.1007/s40316-021-00163-9.pdf#page=6). For linearly independent logarithms with the last coefficient nonzero, its parameter is B=max(1,max_i |b_i|A_i/A_last). For three positive rational primes with the last prime P, the field degree and real-field parameter are both one, and A_i can be their natural logarithms. Its bound is
```
 log|λ| > −C log P log(5B),        C=10^12.
```
Indeed the constant C(3,1) of Lemma 1 is <3*27*9*5*16^4*5 using e<3; its C0 is <30, W0=log(1.5eB)<log(5B), and log2*log3<1. The integer product is <10^12 and is checked in Lean. The hypotheses here are essential: the logs of 2,3,P are linearly independent over the rational numbers by unique factorization, and the final coefficient is the nonzero support-prime determinant ±J or ±K. Nonvanishing of J (odd) and K (proportionality obstruction) was proved in PR282 and PR283 respectively. No approximation in an unknown number field or moving-target Roth theorem is assumed.

In the notation of section 1, the **weighted** coefficient bound is
```
 B <= th/(log P log Q).
```
For example |j*b'−k*b|log2 <= max(j log2*b',k log2*b) <= th/log Q, since j log2<=t, k log2<=h, b<=t/log Q and b'<=h/log Q. Dividing by log P proves the required bound for the coefficient of log2. The same holds for log3. The final coefficient |a*b'−a'*b| is already <=th/(log P log Q). This upper bound exceeds one because t<h and P,Q are factors of W−1. The same calculation works after eliminating the other prime.

Write R=H/T>=1 and r=max(T/log P,T/log Q), both positive with r>0. Because t<=2T and h<=2H, B<=4Rr^2 in either cancellation. The upper bound from section 1 gives log|λ|<−T/2. Applying the weighted theorem to the prime with larger normalized inverse height gives
```
 r < 2C log(20Rr^2).
```
For every r>0, log r<=r/(8C)+log(8C)−1 by log z<=z−1. Substitution and rearrangement give
```
 r < 4C[log(20R)+2log(8C)−2]
   < 4C(70+log R).
```
Thus the stronger effective bound, holding for all four primes and every T>=128, is
```
 log P > T/[4*10^12*(70+log(H/T))].
```
The weighted product chain and self-cutoff algebra are Lean-checked.

**Theorem (unconditional non-effective finiteness at bounded ratio).** For every fixed R0>=1 there are only finitely many solutions in this chart with H/T<=R0. If infinitely many existed, the previous height bound would force T,H→∞ along a subsequence. The weighted lower bound gives log A >= T/C1 >= H/(R0*C1), with C1=4*10^12*(70+log R0), while the fixed-{2,3} Corvaja–Zannier bound gives log A<=log gcd(U,U')=o(H). Contradiction. The elementary final inequality is formalized in Lean. No effective threshold for the finite exceptional points of Corvaja–Zannier is supplied, so this is not a finite certificate excluding those points.

Equivalently, on any unbounded hypothetical sequence of solutions in this chart the ratio log Y/log X must tend to infinity. In particular any family contained in Y<=X^K for a fixed K is finite. The new weighted estimate supersedes the bounded-ratio asymptotic profiles of section 4 (and the one-sixth near-height exclusion of PR284); those hypothetical profiles cannot occur in an infinite sequence. Only the regime of unbounded height ratios and finite exceptions remain. The effective coefficient estimates and the original local valuation cap continue to hold there. This is a genuine unconditional finiteness statement for a large geometric region, not a proof of rank six or of #850.

## 7. Effective ceiling for the remaining unbounded height ratio

One can also use weighted Matveev directly on the larger half-endpoint:
```
 λ' = v log2 + d log3 − a' log A − b' log B
    = log(1+1/(Y−1)).
```
Here choose the larger of log A and log B as last height Lmax; its coefficient is nonzero and the four prime logarithms are rationally independent. Each weighted numerator |coefficient|*A_i is <=H, by the positive product identities for Y and Y−1. Thus the parameter B<=H/Lmax. The n=4 version of Lemma 1 gives log|λ'|>−10^14 log A log B log(5H/Lmax): the constant times C0 is bounded by 81*11*6*20^5*6*35<10^14, again using e<3. Since |λ'|<2/Y, H>128 implies H/2<10^14*T^2*log(5H/Lmax).

Section 6 proves Lmax>T/[4*10^12(70+log R)], R=H/T. Hence
```
 H < 2*10^14*T^2*(37+2log R).
```
The estimate follows from log(2*10^13)<32, log70<5, and log(70+x)<=log70+x for x>=0. In particular with the already established R<10^17 T^2 and log(10^17)<40, we obtain the effective global ceiling
```
 H < 6*10^15*T^2*log T  (T>=128).
```
The constant inequalities use 8^32>2*10^13*3^32 and 8^40>10^17*3^40. Thus the only possible unbounded family lies between a ratio tending to infinity and this explicit quadratic-logarithmic height bound. It remains to rule out such ratios and to handle the finite exceptional sets; this is not yet a full solution.
