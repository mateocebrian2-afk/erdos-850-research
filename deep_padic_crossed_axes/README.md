# Deep p-adic transfers: unbalanced axis segregation and stronger overlap restrictions

Continue [PR285/286](../eliminated_base_logarithms/README.md) in the same right high-high rank-six C=3 chart. Let
```
 X=2^u3^c<Y=2^v3^d, u,v>=3, c,d positive odd, u,v opposite parity,
 U=X−1=A^a B^b, U'=Y−1=A^a' B^b',
 N=2X−1=D^r E^s, M=2Y−1=D^r' E^s'.
 T=log X, H=log Y, R=H/T, G=2^m3^n=gcd(X,Y).
```
We use the proved weighted three-log bound log P>T/[4*10^12(70+log R)] for each of the four moving primes, T>=128, and H<6*10^15 T^2 log T. The bounded-ratio finiteness of PR285 is non-effective; thus on any unbounded hypothetical sequence R→∞. The present arguments restrict that remaining regime, without assuming that ratio tends to one.

## 1. Deep two-logarithm bound, including the prime 2

We use [Bennett, Bugeaud and Mignotte, *Perfect powers with few binary digits and related Diophantine problems, II*, Theorem 6, printed p.150](https://personal.math.ubc.ca/~bennett/BeBuMi-Camb-2012.pdf#page=5), the explicit rational form of [Bugeaud 1999, Theorem 2](https://doi.org/10.1017/S0305004199003692). For multiplicatively independent positive rational p-adic units α1,α2, choose E>1/(p−1) with v_p(α_i−1)>=E; in the 2-adic case require v2(α2−1)>=2. Let g be the least common exponent making both units 1 mod p, and L_i>=max(h(α_i),E log p), B'=b1/L2+b2/L1. The theorem bounds v_p(α1^b1−α2^b2) by
```
 36.1*g*L1*L2/(E^3 (log p)^4)
 * max(log B'+log(E log p)+0.4,6 E log p,5)^2.
```
This application uses positive rational squares and inverses, not a p-adic logarithm of −1.

Let J=|a*b'−a'*b|, s0=ν3(J), and L=2^m 3^max(1,n−s0) from PR282. Each of A,B is congruent to its own sign modulo L. For p in {2,3}, set E2=m+1 and E3=max(1,n−s0). Then A² and B^(−2) are multiplicatively independent positive rational units, their p-adic distances to 1 have valuation at least E_p (at 2 there is the extra factor A+ε), and g=1. Choose L1=2log A,L2=2log B, which are >=E_p log p since p^E_p divides the nonzero integer A²−1 or B²−1 respectively. The valuation of
```
 A^(2a')−B^(−2b') = B^(−2b')*((Y−1)^2−1)
                   = B^(−2b')*Y*(Y−2)
```
is d at p=3 and v+1 at p=2, in particular at least ν_p(Y). No possible cancellation of the real signs affects this calculation.

Since B'=log(U')/(2log A log B), the product B' E_p log p<=H/max(log A,log B). The weighted prime bound implies
```
 log B' + log(E_p log p)+0.4
 < log(4*10^12 R(70+log R))+0.4 < B_R := 37+2log R.
```
Here log(4*10^12)<30, log70<5, and log(70+x)<=log70+x for x>=0. As log A+log B<T, the height product L1 L2=4log A log B<=T². Also log p>2/3 and log p<2. The preceding theorem thus gives a single explicit inequality for both primes:
```
 ν_p(Y) E_p^3 < 28800 T² max(B_R,E_p)^2.
```
Indeed 36.1/(log p)^4<200 and max(B_R,6E_p log p,5)<=12max(B_R,E_p). This simultaneously treats the two ranges of E rather than assuming it is large enough to dominate the logarithmic parameter.

## 2. Axis segregation even when the height ratio diverges

In a crossed pair, exactly one of u,c increases from X to Y. Let q be that increasing prime (2 or 3) and p the decreasing prime. Its exponent in Y is denoted ℓq. For R>=2 its log contribution is at least H−T>=H/2 because the decreasing coordinate contributes at most T. Hence ℓq>=H/4, using log q<2. Section 1 implies
```
 E_q^3 <= 120000*(T/R)*max(B_R,E_q)^2.
 E_q <= max(120000*T/R, (120000*(T/R)*B_R^2)^(1/3)).
```
This split is exact: if E_q>=B_R, divide by E_q²; otherwise use the other branch. In the 3-direction, restore the determinant loss. The weighted individual prime bounds give
```
 J <= TH/(log A log B)
   < R*[4*10^12*(70+log R)]^2,
 log J < 74+3log R.
```
Thus ν3(J)<=log J/log3<74+3log R. If q=2 then ν2(X)=m<E2 because 2 is the increasing prime; for q=3, ν3(X)=n<=E3+ν3(J). In both directions one obtains the effective bound
```
 ν_q(X) <= 74+3log R+
            max(120000*T/R,(120000*(T/R)*(37+2log R)^2)^(1/3)).
```
This is new: it concerns the small coordinate of X even for H/T→∞. As log R=O(log T) by the earlier effective ceiling and R→∞, the right side is o(T). Therefore on every remaining unbounded sequence, after selecting one of the two orientations,
```
 log X = ν_p(X)log p + o(T),
 log Y = ν_q(Y)log q + o(H),   p≠q.
```
In other words, the two halves must be dominated by opposite singleton prime powers. The determination of the increasing coordinate and this ceiling use only unconditional logarithm estimates and the earlier signed lift.

## 3. First-order cancellation in signed-modulus reconstructions

This is an exact algebraic argument, not an asymptotic sieve. Write W=2^i 3^j, with i>=3, j positive odd, and W−1=P^aQ^b (two distinct odd primes). Suppose L0>=24 divides W, P,Q are both congruent to their own signs modulo L0, and let T0=log W, ell=log L0. Choose p as the decreasing singleton prime (the other prime is q), η=ν_q(W)log q, and
```
 M0=p^min(ν_p(L0),ν_p(W/L0)).
```
Then M0 divides both L0 and W/L0. Because log L0<=T0/2+log2 (from (L0−1)^2<=W−1), the smaller of the two p-adic masses in L0 and W/L0 is at least ell−η−2:
```
 log M0 >= min(ell−η,T0−ell−η) > ell−η−2.
```
Use signed normalized coordinates P=εP(1+L0*x), Q=εQ(1+L0*y), where x,y are nonzero signed integers. Since W−1≡−1 mod L0, εP^a εQ^b=−1. Expanding once gives the exact congruence
```
 W/L0 ≡ −(a*x+b*y) mod L0.
```
In particular M0 divides a*x+b*y. The next steps prove that this algebraic cancellation can be forced when L0 has sufficient logarithmic mass.

### 3.1 Exclude overlap above one third, uniformly

Suppose 3ell>T0+η+4. Then W−1<(L0−1)^3 (use log(L0−1)>ell−log2), so a=b=1. The signs are opposite; relabel P=L0*x+1 and Q=L0*y−1 with x,y positive. Direct expansion gives W/L0=L0*xy+y−x. Both x,y are <2W/L0² by the lower factor bound L0−1; thus |y−x|<2W/L0². The preceding lower bound for M0 gives log M0> T0−2ell+log2. Since M0 divides y−x, this forces y=x. The exact product then gives W=L0²*x², impossible as j is odd. Hence the following effective restriction applies to each of the two smaller shifted values:
```
 3 log L0 <= log W + ν_q(W)log q + 4.
```

### 3.2 Squarefree smaller shifted values above one quarter

Suppose 4ell>T0+η+6. Then W−1<(L0−1)^4, so a+b<=3. If sum=3 relabel a=1,b=2. Because each factor is at least L0−1, both primes are <=(W−1)/(L0−1)^2. The signed coordinates therefore obey |x|,|y|<5W/L0³: use L0−1>L0/2 and W/L0³>(1−1/L0)^3; the sharper elementary bound 1/L0<W/L0³ suffices. It follows |x+2y|<15W/L0³. The hypothesis gives log M0>T0−3ell+log15. The divisibility just proved forces x=−2y.

The sign of the first factor is negative (its exponent is one and the other is even), so x<0 and y>0. Put z=L0*y, positive and divisible by 24. The exact polynomial identity then yields
```
 W=1−(1−2z)(1+z)^2 = z²(3+2z).
```
As W is 2,3-smooth, z is 2,3-smooth and the odd factor 3+2z must be a power of 3. If 9|z, that power has valuation exactly one, impossible. Otherwise z=3*2^h with h>=3 and 3+2z=3(1+2^(h+1)), so 3^k=1+2^(h+1) for some k>=1. Modulo 16 this forces 4|k; modulo 5 it is then impossible since 2^(h+1) is nonzero modulo5. Thus sum=3 cannot occur. Only a=b=1 remains: W−1 is squarefree.

The exact polynomial identities, product lower bounds and threshold transfer are checked in Lean. The modular argument is also audited by a finite table of power residues.

## 4. Consequences for both pairs in the residual regime

Use W=X,L0=L for the half-endpoint and W=2X,L0=C (the central signed modulus of PR283) for the centers. In both cases L0 divides W, L0>=24, the sign conditions hold and (L0−1)^2<=W−1. The loss of log modulus compared to log G is at most log J (or log K for 2X), which is O(log R) by the weighted bound. The change in η for W=2X is at most log2.

Section 2 gives η=o(T) along every unbounded hypothetical sequence. Consequently the effective one-third inequality for W=X proves
```
 limsup log G / T <= 1/3.
```
If instead liminf log G/T>1/4 on such a sequence, both moduli satisfy the fourfold threshold eventually; section 3.2 proves that both smaller shifted values must have exactly the squarefree form
```
 X−1=AB, 2X−1=DE.
```
Thus the entire overlap interval strictly above one third is excluded asymptotically even in the unbounded-ratio regime, and the band strictly between one quarter and one third is reduced to simultaneous squarefree smaller shifted values. For log G/T at or below one quarter, or without the liminf condition, this argument does not assert squarefreeness. It also does not exclude isolated finite solutions. The new inequalities are independent of any abc premise.

## Verification scope

The p-adic estimate is an external, unconditional theorem with its deep-unit hypotheses explicitly checked; it is not formalized in Lean. The earlier finite/non-effective height ratio argument is not replaced by an effective cutoff here. Run `python3 deep_padic_crossed_axes/check.py` for arithmetic constants, exact signed congruence identities and the smooth-factor modular checks. `Axes.lean` checks the algebraic bounds, signed polynomial identity and the core divisibility/threshold transfers. No global proof is claimed.

## 5. All fixed multiplicity budgets: one extra exponent excluded

The first-order cancellation is not limited to two or three factors. Fix a,b>=1 and k=a+b, use the signed variables from section 3, and write g0=gcd(a,b). Because every prime factor is >=L0−1, each one is <=(W−1)/(L0−1)^(k−1). Consequently |a*x+b*y|<=k*2^k W/L0^k (the generous bound follows from L0−1>L0/2 and W>(L0−1)^k). If
```
 (k+1)*ell > T0+η+log(k*2^k)+2,
```
the bound log M0>ell−η−2 and the divisibility from section 3 force a*x+b*y=0. Thus x=(b/g0)t0, y=−(a/g0)t0 for a nonzero integer t0. Put z=L0*t0. The polynomial identity becomes
```
 W=1−(1+(b/g0)*z)^a (1−(a/g0)*z)^b = z² F_ab(z).
```
The polynomial F_ab has integral coefficients, nonzero constant coefficient (a*b²+b*a²)/(2*g0²), and degree k−2. If k=2 then W=z², forbidden because the 3-exponent is odd. If k>=3 then F_ab is a fixed nonconstant polynomial with nonzero constant term. Both |z| and F_ab(z)>0 are 2,3-smooth because their product z²F_ab(z)=W is 2,3-smooth.

For fixed (a,b), this has only finitely many z, effectively bounded. To see the effectivity directly, let D=k−2 and c_D be the nonzero leading coefficient. For sufficiently large |z|, F_ab(z) has the sign of c_D z^D and F_ab(z)/(|c_D| |z|^D) is a positive rational equal to 1+O(1/|z|), nonzero difference from 1 except at the finitely many integer roots of the fixed nonzero lower-degree remainder. Write |z|=2^h3^i and F_ab(z)=2^j3^l. Then the ratio is 2^(j−Dh)3^(l−Di)/|c_D| with all variable coefficients O(log |z|). Matveev's real theorem in at most three fixed rational bases gives a lower bound of the form (log |z|)^(-C_ab) for the nonzero difference; that is incompatible with O(1/|z|) above a computable threshold. All coefficient, sign and finite-root bounds can be chosen effectively from F_ab. This does not claim that those effective bounded lists have been exhausted.

Consequently, for any fixed integer k>=2, on an unbounded hypothetical sequence with liminf log G/T>1/(k+1), the sum of the two smaller exponents in each pair is eventually AT MOST k−1. Indeed the signed factor lower bound first gives sum<=k, and if infinitely often sum=k, pass to one of the finitely many fixed positive pairs (a,b); the displayed strict overlap threshold then forces the polynomial cancellation and bounded W, a contradiction. This uses the axis estimate η=o(T) and log J,log K=o(T), not any unproved equidistribution. Section 4 is the first two cases of this general budget improvement. For each k the statement removes a complete multiplicity layer; if the smaller exponent sums stay below k, it does not exclude that family.
