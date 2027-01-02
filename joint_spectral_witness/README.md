# An exact joint profile surviving forty spectral rows, cubic abc, and the multiplicity integral

Continuation of [PR 264](../joint_valuation_spectral_gap/README.md). The previous note forces high rises together with a large radical of low changes for sufficiently large comparable centers, under the generic spectral-row hypothesis. Here we test whether these conditions are already incompatible at the level of log-weighted exponent distributions. The answer is **no**, even after several more cross identities and earlier constraints. This is a countermodel to a specified relaxation, emphatically not an integer counterexample to Erdős #850 and not an assertion that the full spectral theorem or explicit abc admits such a counterexample.

We distinguish the additional exact algebraic identities, the finite certificate, and the missing global constraint.

## 1. Four quadratic two-center identities

Let \(M<N\) denote centers, \(X_i=M+i,Y_i=N+i\) for \(i=-1,0,1\), \(D=N-M,\ S=N+M,\ Q_-=NM-1,\ Q_+=NM+1\). These identities follow by expansion:
\[
\begin{aligned}
N^2(M^2-1)-M^2(N^2-1)&=-DS,\\
(N+1)^2(M-1)^2-(N-1)^2(M+1)^2&=-4DQ_-,\\
Q_-^2-D^2&=(N^2-1)(M^2-1),\\
Q_+^2-S^2&=(N^2-1)(M^2-1).
\end{aligned}
\]
The last two give especially small fractions \(D^2/Q_-^2,\ S^2/Q_+^2\), and their opposite orientations. The same-position fractions \(X_i/Y_i\) and \(-X_i/D\) are also small when the normalized height ratio is strictly below one. At height ratio one we include their inequalities in the relaxation anyway; for actual integers applicability there would require a small-argument check. All generic spectral applications remain conditional on PR 264's (S').

At odd support primes the first two determinant numerators contain the expected extra factors: a center prime divides \(S\) to the minimum valuation if its exponents differ; an endpoint prime divides \(Q_-\) to the minimum when its exponents differ. For equal exponents, the possible extra valuation of \(D\) and the extra valuation of the corresponding sum/product cannot both be positive (reduce the two leading terms modulo p). At ordinary primes outside the three supports, \(D\) is coprime to \(S\) and \(Q_-\), since simultaneous divisibility would place the prime in the center or an endpoint. Also \(S\) and \(Q_+\) have no common outside prime, and \(Q_+\) has no odd support prime. These statements follow from
\[
 (N+M)-(N-M)=2M,\quad
 (NM-1)-M(N-M)=M^2-1,\quad
 M(N+M)-(NM+1)=M^2-1.
\]
We work with an ordinary-prime relaxation; fixed-powers contributions at 2 or 3 have logarithmic mass zero in the displayed profiles. No assertion about general unbounded small-prime losses is needed for a countermodel in this subclass.

## 2. Exact one-parameter family

Normalize logarithms by \(T=\log N\). Let \(\tau=\log M/T\), and choose any real \(\tau\in[1/2,1]\). The model uses normalized log radical and log gap both 1, with every common minimum exponent exactly 1 (the squarefree-gap model). At positions left, center, right choose radical masses
\[
 (r_-,r_0,r_+)=(1/4,1/2,1/4)
\]
and low-rise masses \(a=(1/20,9/50,1/20)\), low-fall masses \(b=(1/20,\min(9/50,\tau-1/2),1/20)\). These are masses of log primes, not frequencies of actual integer primes. For each position put \(h=(1-r-a)/999,\ j=(\tau-r-b)/999,\ m=r-a-b-h-j\). Assign weights:

| Upper exponent e | Lower exponent f | Weight |
|---:|---:|---:|
| 1 | 1 | \(m\) |
| 2 | 1 | \(a\) |
| 1 | 2 | \(b\) |
| 1000 | 1 | \(h\) |
| 1 | 1000 | \(j\) |

All weights are nonnegative over the interval. Their mass at each position is exactly r, their e-weighted moment is 1, and their f-weighted moment is \(\tau\). Each minimum is 1, so the common excess is zero and the normalized sum of gap valuations is exactly 1. In particular large and small changes coexist; both endpoint high-rise weights are positive.

For the additional unknown divisors, assign disjoint exterior prime sets, all with exponent one, allocating normalized masses \(1-r_0\) for the exterior factor of \(S\), \(1+\tau-r_--r_+\) for the exterior factor of \(Q_-\), and \(1+\tau\) for \(Q_+\). At support primes set the ordinary controlled valuations of \(S\) (center) and \(Q_-\) (endpoints) equal to the common minimum 1. These log budgets exhaust the expected normalized heights \(1,1+\tau,1+\tau\); no claims of existence of prime factorizations meeting those budgets are made.

## 3. Forty normalized row tests, all four profiles

The loss functions and height coefficients are the exact rational enclosures from PR 263, derived from [the four-term paper](https://hexagonmath.org/pdf/2612.04228v2), §§9–16. In particular \(L_e,V_e\) decrease, \(L_0=V_0=0\). The check is \(\sum A(e,f) w\ge H\cdot\text{normalized reduced denominator height}\), dropping fixed constants in the asymptotic relaxation. The following counts are per profile:

* 20 single-center rows: ten maps on each center.
* 6 linear cross fractions: both orientations for each pair of positions from PR 264. Ordinary denominator height is \(1+\tau-r_i-r_j\).
* 6 same-position rows \(X_i/Y_i,-X_i/D\). Denominator height is \(1-r_i\), and outside-position gap primes contribute measured/unmeasured exponent-one losses.
* 4 quadratic cross rows (first two identities in §1, each orientation). Heights \(2(1+\tau)-2r_0-r_--r_+\) and \(2(1+\tau)-2(r_-+r_+)\). When the indicated position is in a square, its changed valuation doubles; exterior factors of the numerator contribute their exponent-one unmeasured loss.
* 4 norm identities (last two identities in §1, each orientation). For \(Q_-\), reduce by the squared common endpoint factor. Its normalized denominator height is \(2(1+\tau)-2(r_-+r_+)\); changed endpoint valuations are \(|e-f|\), measured versus unmeasured according to orientation; center gap primes are unmeasured with exponent two, exterior \(Q_-\) primes have exponent two. For \(Q_+\) no ordinary support prime cancels; the height is \(2(1+\tau)\), endpoint valuations of the measured/unmeasured product are \(e+f\), and the other two squared factors have their allocated exponent-two weights.

The code uses directed **lower** enclosures for losses and an **upper** enclosure for H, so passing proves compatibility with the actual coefficients, not merely with a rounded relaxation. The weights and these row expressions are affine in \(\tau\) on each of the intervals \([1/2,17/25]\) and \([17/25,1]\). Checking their three endpoints therefore certifies the whole continuum. All 480 exact rational tests pass; the smallest spectral slack exceeds \(0.0006\), reached at \(\tau=1\) for the second orientation of the center-square cross row. The additional cubic abc power bounds for each row also pass, with normalized slack at least \(1/2\), even using the constant-free inequality of [Ju](https://hexagonmath.org/pdf/2612.03879v2) as an extra conditional restriction.

This is not a classification of all bivariate maps, and it does not refute the existence of a stronger spectral profile. The new norm identities, exact common-minimum budget and known cubic bound still do not close this particular scalar optimization.

### Earlier constraints also pass

The prior [multiplicity integral of PR 79](https://github.com/mateocebrian2-afk/erdos-850-research/blob/2000619095d720fee555fbf1c7c79116b02a1f07/MULTIPLICITY_INTEGRAL.md), normalized here by the log of the upper center, asks that
\[
 E(\tau)=\sum_i\sum_{(e,f),(e',f')}\min(fe',ef')w_{i,e,f} w_{i,e',f'}\le\tau.
\]
The exact endpoint values are below .419 at \(\tau=1/2\), .452 at \(\tau=17/25\), and .453 at \(\tau=1\). On each affine interval the quadratic expression is convex: it is an integral of squares of affine step heights, using \(\min(fe',ef')=ff'\min(e/f,e'/f')\). Thus the entire family satisfies the integral bound, not only the grid.

The elementary growth-prime budget from [RATIONAL_SLOPE](../RATIONAL_SLOPE.md) also passes: with logarithmic gap multiplier zero and \(G=R\) in the model, the reduced lower quotient product has logarithmic height \(3\tau-1\); the radical masses of rising primes at the two endpoints together and the center individually are both smaller. This is only the log-size consequence of that congruence, not the complete congruence at actual primes.

## 4. Local compatibility versus global size: an exact bottleneck

A stronger local observation explains where a useful extra restriction must enter. Given finitely many distinct primes \(p\ge7\), assign each to one of the three support positions and prescribe any positive pair \(e,f\) with minimum one. Choose \(N+i\equiv p^e\bmod p^{e+1}\) and \(M+i\equiv2p^f\bmod p^{f+1}\). They give the prescribed valuations and \(v_p(D)=1\) (if equal both are 1 and the difference has leading coefficient \(-1\)). At the center \(v_p(S)=1\) and at an endpoint \(v_p(Q_-)=1\): when exponents coincide the leading sum is 3 times a unit, nonzero at these primes. The other positions have no such prime.

Exterior S, Qminus and Qplus prime groups can also be chosen disjointly and realized: pick a nonzero residue a modulo p avoiding \(a=\pm1,\ a^2=-1\); such a residue exists for every p≥7. Take \(N=a\) and \(M=-a,a^{-1},-a^{-1}\), respectively. This makes precisely the desired one of S,Qminus,Qplus vanish modulo p, with neither center at a support root and with D nonzero. Lift one variable modulo \(p^2\) to avoid the unique lift making that auxiliary value zero modulo \(p^2\); the relevant derivative is a unit. The ordinary Chinese remainder theorem realizes all these finitely many local patterns simultaneously. It does **not** make the products' remaining prime factors disappear and does not ensure the required sizes.

At an actual squarefree gap \(D=R\) the gap is already determined by the common primes. If \(e,f\) have minimum 1, the simultaneous congruences for the smaller center reduce, for each such prime, to
\[
 M\equiv-i-\mathbf 1_{e>f}D\pmod{p^{\max(e,f)}} .
\]
When \(e=f=1\), both alternatives agree modulo p, with additional lift restrictions modulo \(p^2\). Thus the prime assignments determine a single residue modulo \(Q=\prod p^{\max(e,f)}\). Its normalized log height in the displayed profile is
\[
 \log Q/T=\sum (e+f-1)w=2+3\tau.
\]
This is vastly larger than the smaller center height \(\tau\) and than the gap height 1. A solution must put the least appropriate positive residue into the very short interval for M and simultaneously exhaust the prescribed support, with no new primes. **That global size/reconstruction condition is missing from every log-weight relaxation checked here.** The squarefree-gap exceptional parity at 2 and other known fixed-prime congruences still have to be respected; the witness is an ordinary-prime relaxation, not an actual squarefree gap.

The next direction is to exploit this actual CRT residue, or a bivariate resultant depending on its prime assignments, rather than keep adding scalar inequalities that this explicit joint witness already satisfies.

## 5. Verification boundary

check.py verifies the five-type weights, exact rational spectral bounds at the three endpoint heights, all cubic inequalities, the integral, and the slope growth budget. Witness.lean verifies the polynomial identities, rational moments, convex interpolation and basic common-divisor relations. External spectral/cubic/earlier multiplicity assertions are explicit inputs to the **relaxation** and not claimed to be proved here. No genuine solution, no global nonexistence proof and no new exhaustive finite interval are asserted.

[CI 53318142670](https://github.com/mateocebrian2-afk/erdos-850-research/actions/runs/53318142670) passed all 480 exact rational spectral/cubic row checks, the earlier integral and growth-budget checks, and all ten Lean theorem reports with only standard axioms (no sorryAx or trustCompiler).
