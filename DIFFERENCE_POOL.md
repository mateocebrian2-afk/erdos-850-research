# Inverse enumeration from a reduced difference, and a uniform quotient count

25 December 2026 · Erdős problem #850 · Partial results proposed for review

For positive starts $x<y$ put $X_i=x+i$, $Y_i=y+i$, $D=y-x$ for $i=0,1,2$.
A match means that corresponding entries have equal prime supports. Reduce
$R_i=Y_i/X_i=A_i/B_i$ to lowest terms, and write
$h_i=A_i-B_i=D/\gcd(X_i,Y_i)>0$.

**Claim 1 (computer-assisted).** For every possible match and every pair of
positions, the product of those two lower entries has a prime divisor
greater than 47. Hence at least two of the three positions contain a prime
greater than 47, and **every reduced difference $h_i$ has a prime divisor
greater than 47**. None of the three differences can be 47-smooth, even when
its size is arbitrarily large.

**Claim 2 (analytic).** For a fixed finite set $S$ of $f$ primes whose
exponents change, the total number of matches with changing set $S$, at
all heights, is at most $4\cdot3^f40^{2500(f+7)}$. This is a uniform
cardinality bound depending only on the count of changing primes, not on
their values. It is not a practical enumeration bound and does not
replace the effective height estimate of [CHANGING_PRIMES](CHANGING_PRIMES.md).

Neither claim resolves #850. No priority claim or independent human review.

## 1. Invert the reduced difference

For any match, every prime of $X_j$ divides $D$. If the prime is odd
and $j\ne i$, it cannot divide $X_i$, and hence divides $h_i$.
The same holds for $Y_j$ by support equality. Consequently the entire
prime supports of the two complementary positions $j,k$ in **both**
triples are contained in the primes dividing $2h_i$. This is the
reduction in [PAIR_RADICAL_BOUND](PAIR_RADICAL_BOUND.md), which treats
all pair radicals up to two million. Here we invert it by prescribing
the *set* of allowed primes, not the size of their product.

Let $T$ be any finite prime set containing 2. If the primes dividing a
single $h_i$ are in $T$, both complementary pairs must be $T$-smooth.
It thus suffices to enumerate all positive $t>1$ for which $t^2-1$
is $T$-smooth. A gap-two pair is $(t-1,t+1)$; an adjacent pair is
$((t-1)/2,(t+1)/2)$ when $t$ is odd. Conversely the appropriate
center for each such pair has $T$-smooth square minus one (the adjacent
case only introduces the factor 4). Group these pairs by their gap and
two ordered prime supports. In each group compare every two distinct
pairs and test whether the missing neighbor's support also agrees.

This enumeration covers all possible heights for arbitrary $T$.
Write $k=|T|$. It recovers at most $3^k-2^k$ centers:
each prime is absent, of odd valuation, or of positive even valuation in
$t^2-1$, and the all-even patterns cannot occur. For the fixed combined
support $U\subseteq T$ there are at most $2^{|U|}-1$ centers, by
Størmer's uniqueness theorem (Section 2). For one specified pair of
positions this bounds the number of prospective unordered start pairs
with equal supports at these positions by
$$
 \sum_{U\subseteq T}\binom{2^{|U|}-1}{2}
 =\frac{5^k-3\cdot3^k+2\cdot2^k}{2}.
$$
The number of matches with one fixed quotient $R_i$ is at most
$3^k-2^k$ for $T=P(2h_i)$, because each center determines the
corresponding lower start and the quotient fixes the upper start.
These elementary cardinality bounds need no abc estimate.

## 2. Exact enumeration

Use Størmer's theorem, formalized in
[lean/Erdos850Formal/Stormer.lean](lean/Erdos850Formal/Stormer.lean):
a positive solution of $u^2-dv^2=1$ with all primes of $v$ dividing
$d$ is the fundamental positive solution. For a center $t$, let
$d_0$ be the squarefree part of $t^2-1$, and let $c$ be the
product of the primes occurring to positive even valuation. Then
$t^2-1=d_0c^2z^2$, with all primes of $z$ dividing $d_0c^2$.
The parity patterns above therefore yield at most one center each.
Since $t^2-1$ lies strictly between consecutive squares, $d_0>1$.

The implementation [reduced_difference_pool.py](reduced_difference_pool.py)
uses the efficient reconstruction of [PAIR_RADICAL_BOUND](PAIR_RADICAL_BOUND.md)
but enumerates subsets of $T$, instead of all squarefree products up
to a chosen bound. It permits arbitrary $T$.

For each nonempty subset defining $d_0$, compute its fundamental
positive unit $a+b\sqrt{d_0}$ by exact continued fractions. All second
coordinates of its powers are divisible by $b$; reject if $b$ has a
prime outside $T$. The primes of $b$ not dividing $d_0$ must all
be in $c$. Enumerate every subset of the remaining primes to complete
$c$. For each prime $p\mid c$, compute its least positive index $r_p$
where the second coordinate vanishes modulo $p$; the indices are
precisely its multiples (powers with scalar unit residue form a subgroup).
The least index with $c\mid B_n$ is $n=\operatorname{lcm}_{p\mid c}r_p$.
Computing modular powers and valuations reconstructs just the part
$w$ of $B_n$ supported on the prescribed primes. A genuine center has
$w=B_n$, so $1+d_0w^2$ must be a square; direct support checks validate
each recovered center. A continued-fraction resource limit aborts, never
silently discards a candidate.

No factorization of the missing neighbor is needed. For positive integers
$a,b$, set $g=\gcd(a,b)$; their prime supports coincide exactly when
$a\mid g^{\ell(a)}$ and $b\mid g^{\ell(b)}$, where $\ell(n)$ is
its binary bit length. This follows because every prime exponent of $n$
is at most $\ell(n)$. Modular exponentiation tests the divisibilities
even if the unknown factors are too large to factor.

### Reproduction

~~~sh
python3 reduced_difference_pool.py 47
python3 reduced_difference_pool.py 43 --audit --lehmer-audit
python3 reduced_difference_pool.py --pool 3 5 7
~~~

| Prime cutoff | Squarefree coefficients | Viable fundamental coefficients | Tested parity patterns | Centers | Largest center | Adjacent repeats | Gap-two repeats | Matches |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 37 | 4,095 | 653 | 93,420 | 799 | 9,447,152,318 | 6 | 17 | 0 |
| 43 | 16,383 | 1,185 | 512,788 | 1,404 | 842,277,599,279 | 6 | 17 | 0 |
| 47 | 32,767 | 1,578 | 1,189,520 | 1,837 | 2,218,993,446,251 | 6 | 17 | 0 |

All 23 repeated-support pairs at the largest cutoff fail every applicable
missing-neighbor comparison. The [log](difference_pool.log) records the
complete list. The alternate Lehmer enumeration at cutoff 43 recovers
the *identical center set* from the first $\max(12,(43+1)/2)$ powers,
without parity-pattern, rank or modular reconstruction. It shares the
continued-fraction routine. See Najman,
[Large strings of consecutive smooth integers, Section 2](https://web.math.pmf.unizg.hr/~fnajman/cs.pdf).
A direct $d_0c^2$ Pell enumeration and a brute center scan through
100,000 agree for pools through 3, 5, 7 and 11. The factor-free support
test also agrees with iterative gcd stripping on 39,601 pairs. The run
at 47 has not been independently repeated by the Lehmer enumeration.

The result differs from [SMOOTH_TRIPLES_SEARCH](SMOOTH_TRIPLES_SEARCH.md):
we leave the third coordinate completely unrestricted. The largest
enumerated center exceeds the earlier smaller-start cutoff (and even
the reported larger-start cutoff), although all repeated-support pairs
in the present pool have smaller starts below the smaller-start cutoff.
This calculation does not improve the interval bound.

## 3. A nondegenerate S-unit equation with arbitrary changing multiplicities

Put $r=R_0,s=R_1,t=R_2$, so $r>s>t>1$. The known progression
identity in [CHANGING_SIEVE](CHANGING_SIEVE.md) is
$$
 2rt+2s=rs+st+r+t.
$$
We show that this six-term relation for a match has **no proper
vanishing subsum**. Any proper cancellation must involve just one of
the positive terms. By taking its complement we can assume it is
$2s$. The smallest negative term in absolute value is $t$; the
second smallest is the lesser of $r,st$. Both possible pair sums
are strictly above $2s$, since, with $D=y-x$,
$$
 r+t-2s=\frac{2D}{x(x+1)(x+2)}>0,\qquad
 st+t-2s=\frac{D(x+D)}{(x+1)(x+2)}>0 .
$$
Thus a single negative term would have to equal $2s$.
The possibilities $2s=t$ and $2s=r$ are impossible:
$t<s$ and $r/s=((x+1)y)/(x(y+1))<2$.
The remaining possibilities $2s=rs$ and $2s=st$ force
$r=2$ or $t=2$. These give $D=x$ or $D=x+2$,
respectively. Both contradict support equality at the middle,
because every prime of $x+1>1$ must divide $D$ whereas
$\gcd(x+1,D)=1$. This proves nondegeneracy.

Divide by $2s$ to obtain the linear equation
$$
 \tfrac12 r+\tfrac12 t+\tfrac12 r/s+\tfrac12 t/s-rt/s=1.
$$
Fix a placement of the changing primes. Each odd prime occupies one
position, and 2 at most two (the two endpoints); all changes can be
positive or negative. The group of triples $(r,s,t)$ generated by
these coordinate-prime slots has rank at most $f+1$. The homomorphism
$$
 (r,s,t)\mapsto(r,t,r/s,t/s,rt/s)
$$
is injective and preserves rank. All matches therefore give
nondegenerate solutions in a rank-at-most-$f+1$ subgroup of
$(\mathbb Q^*)^5$. For the coefficients displayed above,
Amoroso and Viada, [Theorem 6.2](https://iris.unito.it/retrieve/handle/2318/1944876/1212223/Duke5.pdf)
give a bound $(8n)^{4n^4(n+q+1)}$ for the number of
nondegenerate solutions of an $n$-variable unit equation in a
multiplicative group of rank $q$. Here this is at most
$40^{2500(f+7)}$ per placement. There are at most $4\cdot3^f$
placements (three choices for each odd prime and four nonempty
choices for 2). The map from a pair to its ratios is injective:
$x=(s-1)/(r-s)$ and $y=xr$.
This proves Claim 2. The bound is uniform even when unchanged primes
are arbitrarily large.

The exact [quotient_unit_controls.py](quotient_unit_controls.py)
checks the proper-subsum characterization $R_0=2$ or $R_2=2$
for 44,850 arbitrary pairs (without assuming support equality).
The proof above, not the sample, establishes the claim.
The unit theorem is classical; priority of its application here is
unassessed. Its cardinality bound is enormous and does not bound
$f$ or the union of changing primes, so it leaves the general
problem open.

## 4. Next target

An exact inverse search can be constructed for any specified support of
a reduced difference, with no bound on its exponents. The unrestricted
problem now requires a restriction on such supports themselves, or a
different global contradiction; continually enlarging one smoothness
pool cannot prove it. A useful next analytical target is to combine the
nondegenerate unit equation with the forced complementary divisors of
each $h_i$, rather than treating the three local sieves independently.

Prepared with ChatGPT at the request of Luis Cebrian Fraile for Mateo
Cebrian Fraile's research project. Independent mathematical review
and assessment of priority are pending.
