# Two necessary increases in endpoint valuations

22 December 2026 · Erdős #850 · Contribution prepared with ChatGPT at the
request of Luis Cebrian Fraile. Partial result pending independent review.

For each endpoint, some prime exponent must increase. At such a prime
the reduced odd-power ratio usually determines both the smaller exponent
and the first nonzero residue of the smaller endpoint. We use this to
exclude infinite families **even without requiring the center supports
to agree**. No height limit, priority claim or resolution of #850 follows.

This continues [the cubic ratio](CUBIC_RATIO.md), [external prime
powers](CUBIC_POWERS.md) and [endpoint parity](ENDPOINT_PARITY.md).
The [shared-support work](https://github.com/mateocebrian2-afk/erdos-850-research/blob/ad85f8a3903cbf770c74600c86f54df13bc2498f/SHARED_ENDPOINTS.md)
already compares two parity states with a common assignment. Section 3
below keeps one fixed assignment for exponentially many states and
uses the direction of change to reject them.

## 1. The local condition

Let $2\le m<n$ and suppose $m-s,n-s$ have the same prime divisors for
each $s=1,-1$. Fix a positive odd integer $r$ and reduce
$U/V=m^r/n$ to positive coprime terms. Assume $\Delta=U-V\ne0$.
Let $P$ be the set of prime divisors of $|\Delta|$. Every endpoint
prime belongs to $P$, since $Un=Vm^r$ and $s^r=s$. Coprimality then gives $p\nmid UV$ for every $p\in P$.

For **each** sign choose a prime $p$ with
$b=v_p(n-s)>a=v_p(m-s)\ge1$. Such a prime exists since the endpoint
increases and its support is unchanged. The two chosen primes are
distinct. Only 2 could divide both endpoints, and one of the two
neighbors of an odd $n$ has valuation exactly one at 2.

Write $h=v_p(|\Delta|)$. We have

$$
s\Delta=V(m^r-s)-U(n-s)
\equiv rV(m-s)\pmod {p^{a+1}}.
$$

Indeed $m=s+(m-s)$, the linear coefficient is $r$ and every higher
power is divisible by $p^{2a}$. Consequently

* If $p\mid r$, then $h\ge a+1\ge2$.
* Otherwise $h=a$ and
  $rV(m-s)/p^h\equiv s\Delta/p^h\pmod p$.

For odd $p\nmid r$, put
$\eta_s(p)=\left(\frac{s rV(\Delta/p^h)}{p}\right)$ using a Legendre
symbol. This equals the symbol of $(m-s)/p^h$. Thus if $\eta_s(p)=-1$,
at least one **other** prime $z$ of the same endpoint has odd exponent
there and satisfies $(z/p)=-1$. This requirement includes the possibility
$z=2$. No symbol is used at 2.

**Test.** Try distinct primes $p,q\in P$ for growth on the left and
right. Enforce the valuation condition at divisors of $r$. For every
required nonresidue choose a prime from $P$ as above. The left group
(consisting of $p$ and its possible additional prime) and the analogous
right group may intersect only at 2. If no choices work, the ratio
is impossible. The test only needs the prime factors of $|\Delta|$.
After factoring, the direct implementation takes at most quartically many
choices in $|P|$. It does not impose all the unit constraints.

## 2. A family excluded without searching for assignments

For $r=3$ suppose $V$ is a square. Assume every prime $p$ of $P$,
with at most one exception, satisfies both conditions

1. $p\equiv17\pmod {24}$,
2. $(z/p)=1$ for every other $z\in P$.

Then the ratio is impossible. Indeed $(-1/p)=1$ and $(3/p)=-1$ by
quadratic reciprocity. The signed integer $\Delta/p^h$ has positive
symbol, regardless of the exponents. Thus $\eta_s(p)=-1$ on both
sides and no required nonresidue exists. At most one prime can increase,
whereas two distinct ones are needed. The same proof works with $U$
square since $V\equiv U\pmod p$. More generally a square residue of $V$
at each of the indicated primes suffices.

Example with $P=\{7,113,233,809,2129\}$ and
$\prod P=317436299383$. All primes except 7 satisfy the two conditions.
Both $28030052^2/28024389^2$ and $317436299387/4$ have this difference
of numerator and denominator. Even using **all** primes of $UV$, PR 9
leaves respectively four and sixteen classes. Both pass the ordered
shared-support test including its default residue moduli. Neither can
give two endpoint matches.

A different mechanism occurs at $2131127/12$ with $P=\{5,7,60889\}$.
On either side 5 and 60889 each require 7. The left can use 7 without
another prime and the right can use 7 with 5 or 60889. Every possible
growth therefore needs 7 somewhere on its own side. The two sides
cannot both use it.

## 3. Separation for any fixed finite set of external primes

Fix $k\ge1$ and a finite set of primes $S$, enlarged to include 2 and
3. We construct ratios satisfying Section 2 for which at least $2^k$
different product classes have the **same ordered endpoint supports**
in the local tests at every modulus supported on $S$. Use $S$ as the
specified set of mandatory center primes. The comparison does not impose
any further prime of $UV$.

Choose distinct primes outside $S$ as follows.

* Choose $w\equiv-1\pmod {16}$ and $w\equiv-1$ at every odd prime in $S$.
* Choose $a,b\equiv9\pmod {16}$ and $k+1$ pairs of primes $c_i,d_i\equiv1\pmod {16}$.
  All these primes are $-1$ modulo 3 and $1$ at every other odd prime
  in $S$. For $z=a,b$ require $v_\ell(z^2-1)=1$ at each odd $\ell\in S$.
* All mutual Legendre symbols among these primes, including $w$, are $+1$.

Take $w$ first. At each subsequent step prescribe 1 modulo earlier
pool primes. Reciprocity gives the reverse symbols because each new
prime is 1 modulo 4. For the valuation requirement lift the prescribed
sign to that sign plus $\ell$ modulo $\ell^2$. The Chinese remainder
theorem and [Dirichlet's theorem, Theorem 18.1](https://math.mit.edu/classes/18.785/2021fa/LectureNotes18.pdf)
give infinitely many choices. Thus every prime except $w$ is 17 modulo
24 and satisfies Section 2.

Let $D=wab\prod_i c_i d_i$. Take $U=((D+1)/2)^2$ and $V=((D-1)/2)^2$.
These are coprime, $U-V=D$, and every prime of $S$ divides $UV$
since $D\equiv\pm1$ at the odd primes and the square roots are consecutive.
For a nonsquare ratio instead take $t>D$ divisible by every prime in $S$
and coprime to $D$, for instance $t=(D+1)\prod_{\ell\in S}\ell$.
Set $V=t^2$ and $U=t^2+D$. These are coprime with $t^2<U<(t+1)^2$.
Both constructions are excluded by Section 2.

For each even subset $I$ of the $k+1$ indices, start with the endpoint
products

$$
A=w a^2\prod_{i\in I}c_i\prod_{i\notin I}c_i^2,\qquad C=b^2\prod_{i\in I}d_i\prod_{i\notin I}d_i^2.
$$

These have fixed disjoint supports. The masks are $w\prod_{i\in I}c_i$
and $\prod_{i\in I}d_i$, giving $2^k$ distinct product classes. They satisfy PR 9 by
the mutual symbols, $(2/p)=1$ throughout the pool and the residues
$-1,1$ of $A,C$ modulo 16 and each odd prime in $S$. Even cardinality
is used at 3. All cross symbols equal 1, including those for primes
of even valuation. The required right-side signs are positive since
every right prime is 1 modulo 8. Both masks change between any two
states and both supports contain multiple primes.

For any modulus $M$ supported on $S$, multiply $A$ by a power of
$a^2$ and $C$ by a power of $b^2$ to achieve $-1,1$ modulo $M$.
Indeed each generator differs from 1 to valuation 4 at 2 and 1 at
each odd prime of $S$. At $\ell^e$ its order is
$\ell^{\max(0,e-f)}$ where $f$ is this valuation, by binomial lifting
as in [PR 8](CUBIC_POWERS.md). This is the size of the subgroup of
units congruent to 1 modulo $\ell^{\min(f,e)}$. The orders at distinct
primes are coprime, so CRT gives one exponent on each side.

Thus any two classes can use local centers $(0,0)$ satisfying even
the cubic relation, with the same ordered supports and prescribed
parities. Exponents may vary with the modulus. These are local witnesses,
not positive solutions. This comparison concerns the stated residue
and mask tests only. The growth proof eliminates every assignment
and needs only the endpoints.

## 4. Reproduction

Run `python3 growth_controls.py` with Python 3.10+ and assertions enabled.
The [recorded run](growth.log) includes the optional `--shared` comparison
with `shared_endpoints.py` and `shared_residues.py` from the revision
linked above. Without those files omit the flag. All other checks use
only the base branch and this contribution.

* For each of $r=1,3,5,9$ the tests compare 13,714 ordered reduced ratios
  with $1\le U,V\le150$ against direct assignments using sets of squares.
  These counts concern the local rule, not distinct starts.
* All 17 repeated ordered endpoint matches among starts 1 through 100,000
  retain every actual pair of growth primes at $r=1,3,5$. These controls
  do not require the centers to share their primes.
* A worked instance checks four classes at modulus $2^8 3^4$ and both
  types of ratio. The three examples in Section 2 use the full mandatory
  sets, with the optional ordered comparison recorded separately.

Use `growth_screen.growth_pairs(U,V,r)` or `growth_screen.obstruction(U,V,r)`.
The default is $r=3$. The cubic wrapper `filtered_solutions` delegates
the case $U=V$ to the existing solver. Trial division limits practical
input sizes. The proof does not provide a bound on the ratios.
