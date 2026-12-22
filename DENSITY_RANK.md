# Almost every start is isolated by quadratic characters

22 December 2026 · Erdős #850 · Proposed analytic result for review

Write $P(m)$ for the set of prime divisors of $m>0$. An ordered support
triple at $x$ is $(P(x),P(x+1),P(x+2))$. The comparison start can have
**arbitrary height** throughout.

**Theorem.** The number of $1\le x\le X$ for which there exists a positive
$y\ne x$ with the same ordered support triple is

$$
O\left(\frac{X}{(\log X)^{1/25}}\right).
$$

More strongly, the three individual Legendre matrices of the project's
[pairwise rank criterion](PAIRWISE_SUPPORT_RANK.md) all have full column
rank outside a set of this size. Even after deleting **any** at most
$\lfloor(\log\log X)/1000\rfloor$ rows per matrix, all three retain full
column rank outside a set of size $O(X/(\log X)^{1/30})$.

The assertion about the matrices concerns an explicit certificate
independent of whether #850 has finitely many solutions. The proof uses
elementary sieving, real characters and the classical Størmer theorem.
It assumes neither an abc estimate nor the recent proposed height cutoff.
The exceptional set might still be infinite. All logarithms are natural.
There is no claim of external review or priority.

For comparison, [Zhang, Theorem 1](https://ryzfsu.github.io/papers/equal-radicals-consecutive-products.pdf)
gives $O_\varepsilon(X^{2/3+\varepsilon})$ for pairs with equal product
radicals and **both** starts at most $X$ for a fixed block length.
Here only the start being tested is bounded, and the hypotheses on the
other start refer to the individual positions. These estimates concern
different counting problems.

## 1. The certificate and its consequences

Fix $i\in\{0,1,2\}$, put $n=x+i$ and let $h=i-j$ for the other two
indices $j$. The possible pairs of offsets $h$ are $(-1,-2),(1,-1),(2,1)$.
Take columns $p\mid n$ and rows the odd primes $q\mid n-h$ from the
two other positions. No odd prime occurs twice or divides $n$ as well.
Use the Legendre symbol with values in $\{1,-1\}$ on units.
The entry over $\mathbb F_2$ is 1 when $(p/q)=-1$ and 0 otherwise.

A nonzero column combination is a squarefree divisor $d>1$ of $n$.
Its weight is the number of these rows with $(d/q)=-1$. Thus it
suffices to bound the number of starts having such a divisor of weight
at most $K$, using

$$
L=\log(X+2),\quad K=\lfloor\eta\log L\rfloor,\quad
\eta\in\{0,1/1000\}.
$$

Replacing $\log\log X$ by $\log L$ only increases the allowed deletions.

Outside the exceptional set for this $K$, the following statements hold.

* There is no $y>x$ such that at **two** positions $i$ we have
  $P(y+i)\subseteq P(x+i)$ and at all three positions together at most
  $K$ odd prime occurrences of the lower triple are missing above.
  The third position may introduce any number of new primes.
* If the two inclusions are equalities, every distinct positive $y$
  is excluded under the same missing-prime condition, in either order.

Indeed, at either of the two positions the parity difference is a vector
on the lower support. At every retained foreign prime both entries are
$h\bmod q$, so the character bit of the ratio is zero there. Full rank forces equality of
the parities at both positions. The products at the two positions
therefore have the same squarefree part.

Here is the classical final step from [Størmer, as stated by Klazar,
Theorem 2](https://kam.mff.cuni.cz/~klazar/stormer.pdf). For adjacent
positions multiply both products by 4 and use $4v(v+1)=(2v+1)^2-1$.
Otherwise use $v(v+2)=(v+1)^2-1$. We get $m^2-1,n'^2-1$ with $2\le
m<n'$, equal squarefree parts and upper prime set contained in the lower.
Retain exponent 1 at each prime of odd valuation in $n'^2-1$ and 2 at
each of positive even valuation, forming $D$. Then $n'^2-1=Dw^2$
with every prime of $w$ dividing $D$, and $m^2-1=Du^2$ by containment
and parity. This contradicts the larger solution being fundamental.
For equal sets we can put the smaller start first at this last step.

In particular, for any fixed $b$, infinitely many **realized** ordered
support triples having at least $b$ primes in each position are unique.
Impose $b$ distinct primes greater than 2 at each of the three positions,
all disjoint, by CRT. The resulting fixed progression has positive density.
The rank bound applies to all but a relative density zero subset of it.

## 2. Two reductions

Write $n=m\ell$ with $m\le\sqrt{X+2}$ by taking the smaller of $d$
and $n/d$. In the two cases respectively the symbol at a row of type $h$
is

$$
(d/q)=(c_h m/q),\qquad
c_h=1\ \text{for both types},\quad\text{or}\quad c_h=h.
$$

Here parentheses denote Legendre symbols. In the second case use
$dm=n\equiv h\bmod q$ and the fact that a sign is its own inverse.
In the first case $m=d>1$ is squarefree. In the second, $m$ need not
be squarefree. We count the two cases separately, allowing any $m$
in the large range. Crucially, for small $m$ at least one $c_h m$ is
a nonsquare. Both are nonsquares except possibly for $m$ a square or
twice a square in the second case.

We give details of the elementary upper sieve used below. For large $W$
set

$$
z=\exp(W/(10000\log W)),\qquad J=2\lceil50\log W\rceil.
$$

In an interval of length $H\ge\exp(W/2)$, for each odd prime $q\le z$
mark $\nu_q\in\{0,1,2\}$ residue classes. Use half-open intervals. Let $B(t)$ count how many
primes mark $t$. Uniformly for $0\le v\le1$,

$$
\sum_t v^{B(t)}\ll H\prod_{3\le q\le z}
 \left(1-(1-v)\nu_q/q\right). \tag{1}
$$

Products and sums over $q$ are over primes. Use $0^0=1$. To prove (1),
activate each prime independently with probability $1-v$. The chance
that $t$ avoids all active marks is $v^{B(t)}$. Apply upper Bonferroni
through the even order $J$ and average. For a subset of primes of product
$D$ the intersection count is $H\prod_{q\mid D}(\nu_q/q)$ with error
at most $\prod_{q\mid D}\nu_q$ by CRT. The total rounding error is
at most $2^J z^J\le e^{W/10}$ for large $W$. By
[Mertens' estimates](https://wiki.math.ntnu.no/_media/ma3150/2019v/chebyshev_mertens.pdf)
the sum of mark densities is at most $3\log W$. Hence the omitted
main terms divided by $H$ have absolute sum at most
$\sum_{j>J}(3\log W)^j/j!\ll W^{-10}$ by $j!\ge(j/e)^j$.
The product in (1) is $\gg(\log z)^{-2}$, absorbing both errors.

## 3. Small divisors and small complements

Set $a=19/40$, $v=1/1000$. First take $m\le\exp(L^a)$, using $W=L$
in (1). For $q\nmid 2m$, mark the class $m\ell\equiv h\bmod q$ if
$(c_h m/q)=-1$, separately for the two distinct offsets. These
classes are distinct. A desired start has at most $K$ marks on $\ell$.

For each nonsquare $A=c_hm$ we have uniformly in this range

$$
\sum_{\substack{3\le q\le z,\ q\nmid m\\(A/q)=-1}}\frac1q
\ \ge\ \left(\frac{1-a}{2}-o(1)\right)\log L. \tag{2}
$$

To see this, on odd integers coprime to $2m$ use the Jacobi character
$\chi(t)=(A/t)$, extended by zero on nonunits modulo $8m$.
Quadratic reciprocity gives periodicity and nonprincipality. An odd
prime of odd valuation in $|A|$ supplies a nontrivial independent
Legendre factor by CRT. Otherwise the nonsquare sign or factor 2
gives a nonprincipal character modulo 8. At $\sigma=1+1/\log z$
the [Dirichlet Euler product](https://ocw.mit.edu/courses/18-785-number-theory-i-fall-2021/mit18_785f21_lec18.pdf)
gives

$$
\sum_{q\le z}\chi(q)/q
=\log L(\sigma,\chi)+O(1)\le \log\log(16m)+O(1).
$$

Here $L(\sigma,\chi)$ denotes the Dirichlet function. The bound follows
by summing absolutely through $8m$ and bounding the tail by partial
summation with character sums at most $8m$. Changing the weights below
$z$ costs at most $\sum_{q\le z}(\log q)/(q\log z)=O(1)$.
The tail above $z$ is $O(1)$ by Chebyshev's bound and partial summation,
since $\int_z^\infty t^{-\sigma}/\log t\,dt=\int_1^\infty e^{-u}/u\,du$.
Higher Euler powers contribute $O(1)$. Omitting primes of $2m$ from
the unweighted reciprocal sum costs $O(\log\log L)$ by splitting at
$L$ and counting the larger divisors using $\log(2m)$. Mertens and
$\log\log z=\log L-O(\log\log L)$ now give (2).

Apply (1) over $1\le\ell\le(X+2)/m$ and multiply by $v^{-K}$.
For two nonsquares, summing $1/m$ costs $O(L^a)$. For the exceptional
squares and twice squares it costs $O(1)$. The resulting count is

$$
\ll X v^{-K}\left(L^{a-(1-v)(1-a)+o(1)}
             + L^{-(1-v)(1-a)/2+o(1)}\right). \tag{3}
$$

## 4. Large divisors and large complements

Cover $L^a<\log m\le L/2$ by $O(\log L)$ blocks
$W<\log m\le2W$ with $W=2^j L^a$, truncating the last block.
Use $z$ from Section 2 for this $W$. Write $k$ for the number of odd
primes through $z$ dividing either $n-h$. Each has just one type $h$.

We may discard starts with $k\ge k_0=\lceil10\log W\rceil$ at a cost
$O(XW^{-5})$ per block. Indeed choose $k_0$ marked primes and their
types. Their product is at most $z^{k_0}<e^{W/100}$, so CRT charges at
most twice $(X+2)$ divided by that product per choice. Thus the count is

$$
\ll X\frac{(2\sum_{3\le q\le z}1/q)^{k_0}}{k_0!}
\le X W^{10\log(2e/10)+o(1)}\ll X W^{-5}.
$$

Now fix the exact set of $k<k_0$ primes and assign each its type.
Write $D$ for their product. There are two bounds for the same set of
starts with this specification.

**Counting starts once.** The selected congruences fix $n\bmod D$.
Every remaining odd prime through $z$ must avoid both offsets.
Apply (1) with zero weight to the progression parameter. The cost is

$$
\ll \frac X D W^{-2+o(1)}. \tag{4}
$$

**Counting factorizations.** For a given $m$ coprime to $D$, the same
congruences now fix $\ell\bmod D$. Excluding the remaining primes as
before, skipping divisors of $m$, gives

$$
\ll \frac X {mD}W^{-2+o(1)}. \tag{5}
$$

Both applications are uniform. Indeed $D<e^{W/100}$ and $m\le e^{L/2}$,
so even the shorter progression has length at least $e^{W/2}$ for
large $X$. The loss from omitting prime divisors of $mD$ is
$W^{o(1)}$, since $\log(mD)\le3W$ and
$\sum_{q\mid mD}1/q=O(\log\log W)$ by splitting at $W$.
The remaining two-class product is bounded above by
$(\log z)^{-2}$ times a constant before those omissions.

For the specified primes, at most $K$ of the signs $(c_h m/q)$ can
be negative. For each sign pattern the proportion of **all** residues
$m\bmod D$ realizing it is $\prod_{q\mid D}(q-1)/(2q)\le 2^{-k}$
by CRT. The possible $m$ thus occupy a proportion at most

$$
2^{-k}\sum_{j=0}^{\min(k,K)}\binom{k}{j}
\le v^{-K}\left(\frac{1+v}{2}\right)^k.
$$

This counts residues of $m$ exactly, without assuming independence
of prime divisors of the starts. Since $m>e^W$ and
$D<e^{W/100}$, summing $1/m$ over each permitted residue in the block
costs $O(W/D)$ by summing complete periods and the boundary periods.
Thus (5), summed over the permitted $m$, is bounded by the expression
in (4) times $O(W v^{-K}((1+v)/2)^k)$, with uniform subpower losses.

Take the geometric mean of the two bounds. Sum over the sets and
their type assignments using
$\sum 1/D\le(2\sum_{3\le q\le z}1/q)^k/k!$ at fixed $k$.
Extending the resulting exponential series to infinity gives the
following block estimate, including the discarded tail:

$$
\begin{aligned}
&\ll X W^{-5}+
 X W^{-3/2+o(1)}v^{-K/2}
 \exp\left(2\sqrt{(1+v)/2}\sum_{3\le q\le z}1/q\right)\\
&\ll X W^{-5}+X v^{-K/2}W^{-3/2+\sqrt{2(1+v)}+o(1)}. \tag{6}
\end{aligned}
$$

## 5. Exponents and checks

Since $W\ge L^a$, summing (3) and (6) saves the following exponent of
$L$, up to $o(1)$, with the three positions, two cases and number of
blocks absorbed:

$$
\min\left\{
(1-v)(1-a)-a-\eta\log1000,\quad
(1-v)(1-a)/2-\eta\log1000,\quad
a(3/2-\sqrt{2(1+v)})-\eta(\log1000)/2
\right\}.
$$

Using $\sqrt{2.002}<1.415$ and $\log1000<7$ gives at least
$0.040375>1/25$ for $\eta=0$ and $0.036875>1/30$ for $\eta=1/1000$.
This proves both claims. All estimates are asymptotic. The constants
do not provide a useful finite cutoff.

Run **python3 density_checks.py** with assertions enabled to reproduce
[the controls](density_checks.log). The program checks the numerical
margins with rational arithmetic and compares bit-vector weights with
direct square tables, including the complementary-divisor identity,
through 1,000. Among 100,000 starts, 25,010 have three full matrices
and 71,851 have at least two. Only 369 have all three robust to one
row deletion. These are counts for the basic odd-prime rows alone.
The asymptotic theorem does not predict high coverage at that scale.
No finite sample is used in the proof.

Prepared with ChatGPT at the request of Luis Cebrian Fraile for the project
directed by Mateo Cebrian Fraile. The proposed contribution is the
exceptional-set estimate for the existing certificate and its robustness
under row deletions. Independent mathematical review is pending.
