# A limitation of simultaneous congruences at all support primes

22 December 2026 · Erdős #850 · Proposed result for review

Prepared with ChatGPT for Mateo Cebrian Fraile's project. This develops
the question left by Luis Cebrian Fraile's [fixed-prime example](CUBIC_POWERS.md)
and the [shared endpoint test](SHARED_ENDPOINTS.md). Here the starting
triple is an actual triple of consecutive squarefree integers. We keep
all three exact supports, fixed exponent parities, and every prime
dividing the starting triple. The proof below needs external review.
No priority claim or resolution of #850 is intended.

## 1. Statement

Write $P(n)$ for the prime divisors of $n$ and $sf(n)$ for the product
of those of odd valuation. Let $X_i=x+i$ for $i=0,1,2$ and
$P=\bigcup_i P(X_i)$. A local test for a proposed squarefree triple
$F=(F_0,F_1,F_2)$ at modulus $m$ asks for three positive integers with

$$
P(Y_i)=P(X_i),\quad X_i\mid Y_i,\quad sf(Y_i)=F_i,\qquad
Y_i\equiv y+i\pmod m
$$

for a common residue $y$. The same exponent of each prime is used
throughout this entire modulus. Actual consecutive integers satisfy the
divisibilities automatically when the $X_i$ are squarefree.

**Theorem.** Fix any finite set $S$ of external test primes. For every
sufficiently large integer $k$ there is an $x$ with all three $X_i$
squarefree and each having at least $k$ prime factors, for which at least
$2^{3k-O_S(\log k)}$ different triples $F$ have the following properties.

1. The three changes $W_i=X_i/F_i$ are nontrivial, pairwise distinct
   squarefree divisors of their respective $X_i$. Each $F_i$ retains
   at least one of the designated large primes below.
2. The local test passes for **every** modulus supported on $P\cup S$,
   with unlimited powers and arbitrary combinations of these primes.
   The integers $Y_i$ can be required to exceed any given bound.
3. There is **no** actual positive start $y$ with these supports and
   squarefree parts.

The support primes depend on $x$ and are all included. The parity choices
are fixed before the modulus is given. The witnessing integers may vary
with the modulus. The conclusion concerns tests of the displayed form.
It does not cover adaptive external primes, exact Pell reconstruction,
order or size relations beyond the local conditions, or arbitrary other
uses of the supports.

## 2. Selecting three blocks of primes

Take $N=2^{12k^4}$. We first find three disjoint sets $A_0,A_1,A_2$
of $k$ primes each in $(N,2N)$, all 3 modulo 4. Write $A$ for their
union, $B_i=\prod_{p\in A_i}p$ and $M=B_0B_1B_2$. We require

* for fixed $i\ne j$, the Legendre symbol $(g/p)$ is constant as
  $g\in A_i,p\in A_j$ vary,
* for all distinct $p,g\in A$, $v_p(g^{p-1}-1)=1$,
* for $p\in A_i$, $j\ne i$ and $1\le u\le k^2$,
  $B_j u\not\equiv j-i\pmod p$.

Here is an existence proof. The
[prime number theorem in arithmetic progressions, Theorem 4.12](https://kskedlaya.org/ant/chap-primes-in-ap.html)
gives $n\asymp N/\log N$ candidate primes. For fixed $p$, at most
$O(\sqrt N)$ other candidates $g$ can have $g^{p-1}=1\bmod p^2$.
Indeed, each unordered pair of such primes gives a distinct integer
product below $4N^2$, itself a root of $T^{p-1}=1\bmod p^2$.
There are at most $p-1$ root classes, since each nonzero root modulo
$p$ lifts uniquely by a linear expansion. Each class occurs at most
four times in that range.

Join two candidates if either direction fails the valuation requirement.
There are $O(n\sqrt N)$ edges. A random ordering, keeping vertices
preceding all their neighbors, gives an independent set of expected
size $\sum_v 1/(1+\deg v)\ge n^2/(n+2\#\text{edges})$ by Cauchy.
Thus an independent set of size at least $2^{3k^4}$ exists for large $k$.

On this set direct $g\to p$ when $(g/p)=1$. Quadratic reciprocity
makes this a tournament. Among $2^h$ vertices we can find $h$ in
a transitive order by taking one vertex and recursing on its larger
in- or out-neighborhood, placing the vertex at the appropriate end.
Split $3k^4$ ordered vertices into three successive blocks of $k^4$.
Every cross-block sign is constant.

In each block sample $k$ distinct vertices uniformly without replacement.
For $i\ne j$, fix a sampled position $p$ in block $i$ and an integer
$1\le u\le k^2$. Condition on all choices except the last pick in block
$j$. The forbidden congruence specifies one residue for that pick modulo
$p$, hence at most one candidate since the interval has length $N<p$.
A union bound gives failure probability at most
$6k^3/(k^4-k+1)=o(1)$. This establishes the three requirements.

## 3. Completing an actual squarefree triple

Choose $0\le x_0<4M$ with $x_0\equiv1\pmod4$ and
$x_0\equiv-i\pmod {B_i}$ by CRT. Choose $x=x_0+4Mh$ uniformly for
$1\le h\le H=M^2$. In particular $X_j\le8MH$ and
$\log M=O(k^5)$. We can arrange simultaneously that

1. all three $X_j$ are squarefree,
2. the remaining prime set $R=(P\cup S\cup\{2\})\setminus A$ has
   $O_S(\log k)$ elements,
3. $p\nmid r-1$ for every $p\in A$ and $r\in R$.

For (1), 4 divides none of the three. For selected primes the chance
of a second factor is at most $\sum_{p\in A}(1/p+1/H)=o(1)$.
For other odd primes, the total failure probability is at most

$$
3\sum_{r\ge3,\ r\text{ odd}} r^{-2}
  +3\sqrt{8MH}/H < 0.71+o(1).
$$

This uses invertibility of $4M$ modulo each relevant prime square
and the value $\pi^2/8-1$ of the displayed sum before multiplication
by three.

For (2), a prime $r\le H$ outside $A\cup\{2\}$ divides a given
coordinate with probability at most $1/r+1/H$. The sum of reciprocal
primes through $H$ is $O(\log\log H)$, for example by taking
$s=1+1/\log H$ and using $\sum_{r\le H,\ r\text{ prime}}1/r
\le e\log\zeta(s)\le e\log(1+\log H)$ from the Euler product.
There is at most one prime above $H$ in each coordinate for large $k$.
Thus the expected size of $R$ is $O_S(\log k)$. By Markov's inequality
the constant can be chosen so the probability of exceeding it is below
$0.1$.

For (3), the primes of $S$ are eventually below $N$. Fix $p\in A_i$
and a coordinate $j$. For primes $r\le H$ outside $A$ with
$r\equiv1\pmod p$, sum the preceding divisibility probabilities over
$r=1+tp$, $t\ge1$. This costs $O((1+\log H)/p)$.

For larger $r$, put $X_j/B_j=ru$, so $1\le u\le8M/B_j$. The left
side is a linear function of $h$ with step $4M/B_j$. Necessarily
$\gcd(u,M/B_j)=1$, since no prime selected in another block divides
$X_j$. Also the left side must be $u$ modulo $pu$.

* If $i=j$, the step has gcd at most 4 with $pu$. The probability
  for each $u$ is at most $4/(pu)+1/H$. Summing costs
  $O((1+\log M)/p+M/H)$.
* If $i\ne j$, we need $B_j u\equiv j-i\pmod p$, so $u$ is in
  one residue class and exceeds $k^2$ by construction. The weaker
  requirement that $u$ divide the linear function costs at most
  $4/u+1/H$. The first admissible term in the reciprocal sum is at
  most $1/k^2$ and the remaining terms are bounded by a harmonic sum
  divided by $p$. The total is $O(k^{-2}+(1+\log M)/p+M/H)$.

Summing over the $3k$ selected primes and three coordinates gives $o(1)$.
All three conditions therefore hold for some choice. Distinct selected
primes also satisfy $p\nmid g-1$ since $g<2N<2p$ and $g$ is odd.

## 4. Many fixed parity choices

Fix $i$ and depth $a\ge1$. Use the auxiliary modulus

$$
D_i(a)=\prod_{r\in R}r^a\prod_{p\in A\setminus A_i}p.
$$

All primes in $A_i$ are units here. Let $G$ be the subgroup they generate.
The exponent parity vectors of products equal to 1 modulo $D_i(a)$
are exactly the kernel of the map from $\mathbf F_2^k$ to $G/G^2$
sending a bit to its generator class. Indeed if a product lies in
$G^2$, the inverse of that square corrects it without changing parities.
Negative exponents may be made positive by adding even multiples of
orders.

The index $|G/G^2|$ equals the number of elements of $G$ squaring to 1
by counting the kernel of squaring. On the prime powers from $R$ there
are at most $2^{|R|+1}$ possible such projections, since the odd
components each have at most two roots and the 2-component at most
four. Across **all** the other selected primes together there are
at most two sign patterns. Indeed at each such prime $p$, the two
roots $1,-1$ have opposite quadratic characters because $p=3\bmod4$.
The character of any product of generators is determined there by
the sum of its exponents modulo 2, by the constant cross-block signs.
Thus the kernel dimension is at least $k-|R|-2$.

The kernels decrease with depth. A nested sequence of subspaces of
a fixed finite vector space eventually stabilizes, so their intersection
has the same lower bound on dimension. In each block take any nonzero
vector in this intersection other than the all-ones vector. Let $W_i$
be its selected prime product and $F_i=X_i/W_i$. The changes are
pairwise coprime and nontrivial. Each remaining $F_i$ contains a
selected prime. This gives $2^{3k-O_S(\log k)}$ triples.

## 5. Lifting all three coordinates at once

Fix a depth $a$. We prescribe a common start residue by

$$
y\equiv x\pmod {r^a}\ (r\in R),\qquad
y\equiv-j\pmod {p^a}\ (p\in A_j).
$$

Start the multiplier $Z_i$ with the selected parities and value 1
modulo $D_i(a)$. At $p\in A_j$, $j\ne i$, we need
$Z_i\equiv(i-j)/X_i\pmod {p^a}$. This target is 1 modulo $p$.
Write $Q=\prod_{r\in P\cup S\cup\{2\}}r^a$ and set

$$
b_p=(p-1)\operatorname{lcm}_{r\mid Q,\ r\ne p,\ r\text{ prime}}
\varphi(r^a).
$$

By Section 3, $p\nmid b_p$. For any $g\in A_i$ the power $g^{b_p}$
is 1 modulo all other prime powers **where $g$ is a unit**, and
$v_p(g^{b_p}-1)=1$ by Section 2 and binomial expansion. Its powers
therefore cover the whole subgroup 1 modulo $p$ at $p^a$.
Indeed taking a $p$-th power raises that valuation by one. This
corrects each foreign target separately without changing any exponent
parity, since $b_p$ is even.

Finally increase every selected exponent of $Z_i$ to at least $a$ by
adding even multiples of the unit orders at all other primes. This
gives zero at its own prime power. Hence $Y_i=X_i Z_i$ has the required
support, divisibility, parity and residue at every prime power of $Q$.
Any requested modulus divides a sufficiently deep $Q$. Arbitrarily
large coordinates are possible by this same final increase.

## 6. Why most of these choices are false positives

Hold the first two squarefree parts fixed. By the
[Størmer pair argument](PAIRWISE_SUPPORT_RANK.md), the fixed supports of
the first two entries and the squarefree part of their product determine
at most one positive start. This is the classical fundamental-solution
criterion in [Klazar, Theorem 2](https://kam.mff.cuni.cz/~klazar/stormer.pdf)
applied to $(2y+1)^2-1=4y(y+1)$. Therefore at most one of the exponentially
many choices for the last part can be genuine for each fixed first pair.
Discarding at most that one retains the claimed count, proving the theorem.

The construction permits $k$ arbitrarily large, so neither the number
of primes nor the sizes of the retained squarefree parts are bounded.
It leaves open how to choose effective external tests depending on
the actual support. The [worked example](LOCAL_TRIPLE_EXAMPLE.md)
illustrates this distinction with a small external modulus.
