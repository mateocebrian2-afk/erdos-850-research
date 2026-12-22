# Detecting rational exponent patterns on one coordinate

22 December 2026 · Erdős #850 · Proposed partial result for review

This extends Mateo Cebrián Fraile's [exponent synchronization argument](https://github.com/mateocebrian2-afk/erdos-850-research/blob/55f6435310641296180c1fec8416ff3c2b5a1615/EXPONENT_SYNC.md).
That note assumes a convergent sum of reciprocal exceptional primes
relative to an integer. Here a sequence of sparse intervals suffices,
and the comparison exponents can be any fixed rationals. The method
uses the Murty–Murty level of distribution in a **fixed** number field
at each application. No uniformity in the field is assumed.

## 1. Statement

Let $S_0,S_1,S_2$ be finite prime sets with adjacent sets disjoint,
as for the supports of $x,x+1,x+2$. Write $P=\bigcup_j S_j$.
For $p\in S_j$ let $E_{jp}\in\widehat{\mathbb Z}$, i.e. a compatible
family of residues modulo all positive integers. For each prime
$q\notin P$ require that the three units

$$
Y_j(q)=\prod_{p\in S_j}p^{E_{jp}\bmod(q-1)}\pmod q
$$

satisfy $Y_j(q)-Y_i(q)=j-i$ for all positions. There is no requirement
at prime powers of $q$.

Choose **one** index $i$, integers $a_p$ for $p\in S_i$, and $h\ge1$.
Define

$$
\alpha=\prod_{p\in S_i}p^{a_p/h}>0,\qquad
B=\{r\text{ prime}: hE_{ip}\not\equiv a_p\bmod r
                 \text{ for some }p\in S_i\}.
$$

**Theorem.** Suppose for every fixed $0<c<1$ we have

$$
\liminf_{X\to\infty}\ \sum_{\substack{X^c<s\le X\\s\in B}}1/s=0. \tag{1}
$$

Then $t=\alpha-i$ is a positive integer, each $t+j$ is supported
in $S_j$, and $E_{jp}=v_p(t+j)$ in $\widehat{\mathbb Z}$ for every
entry. In particular all the $a_p/h$ are nonnegative integers.

Equivalently, if this conclusion fails, for that comparison there
exist $c,\eta>0$ with $c<1$ such that **every sufficiently large**
interval $(X^c,X]$ carries at least $\eta$ in reciprocal disagreements.
In particular the lower limit of
$(\sum_{s\le X,s\in B}1/s)/\log\log X$ is positive, by iterating
$X\mapsto X^c$ down to a fixed threshold. Thus even a zero lower
limit of this normalized sum suffices for rigidity.

For scale, the union of prime intervals
$(\exp(\exp(k^2)),\exp(\exp(k^2+1))]$ for integers $k\ge1$ satisfies
(1) but has divergent reciprocal sum by Mertens' theorem. This is
an example of sets, with no assertion that such a set arises from a
passing system.

**Scope.** This is a local-to-global criterion. It leaves open systems
with frequent disagreement against every comparison. Even an ordinary
second integer triple with the prescribed supports would pass every
external test. Relative to the first triple its exponents at each
position would disagree modulo all but finitely many primes. Thus
the theorem alone cannot prove uniqueness in #850.

## 2. Selecting primes with controlled factors of q−1

**Lemma.** Fix a finite Galois extension $L/\mathbb Q$ and a conjugacy
class $C$. Let $T$ contain 2 and all ramified primes, with $T$ finite.
Suppose the $T$-part of $q-1$ is a fixed $d$ for all unramified
primes of class $C$ outside $T$. If (1) holds, there are arbitrarily
large such $q$ with

$$
q-1=dR,\quad R\text{ squarefree},\quad
s\mid R,\ s\text{ prime}\ \Longrightarrow\ s\notin B.
$$

We use fields of degree at least four. For smaller fields enlarge by
$\mathbb Q(\zeta_8)$ and take one class above $C$, introducing no new
ramification outside $T$.

**Proof.** In $[X/2,X)$ first remove primes $q$ for which $q-1$
has a prime factor outside $T$ at most $z=X^c$. For squarefree moduli
$m$ prime to $T$ the sieve density for $m\mid q-1$ is $1/\varphi(m)$.
The total absolute remainder up to $X^\theta$ is
$O_A(X/(\log X)^A)$ for some fixed $\theta>0$ and all fixed $A$,
by [Murty–Murty, as stated in Thorner, (4.4) and Lemma 4.1](https://arxiv.org/pdf/1401.6677#page=8)
(decrease the level slightly for the half interval). The unsifted
count is asymptotic to a positive constant times $X/\log X$.

Apply the [fundamental lemma of the combinatorial sieve](https://websites.umich.edu/~lagarias/675notes/Estimate5-2015.pdf)
with a large fixed parameter $u$ making the relative error less than
$1/2$, and $cu<\theta$. The product of $1-1/(s-1)$ over primes
$s\le z$ outside $T$ is comparable to $1/\log z$ by Mertens, and
its inverse on subintervals satisfies the dimension-one condition
since each factor differs from $1-1/s$ by $O(1/s^2)$. We obtain at least

$$
b\,X/(c\log^2 X)
$$

survivors, with $b>0$ independent of sufficiently small fixed $c$
(the threshold in $X$ may depend on $c$).

Here is the upper sieve estimate used twice below. For $1\le k\le M$
forbid the zeros of $k(ak+1)$ at all odd primes up to $w=M^{1/(3u)}$
except for a fixed finite set containing any odd prime of $a$ up to
$w$. For large fixed $u$, at most $O(M/\log^2 M)$ integers survive,
uniformly in $a$ under this condition. Indeed there are two forbidden
classes at each sieving prime, giving dimension two by Mertens.
Apply the same lemma to the values of the polynomial, with remainder
at most $2^{\omega(m)}$ for squarefree $m$ by CRT. Their sum up to
$M^{1/3}$ is $O(M^{1/3}\log M)$ by the divisor bound on average.
We can increase $u$ once to handle both dimensions.

* The case $R=1$ disappears for large $X$. If $R$ is prime,
  $q=dR+1$ contributes $O_d(X/\log^2 X)$ possibilities by this
  estimate with $a=d$, $M=X/d$, since both primes exceed $w$.
  Fix $c$ small enough to lose less than a quarter of the lower
  bound here.
* Any square factor from $s>z$ costs at most
  $\sum_{z<s\le\sqrt X}(X/s^2+1)=O(X/z+\sqrt X)$ possibilities.
* For composite $R$ containing a bad prime $s>z$, write
  $q=sk+1$. Then $k=d(R/s)>z$ and $M=X/s>z$.
  Use the upper sieve on $k$ with cutoff $w=M^{c/(3u)}\le z$,
  omitting $T$. The proof above still works, with constants now
  depending on $c$. Indeed $s>w$, $k$ has no prime divisor outside
  $T$ up to $w$, and $q>w$. Since $\log M\ge c\log X$, the total
  cost is at most
  $O_{c,T}(X/\log^2 X)\sum_{z<s\le X,s\in B}1/s$.

With $c$ now fixed, choose arbitrarily large $X$ from (1).
The last two costs are negligible on that sequence. This proves
the lemma. Removing the prime case separately is essential since
there $k=d$ could be bounded.

## 3. Prescribing one power residue

For a finite set $H$ of primes take $d$ divisible by 8 and by every
prime in $H$. There are arbitrarily large primes $q$ as in Section 2,
with $T$ the prime divisors of $d$, for which all $p^R$ for $p\in H$
are 1 modulo $q$, **or**, at our choice, one specified $p^R$ has
any prescribed order $m\mid d/2$ and all the others are 1.

Here are details, also used in Section 4. For $b$ divisible by 8 and
all of $H$, let $F$ be any cyclotomic field containing $\zeta_b$.
In $F^\times/F^{\times b}$ the primes in $H$ generate a direct
product of cyclic groups of order $b/2$. Indeed $\sqrt p\in
\mathbb Q(\zeta_b)$ by the [quadratic Gauss sum](https://ocw.mit.edu/courses/18-786-topics-in-algebraic-number-theory-spring-2010/d6cd769275b6499f9c60f2bb2a1f5cf8_MIT18_786S10_lec12.pdf) (and the eighth roots
for 2). Conversely, if $\prod p^{u_p}$ is a $b$-th power in $F$, its
positive real $b$-th root lies in $F$. All conjugates of this root
are real since complex conjugation is central. They can differ only
by sign, so its square is rational. Hence $b\mid2u_p$ for every $p$.

By the [Kummer pairing, Milne 5.29–5.31](https://www.jmilne.org/math/CourseNotes/FT461.pdf#page=73),
over $F$ we can multiply the positive $b$-th roots independently by
arbitrary $(b/2)$-th roots of unity. Also any automorphism of $F$
fixing the $\sqrt p$ extends to fix the positive $b$-th roots:
correct any lift by these independent multipliers.

Use $b=d$, $F=\mathbb Q(\zeta_{d\,\mathrm{rad}(d)})$ and the automorphism
with exponent $1+d$. It fixes $\zeta_d$ and prescribes the exact
$d$-prime part of $q-1$ as $d$. Lift fixing all positive roots,
then apply the desired multipliers. The resulting splitting field
ramifies only at primes of $d$ by the discriminants of the binomials
and the cyclotomic field. Apply Section 2 to the conjugacy class of
this lift. Choose a prime above $q$ with precisely that Frobenius.
Reduction gives $\sigma(p^{1/d})/p^{1/d}=p^R\bmod q$,
with orders preserved as $q\nmid d$. This proves the assertion.

## 4. Why a fractional power cannot occur

Suppose $\alpha$ is irrational. Choose any adjacent $j$ and set
$\beta=\alpha+j-i\ne0$. No nonzero power of $\beta$ is rational.
Indeed a conjugate $\alpha'\ne\alpha$ has the same absolute value
as $\alpha$ since $\alpha^h$ is rational. The two distances to
$-(j-i)$ are different since $\alpha>0$ and
$\mathrm{Re}(\alpha')<\alpha$.

Take $d_0$ divisible by 8, $h$, all primes in $P$ and all primes
below nonzero ideal valuations of $\beta$ in $\mathbb Q(\alpha)$.
Put $b=hd_0$ and

$$
K=\mathbb Q(\zeta_{b\,\mathrm{rad}(d_0)},\ p^{1/b}:p\in P).
$$

By Section 3 there is an automorphism $\tau$ of $K$ acting on the
displayed root of unity by $1+d_0$ and fixing all displayed positive
radicals. In particular it fixes $\alpha,\beta$. The field $K$ is
Galois and unramified outside the primes of $d_0$.

For all sufficiently large primes $r$ the elements of $P$ together
with $\beta$ are independent modulo $K^{\times r}$. Here is an
elementary justification. If a family of these elements $z_l$
had relations $\prod_l z_l^{e_l}=\gamma^r$ with $0\le e_l<r$ for
infinitely many primes, all such $\gamma$ would have uniformly bounded
denominators and archimedean conjugates. The first claim follows by
taking ideal valuations, which are bounded and supported in a fixed
finite set, and the second by absolute values at each embedding.
Clearing a common denominator gives algebraic integers in a fixed
field with bounded conjugates, a finite set by their monic polynomials.
Reusing the same $\gamma$ at two different primes forces the vectors
$(e_l/r)_l$ to coincide by multiplicative independence over the
integers, hence both are zero. Independence over the integers follows
from the observation about $\beta$ and unique factorization in
$\mathbb Q$.

Choose such a large $r\notin B$ prime to $d_0$, possible by (1)
and Mertens. Since $K$ is unramified at $r$ and the cyclotomic
extension of conductor $r^2$ is totally ramified there, the two
fields are disjoint over $\mathbb Q$. Over $K(\zeta_r)$ the same
elements **together with** $\zeta_r$ are independent modulo $r$-th
powers: the norm to $K$ eliminates $\zeta_r$ and raises the others
to $r-1$, and $\zeta_{r^2}\notin K(\zeta_r)$.

Extend $\tau$ fixing $\zeta_r$. By the Kummer pairing we can lift
this automorphism so that it fixes every $p^{1/r}$, moves
$\beta^{1/r}$ by a nontrivial $r$-th root of unity, and acts on
$\zeta_{r^2}$ by $1+r$. Indeed it fixes the radicands, so the three
types of multipliers of any initial lift can be adjusted independently.
Extend to the normal closure over $\mathbb Q$. No new primes outside
$d_0r$ ramify: away from them all the radicands and their conjugates
are units and the root degrees are invertible, so the local
binomials have unit discriminant.

Apply Section 2 to its class with $d=d_0r$ and $T$ the primes of $d$.
At a prime above $q$ realizing the chosen Frobenius, each positive
$p^{1/b}$ reduces to an element of $\mathbb F_q^\times$. Thus the
reduction of $p^{1/h}$ has order dividing $(q-1)/d_0=rR$.
By $r\notin B$ and
the squarefreeness of $R$ with all its prime factors outside $B$, we have
$hE_{ip}\equiv a_p\bmod rR$. Therefore $Y_i(q)$ equals the
reduction of $\alpha$. Its neighbor must be the reduction of $\beta$.
But all bases in $S_j$ are $r$-th powers modulo $q$, while $\beta$
is not: Frobenius fixes $\zeta_r$ and moves every root of
$Z^r-\beta$. This contradiction proves rationality.

## 5. Recovering the integer and all exponent residues

Now $a_p/h=v_p(\alpha)$ are integers, possibly negative at first.
Write $N_j=\alpha+j-i$. Take $H$ to contain $P$ and the primes in
the numerators and denominators of the nonzero $N_j$. Include $h$
as a divisor of $d$ in Section 3.

First take all multipliers trivial. Each base has order dividing
$R$, and $R$ is coprime to $h$, so $Y_i(q)=\alpha\bmod q$.
Consequently $Y_j(q)=N_j\bmod q$ at all positions. No $N_j$ is
zero. None is negative either: every $Y_j(q)^R$ is 1, whereas
a negative $N_j$ would have $N_j^R=-1\bmod q$ since $R$ is odd.

Next fix **any** prime $r\notin B$ not dividing $2h$. Enlarge $d$
to be divisible by $2r$. For each $p\in H$ in turn, use Section 3
with just $p^R$ of order $r$. Every base has order dividing $rR$,
so again $Y_i(q)=\alpha\bmod q$ by agreement modulo $rR$. Raising
$Y_j(q)=N_j\bmod q$ to $R$ now gives

$$
E_{jp}\equiv v_p(N_j)\pmod r
$$

with the convention $E_{jp}=0$ outside $S_j$. This holds for
infinitely many $r$, hence $N_j$ is supported in $S_j$. Adjacent
positive rationals differing by 1 have the same reduced denominator,
which must here be 1 by adjacent disjointness. Thus $t=N_0$ is a
positive integer.

Finally fix any $m\ge2$ and $p\in P$. Take $2mh\mid d$, with
just $p^R$ of order $m$. Every prime of $R$ is good and coprime
to $2h$. By the previous paragraph **all** coordinates agree with
their targets in the exponents modulo $R$. At a position omitting
$p$ (there is one by adjacent disjointness), this gives
$Y_j(q)=N_j\bmod q$ because all other base orders divide $R$.
Consecutiveness gives the same equality everywhere. Taking $R$-th
powers yields $E_{jp}=v_p(N_j)\bmod m$ at every position. This
proves the theorem.

## 6. Finite checks and limitations

Run **python3 window_checks.py** with assertions enabled. The script checks
two specializations by direct modular arithmetic.

* Suppose $(2^a,3^b,2^c)$ are consecutive modulo each of
  $174121,5283961,6361,1321$. If $a\equiv1$ modulo each of
  $5,53,1451,4003$, then $(a,b,c)\equiv(1,1,2)\bmod12$.
  Indeed the first three external primes force $b\equiv1$ modulo
  $5,11,12$ respectively. At the fourth prime the order of 3 divides
  55, so the two powers of 2 must be 2 and 4. The order of $2^{55}$
  there is 12.
* Suppose $3^b-2^a=1\bmod12841$. Comparison with $\sqrt2$ forces
  $2a\not\equiv1$ at 5 or 107. Otherwise $2^a=424\bmod12841$
  since $2^{535}=1$ there. But 425 is not a fifth power whereas
  3 is, as witnessed by their 2568th powers 6051 and 1.

These are checks on the transfer argument.
They do not test the asymptotic sieve or assume a second triple exists.

The auxiliary fields and thresholds can grow with the comparison,
the supports and the requested exponent modulus. In particular the
finite checks through 10,000 in the earlier note do not imply (1).
The proof uses no general Skolem conjecture, gives no new numerical
height cutoff and does not settle the original problem.

Prepared with ChatGPT at the request of Luis Cebrian Fraile.
Independent mathematical review and any assessment of priority are pending.
