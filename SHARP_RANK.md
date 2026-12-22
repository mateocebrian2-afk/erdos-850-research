# The logarithmic exponent for two failures in Erdős #850

22 December 2026 · Proposed proof for independent review

Let $F(X)$ count $1\le x\le X$ with at least two deficient **basic**
Legendre matrices from [the pairwise criterion](PAIRWISE_SUPPORT_RANK.md).
Let $F_5(X)$ count the same after adding the middle row at 5 when
$x\equiv1,2\pmod5$, as in [the previous note](JOINT_RANK.md).
Let $C(X)$ count starts in that range admitting a distinct positive
partner of arbitrary size with the same prime sets at each position.

**Claim.** With $L=\log(X+2)$ and $\delta=3-\sqrt6$,

$$
 C(X)\le F_5(X)\le F(X)\le X L^{-\delta+o(1)},\qquad
 F_5(X)\ge X L^{-\delta-o(1)}.
$$

Thus the two tests have the same sharp logarithmic exponent. The
upper bound improves the exponent $1/2$ in [JOINT_RANK.md](JOINT_RANK.md)
at zero tolerance. The lower bound concerns test failures only. It
provides no examples of matching triples. No claim is made for the
optimality of stronger tests using higher powers or other moduli.

There is a further distinction useful for the search. Outside
$O(X L^{-0.56+o(1)})$ starts, a collision with partner $y$ requires
at least one of

$$
 y+1=v^2,\qquad y+2=v^2,\qquad y+2=2v^2
$$

for a positive integer $v$. The exception depends only on the tested
start. This conclusion holds separately for every partner.

## 1. Witnesses and analytic inputs

Put $n_i=x+i$ for $0\le i\le2$. A failure at $i$ means that some
squarefree $d_i>1$ dividing $n_i$ has $(d_i/q)=1$ at every odd prime
$q\mid n_t$ for $t\ne i$. Indeed the bits of the matrix record which
individual symbols are negative. A partner supplies the squareclass
of $(y+i)/n_i$ at each position. The three classes are pairwise
distinct by [Størmer's theorem applied to pairs](PAIRWISE_SUPPORT_RANK.md#1-classical-squareclass-separation-all-pairs-of-coordinates).
Each nonidentity class gives a failure since both terms are $i-t$
modulo $q$. The row at 5 holds since if all three terms avoid 5,
the middle term is 2 or 3 modulo 5. This proves the first inequalities.

As before let $m_i=\min(d_i,n_i/d_i)\le e^{L/2}$. The symbols to test
at $t$ equal $(c_{it}m_i/q)$, with $c_{it}=1$ if $m_i=d_i$, and
$c_{it}=i-t$ otherwise. Call a witness *special* if one of its two
arguments $c_{it}m_i$ is a positive square. This requires the second
choice. The full list follows by inspecting the offsets.

| Position | $m_i$ | Remaining restriction on odd primes | Partner term if this is its class |
|---|---|---|---|
| 1 | $r^2$ | $(-1/q)=1$ at $n_2$ | $y+1=v^2$ |
| 2 | $r^2$ | $(2/q)=1$ at $n_0$ | $y+2=v^2$ |
| 2 | $2r^2$ | $(2/q)=1$ at $n_1$ | $y+2=2v^2$ |

Indeed $n_i d_i=m_i d_i^2$ in this case. All other witnesses are
called ordinary. We will count two ordinary witnesses at distinct
positions with a stronger saving than $\delta$.

Here are the precise inputs from [Sections 2–4 of JOINT_RANK.md](JOINT_RANK.md).
Set $H=\log L$. Write $Z_s=\exp(L^s/(10^5 H))$ for
$s\in\{1,0.94,0.8\}$ and let $w_s$ count distinct prime factors
from $[5,Z_s]$. Use $w=w_1$. Discard starts with more than
$T=\lceil40H\rceil$ such primes in the triple at cost $O(XL^{-20})$.

* On an interval of length $N\ge\exp(L^s/3)$ apply (1) there with
  cutoff $Z_s$. For up to three marked residues at each prime, of
  weights $b_{q,j}\in[0,2]$ and weight 1 elsewhere, the sum of the
  products on integers hitting at most $T$ marks is at most
  $O(N)\exp(\sum_q\sum_j(b_{q,j}-1)/q)$. Any subset of cutoff primes
  can be used. The same proof works since $Z_s^{T+2\lceil100H\rceil}
  <\exp(L^s/100)$ and the sum of marked densities is still at most $4H$.
  We may also use this estimate in a progression after changing the
  variable, omitting primes dividing its step.
* For nonsquare $cm$, $c\in\{1,-1,2,-2\}$, the sum of
  $(cm/q)/q$ over $5\le q\le Z_s$ is bounded above by $O(\log H)$
  outside $O(M/(\log M)^{10})$ exceptional $m$ in each large dyadic
  block $(M,2M]$. This uses (2) and the average improvement there
  with $\sigma=1+1/\log Z_s$, taking the union over our finite list.
  Use the trivial upper bound $\log B_c(m)+O(1)$ with
  $B_c(m)\ll\log(2m)$ on exceptions. We only need $m\le X+2$.
  Factors of 4 in $c$ may be dropped. Omitting primes dividing any
  positive integer $\le (X+2)^3$ costs $O(\log H)$ in reciprocal
  sums, by splitting at $L$. All fixed powers of $H$ are $L^{o(1)}$.
* Discard starts with **any ordinary** witness having exceptional
  $m_i$ or $m_i=r^2,2r^2$. The cost is $X L^{-1+o(1)}$ by (5) there
  with all weights 1 and zero tolerance. Indeed the bound for a
  fixed $m$ is $X L^{-1+o(1)}\log(2m)/m$, summable over these sets.
  We call the remaining ordinary witnesses regular. At the two
  positions away from a regular witness the tested characters stay
  nonprincipal even after multiplication by either fixed character
  $(-1/q)$ or $(2/q)$.

For clarity, the one-witness estimate (5) for regular $m=m_i$, with
$w_t=w(n_t)$ and weights $A^{w_i}b^{w_j}c^{w_k}$, is

$$
 \ll {X\over m} A^{w(m)}
 L^{A-3+(b+c)/2+o(1)}. \tag{1}
$$

Here $1/2\le A\le1$, $1\le b,c\le2$. The three classes for $x$
modulo $q\nmid m$ have weights $A$, $b$ times the first sign indicator
and $c$ times the second. Primes of $m$ contribute $A^{w(m)}$.
The reciprocal sum of $A^{w(m)}/m$ to $e^{L/2}$ is $\le L^{A+o(1)}$
by the Euler product. All losses denoted $o(1)$ in the exponents
below are uniform within the indicated ranges.

## 2. At least one special witness

Two special witnesses at distinct positions restrict different terms
by the table. At each term a fixed character forbids half the primes
in reciprocal density, so the sieve on $x$ costs $X L^{-1+o(1)}$.
Here and below the fixed character sums follow from
[Mertens for arithmetic progressions](https://people.math.carleton.ca/~williams/papers/pdf/057.pdf)
modulo 4 or 8, by taking logarithms.

Suppose the other witness is regular at $i$. If the special restriction
is on $n_i$ itself, use (1) with all weights 1. The $n_i$ class is
now forbidden at half the primes in reciprocal density, saving another
$L^{-1/2+o(1)}$ for fixed $m$. Also $m$ uses only allowed odd primes,
so its reciprocal sum is at most $L^{1/2+o(1)}$ by the Euler product.
The cost is again $X L^{-1+o(1)}$.

Otherwise let the special restriction fall on $n_k$, with $j$ the
third position. In (1) replace $c/2$ by $c/4$. The local indicator
is $(1+\chi)(1+\psi)/4$ for the regular and fixed signs. All three
nonconstant terms have reciprocal sums bounded above by $O(\log H)$
by Section 1. Put $B=\sqrt{3/2}$.

* If $w_i\le w_j+w_k$, use $A=B/2$, $b=c=2/B$. The weight majorizes 1
  and the exponent after summing over $m$ is
  $B-3+3/(2B)=\sqrt6-3$.
* If $w_i>w_j+w_k$, drop the regular witness and weight by
  $B^{w_i-w_j-w_k}$. The sieve on $x$ with the one fixed restriction
  gives exponent $B-3+3/(2B)=\sqrt6-3$.

This accounts for all pairs with a special witness.

## 3. Two regular witnesses

Write $a=0.94$, $b=0.8$. We prove an upper bound $X L^{-0.56+o(1)}$.
First handle two end ranges by charging to the witness at the position
with smaller $w_i$ among the two. Use (1) with weights $1/2,2,1$
respectively on that position, the other failed position and the
remaining position. This gives
$X L^{-1+o(1)}2^{-w(m)}/m$ at the charged divisor.

* When both divisors are $\le\exp(L^b)$, the reciprocal sum with
  this weight is at most $L^{b/2+o(1)}$ by the Euler product since
  $\exp(L^b)<Z_1$ eventually. The saving is $0.6$.
* When their product exceeds $\exp(L-L^a)$, each divisor lies in
  $[\exp(L/2-L^a),\exp(L/2)]$. On each dyadic block meeting this
  strip the weighted reciprocal sum restricted to $w(m)\le T$ is
  at most $L^{-1/2+o(1)}$ by the interval sieve with weight $1/2$
  at zero. At most $O(L^a)$ blocks occur. The saving is $0.56$.

For the other pairs let $m=m_i\le n=m_j$ be the two divisors
(the letter $n$ without a subscript now denotes a divisor). Write
$k$ for the remaining position. We have $(m,n)\mid 2$ and $mn\le
\exp(L-L^a)$. Use the following scales.

| Range | $s$ for sieving $x$ | $t$ for sieving $n$ | $u$ with $m,n\le\exp(L^u)$ |
|---|---|---|---|
| $\exp(L^b)<n\le\exp(L^a)$ | 1 | $b$ | $a$ |
| $n>\exp(L^a)$ | $a$ | $a$ | 1 |

**First sieve.** Fix the two divisors and one orientation for each. The progression $m\mid x+i$, $n\mid x+j$ has step at least
$mn/2$ and at most $mn$. Its length in the progression variable is
$\asymp X/(mn)$, large enough for $Z_s$ by the table. At cutoff primes
not dividing $mn$, the three marked classes have weights

$$
 (1+e)/2,\qquad (1+f)/2,\qquad (1+g)(1+h)/4,
$$

where $e=(c_{ji}n/q)$, $f=(c_{ij}m/q)$ and
$g=(c_{ik}m/q)$, $h=(c_{jk}n/q)$. Here each parenthesized quotient
denotes a Legendre symbol. The first two weights enforce one test
each and the last enforces both. Subtracting 3 from their sum gives
$-7/4+(2e+2f+g+h+gh)/4$.

The character for $gh$ is nonprincipal since $(m,n)\mid2$ and each
regular divisor has an odd prime of odd valuation. Thus the bound is

$$
 \frac{X}{mn} L^{-7s/4+o(1)} \tag{2}
$$

unless $mn$ is exceptional in Section 1. In that case multiply (2)
by $O(\log(2mn)^{1/4})$. These exceptions cost at most
$X L^{-7s/4+o(1)}$ altogether. Indeed on a dyadic block of products
$D<d\le2D$ use Cauchy–Schwarz with
$\sum_{d\le 2D}\tau(d)^2\ll D\log^3(2D)$, which follows from
$\tau(d)^2\le\tau_4(d)$ prime power by prime power and the harmonic
sum over three factors. The weighted reciprocal contribution is
$O((\log D)^{1/4+3/2-5})$, summable over blocks.

**Second sieve.** Keep the restrictions at primes of $mn$ which were
omitted in (2). For fixed $m$ put
$D=\prod_{5\le q\le Z_t,\ q\mid m}q$. Since $w(m)\le T$ we have
$D\le\exp(L^t/100)$. At these primes $e=1$ is required, so $n$ lies
in at most $D\,2^{-w_t(m)}$ classes modulo $D$. At other cutoff
primes dividing $n$, $f=1$ is required. In each permitted progression,
sieve the variable $n$ on a full dyadic block meeting the stated range.
Its length after division by $D$ exceeds $\exp(L^t/3)$ for large $L$.
Mark the zero class modulo $q\nmid D$ with weight $(1+f)/2$.
The sum of $f/q$ is bounded above as in Section 1. Since $w(n)\le T$,
the cost in reciprocal weight per block is at most

$$
 2^{-w_t(m)} L^{-t/2+o(1)}.
$$

There are $O(L^u)$ blocks. Finally
$\sum_{m\le\exp(L^u)}2^{-w_t(m)}/m\le L^{u-t/2+o(1)}$
by the Euler product split at $Z_t$. Thus summing (2) costs at most

$$
 X L^{-7s/4+2u-t+o(1)}.
$$

The two savings are $0.67$ and $0.585$. This proves the claimed
ordinary-pair bound. In particular any partner avoiding the three
square conditions would give two ordinary witnesses, proving the
additional assertion in the introduction. No independence of the
two divisors or of the two matrices has been assumed.

## 4. Matching lower bound for the tests

We force a special failure at 1 and more columns than rows at 0.
Take positive coprime integers $A,B'$ in $[\sqrt X/4,\sqrt X/2]$
and set $N=A^2+(B')^2$, $x=N-2$. Require

$$
 (A,B')\equiv (3,0)\pmod {16},\qquad
 (A,B')\equiv (1,1)\pmod 3,\qquad
 (A,B')\equiv (1,0)\pmod 5.
$$

Then $N\equiv9\pmod {16}$, $N\equiv11\pmod {15}$. All primes of
$N$ are 1 modulo 4 since $-1$ is a square at each. The middle term
$N-1$ has 2-adic valuation 3. Its nontrivial squarefree part is a
kernel vector since $N-1$ is 1 at primes of $x$ and $-1$ at primes
of $N$. The extra row at 5 is inactive as $5\mid N-1$. Write
$\omega$ for the number of distinct prime factors. It suffices that

$$
 \omega(N-2)>\omega(N-1)+\omega(N). \tag{3}
$$

We include the counting details to avoid assuming a joint distribution
law for the three terms. Write $B=\sqrt{3/2}$ as in Section 2 and
fix any sufficiently small $\epsilon>0$. Put
$\lambda=(B+\epsilon,1/B,1/(2B))$. At primes $7\le q\le Z_1$
specify exactly $k_i=\lfloor\lambda_i H\rfloor$ primes of type $i$,
meaning $q\mid N-2+i$ and $(A,B')\not\equiv(0,0)\pmod q$.
Require no divisibility of any term by any other prime in this range.
Only specify primes above $H^2$. The three types are disjoint.

Let $\rho_i(q)$ be the fraction of all residue pairs of type $i$.
For $\eta=(-1/q)$ the numerators over denominator $q^2$ are

$$
 q-\eta,\qquad q-\eta,\qquad (1+\eta)(q-1).
$$

For nonzero target $c$ the count is
$q+\sum_a ((c-a^2)/q)=q-\eta$, by counting $a^2-b^2=c$ via its
two linear factors. For zero target count the nonzero points on the
two lines when they exist. At unspecified primes exclude also the
origin, so the forbidden density is $r(q)=q^{-2}+\sum_i\rho_i(q)$.
Consequently

$$
 \prod_{7\le q\le Z_1}(1-r(q))=\exp(-3H+o(H)),\qquad
 \sum_{H^2<q\le Z_1}\frac{\rho_i(q)}{1-r(q)}=H+o(H)
$$

by Mertens, including the progression $1\bmod4$ for the last type.

**Uniform count for each specification.** Up to a fixed positive
factor for the box and initial congruences, the number of pairs is
asymptotic to

$$
 X\prod_{7\le q\le Z_1}(1-r(q))
 \prod_i\prod_{q\text{ specified at }i}\frac{\rho_i(q)}{1-r(q)}. \tag{4}
$$

Use only specifications of positive density. To verify (4), use
Bonferroni at the two consecutive depths $2\lceil100H\rceil$ and
$2\lceil100H\rceil+1$ on the unspecified primes. At each intersection
the total modulus including the specified primes is at most
$240 Z_1^{\sum k_i+2\lceil100H\rceil+1}<X^{0.01}$. By counting each
pair of residues in the box the relative rounding error per nonempty
intersection is $O(X^{-0.48})$. Relative to the specified density
alone the sum of absolute main terms is at most
$\prod(1+r(q))\le\exp(4H)$ and the truncation error is bounded by
$\sum_{j>2\lceil100H\rceil}(4H)^j/j!\ll L^{-10}$. Both errors are
negligible compared with the avoidance product. This proves (4)
uniformly before requiring coprimality at larger primes.

Sum (4) over the disjoint specifications. For each type take ordered
samples with replacement with probabilities proportional to
$\rho_i(q)/(1-r(q))$ on $H^2<q\le Z_1$. Each atom is $O(H^{-3})$,
so the probability of any repeated prime across all $O(H)$ draws is
$O(1/H)$. Divide by $\prod k_i!$ to forget the orders. Stirling's
formula now gives the pair count

$$
 X L^{-3+\sum_i\lambda_i(1-\log\lambda_i)+o(1)}. \tag{5}
$$

**Large primes.** Pairs with a common prime $p>Z_1$ cost $O(X/Z_1)$
even before the conditions, by summing $X/p^2$. For any fixed
$Z_1<p\le X^{1/10}$ we may impose divisibility of one term by $p$
in (4) at cost $O(1/p)$ relative to that count. Indeed the additional
modulus leaves the total below $X^{0.11}$ and the same rounding
argument applies, now with relative error $O(X^{-0.38})$ per
intersection. The sum of these costs is $O(\log H)$ by Mertens.
Primes larger than $X^{1/10}$ contribute only $O(1)$ per triple.
By Markov's inequality all but a vanishing fraction of the pairs
have at most $\sqrt H$ primes beyond the cutoff in total. Therefore
(3) holds for the retained pairs since $B=1/B+1/(2B)$ and
$\epsilon H$ dominates $\sqrt H$ and the fixed primes.

**Multiplicity.** A primitive positive representation determines a
root $A/B'$ of $-1$ modulo $N$. Equal roots for two representations
give a determinant divisible by $N$ and strictly smaller in absolute
value than $N$ by positivity and equal lengths. The pairs are then
identical. There are at most $2^{\omega(N)}$ roots by CRT and unique
lifting at odd primes. Hence the loss in converting (5) to distinct
starts is at most $L^{\lambda_2\log 2+o(1)}$.
As $\epsilon\downarrow0$ we have

$$
 \sum_i\lambda_i\longrightarrow 2B=\sqrt6,\qquad
 \sum_i\lambda_i\log\lambda_i+\lambda_2\log2\longrightarrow
 (B-1/B-1/(2B))\log B=0.
$$

This proves the lower bound. For example $x=399399$ satisfies the
local conditions and (3). It illustrates a failure of the certificate,
with no implication of a second start.

## 5. Which parity patterns remain?

The proof gives more than the square conditions. Outside a set of
$X L^{-0.56+o(1)}$ starts, any partner has exactly one special
difference, one ordinary difference and one identity squareclass.
Indeed two ordinary or two special differences are already covered by
the stronger estimates. If the ordinary difference is at the position
subject to the special restriction, Section 2 also gives the stronger
saving. Hence the following list is exhaustive outside that set.

| Special condition | Ordinary position | Quotient forced to be a rational square |
|---|---|---|
| $y+1=v^2$ | 0 | $(y+2)/(x+2)$ |
| $y+2=v^2$ | 1 | $y/x$ |
| $y+2=2v^2$ | 0 | $(y+1)/(x+1)$ |

**Application without a size threshold.** For the family of
[Section 6 of the previous note](JOINT_RANK.md#6-an-infinite-obstruction-to-the-basic-certificate)
put $u=73+510r$, $x=(u^2-25)/17$. For **every** $r\ge0$ with
$r\equiv3\pmod7$, any distinct partner must give at least two
ordinary differences. In particular two matrices must still fail
after ignoring all special witnesses.

Indeed $x\equiv0\pmod3$, $x\equiv2\pmod5$, $x\equiv1\pmod7$.
The partner has $y\equiv0\pmod3$ and $y\equiv1,2\pmod5$.
This rules out a square at $y+2$ modulo 3 and at $y+1$ modulo 5.
If $y+2$ is twice a square, then $y\equiv1\pmod5$ and $y/x$
is a nonsquare modulo 5. Also the triple avoids 7, so
$y\equiv1,2,3,4\pmod7$. Of the four possible last residues
$3,4,5,6$ only 4 is twice a square. Thus $y+1\equiv3\pmod7$,
while $x+1\equiv2\pmod7$. The middle quotient is a nonsquare
modulo 7. Both nonidentity differences at 0 and 1 are ordinary.
If the last term is not twice a square, all nonidentity differences
are ordinary and at least two exist by Størmer.

This is a necessary condition on the whole progression. The global
exceptional-set estimate by itself cannot exclude a family of order
$\sqrt X$.

## 6. A finite exclusion with unbounded partner

For $r=3+7t$ with $0\le t<1000$ there is **no** distinct partner.
These are 1,000 individual starts, the last being $748874087592$.
Every one fails the basic test. Enumerating all squarefree divisors
of each term gives 34, 776, 187 and 3 starts with respectively
zero, one, two and three positions admitting an ordinary witness.
Thus Section 5 alone certifies 810 starts.

For a separate certificate on all 1,000 starts use the project's
[2-primary lift](PAIRWISE_SUPPORT_RANK.md#3-stronger-2-primary-exponent-congruence-sieve)
with a fixed residue at 5. For each of the two choices $y\bmod5$
keep it fixed through all further tests. Write $z_{ip}$ for the
exponent of $p$ in $y+i$ minus its exponent in $x+i$. At each odd
prime $q$ of a different term impose

$$
 \prod_{p\mid x+i}p^{z_{ip}}=1\pmod q.
$$

At 5 and a further external prime $q$ avoiding all terms the right
side is instead $(y+i)/(x+i)$ in the corresponding field. For the
further prime try every common $y\bmod q$ from 1 to $q-3$. Project
each equation to the part of order $2^h$ by raising to the odd part
of the group order $q-1=2^h l$. Expressing the images as powers of
a generator of that part gives affine rows modulo $2^h$.

Divide each row, including its right side and modulus, by their
common gcd. Drop trivial rows and reject an even left side with odd
right side. Normalize an odd pivot in a row of largest modulus and
eliminate it from every other row, valid since their moduli divide
the pivot modulus. Record the pivot row modulo 2 and repeat on the
remaining rows. Every actual parity vector must satisfy the recorded
rows. Convert each such vector to its squarefree product. Keep only
triples of pairwise distinct products by Størmer. For each further
prime listed in the code a surviving triple needs a common local
start supporting its three products with the same fixed choice at 5.
The exponents may vary between tests, which only relaxes the conditions.

Neither choice at 5 leaves a triple. The program also carries the
known identity triple separately as a positive control on the branch
$y\equiv x\pmod5$. It verifies the projection against brute force
for all 512 pairs of affine rows in two variables modulo 4 and 2.

## 7. Checks and scope

Run **python3 sharp_checks.py** (Python 3.9+) with assertions enabled alongside
[density_checks.py](density_checks.py) to reproduce
[the log](sharp_checks.log). The checks cover the rational saving
margins, the simultaneous local weights, primitive residue counts,
the root injection on a finite box, the residue and lift tests in
Sections 5–6 and the two actual matrix failures
for all eight examples through one million satisfying the local
conditions on $N$ and (3). The asymptotic proof is independent of
these checks. No effective search cutoff is supplied.

Prepared with ChatGPT at the request of Luis Cebrian Fraile for the
project directed by Mateo Cebrian Fraile. Independent verification
and assessment of priority are pending. Erdős #850 remains open.
