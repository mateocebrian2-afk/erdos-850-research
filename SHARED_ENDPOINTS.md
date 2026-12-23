# Shared supports before choosing the endpoint primes

22 December 2026 · Erdős #850 · Partial result for review

This extends Luis Cebrian Fraile's [endpoint parity test](ENDPOINT_PARITY.md)
(PR 9) and [cubic residue tests](CUBIC_POWERS.md). Prepared with ChatGPT
for Mateo Cebrian Fraile's project. The underlying Størmer theorem and
modular sieve methods are classical. External review and novelty assessment
are pending.

## 1. Two centers and one assignment

Fix a finite pool $P$ of allowed primes of $T^2-1$ and a set $B$ of
primes required to divide $T$, for integer centers $T>1$. Remove $B$
from $P$. There can be unused primes and extra center primes.
We ask whether two different centers can have the same prime divisors
of their endpoint products, or more strongly the same prime divisors
on each side. A solution of #850 must satisfy the stronger match. In both tests,
the center radicals may differ.

Keep **all** ordered pairs $(L,R)$ of squarefree parts from PR 9, including
different pairs with the same product class. Here $L$ stands for
$\operatorname{sf}(T-1)$ and $R$ for $\operatorname{sf}(T+1)$.
Define $d=LR/\gcd(L,R)^2$. Distinct centers sharing the endpoint
prime union must have different $d$. Indeed, if the common radical
is $E$ and $d$ is the same, then both centers solve

$$T^2-d(E/d)^2 z^2=1$$

with every prime of $z$ dividing $E$. Each prime of $E$ occurs in
$T^2-1$ with exponent at least one for odd parity and two for even
parity, so $z$ is integral. Both solutions would be fundamental by
[Størmer's theorem, Klazar Theorem 2](https://kam.mff.cuni.cz/~klazar/stormer.pdf).
See also [the project's pairwise argument](PAIRWISE_SUPPORT_RANK.md).

For a state $s=(L,R)$ let $F_-(s),F_+(s)$ be the prime factors of $L,R$
respectively. These primes are forced. For odd $p\in P$, define permitted
sets by

$$
p\in A_-(s)\iff p\nmid R\ \text{ and }\ (R/p)=(2/p),\qquad
p\in A_+(s)\iff p\nmid L\ \text{ and }\ (L/p)=(-2/p),
$$

using Legendre symbols. Include 2 in **both** permitted sets precisely
when $2\mid LR$, and then force it on both sides. One neighbor of an
odd center has valuation exactly one at 2. Both neighbors of an even
center are odd. In the program the parity masks store the unaugmented
forced sets, since the permitted sets already enforce matching parity
of the centers.

These permissions apply even to hidden primes of positive even valuation.
For example, if $p$ divides $T-1$ then $T+1$ is 2 modulo $p$, and
$T+1$ is $R$ times a square unit at $p$.

**Common union test.** Write $F=F_-\cup F_+$ and $A=A_-\cup A_+$.
Keep two states $s,t$ only if their product classes differ and

$$F(s)\cup F(t)\subseteq A(s)\cap A(t).$$

**Ordered test.** Require different product classes and the two separate
inclusions

$$F_i(s)\cup F_i(t)\subseteq A_i(s)\cap A_i(t),\qquad i\in\{-,+\}.$$

If no such pair exists, the corresponding match is impossible at any
height. These conditions are exact for the relaxed assignment problem.
In the ordered case choose the forced unions themselves. An odd prime
forced on opposite sides would violate the inclusions, and 2 is treated
together. For the union case use the forced union and place each as yet
unassigned odd prime on any permitted side separately in each state.
Exponents of newly assigned primes can have even parity. Such assignments
need not give actual integers separated by two.

## 2. Restricting the square multipliers

For each ordered-compatible pair write $C_i=A_i(s)\cap A_i(t)$ and
$J_i=F_i(s)\cup F_i(t)$. For either state and either side let $H$
be its squarefree part. Modulo any $q\ge2$ that endpoint must belong to

$$
H\prod_{p\in J_i,\ p\nmid H}p^2
\ \cdot\ \langle p^2:p\in C_i\rangle_{\rm monoid}\pmod q.
$$

Every forced exponent missing from $H$ is positive even. All remaining
exponents after division by the displayed base are nonnegative even.
The finite multiplicative monoid includes the empty product and handles
nonunits. Its computation closes a residue set under multiplication,
without dividing modulo $q$. Allowing an optional odd prime on both
sides enlarges these local sets and is safe for exclusion.

Shift the left set by $+1$ and the right by $-1$. Their intersection
must contain a multiple of $\gcd(q,\prod_{p\in B}p)$ for each state.
The two centers may have different residues. The implementation uses
16, 9, 5, 7, 13, 17, 25, 31, 37, 41, 61, 73 and 97 separately.
This is a necessary test only. The method is exponential in the pool
size in the worst case and can compare quadratically many state pairs.

For the reduced [cubic ratio](CUBIC_RATIO.md) $U/V=m^3/n\ne1$, use
$P$ equal to the prime divisors of $|U-V|$ and any $B$ among those
of $UV$. No factorization of $UV$ is needed if a subset is supplied.

## 3. Exponentially many classes with mutually incompatible supports

**Theorem.** For every even $k\ge2$ and finite set of primes $S$ there
are infinitely many pools with $4k+1$ primes and $k+1$ mandatory primes
such that PR 9 retains exactly $2^k$ product classes, yet the common
union test excludes every pair. Each individual class even permits
local endpoint products at all moduli supported on $S\cup B\cup\{2\}$,
with its prescribed parities and support. This statement concerns the
specified subset $B$ in the PR 9 comparison.

Choose distinct primes $q_0,\ldots,q_k$ congruent to 3 modulo 4 outside
$S$, making up $B$. The pool consists of a prime $p_0$ congruent to
7 modulo 8 and blocks $(a_i,b_i,c_i,d_i)$ of primes congruent to
5 modulo 8, for $1\le i\le k$. Impose the following residues.

* At $q_0$ and each odd prime of $S$, only $p_0$ is $-1$, all others 1.
* At $q_i$ for $i>0$, only $a_i,b_i$ are $-1$, all others 1.
* Among distinct pool primes all mutual Legendre symbols are positive
  except the pairs $a_i,c_i$ and $b_i,d_i$, which have negative signs
  in both directions.
* For every first-block prime $p$ and odd $s\in S\cup B$ require
  $v_s(p^2-1)=1$.

These conditions can be imposed successively. Take $p_0$ first.
Lift each required block residue $\pm1$ to $\pm1+s$ modulo $s^2$.
Prescribe a square or nonsquare unit modulo each earlier pool prime
according to the sign table. Quadratic reciprocity gives the reverse
symbol since each new prime is 1 modulo 4. CRT gives a unit class
and [Dirichlet's theorem, Theorem 18.1](https://math.mit.edu/classes/18.785/2021fa/LectureNotes18.pdf)
gives infinitely many choices. Avoid all previous primes.

At $q_0$ the two characters force $p_0$ into $L$ alone. At $q_i$ they
force exactly one of $a_i,b_i$ into $L$ and an even number into $R$.
Disjointness forces neither into $R$. Neither $c_i$ nor $d_i$ can be in
$L$, since it would need its unique negative partner in $R$ to obtain
$(2/p)=-1$. If $a_i$ is in $L$, it needs $c_i$ in $R$ for that same
reason. The prime $d_i$ cannot be in $R$ since $b_i$ is absent from
$L$ and $(-2/d_i)=-1$. Interchanging the pairs gives the other choice.

Conversely, choose either $(a_i,c_i)$ or $(b_i,d_i)$ in each block
for the left and right respectively. All character requirements hold,
including $(R/p_0)=(2/p_0)=1$. As $k$ is even, $L,R$ are 7 and 1
modulo 8. Thus all $2^k$ choices pass with distinct products. In each
block the unused pair has positive symbols against both masks, so
neither unused prime is permitted on **either** side, even with an even
exponent. The forced union is the entire permitted union. Two different
choices therefore have incompatible unions.

**Local check and ratios.** For a chosen state its actual mask products
$L,R$ are $-1,1$ at every odd prime of $S\cup B$, and modulo 8.
Multiplying each side by powers of the square of its selected first-block
prime lifts these residues to $-1,1$ modulo every modulus supported on
$S\cup B\cup\{2\}$. Indeed the square is 1 with difference of valuation
one at every specified odd prime, and valuation three at 2. Its powers
generate all units equal to 1 modulo that prime (modulo 8 at 2, truncated
at the modulus). The orders are powers of distinct primes so one exponent
per side suffices by CRT, as in [PR 8](CUBIC_POWERS.md). This preserves
both parity and support. It gives local center zero only.

Write $D$ for the product of the pool. Since $D\equiv\pm1\pmod q$
for $q\in B$, the coprime squares $U=((D+1)/2)^2$, $V=((D-1)/2)^2$
have difference $D$ and $B$ divides their product prime by prime.
For nonsquare ratios take a prime $z$ outside the pool and $B$,
choose $V\equiv1\pmod D$, $V\equiv-D\pmod q$ for $q\in B$,
$V\equiv z\pmod {z^2}$, and set $U=V+D$. Then $v_z(V)=1$ and
$\gcd(U,V)=1$. In both branches the two zero residues satisfy the
PR 8 cubic test at all the indicated moduli. Other mandatory primes
or adaptive moduli could strengthen earlier tests.

## 4. Checks

The table counts starts, with $P$ the actual union of the endpoint
primes and $B$ the actual center primes. The methods receive no
partition, allow unused primes and do not require exact center support.
The columns count cumulative exclusions of a distinct partner.

| Starts | PR 9 singleton | Common union | Ordered | Ordered with residues |
|---|---:|---:|---:|---:|
| 1–100,000 | 28,325 | 36,023 | 39,204 | 52,116 |
| 16,000,001–16,010,000 | 2,623 | 3,378 | 3,659 | 4,694 |

For example, at $x=16,002,204$ the five classes admit no common union.
At $16,003,007$ the six classes admit a shared union but no ordered
match. At $16,000,131$ the twelve classes still admit an ordered match
before the residue test. The tests use less information than the
existing fixed-support driver. These counts alone prove no new
contiguous interval.

Run with Python 3.10+ and assertions enabled.

~~~sh
python3 shared_controls.py > controls.out
diff -u shared_controls.log controls.out
python3 shared_scan.py > scan.out
diff -u shared_scan.log scan.out
~~~

[Controls](shared_controls.log) compare all 2,187 disjoint choices
of two pools from the first seven primes to direct assignments,
including 294,688 pair comparisons. They check 13,608 residue computations,
retain all 17 actual repeated ordered endpoint pairs among the first
100,000 starts, and test a two-block construction with $S=\{5\}$.
[Scan](shared_scan.log) also checks the true masks and actual prime
permissions at every start. Both programs share the PR 9 mask generator
with the main test. The small direct-assignment oracle avoids that generator.

Use `shared_endpoints.witness(P,B,ordered=False)` for the common union
and `shared_residues.witness(P,B)` for the ordered test with residues.
A return value of `None` proves exclusion. A surviving mask pair makes
no existence claim. Both modules expose `obstruction(U,V,mandatory=B)`
for modest ratios or specified mandatory subsets.
