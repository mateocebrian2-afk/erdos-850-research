# Endpoint parity before choosing the supports

Contribution prepared with ChatGPT at the request of Luis Cebrian Fraile.
Partial result for review. No priority claim.

**Result.** Given a pool of allowed endpoint primes and a subset of
mandatory center primes, we restrict the squarefree part of the endpoint
product before assigning the primes to the two endpoints. A singleton
rules out a collision. For arbitrarily large pools there are infinitely
many reduced cubic ratios for which this argument leaves one class while
the [affine product test](AFFINE_ENDPOINTS.md) leaves arbitrarily many
and the [joint residue test](CUBIC_POWERS.md) passes at every modulus
over a prescribed finite prime set. This holds for square and nonsquare
ratios. The construction below also allows the auxiliary center primes
in the residue test.

## 1. Keeping the two parity vectors

Let $T\ge2$, let $P$ contain all primes of $T^2-1$, and let $B$ be
any set of primes dividing $T$. Delete $B$ from $P$. Write
$L=\operatorname{sf}(T-1)$ and $R=\operatorname{sf}(T+1)$, where sf
retains primes of odd valuation. Identify squarefree products with
binary masks on $P$. We use ordinary products inside Legendre symbols.
Keep the following pairs of masks.

1. For odd $q\in B$, require $(L/q)=(-1/q)$ and $(R/q)=1$.
2. An odd prime cannot occur in both masks. For each odd $p\mid L$
   require $(R/p)=(2/p)$, and for each odd $p\mid R$ require
   $(L/p)=(-2/p)$.
3. If both masks are odd integers, require $R-L\equiv2\pmod8$.
   If either integer is even, require $2\notin B$.
4. Keep distinct nontrivial products $d=LR/\gcd(L,R)^2$.

Indeed, (1) follows from the residues of the endpoints modulo $q$.
In (2), a bit equal to one certifies divisibility even without knowing
the full support. The opposite endpoint is then $2$ or $-2$ modulo
that prime. A zero bit does not certify absence. For (3), an odd center
has one neighbor of exact 2-adic valuation one, so two odd masks force
an even center. Odd squares are 1 modulo 8. Finally $T^2-1$ lies strictly
between consecutive squares and $d=\operatorname{sf}(T^2-1)$.

**Collision criterion.** At most one surviving $d$ excludes two
distinct centers with the same middle radical by the
[least-index theorem](MIDDLE_RANK_RECONSTRUCTION.md). It also excludes
two distinct centers with the same combined endpoint radical by the
[Størmer argument](PAIRWISE_SUPPORT_RANK.md). Neither radical needs
to be specified in advance. This does not imply a unique center when
both radicals can vary.

For reduced $U/V=m^3/n\ne1$, take $P$ to be the prime factors of
$|U-V|$ and take any subset of the primes of $UV$ for $B$, as justified
in [CUBIC_RATIO.md](CUBIC_RATIO.md). The same test applies to a known
start $x$, using $T=x+1$, $P$ the factors of $T^2-1$ and $B$ the
factors of $T$. In each use a genuine collision needs at least two
distinct products. No height limit is used.

**Algorithm.** Enumerate $R$ only in the kernel of (1). For each $R$,
(1) gives affine equations for $L$. Each odd prime of $R$ forbids its
bit in $L$ and adds a character equation. Each odd prime outside $R$
failing the first character test in (2) also forbids its bit in $L$.
For the even-center branch use the two characters of odd units modulo
8 to encode $L\equiv R-2$. In the odd-center branch at least one mask
contains 2. Solve the resulting binary systems by the existing affine
solver. Stopping at two different nontrivial products suffices for
exclusion. The worst case is exponential. Unlike the earlier
[fixed-support equations](PAIRWISE_SUPPORT_RANK.md), the inputs allow
unused primes and unknown sides.

## 2. An infinite separation from the previous tests

Fix any finite set $S$ of primes and any $k\ge3$. We construct a pool
of $2^k$ odd primes and a set $Q$ of mandatory odd center primes.
Even with $B=Q\cup\{2\}$, the affine product test gives $2^k$ nonzero
masks. The new test gives just one already with $B=Q$.

Index the pool by $t\in\mathbf F_2^k$, with a distinguished prime $p_0$.
For each nonzero nonbasis vector $t$, choose a basis vector $e_i$ in
its support and form the triple $\{e_i,t+e_i,t\}$. Take one distinct
prime $q_t\equiv3\pmod4$ outside $S$ per triple and one extra such
prime $q_0$. These form $Q$.

Choose $p_0\equiv7\pmod8$ and $p_0\equiv-1$ at every odd prime of
$S\cup Q$. At $q_0$ all other pool primes are 1. At $q_t$ precisely
the three other primes indexed by its triple are $-1$, all remaining
ones apart from $p_0$ are 1. At odd primes of $S$ every prime other
than $p_0$ is 1. All these specifications are congruences.

Take $p_{e_i}\equiv5\pmod8$ with $(p_0/p_{e_i})=1$, and all remaining
nonzero-index primes 1 modulo 8. For $p_{e_1}$ also require
$v_s(p_{e_1}^2-1)=1$ for every odd $s\in S\cup Q$.
These choices exist by CRT and
[Dirichlet's theorem](https://math.mit.edu/classes/18.785/2021fa/LectureNotes18.pdf),
Theorem 18.1. For the symbol condition one may impose 1 modulo $p_0$
and use quadratic reciprocity. For the valuation condition lift each
prescribed sign to that sign plus $s$ modulo $s^2$. All residue classes
are units. Choose distinct primes, with infinitely many choices.

**Why only one class remains.** At $q_0$ the left mask has bit 1 at
$p_0$ and the right mask has bit 0. At each $q_t$ equation (1) says
that the sum of the three indicated bits is zero, separately for both
masks. Thus the remaining bits of each mask are the values of a linear
form on the nonzero vectors. This follows by induction on Hamming
weight from $f(t)=f(e_i)+f(t+e_i)$. Conversely every linear form
satisfies these equations. The old product test has the same free
linear form and the fixed bit 1 at $p_0$. All its products are 3
modulo 4, so adding the old row for 2 changes nothing.

Two nonzero forms both take value 1 somewhere. For equal forms this
is immediate and for distinct forms the map to two bits is onto.
This is the intersecting property of the binary simplex code. As odd
primes cannot occur on both sides, at least one form vanishes.

* If the right form vanishes then $R=1$. A nonzero left form contains
  a basis prime $p\equiv5\pmod8$, contradicting $(2/p)=(1/p)$.
* If the left form vanishes then $L=p_0$. A nonzero right form
  contains a basis prime $p$ with $(-2/p)=-1$ and $(p_0/p)=1$,
  again impossible.

The remaining masks $L=p_0,R=1$ pass (1)–(4), including modulo 8.
They give only $d=p_0$. The proof uses the elementary intersection
property above, with no computational bound on $k$.

## 3. Realizing the pool by ratios

Let $D=\prod_t p_t$. For the square branch take

$$
 U=((D+1)/2)^2,\qquad V=((D-1)/2)^2.
$$

These are coprime with difference $D$. Every $q\in Q$ divides $UV$
since $D\equiv\pm1\pmod q$. For the nonsquare branch choose an odd
prime $z$ outside the pool and $S\cup Q$. Take any positive $V$ with

$$
 V\equiv1\pmod D,\qquad V\equiv-D\pmod q\ (q\in Q),\qquad
 V\equiv z\pmod {z^2},\qquad U=V+D.
$$

CRT supplies infinitely many choices. They are reduced and $v_z(V)=1$.
For either branch the pool is exactly the prime set of $|U-V|$.
The comparison with the old affine test uses the stated subset
$Q\cup\{2\}$ of mandatory primes. Indeed $D$ is odd so one of $U,V$
is even. Other prime factors of $UV$ could strengthen that older test.

**Local escape.** For every modulus $M>1$ supported on
$S\cup Q\cup\{2\}$, the pair $(0,0)$ passes the [PR 8 test](CUBIC_POWERS.md).
In fact assign $p_0,p_{e_1}$ to the left and all remaining primes to
the right. Write $g=p_{e_1}^2$. At each odd $s^a\Vert M$ we have
$v_s(g-1)=1$. At 2 we have $v_2(g-1)=3$. By the binomial lifting
argument in PR 8, the powers of $g$ generate all units congruent to
1 modulo $s$ at odd $s$, and all units congruent to 1 modulo
$2^{\min(3,a)}$ at 2. The corresponding orders are powers of distinct
primes. CRT on exponents therefore represents $-p_0^{-1}$ by one
power of $g$ modulo $M$. A positive exponent is possible by periodicity.
Hence the left can represent $-1$ and the right can represent 1 by
taking positive multiples of the individual orders. This works for
both centers and both ratios, with exponents allowed to vary with $M$.
These are local witnesses only. No claim concerns all adaptive moduli.

## 4. Reproduction and limits

Run `python3 endpoint_parity_controls.py` from the repository root
with Python 3.10+ and assertions enabled. See [the recorded output](endpoint_parity.log).
The controls compare 2,187 disjoint pool pairs against direct enumeration
of both masks using sets of squares. A worked example at k = 3 uses
Q = {3, 7, 11, 19, 23} and tests both types of ratios. The infinite
statements follow from the proofs above, independently of these checks.

For starts 1 through 100,000, use the actual endpoint prime union and
all actual middle primes, without specifying the endpoint partition.
Each method retained the true squarefree product in every case.

| Product classes left | Starts |
| --- | ---: |
| One by both methods | 5,015 |
| More than one by affine, one by this test | 23,310 |
| More than one by both | 71,675 |

This compares only with `affine_endpoints.parameters` without external
rows. The earlier fixed-support sieves use more input and can be much
stronger. These figures do not improve their combined interval bound.
Two selected starts outside the interval illustrate the class reduction.

| Start x | Center T | Affine classes | Only remaining d |
| ---: | ---: | ---: | ---: |
| 16,000,203 | 16,000,204 | 16 | 256,006,528,041,615 |
| 16,000,430 | 16,000,431 | 16 | 16,000,862,011,610 |

Each start is excluded individually, with unrestricted partner. No claim
is made that other methods miss either example.

Use `endpoint_parity.classes(P,B)` for the masks converted to integers,
`obstruction(U,V,mandatory=Q)` for a selected subset of center primes,
or `filtered_solutions(U,V)` to continue with the exact cubic solver.
Omitting the subset uses all primes of UV. Factoring uses trial division,
so the software is intended for modest inputs or supplied prime pools.
The method leaves the general problem open.
