# Generating endpoint parameters before the Pell calculation

Contribution prepared with ChatGPT at the request of Luis Cebrian Fraile.
Base 1d55b2f. Review and priority assessment pending.

Fix a finite prime pool P for the factors of T-1 and T+1, T>1.
Optionally require every prime in B to divide T. Unless exact=True,
additional center primes are unrestricted. Write T²-1=d U² with
d squarefree. The earlier endpoint generator tried every nonempty
subset of P. Here we generate only the solutions of an affine binary
system, then apply the same rank and exact support checks.

## Necessary conditions

Remove all members of B from the columns for d since gcd(T,T²-1)=1.
For each odd q in B we have d U² = -1 modulo q. Thus (d/q)=(-1/q).
Represent negative Legendre symbols by 1, positive by 0. This is a
linear equation on the bits selecting the factors of d. For 2 in B,
T is even and d is 3 modulo 4, giving one further character equation.
This uses the project's earlier Legendre method on the squarefree
endpoint product before computing fundamental units.

For an optional odd prime q outside P let H be the subgroup generated
by P modulo q. The residues of T-1 and T+1 must form a pair a,a+2 in H.
An empty list excludes the whole pool. If all such pairs have the
same Legendre symbol of a(a+2), this forces the character of d at q
even with no center restrictions. If both signs occur the test gives
no row. Computing H by multiplication is finite. The empty product is
allowed. In particular no positive exponent is required for a pool prime.

With m remaining columns and rank r, an inconsistent system gives no
parameters. Otherwise there are 2^(m-r) masks, less one if the zero
mask occurs because T²-1 is nonsquare. Triangular elimination gives a
particular solution and one homogeneous vector per free variable.
Gray traversal enumerates the masks without visiting the rest of the
power set. The worst case r=0 remains exponential.

**Uniqueness for collisions.** If the system permits at most one nonzero
mask, no two starts in this class have the same middle radical. This
follows from the earlier exact reconstruction for (d,rad(T)).
It applies even if B is only a subset of the common center support.
A single mask need not give a single center when that radical varies.

## Forced side and an infinite family with no center assumption

If all members of P are ±1 modulo an odd external prime q, the only
possible pair is (-1,1). Hence the sum of the bits selecting primes
congruent to -1 is odd. This uses the sign inside the two-element
subgroup even if -1 is a square in the full group. If precisely one
prime p of P is congruent to -1, it divides T-1 to odd exponent.
It is odd, so it cannot also divide T+1. If every prime of P is forced
to the left by some such test, T+1 would have to be 1, impossible.

For every m>=1 choose distinct odd primes q_1,...,q_m. Choose distinct
odd primes p_i congruent to -1 at q_i and +1 at every other q_j.
These are reduced residue classes by the Chinese remainder theorem,
so infinitely many choices exist by Dirichlet's theorem (see
[Theorem 4.4](https://math.berkeley.edu/~ltomczak/notes/Mich2022/AnaNT_Notes.pdf)).
The pool of p_i admits no gap-two pair, regardless of height.
For a less restrictive version add one arbitrary prime congruent
to +1 at all q_j. Then T+1 must be a power of that prime, excluding
a three-position collision by the prime-power lemma of
SMALLER_START_BOUND.md. This latter conclusion is for collisions only.
The generator retains genuine single starts in such pools.

For instance P=(17239,48281,31721) and q=(5,13,17) give the diagonal
minus signs above. Each q is 1 modulo 4, so the ordinary quadratic
rows alone at these primes are trivial. The forced-side test rules
out the pool before any Pell computation. This family restricts the
allowed endpoint primes. It does not cover arbitrary pools.

## Comparisons

Run with Python 3.10+ and assertions enabled from the repository root.

    python3 affine_endpoints.py > rerun.log && diff -u affine_endpoints.log rerun.log
    python3 affine_controls.py

For P all primes through 31 and no external rows, PR 4 tries 2,047
fundamental units. The following rows require B to divide the center
in the sense above. The comparison filters PR 4 to the same conditions.

| Mandatory primes B | Units computed | Centers |
|---|---:|---:|
| none | 2,047 | 591 |
| 2 | 512 | 109 |
| 3 | 512 | 95 |
| 2 and 3 | 128 | 23 |
| 251, 383, 7703 | 256 | 1 |

For B={2,3}, removing those two columns alone leaves 511 nonempty
masks. The two character rows reduce this to 128. For P={2,7,29,31}
and B={3,5,13,23} the only parameter is d=14, yielding T=13455.
For P={2,11,41,47,59,97}, B empty, external primes 3 and 43 reduce
63 masks to 16, retaining the sole center T=3. These examples were
selected to illustrate behavior. Counts of units are not runtimes.

The controls compare 500 small binary systems with exhaustive enumeration,
48 scans against PR 4 including exact and partial center requirements,
and the forced-side example. Both scans share Pell and rank code.
The tests do not extend a height bound or resolve the general problem.
