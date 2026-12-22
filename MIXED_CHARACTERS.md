# Why external moduli alone fail, and a mixed cubic obstruction

22 December 2026 · Erdős #850 · Partial result for review

This continues the project's [local limitation theorem](LOCAL_TRIPLE_BARRIER.md)
and [modulo 65 example](LOCAL_TRIPLE_EXAMPLE.md), and Luis Cebrian Fraile's
[linked exponents](LINKED_EXPONENT_SIEVE.md). Prepared with ChatGPT for
Mateo Cebrian Fraile's project. External review and novelty assessment pending.

## 1. Quantifiers and an infinite family

Write $X_i=x+i$ for $0\le i\le2$, $S_i=P(X_i)$ for the set of its
prime divisors, $P=\bigcup S_i$, and $sf$ for the squarefree part
obtained by retaining odd valuations. Fix proposed squarefree parts $F_i$.
A modular test at $m$ asks for three positive products satisfying

$$
P(Y_i)=S_i,\qquad sf(Y_i)=F_i,\qquad Y_i\equiv y+i\pmod m
$$

for a common residue $y$. One may additionally require $X_i\mid Y_i$
in the divisibility branch. A rejection even without this extra condition
excludes an actual partner. We call $m$ external when it is coprime to
all primes of $P$, internal when supported on $P$, and mixed otherwise.

**The proposed external-only principle is false.** Even after a false
candidate is known, there need not be any external modulus rejecting
it. This remains true if one first requires that the candidate pass
every internal modulus separately, as Section 2 shows. Passing at $m$
and at $n$ permits different exponents in the two tests. Passing at
$mn$ requires the same exponents.

**Subset observation.** Suppose some integer $t\ge1$ has
$P(t+i)\subseteq S_i$ and $sf(t+i)=F_i$ for all $i$. For every
external modulus $m$ and positive $h$, take

$$Y_i=(t+i)X_i^{2h\varphi(m)}.$$

Euler's theorem gives the common start $t$ modulo $m$. The supports
are exact, all $X_i$ divide $Y_i$ and the even exponent preserves
the squarefree parts. These products can be made arbitrarily large
when $x>1$. This argument also works if only the **missing** primes
are external to $m$ and $t+i$ already contains the required valuations
at the other primes: replace $X_i$ in the power by the product of
missing primes. For $X_i$ with higher missing valuations take $h$
large enough.

**Infinitely many false candidates.** Fix any odd $t>1$. Choose a prime
$q>t+2$ congruent to $-1$ modulo $4t$ by
[Dirichlet's theorem](https://math.mit.edu/classes/18.785/2021fa/LectureNotes18.pdf).
Then $(-t/q)=-1$. Indeed $q$ is 3 modulo 4 and for each prime
$p\mid t$, reciprocity gives $(p/q)=(-1/p)(q/p)=1$.
Choose three further distinct odd primes $r_i$ outside $P(t(t+1)(t+2))$
and different from $q$. Impose

$$
x\equiv t\pmod{t(t+1)(t+2)},\qquad x\equiv-1\pmod q,\qquad
x\equiv r_i-i\pmod{r_i^2}\quad(0\le i\le2).
$$

CRT gives arbitrarily large starts. Each parity change $sf(X_i(t+i))$
contains its own $r_i$ and neither of the others. In particular these
changes satisfy pairwise Størmer separation. All external tests pass
by the observation, but $q\mid y+1$ would force $y\equiv-1\pmod q$,
impossible for $sf(y)=sf(t)$. This first family fails an internal test.
The next example addresses that limitation.

## 2. A false candidate passing both entire collections separately

Take $x=21,821,191$ and $t=7$. The factorizations are

| $i$ | $X_i$ | $F_i$ | $W_i=sf(X_i F_i)$ |
|---|---|---:|---:|
| 0 | $7\cdot271\cdot11503$ | 7 | 3117313 |
| 1 | $2^3\cdot739\cdot3691$ | 2 | 2727649 |
| 2 | $3^2\cdot139\cdot17443$ | 1 | 2424577 |

Here $X_i=(7+i)W_i$. In particular $Y_i=(7+i)W_i^{2h\varphi(m)}$
works whenever $m$ avoids the six primes dividing $W_0W_1W_2$,
even if $m$ includes 2, 3 or 7. Thus no external modulus can work.

**Internal tests at all powers.** Write $A_0=\{7,271,11503\}$,
$A_1=\{739,3691\}$, $A_2=\{139,17443\}$. Put $E=\prod_{p\in P}p$.
The following facts are verified in [mixed_controls.py](mixed_controls.py).

1. All odd support primes are 3 modulo 4. No $p\in\bigcup A_i$
   divides $r-1$ for any other $r\in P$.
2. Each $W_i$ is a square unit at every odd support prime outside $A_i$.
   For $g=7,739,139$ respectively, $W_i$ is 1 modulo
   $2^{v_2(g^2-1)}$.
3. For each $p\in A_j$, $j\ne i$, some $g\in A_i$ satisfies
   $g^{p-1}\not\equiv1\pmod {p^2}$.

For arbitrary $a\ge1$, prescribe $y\equiv x\pmod{6^a}$ and
$y\equiv-j\pmod{p^a}$ for $p\in A_j$. Seek $Y_i=X_i Z_i$ with
$Z_i$ supported in $A_i$ and squarefree part $W_i$.
The [earlier example's lifting argument](LOCAL_TRIPLE_EXAMPLE.md)
applies even though $X_1,X_2$ are not squarefree. Here are the details.

Start with $Z_i=W_i^{L_i}$ for the odd lcm $L_i$ of
$r^{a-1}(r-1)/2$ over odd $r\in P\setminus A_i$.
This multiplier is 1 at every such $r^a$. At 2, powers of $g^{2L_i}$
for the indicated $g$ can correct it to 1 modulo $2^a$. Squaring
increases the valuation of the difference from 1 by exactly one,
so these powers cover the required subgroup without changing the
odd unit residues or the parities.

At a foreign $p\in A_j$, we need $Z_i=(i-j)/X_i\bmod p^a$,
which equals 1 modulo $p$. For the $g$ of fact 3 use powers of

$$g^{(p-1)\operatorname{lcm}_{r\in P\setminus\{p\}}\varphi(r^a)}.$$

The lcm is prime to $p$, so this generator differs from 1 with
valuation one at $p$ and its powers cover all units equal to 1
modulo $p$. This follows by binomial lifting, as each $p$-th power
raises that valuation by one. The correction preserves the other
unit residues and the parities. Finally raise every exponent in $A_i$
to at least $a$ by adding even multiples of its orders at all other
prime powers. Then $Y_i$ vanishes at each own selected prime power.
All coordinates now have the prescribed residues modulo $E^a$,
exact supports, squarefree parts $F_i$, and $X_i\mid Y_i$.
Every internal modulus divides some $E^a$.

## 3. A two-prime contradiction

The mixed modulus $11503\cdot19=218557$ rejects the same candidate.
Indeed $11503\mid y$ and $y+2=3^u139^v17443^w$. Direct powering gives

| Base | Power 3834 modulo 11503 | Power 6 modulo 19 |
|---|---:|---:|
| 3 | 467 | 7 |
| 139 | 11035 | 11 |
| 17443 | 1 | 1 |

In each column the first two entries are inverse primitive cube roots
of unity. Since $2^{3834}=467\bmod11503$, the first column forces
$u-v=1\bmod3$. The second forces $(y+2)^6=7\bmod19$.

But 19 is outside all three supports. Requiring $7y,2(y+1),y+2$
to be nonzero squares modulo 19 leaves only $y=7,9\bmod19$.
The sixth powers of $y+2$ are respectively 11 and 1. This contradiction
also holds for local products with one common start modulo 218557,
without any divisibility assumption on the lower triple.

**The whole start can be excluded.** Checking each squarefree divisor
$d$ of $X_i$ against $(i-j)d$ being a nonzero square at every odd
$p\mid X_j$, $j\ne i$, gives the following lists.

| Position | Possible squarefree parts |
|---|---|
| 0 | 7, 21821191 |
| 1 | 2, 5455298 |
| 2 | 1, 2424577 |

For distinct starts [Størmer separation](PAIRWISE_SUPPORT_RANK.md)
requires pairwise different $sf(X_iF_i)$. This leaves four combinations.
The nonzero square tests on $(y+i)F_i$ at 5 leave just
$(7,2,1)$ and $(7,5455298,1)$. Their middle ratio $2727649$ is a
square modulo 19, so Section 3 excludes both. This single-start
argument requires neither the quartic cutoff nor a bound on $y$.

## 4. General odd-order test

[mixed_characters.py](mixed_characters.py) uses $\ell=3$ or 5. At any
prime $q=1\bmod\ell$ put $C_q(b)=b^{(q-1)/\ell}\bmod q$.
For each coordinate enumerate its exponent vectors modulo $\ell$.
Keep a vector with product $N_i$ precisely when
$C_p(N_i)=C_p(i-j)$ for all $p\in S_j$, $j\ne i$, $p=1\bmod\ell$.
The character is unchanged by adding multiples of $\ell$ to exponents
at these unit positions.

At an external $q=1\bmod\ell$, list triples of nonzero consecutive
residues whose quadratic characters match $F_i$. For each such triple
retain the sets of exponent vectors that also match its three $C_q$
values. The program intersects the three sets simultaneously along
the choices at successive primes. An empty exhaustive search excludes
the candidate. Any genuine solution would follow a surviving path
with the same vector at each prime. Hitting a budget is inconclusive.

This extends the [simultaneous 2-primary filter](MULTI_LINKED_SIEVE.md)
by testing additional odd orders. The different orders are applied
separately. A surviving path is only a necessary condition.

## 5. Reproduction and limits

Run Python 3.10+ without optimization from the repository root.

~~~sh
python3 mixed_controls.py > checks.out
diff -u mixed_controls.log checks.out
python3 mixed_comparison.py > comparison.out
diff -u mixed_comparison.log comparison.out
python3 mixed_certificates.py > certificates.out
diff -u mixed_certificates.log certificates.out
~~~

[Controls](mixed_controls.log) verify the example, retain 4,000 genuine
coordinate tests and compare 420 small cases with direct enumeration
using powers of order $2\ell$. The [comparison](mixed_comparison.log)
runs starts 20,000,001–20,100,000 before using any quartic cutoff or
middle/Pell reconstruction. The baseline generated 12,625 candidate
triples, the fixed sieve left 3,998 and the earlier simultaneous
2-primary sieve left 15. The order-three filter removes 14 of these
and order five removes the last one. Direct Cartesian enumeration
rechecks the odd-order decisions on all 15. The interval calculation
through 22 million uses the pre-existing verifier separately.

**All 15 survivors admit the subset observation.** The small starts
used are 3, 5, 6, 7, 8, 14, 27 and 48. Thus even a search through
every external modulus could not remove any of these 15. The
[standalone certificate checker](mixed_certificates.py) factors the
anchors and subset starts by trial division and checks every reduced
mixed certificate by direct exponent enumeration modulo $2\ell$.
It uses only the listed internal and external primes and compares its
cases with the logged survivors. See the [certificates](mixed_certificates.log).
The 15 candidates and the separate worked candidate also fall below
the [earlier quartic cutoff](QUARTIC_SQUAREFREE_BOUND.md) on the proposed
partner, so no additional interval is attributed to the new filter.

This disproves completeness for external-only tests, including their
use after all purely internal tests. Whether every false candidate
fails at some unrestricted **mixed** modulus remains a separate question.
