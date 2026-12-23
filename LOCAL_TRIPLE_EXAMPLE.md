# An explicit three-coordinate test at x = 41,942,881

22 December 2026 · Single start, unrestricted partner · Pending review

This example illustrates the local phenomenon in the
[general construction](LOCAL_TRIPLE_BARRIER.md). It uses the weaker
condition that two of the three exponent parity vectors change.
The asymptotic construction changes all three.

**Claim.** This start has no distinct positive partner with the same
ordered prime supports. One candidate survives *all* simultaneous
moduli made out of the eight support primes. The two external primes
5 and 13 exclude it together.

## 1. Parity reduction

The three squarefree integers factor as follows.

| Position | Integer | Factorization |
|---|---:|---|
| 0 | 41,942,881 | 1319 × 31799 |
| 1 | 41,942,882 | 2 × 3719 × 5639 |
| 2 | 41,942,883 | 3 × 2251 × 6211 |

Write $X_i=x+i$, $F_i=sf(y+i)$ and $W_i=X_i/F_i$.
The [pairwise Størmer argument](PAIRWISE_SUPPORT_RANK.md) requires
the three $W_i$ to be pairwise distinct for $y\ne x$.
For any odd $p\mid X_j$, $j\ne i$, the residue of $y+i$ is $i-j$
modulo $p$. Hence $(i-j)F_i$ must be a nonzero square there.
Checking the squarefree divisors gives

| Coordinate | Possible squarefree parts |
|---|---|
| 0 | 41942881 |
| 1 | 2, 41942882 |
| 2 | 1, 3, 13980961, 41942883 |

Since $W_0=1$, the unchanged choices at both other coordinates are
forbidden. The first and last entries are odd. Their square factors
are 1 modulo 8, hence $F_2-F_0=2\bmod8$. This leaves exactly

$$F=(41942881,2,3),\qquad W=(1,20971441,13980961).$$

## 2. Simultaneous survival at every support modulus

Let $A_0=(1319,31799)$, $A_1=(3719,5639)$,
$A_2=(2251,6211)$, $A$ their union and $E=6\prod_{p\in A}p$.
For arbitrary depth $a\ge1$ put $Q=E^a$. We seek three products
$Y_i=X_i Z_i$ with $Z_i$ supported on $A_i$, fixed parity changes
$W_i$, and $Y_i\equiv y+i\pmod Q$ for one CRT residue given by

$$
y\equiv x\pmod{6^a},\qquad y\equiv-j\pmod{p^a}\quad(p\in A_j).
$$

The following finite facts suffice, all checked by
[ordinary integer arithmetic](local_triple_check.py).

* All odd support primes are 3 modulo 4. No $p\in A$ divides $r-1$
  for another support prime $r$.
* For every odd support prime $r$ outside $A_i$, $W_i$ is a square
  unit modulo $r$.
* For each $p\in A_j$, $i\ne j$, at least one $g\in A_i$ satisfies
  $g^{p-1}\not\equiv1\pmod{p^2}$.
* For the first prime $g$ of each block, $v_2(g^2-1)$ is respectively
  4, 4 and 3. Each $W_i$ equals 1 modulo the corresponding power of 2.

Take $L_i$ the lcm of $r^{a-1}(r-1)/2$ for the odd support primes
outside $A_i$. This is odd, and $W_i^{L_i}$ is 1 at each of those
prime powers by Euler's criterion and binomial lifting. It has the
desired parity. For the first prime $g$ in the block put $b=v_2(g^2-1)$.
The powers of $g^{2L_i}$ cover all units equal to 1 modulo
$2^{\min(a,b)}$ at $2^a$, since each squaring raises the valuation of
the difference from 1 by exactly one. Multiplying by such a power
restores 1 at $2^a$ while preserving the previous unit residues.

For each foreign $p\in A_j$, take the indicated $g$ and use the
correction of [Section 5](LOCAL_TRIPLE_BARRIER.md#5-lifting-all-three-coordinates-at-once)
to put $Z_i=(i-j)/X_i\bmod p^a$. Increase the exponents on $A_i$
by even multiples of the other unit orders to make $Y_i$ zero at
each of its own selected prime powers. These products prove the
claim for every $a$. They are local witnesses and need not be consecutive.

## 3. Why 65 works

For each coordinate multiply the finite orbits of its primes with
positive exponents having the required parity. For prime $p$ use
$p,p^3,\ldots$ when $p\mid F_i$ and $p^2,p^4,\ldots$ otherwise.
The resulting sets modulo 65 are

| Coordinate | Residues |
|---|---|
| 0 | 6, 11, 21, 31, 41, 46 |
| 1 | 2, 8, 32, 33, 57, 63 |
| 2 | 3, 12, 17, 22, 23, 27, 38, 42, 43, 48, 53, 62 |

Testing 5 alone allows just $y=1\bmod 5$. Testing 13 alone allows
just $y=7\bmod 13$. Together these force $y=46\bmod65$, yet
$47$ is missing from the middle row. Thus no genuine partner exists.
This is a simple instance of the repository's existing
[linked-prime principle](MULTI_LINKED_SIEVE.md).

## 4. Reproduction

~~~sh
python3 local_triple_check.py > local.out
diff -u local_triple_check.log local.out
~~~

Python 3.10+ with assertions enabled, no third-party packages.
The [log](local_triple_check.log) includes explicit modular replays
through $E^{32}$ at selected depths. The proof covers arbitrary depths.
The example was selected by searching factorizations for the displayed
lifting conditions. No interval above 20 million is claimed.
