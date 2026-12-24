# An exact congruence sieve for the primes whose exponents change

24 December 2026 · Erdős #850 · Computer-assisted result proposed for review

For positive starts $x<y$ with matching prime sets at each offset $0,1,2$, put
$$
 X_i=x+i,\quad Y_i=y+i,\quad D=y-x,\quad
 r_i=Y_i/X_i=\prod_{p\in E_i}p^{e_{ip}},\qquad
 e_{ip}=\nu_p(Y_i)-\nu_p(X_i).
$$
Here $E_i$ consists of primes with nonzero change, allowing negative changes. Let $S=E_0\cup E_1\cup E_2$, $f=|S|$, $P=\prod_{p\in S}p$. Unchanged prime factors may be arbitrarily large.

**Proposed exclusion.** Any such match satisfies
$$
 \boxed{P>100000,\qquad \max S\ge19.}
$$
In fact the following sets of changing primes are excluded at every height.

| $f$ | Upper limit on every prime in the test | Sets tested | Assignments of primes to positions |
|---:|---:|---:|---:|
| 3 | 251 | 24,804 | 155,714 |
| 4 | 47 | 1,365 | 56,056 |
| 5 | 23 | 126 | 23,450 |
| 6 | 17 | 7 | 5,046 |
| 7 | 17 | 1 | 2,471 |

In particular the three- and four-prime cases through 13 of [PR 36](LATTICE_REDUCTION.md) are excluded. The calculation does not use any upper or lower height bound, any divisibility of one triple by the other, or any abc inequality. It is separate from the asymptotic estimate of [PR 34](CHANGING_PRIMES.md).

## 1. An exact identity

The three numbers $1/(r_i-1)=X_i/D$ are in arithmetic progression. Clearing denominators gives
$$
 2r_0r_2-r_0r_1-r_1r_2-r_0-r_2+2r_1=0. \tag{1}
$$
This avoids heights of $X_i$ in the second comparison of PR 36. We use **congruences** for (1), which need not give a new linear form in logarithms.

Every $E_i$ is nonempty since $r_i>1$. Every changing prime divides $D$ because it divides both corresponding entries. Odd primes occur in just one $E_i$ since their positions differ by at most 2. Only 2 may occur twice, in $E_0$ and $E_2$. In fact each ratio needs some prime with positive change, and 2 cannot increase at both endpoints since one upper endpoint then has valuation 1. Thus $f\ge3$.

**Parity of the exponent vectors.** At most one $r_i$ is a rational square. To see this for $i<j$, the product $X_iX_j$ is one less than a square when $j-i=2$. For adjacent entries use $4X_iX_j$ instead. Call the resulting numbers $u^2-1$ and $v^2-1$ in the two triples. If both ratios are squares, these numbers have identical prime supports and corresponding exponents of equal parity. Form $d$ from this common support, giving each prime exponent 1 for odd parity and 2 for even parity. Then $u^2-1=d a^2$, $v^2-1=d b^2$ and all primes of $ab$ divide $d$. This contradicts [Størmer's theorem as given by Klazar, Theorem 2](https://kam.mff.cuni.cz/~klazar/stormer.pdf), since $u<v$. See also [the earlier Pell argument](PAIRWISE_SUPPORT_RANK.md).

## 2. Tests at a period M

Represent each signed exponent modulo an even period $M$ by a digit in $[0,M)$. Zero is allowed even for a prime assigned to a position. It represents multiples of $M$ of either sign. Denote by $s_j$ the product evaluated with these digits. For any modulus coprime to all bases in $E_j$, the unknown factor $r_j/s_j$ is an $M$-th power of a unit. The following tests are necessary.

**At a changing odd prime $p\in E_i$.** For $j\ne i$, $p\nmid X_j$ and $p\mid D$, so $r_j\equiv1\bmod p$. Thus
$$
 s_j^{(p-1)/\gcd(p-1,M)}\equiv1\pmod p. \tag{2}
$$
This works even before $p-1$ divides the period. If $p(p-1)\mid M$, the residues for the other two positions $j,k$ are exact modulo $p^2$. Use
$$
 (j-i)(s_j-1)\equiv(k-i)(s_k-1)\pmod{p^2}. \tag{3}
$$
Indeed $X_j(r_j-1)=X_k(r_k-1)=D$ and replacing $X_j$ by $j-i$ discards $X_i(r_j-1)$, divisible by $p^2$. The same holds for $k$. We never evaluate negative powers of $p$ modulo $p$.

**At 2.** If 2 changes at an endpoint, the centers are odd. When 2 changes at both endpoints, the position with valuation 1 swaps, giving $D\equiv2\bmod4$. If it changes at just one endpoint, the position with valuation 1 stays fixed, giving $D\equiv0\bmod4$. Therefore $s_1\equiv r_1\equiv3$ or $1\bmod4$, respectively. Odd units raised to an even period are 1 modulo 4. In all cases reject if two positions have all digits even by Section 1.

**At an odd prime $\ell\notin S$ with $\ell-1\mid M$.** All three ratios are well-defined units modulo $\ell$ with exact residues $s_i$. Require (1). Also reject any two equal residues different from 1. Indeed
$$
 X_i(r_i-1)=X_j(r_j-1)
$$
would imply $(i-j)(r_i-1)=0\bmod\ell$ for equal residues, and $\ell\nmid i-j$. This test applies even if some $X_i$ has an unchanged factor $\ell$.

Equivalently, if none of the residues is 1, the three reciprocals of $s_i-1$ must form a nonconstant arithmetic progression. Exactly one residue equal to 1 is impossible by (1). Two or three equal to 1 pass this test. The second program uses this formulation.

## 3. Enumeration and reproducibility

The first table uses 26,303 sets and 242,737 assignments. The separate product test uses all squarefree $P\le100000$ with at least three factors. At most six factors occur because $2\cdot3\cdot5\cdot7\cdot11\cdot13\cdot17=510510$. Each prime is at most $\lfloor100000/6\rfloor$. The two tests overlap.

For each set, assign each odd prime to one of the three positions. Allow 2 at any one position or at both endpoints. Discard empty positions. This allows some impossible sign patterns, so it only enlarges the search. For each assignment enumerate the complete lifts through the periods
$$
 2,\ 4,\ 12,\ 60,\ 120,\ 240,\ 720,\ 1440,\ 15840.
$$
At every step enumerate all digits congruent to their predecessors modulo the previous period, starting with period 1. Test (2) at every stage, (3) at the first qualifying period and the outside-prime test once per qualifying odd prime up to 1441. The checks are permanent under further lifting. Any genuine match would give a surviving path through every period.

The last step multiplies the period by 11. In the product test, at period 1440 there were still 256 paths for five primes. At 15840 none survive. In particular this step can use the full residue modulo 23 because $22\mid15840$, alongside additional auxiliary primes.

* [Primary program](changing_sieve.cpp) generates prime sets recursively and uses modular powers, (1) and (3).
* [Audit](audit_changing_sieve.cpp) enumerates subsets by binary masks and factors candidate products separately. It checks (2) by indexing the powers of a primitive root in each small prime field. It compares reciprocal progressions outside the set and divides (3) by $p$ before comparing residues.
* [Shared output](changing_sieve.log) gives the number of paths **after** each period. A path is an assignment with a tuple of exponent residues. Counts can increase as lifts branch. Both programs return failure for any unresolved assignment. They share the mathematical argument. Matching counts do not constitute independent peer review.

Run from the repository root with C++17.

~~~sh
g++ -std=c++17 -O3 changing_sieve.cpp -o /tmp/changing_sieve
g++ -std=c++17 -O3 audit_changing_sieve.cpp -o /tmp/audit_changing_sieve
/tmp/changing_sieve > /tmp/changes.log
/tmp/audit_changing_sieve > /tmp/check_changes.log
diff -u changing_sieve.log /tmp/changes.log
diff -u changing_sieve.log /tmp/check_changes.log
~~~

These finite exclusions give no upper bound for $P$ and no argument that a fixed list of modular tests will handle all prime sets.
