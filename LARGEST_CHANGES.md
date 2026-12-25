# The largest changing prime is at least 29

25 December 2026 · Erdős #850 · Computer-assisted result proposed for review (earlier versions: 24 December with one set open, 25 December with the bound 23)

Use the notation of [CHANGING_SIEVE.md](CHANGING_SIEVE.md). For positive starts $x<y$ with matching prime sets at each offset $0,1,2$, let $S$ be the set of primes whose exponent differs between $x+i$ and $y+i$ for some $i$. CHANGING_SIEVE proved $\max S\ge19$.

**Proposed result.** Every match has
$$
 \boxed{\max S\ge29.}
$$
The proof uses no height bound and no abc inequality. It relies on the earlier computations of CHANGING_SIEVE and [PRODUCT_CHANGES.md](PRODUCT_CHANGES.md) to reduce the question to finitely many sets. Sections 1 to 3 treat largest prime 19, Section 5 largest prime 23, and Section 6 gives the new test that closed the last set.

## 1. Reduction to six sets

Suppose $\max S=19$. Then $|S|\ge3$, and two earlier results apply:

* CHANGING_SIEVE excludes three, four and five changing primes, since it covers every such set with largest prime up to 251, 47 and 23 respectively;
* PRODUCT_CHANGES excludes every set with $\prod_{p\in S}p\le10^6$.

A direct check of the 120 sets $T\cup\{19\}$ with $T\subseteq\{2,3,5,7,11,13,17\}$ and $|T|\ge2$ leaves six:
$$
\begin{gathered}
\{5,7,11,13,17,19\},\quad \{2,3,5,11,13,17,19\},\quad \{2,3,7,11,13,17,19\},\\
\{2,5,7,11,13,17,19\},\quad \{3,5,7,11,13,17,19\},\quad \{2,3,5,7,11,13,17,19\}.
\end{gathered}
$$

## 2. The six sets are excluded

Every placement goes through the exact congruence sieve of CHANGING_SIEVE. Each odd prime sits at one offset, and 2 at one offset or at both endpoints, with no offset empty. The tests are those listed in Section 2 of [FOUR_CHANGES.md](FOUR_CHANGES.md). The periods are
$$
2,\ 4,\ 12,\ 60,\ 180,\ 360,\ 720,\ 1440,\ 15840.
$$
Paths left after each period:

| Set | Placements | 2 | 4 | 12 | 60 | 180 | 360 | 720 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| $\{5,7,11,13,17,19\}$ | 540 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| $\{2,3,5,11,13,17,19\}$ | 2,471 | 116 | 1,480 | 21,360 | 18,952 | 108 | 0 | 0 |
| $\{2,3,7,11,13,17,19\}$ | 2,471 | 146 | 288 | 7,728 | 212,400 | 0 | 0 | 0 |
| $\{2,5,7,11,13,17,19\}$ | 2,471 | 14 | 224 | 12,960 | 0 | 0 | 0 | 0 |
| $\{3,5,7,11,13,17,19\}$ | 1,806 | 12 | 96 | 864 | 0 | 0 | 0 | 0 |
| $\{2,3,5,7,11,13,17,19\}$ | 7,855 | 140 | 3,504 | 225,936 | 3,335,568 | 12,460,572 | 192 | 0 |

The later periods 1440 and 15840 receive no paths.

## 3. The chain of periods

Any chain of even periods, each dividing the next, gives valid tests. A path survives only if it passes every test applied so far, and lifting cannot undo a failed test. The standard chain of CHANGING_SIEVE runs $60,120,240,720$. At 120 and 240 it brings in only the outside primes 41 and 241. The primes $37,73,181$ arrive at 720, after the paths have multiplied. The chain above instead runs $60,180,360,720$: 37 and 181 enter at 180, and 41 and 73 at 360.

For large sets the difference is decisive.

* With the standard chain, the eight-prime set did not finish. One placement, $E_0=\{2,3,7,11,17\}$, $E_1=\{5,13,19\}$, $E_2=\{2\}$, ran for half an hour.
* With the new chain that placement dies in 15 seconds, and the whole set takes about seven and a half minutes.
* $\{2,3,7,11,13,17,19\}$ drops from six and a half minutes to five seconds.

An early factor 7 was tried as well, and it made matters worse.

## 4. Implementations and reproduction

* [Primary program](set_sieve.cpp). It is `product_changes.cpp` restricted to one set, with a faster join. At the first outside prime $\ell$ of each period, the progression identity fixes the centre residue $v=(u+w-2uw)/(2-u-w)$ from the endpoint residues, unless $u=w=1$. The centre table is sorted by its residue at $\ell$. The option `-m` sets the chain by its successive factors, and `-P` adds the pinned-prime test of Section 6.
* [Audit](audit_set_sieve.cpp). It is `audit_product_changes.cpp` with its own join. The reciprocals of $s-1$ at the first external prime form a progression, with 0 marking $s=1$. Two nonzero endpoint values force the centre value, exactly one zero forces 0, and two zeros leave it free. It takes the same options `-m` and `-P`.
* [Output](set_sieve.log), one line per set. Both programs print it identically.
* **Check.** With the standard chain, both programs reproduce the seven-prime row of `changing_sieve.log` for $\{2,3,5,7,11,13,17\}$.

They share the mathematical argument, so matching counts are not independent review. Run from the repository root with C++17. The eight-prime set takes about eight minutes for the primary program and longer for the audit.

~~~sh
for src in set_sieve audit_set_sieve
do
  g++ -std=c++17 -O3 "$src.cpp" -o "/tmp/$src" || exit 1
  for s in "5 7 11 13 17 19" "2 3 5 11 13 17 19" "2 3 7 11 13 17 19" "2 5 7 11 13 17 19" "3 5 7 11 13 17 19" "2 3 5 7 11 13 17 19"
  do "/tmp/$src" -m 2,2,3,5,3,2,2,2,11 $s || exit 1; done > "/tmp/$src.log"
  diff -u set_sieve.log "/tmp/$src.log" || exit 1
done
~~~

## 5. The sets with largest prime 23

**Result.** No set with largest prime 23 survives.

As in Section 1, CHANGING_SIEVE and PRODUCT_CHANGES leave 51 sets with largest prime 23. Their list is [sets_23.txt](sets_23.txt), plus the nine primes up to 23. Fifty of them are excluded by the same sieve with the same chain of periods:

| Primes | Sets | Placements | Largest path count at one period | Unresolved |
|---:|---:|---:|---:|---:|
| 6 | 16 | 9,273 | 11,188 | 0 |
| 7 | 26 | 59,591 | 3,511,956 | 0 |
| 8 | 8 | 60,781 | 44,270,748 | 0 |

The full counts are in [set_sieve_23.log](set_sieve_23.log), one line per set, printed identically by both programs. The primary program took about 2.4 hours of processor time in total, of which 2.1 hours went to the eight sets of eight primes. The slowest, $\{2,3,5,11,13,17,19,23\}$, took 37 minutes. Reproduce with

~~~sh
for src in set_sieve audit_set_sieve
do
  g++ -std=c++17 -O3 "$src.cpp" -o "/tmp/$src" || exit 1
  while read -r s; do "/tmp/$src" -m 2,2,3,5,3,2,2,2,11 $s || exit 1; done < sets_23.txt > "/tmp/$src.23.log"
  diff -u set_sieve_23.log "/tmp/$src.23.log" || exit 1
done
~~~

**The nine primes up to 23.** That set has 24,455 placements. With the chain alone, 21 of them had not finished after many hours. All 21 have the prime 2 alone at one endpoint, a pure ratio $2^a$. With the pinned-prime test of Section 6 (option `-P`), the whole set dies in about four minutes for the primary program and six for the audit. The two counts are identical ([set_sieve_nine.log](set_sieve_nine.log)):

| Set | Placements | 2 | 4 | 12 | 60 | 180 | 360 | 720 | 1440 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $\{2,3,5,7,11,13,17,19,23\}$ | 24,455 | 40 | 1,664 | 89,856 | 3,026,320 | 1,863,360 | 648,192 | 70,656 | 0 |

So no set with largest prime 23 survives, and $\max S\ge29$.

Reproduce the nine-prime line with

~~~sh
for src in set_sieve audit_set_sieve
do
  g++ -std=c++17 -O3 "$src.cpp" -o "/tmp/$src" || exit 1
  "/tmp/$src" -P -m 2,2,3,5,3,2,2,2,11 2 3 5 7 11 13 17 19 23 > "/tmp/$src.nine.log" || exit 1
  diff -u set_sieve_nine.log "/tmp/$src.nine.log" || exit 1
done
~~~

## 6. Pinned primes

Suppose an offset $j$ carries a single changing prime $p$, so $R_j=p^e$ is a pure ratio. For every odd changing prime $q\notin E_j$ we have $R_j\equiv1\pmod q$: such a $q$ divides $D$ and not $X_j$. Hence $\operatorname{ord}_q(p)\mid e$, and $L\mid e$ for $L=\operatorname{lcm}_q\operatorname{ord}_q(p)$.

Let $\ell\notin S$ be a prime with $p^L\equiv1\pmod\ell$. Then $R_j\equiv1\pmod\ell$ exactly. With $r_j=1$, the progression identity
$$
2r_0r_2-r_0r_1-r_1r_2-r_0-r_2+2r_1=0
$$
becomes $-(r_a-1)(r_b-1)\equiv0$ when $j$ is an endpoint, and $2(r_0-1)(r_2-1)\equiv0$ when $j=1$. In both cases, for the other two offsets $a,b$,
$$
R_a\equiv1\ \text{ or }\ R_b\equiv1\pmod\ell .
$$

At a period $M$ the evaluated residue $s_a$ differs from $R_a$ by an $M$-th power of a unit. So $R_a\equiv1$ forces $s_a$ to be an $M$-th power residue, that is $s_a^{(\ell-1)/\gcd(M,\ell-1)}\equiv1\pmod\ell$. The test requires this of $s_a$ or of $s_b$, for every pinned $\ell$. Unlike the outside-prime test, it applies at every period, whether or not $\ell-1$ divides $M$.

For $S=\{2,\dots,23\}$ with $R_j=2^a$ we get $L=3960$, and the pinned primes include $31,37,41,61,73,89,151,181,241,331,\dots$. At period 12, for instance, 37, 61, 73, 181 and 241 each pass a random pair with probability about $1/6$. Both programs take the 64 smallest pinned primes below 5000 for each pure offset. The primary program tests residues through discrete logarithms. The audit computes the order of $p$ by its own divisor search and tests by direct exponentiation.

On $\{2,3,7,11,13,17,19\}$, for example, the paths die at the period 4 instead of 60. With and without `-P`, the two programs agree on the six sets of Section 2. The option is off by default, so the logs of Sections 2 and 5 are reproduced without it.

## 7. Limits

Raising the bound to 31 needs the 199 sets with largest prime 29 that earlier results leave: 70 of six primes, 83 of seven, 36 of eight, 9 of nine and the ten primes up to 29. The ten-prime set did not finish in nine minutes even with `-P`.

Claude (Anthropic) derived, programmed and checked this note with automated tests only. It has not had human review, and no priority claim is made.
