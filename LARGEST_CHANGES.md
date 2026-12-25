# The largest changing prime is at least 23

25 December 2026 · Erdős #850 · Computer-assisted result proposed for review (first version 24 December, with one set open)

Use the notation of [CHANGING_SIEVE.md](CHANGING_SIEVE.md). For positive starts $x<y$ with matching prime sets at each offset $0,1,2$, let $S$ be the set of primes whose exponent differs between $x+i$ and $y+i$ for some $i$. CHANGING_SIEVE proved $\max S\ge19$.

**Proposed result.** Every match has
$$
 \boxed{\max S\ge23.}
$$
The proof uses no height bound and no abc inequality. Through Section 1 it uses the earlier computations of CHANGING_SIEVE and [PRODUCT_CHANGES.md](PRODUCT_CHANGES.md).

The first version of this note left the eight primes up to 19 open. They fall to a different chain of periods, which brings the strongest outside primes in earlier (Section 3).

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

* [Primary program](set_sieve.cpp). It is `product_changes.cpp` restricted to one set, with a faster join. At the first outside prime $\ell$ of each period, the progression identity fixes the centre residue $v=(u+w-2uw)/(2-u-w)$ from the endpoint residues, unless $u=w=1$. The centre table is sorted by its residue at $\ell$. The option `-m` sets the chain by its successive factors.
* [Audit](audit_set_sieve.cpp). It is `audit_product_changes.cpp` with its own join. The reciprocals of $s-1$ at the first external prime form a progression, with 0 marking $s=1$. Two nonzero endpoint values force the centre value, exactly one zero forces 0, and two zeros leave it free.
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

## 5. Toward 29: the sets with largest prime 23

**Proposed partial result.** If $\max S=23$, then $S=\{2,3,5,7,11,13,17,19,23\}$. So $\max S\ge29$ except possibly for that single set of nine primes, which is still running.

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

**The nine primes up to 23.** That set has 24,455 placements. With the same chain, the primary program finished 24,434 of them. It ran the first 18,452 without a limit (the slowest took about four minutes). It then scanned the rest with a budget of two minutes per placement and deferred whatever exceeded it. No placement survived, but these runs are not audited. The 21 deferred placements all have the prime 2 alone at one endpoint, so $R_0=2^a$ or $R_2=2^a$ is a pure power of 2, with four to six primes beside 2 at the other endpoint. One of them, $E_0=\{2,3,5,13,19\}$, $E_1=\{7,11,17,23\}$, $E_2=\{2\}$, was still running after twenty minutes alone. The whole set had run for more than seven hours. Closing it probably needs a different enumeration for this shape, or about a day of processor time.

Claude (Anthropic) derived, programmed and checked this note with automated tests only. It has not had human review, and no priority claim is made.
