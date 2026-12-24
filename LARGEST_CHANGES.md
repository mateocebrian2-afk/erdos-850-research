# The largest changing prime is 19 only if all eight primes up to 19 change

24 December 2026 · Erdős #850 · Computer-assisted partial result proposed for review

Use the notation of [CHANGING_SIEVE.md](CHANGING_SIEVE.md). For positive starts $x<y$ with matching prime sets at each offset $0,1,2$, let $S$ be the set of primes whose exponent differs between $x+i$ and $y+i$ for some $i$. CHANGING_SIEVE proved $\max S\ge19$.

**Proposed result.** If $\max S=19$, then $S=\{2,3,5,7,11,13,17,19\}$. Equivalently, $\max S\ge23$ unless the changing primes are exactly the eight primes up to 19.

That one set remains open; see Section 3. The proof uses no height bound and no abc inequality. Through Section 1 it uses the earlier computations of CHANGING_SIEVE and [PRODUCT_CHANGES.md](PRODUCT_CHANGES.md).

## 1. Reduction to six sets

Let $\max S=19$. Then $|S|\ge3$, and:

* three, four or five changing primes are excluded by CHANGING_SIEVE, which covers all such sets with largest prime up to 251, 47 and 23 respectively;
* any set with $\prod_{p\in S}p\le10^6$ is excluded by PRODUCT_CHANGES.

A direct check of the 120 sets $T\cup\{19\}$ with $T\subseteq\{2,3,5,7,11,13,17\}$ and $|T|\ge2$ leaves six:
$$
\begin{gathered}
\{5,7,11,13,17,19\},\quad \{2,3,5,11,13,17,19\},\quad \{2,3,7,11,13,17,19\},\\
\{2,5,7,11,13,17,19\},\quad \{3,5,7,11,13,17,19\},\quad \{2,3,5,7,11,13,17,19\}.
\end{gathered}
$$

## 2. Five of them are excluded

Every placement goes through the exact congruence sieve of CHANGING_SIEVE, with the period extension of [FOUR_CHANGES.md](FOUR_CHANGES.md). (None of these sets triggers an extension.) Paths left after each period:

| Set | Placements | 2 | 4 | 12 | 60 | 120 | 240 | 720 | 1440 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $\{5,7,11,13,17,19\}$ | 540 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| $\{2,3,5,11,13,17,19\}$ | 2,471 | 116 | 1,480 | 21,360 | 18,952 | 334,592 | 368,640 | 0 | 0 |
| $\{2,3,7,11,13,17,19\}$ | 2,471 | 146 | 288 | 7,728 | 212,400 | 1,347,072 | 9,830,400 | 0 | 0 |
| $\{2,5,7,11,13,17,19\}$ | 2,471 | 14 | 224 | 12,960 | 0 | 0 | 0 | 0 | 0 |
| $\{3,5,7,11,13,17,19\}$ | 1,806 | 12 | 96 | 864 | 0 | 0 | 0 | 0 | 0 |

The two sets without 2 die by the period 60. The costly sets contain both 2 and 3.

## 3. The open set

For $\{2,3,5,7,11,13,17,19\}$ the sieve completed about 6,000 of its 8,748 placements. It then spent half an hour on the single placement
$$
E_0=\{2,3,7,11,17\},\qquad E_1=\{5,13,19\},\qquad E_2=\{2\}
$$
without finishing, and was stopped. Five exponents are free at one endpoint, so each period multiplies the branches by the fifth power of its factor. Inserting the factor 7 early in the chain, to bring in the outside primes $29,43,71,211,421$, made a smaller test set slower, not faster.

**A possible handle.** In that placement $R_2=2^a$ is a pure power. So $y+2=2^a(x+2)$, and with $K=2^a-1$,
$$
R_1=2^a+\frac{K}{x+1},\qquad R_0=2^a+\frac{2K}{x}.
$$
Every changing odd prime divides $K$, so $360\mid a$. Using this structure analytically, rather than as one more congruence, may be the way to finish this set.

## 4. Implementations and reproduction

* [Primary program](set_sieve.cpp). It is `product_changes.cpp` restricted to one set, with a faster join. At the first outside prime $\ell$ of each period, the progression identity fixes the centre residue $v=(u+w-2uw)/(2-u-w)$ from the endpoint residues, unless $u=w=1$. The centre table is sorted by its residue at $\ell$. On a heavy test set this halves the time.
* [Audit](audit_set_sieve.cpp). It is `audit_product_changes.cpp` with its own join. The reciprocals of $s-1$ at the first external prime form a progression, with 0 marking $s=1$. Two nonzero endpoint values force the centre value, exactly one zero forces 0, and two zeros leave it free.
* [Output](set_sieve.log), one line per set. Both programs print it identically.
* **Check.** For $\{2,3,5,7,11,13,17\}$ both programs reproduce the seven-prime row of `changing_sieve.log`.

They share the mathematical argument, so matching counts are not independent review. Run from the repository root with C++17. The slowest set takes about seven minutes per program.

~~~sh
for src in set_sieve audit_set_sieve
do
  g++ -std=c++17 -O3 "$src.cpp" -o "/tmp/$src" || exit 1
  for s in "5 7 11 13 17 19" "2 3 5 11 13 17 19" "2 3 7 11 13 17 19" "2 5 7 11 13 17 19" "3 5 7 11 13 17 19"
  do "/tmp/$src" $s || exit 1; done > "/tmp/$src.log"
  diff -u set_sieve.log "/tmp/$src.log" || exit 1
done
~~~

## 5. Limits

The bound $\max S\ge23$ is not proved: the eight-prime set is open. Raising the bound further would also need the sets with largest prime 23, which include nine-prime sets.

Claude (Anthropic) derived, programmed and checked this note with automated tests only. It has not had human review, and no priority claim is made.
