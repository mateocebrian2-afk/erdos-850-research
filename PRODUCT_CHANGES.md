# The product of the changing primes exceeds one million

24 December 2026 · Erdős #850 · Computer-assisted result proposed for review

Use the notation of [CHANGING_SIEVE.md](CHANGING_SIEVE.md). For positive starts $x<y$ with matching prime sets at each offset $0,1,2$, let $E_i$ be the primes whose exponent differs between $x+i$ and $y+i$, let $S=E_0\cup E_1\cup E_2$, and let $P=\prod_{p\in S}p$.

**Proposed result.** Every match has
$$
 \boxed{P>10^6.}
$$
The previous bound was $P>10^5$ ([CHANGING_SIEVE.md](CHANGING_SIEVE.md)). The proof uses no bound on $x$ or $y$, no divisibility of one triple by the other, no abc inequality and no earlier computation. There is no restriction on the exponents or on the primes whose exponents do not change. The unrestricted problem remains open.

## 1. Method

By Section 1 of CHANGING_SIEVE, $|S|\ge3$. So it suffices to exclude every squarefree $P\le10^6$ with at least three prime factors. There are at most seven, since $2\cdot3\cdot5\cdot7\cdot11\cdot13\cdot17\cdot19>10^6$. For each such set, every placement is tested: each odd prime at one offset, and 2 at one offset or at both endpoints, with no offset empty. Sign patterns are not imposed, so this only enlarges the search.

Each placement goes through the exact congruence sieve of Section 2 of CHANGING_SIEVE. The tests are listed in Section 2 of [FOUR_CHANGES.md](FOUR_CHANGES.md):

* power residues at the changing odd primes, and the congruence modulo $p^2$ once $p(p-1)$ divides the period;
* the residue of $R_1$ modulo 4 when 2 changes at an endpoint;
* at most one rational square among the $R_i$;
* the progression identity and distinct residues at outside primes $\ell\le1441$ with $\ell-1$ dividing the period.

The periods are $2,4,12,60,120,240,720,1440,15840$. The fixed extension rule of FOUR_CHANGES then appends up to three factors from $2,3,5,7,11,13,17,19,23$ when some $p-1$ needs them. Extra periods only add necessary tests.

## 2. Counts

All squarefree $P\le10^6$ with at least three prime factors, summed over the two shards of the run:

| Primes | Sets | Placements | 2 | 4 | 12 | 60 | 120 | 240 | 720 | 1440 | 15840 | $E_1$ | $E_2$ | $E_3$ | Unresolved |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 3 | 206,964 | 1,672,569 | 393,854 | 444,328 | 361,392 | 171,104 | 201,616 | 4,856 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| 4 | 92,966 | 4,460,784 | 952,324 | 2,061,064 | 2,898,912 | 4,239,216 | 9,333,160 | 589,936 | 416 | 64 | 16 | 0 | 0 | 0 | 0 |
| 5 | 18,387 | 3,740,720 | 589,674 | 2,520,420 | 6,928,968 | 23,378,208 | 161,397,752 | 26,237,420 | 2,336 | 6,016 | 0 | 0 | 0 | 0 | 0 |
| 6 | 1,235 | 917,357 | 75,310 | 690,056 | 3,760,584 | 18,563,092 | 87,812,904 | 13,266,104 | 3,904 | 5,120 | 0 | 0 | 0 | 0 | 0 |
| 7 | 8 | 19,768 | 396 | 6,064 | 202,896 | 1,300,216 | 10,089,888 | 8,736,384 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| all | 319,560 | 10,811,198 | 2,011,558 | 5,721,932 | 14,152,752 | 47,651,836 | 268,835,320 | 48,834,700 | 6,656 | 11,200 | 16 | 0 | 0 | 0 | 0 |

The set counts by size agree with a separate count of squarefree integers in Python. Sixteen paths of four primes reach 15840 and die at the first extension. The rule of FOUR_CHANGES gives an extended chain to 196,055 sets, but the extra periods act only on paths that survive 15840.

The costliest set is $\{2,3,5,7,11,17,19\}$, at about five minutes of processor time on its own. Because 11, 17 and 19 belong to $S$, the outside primes that prune hardest at the middle periods are unavailable. It leaves 7,680,000 paths after 720 and none after 1440.

A path is a placement with a tuple of exponent residues. The columns give the paths left after each period; $E_1$ to $E_3$ are the extension periods. Counts can grow from one period to the next as lifts branch.

## 3. Implementations and reproduction

* [Primary program](product_changes.cpp). It factors candidates with a smallest-prime-factor sieve. For the changing primes it uses discrete logarithms: tables up to 20000 and baby-step giant-step above. It reads residues modulo outside primes from tables.
* [Audit](audit_product_changes.cpp). It is adapted from `audit_changing_sieve.cpp` and factors by trial division. Above 20000 it applies test (2) by direct exponentiation, raising the evaluated product to $(q-1)/\gcd(M,q-1)$, rather than through logarithms. Below 20000 it uses its own tables. It computes residues by repeated squaring and the outside-prime test through progressions of inverses.
* [Shared output](product_changes.log), one block per shard. Both programs print it identically.
* **Check against the committed run.** Run with $N=10^5$, both programs reproduce, row for row, the four product rows of `changing_sieve.log` (the extension columns are zero).

They share the mathematical argument, so matching counts are not independent review. Run from the repository root with C++17:

~~~sh
for src in product_changes audit_product_changes
do
  g++ -std=c++17 -O3 "$src.cpp" -o "/tmp/$src" || exit 1
  for s in 0 1; do "/tmp/$src" 1000000 $s 2 || exit 1; done > "/tmp/$src.log"
  diff -u product_changes.log "/tmp/$src.log" || exit 1
done
~~~

On the machine used, the primary program takes about an hour of processor time in total and the audit about two hours.

## 4. Limits

The bound is a finite computation. It gives no argument that $P$ must be large in terms of $x$ or $y$, beyond the asymptotic estimate of [CHANGING_PRIMES.md](CHANGING_PRIMES.md). Raising $\max S\ge19$ needs sets of eight or more primes. The present lifting, which branches over all exponents at once, did not finish for $\{2,3,5,7,11,13,17,19\}$ in fifteen minutes, so that would need a different enumeration.

Claude (Anthropic) derived, programmed and checked this note with automated tests only. It has not had human review, and no priority claim is made.
