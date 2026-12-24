# Four changing primes: the largest exceeds 1000

24 December 2026 · Erdős #850 · Computer-assisted result proposed for review

For positive starts $x<y$ with matching prime sets at each offset $0,1,2$, use the notation of [CHANGING_SIEVE.md](CHANGING_SIEVE.md):
$$
 X_i=x+i,\quad Y_i=y+i,\quad D=y-x,\quad R_i=Y_i/X_i=\prod_{p\in E_i}p^{e_{ip}},\qquad e_{ip}=\nu_p(Y_i)-\nu_p(X_i),
$$
where $E_i$ holds the primes with **nonzero** change and $S=E_0\cup E_1\cup E_2$.

**Proposed result.** If exactly four primes change exponent, then $\max S>1000$.

With [THREE_CHANGES.md](THREE_CHANGES.md) ($|S|=3\Rightarrow\max S>100000$) and Section 1 of [CHANGING_SIEVE.md](CHANGING_SIEVE.md) ($|S|\ge3$): **a match whose changing primes are all at most 1000 has at least five of them.** The previous bound for four primes was 47 ([CHANGING_SIEVE.md](CHANGING_SIEVE.md)). There is no bound on $x$, $y$, the exponents, or the primes whose exponents do not change. The unrestricted problem remains open.

**Dependencies.** Case (a) below uses [TWO_PURE_RATIOS.md](TWO_PURE_RATIOS.md) (PR 39), which in turn uses the project's smaller-start bound $x>1.4\cdot10^8$. That bound is computer-assisted and was not rerun in PR 39. Case (b) uses no height bound at all. Both programs of PR 39 were rerun for this note, with output identical to the committed logs.

## 1. Where four changing primes can sit

The following facts are proved in Section 1 of [CHANGING_SIEVE.md](CHANGING_SIEVE.md) and [THREE_CHANGES.md](THREE_CHANGES.md).

* Every changing prime divides $D$.
* An odd prime changes at one offset only.
* The prime 2 changes at two offsets only if they are both endpoints, and then with opposite signs.
* Each $R_i>1$ needs a prime with positive change.

**(a) The prime 2 changes at most once.** The four primes then fill the three offsets as $2+1+1$. An offset with a single changing prime $p$ has $R_i=p^a$ with $a>0$. So two offsets carry pure prime-power ratios of distinct primes. [TWO_PURE_RATIOS.md](TWO_PURE_RATIOS.md) excludes every such pair with both primes odd and at most 10000, or with one prime equal to 2 and the other at most $10^6$. The third ratio is unrestricted. All four primes are at most 1000 here, so case (a) is excluded.

**(b) The prime 2 changes at both endpoints.** Then $S=\{2,q,r,s\}$ with odd $q<r<s$. Each odd prime sits at one of the three offsets, and the centre needs at least one of them. That gives $3^3-2^3=19$ placements per set. Some placements also have two pure ratios and so fall under (a) as well, for example $E_0=\{2\}$, $E_1=\{q\}$, $E_2=\{2,r,s\}$. Up to reflection, two shapes are new:
$$
 E_0=\{2,r\},\ E_1=\{q\},\ E_2=\{2,s\}\qquad\text{and}\qquad E_0=\{2\},\ E_1=\{q,s\},\ E_2=\{2,r\}.
$$
Each has only one pure ratio, so the two-term linear form of PR 39 is not available. The sieve below treats all 19 placements for every set with $s\le1000$.

## 2. The sieve

The tests are those of Section 2 of [CHANGING_SIEVE.md](CHANGING_SIEVE.md), whose derivations were rechecked for this note. Each signed exponent is lifted through every residue modulo a chain of even periods $M$. At each period the following are required.

1. **Changing odd primes.** For $p\in E_i$ and $j\ne i$, $R_j\equiv1\pmod p$. So the evaluated product is an $M$-th power residue modulo $p$. Once $p(p-1)\mid M$, the two residues for $j,k\ne i$ are exact modulo $p^2$, and $(j-i)(s_j-1)\equiv(k-i)(s_k-1)\pmod{p^2}$.
2. **The prime 2.** It changes at both endpoints, so the centres are odd and $D\equiv2\pmod4$. Hence $R_1\equiv3\pmod4$.
3. **Parity.** At most one $R_i$ is a rational square, by Størmer's theorem.
4. **Outside primes.** For an odd prime $\ell\notin S$ with $\ell-1\mid M$ and $\ell\le1441$, all three residues are exact. They must satisfy $2s_0s_2-s_0s_1-s_1s_2-s_0-s_2+2s_1\equiv0\pmod\ell$, and no two of them may be equal unless both are 1.

Every genuine match would leave a surviving path through every period. Tests 1 to 3 are applied at every period. The exact tests, modulo $p^2$ and modulo outside primes, are applied once, at the first period where they qualify. Further lifting preserves every test.

**Periods.** The standard chain is $2,4,12,60,120,240,720,1440,15840$, as in CHANGING_SIEVE. With primes up to 1000 one set survives it: $\{2,5,137,647\}$, with $5$ beside 2 at one endpoint and $137,647$ in the centre. The reason is visible: $136=2^3\cdot17$ and $646=2\cdot17\cdot19$, while $15840=2^5\cdot3^2\cdot5\cdot11$. So the tests at 137 and 647 only see small quotients of their unit groups. Both programs therefore append up to three further factors to the chain, set by set, by one fixed rule. They take the factors $\ell\in\{2,3,5,7,11,13,17,19,23\}$ in increasing order, keeping $\ell$ whenever some odd $p\in S$ has $\nu_\ell(p-1)>\nu_\ell(15840)$. Extra periods only add necessary tests, so this cannot exclude a genuine match. For $\{2,5,137,647\}$ the chain continues with $15840\cdot17$, and the last 16 paths die there.

## 3. Counts

Paths left after each period, summed over the two shards of the run (largest prime $s\le1000$):

| Sets | Placements | 2 | 4 | 12 | 60 | 120 | 240 | 720 | 1440 | 15840 | Extensions | Unresolved |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 762,355 | 14,484,745 | 4,183,140 | 11,921,672 | 35,547,772 | 121,039,016 | 208,119,760 | 8,960,848 | 50,496 | 6,208 | 16 | 0 | 0 |

All 16 paths at 15840 belong to $\{2,5,137,647\}$, in the two reflected placements of Section 2. The rule of Section 2 gives an extended chain to 644,875 sets, but the extra periods act only on paths that survive 15840.

A path is a placement together with a tuple of exponent residues. Counts can increase from one period to the next as lifts branch.

## 4. Implementations and reproduction

* [Primary program](four_changes.cpp). It is derived from `changing_sieve.cpp` but evaluates residues modulo odd primes through a table of discrete logarithms. A product is an $M$-th power residue modulo $p$ when its logarithm is divisible by $\gcd(M,p-1)$. It places the odd primes recursively.
* [Audit](audit_four_changes.cpp). It is adapted from `audit_changing_sieve.cpp`, with its own primitive-root search. It enumerates placements by base-3 and base-4 codes and keeps those with 2 at both endpoints. It computes residues by repeated squaring and replaces the outside-prime identity by the equivalent progression of inverses. The fix for 64-bit accumulation in its discrete-log test matters only for the extended periods.
* [Shared output](four_changes.log), one line per shard. Both programs print it identically. The number after `assignments` counts placements. The next twelve numbers count paths after the nine standard periods and after up to three extensions. At $B=47$, $100$ and $200$ both programs also agree with unoptimized versions, made by minimal edits to the two programs of CHANGING_SIEVE.

They share the mathematical argument, so matching counts are not independent review. Run from the repository root with C++17:

~~~sh
for src in four_changes audit_four_changes
do
  g++ -std=c++17 -O3 "$src.cpp" -o "/tmp/$src" || exit 1
  for s in 0 1; do "/tmp/$src" 1000 $s 2 || exit 1; done > "/tmp/$src.log"
  diff -u four_changes.log "/tmp/$src.log" || exit 1
done
~~~

The primary program takes about half an hour of processor time and the audit about forty minutes, on one core of the machine used. The optional arguments `q r s` after the shard numbers select a single set, for example `1000 0 1 5 137 647`.

## 5. Limits

* Four changing primes with one prime above 1000 remain open. So do five or more primes beyond the ranges of CHANGING_SIEVE (five primes up to 23, six or seven up to 17) and of [PRODUCT_CHANGES.md](PRODUCT_CHANGES.md) (product up to $10^6$).
* Nothing here shows that a fixed list of periods disposes of every set. Larger primes have larger $p-1$, and the extension rule only covers factors up to 23.
* Case (a) inherits the review status of PR 39 and of the smaller-start computation.

Claude (Anthropic) derived, programmed and checked this note with automated tests only. It has not had human review, and no priority claim is made.
