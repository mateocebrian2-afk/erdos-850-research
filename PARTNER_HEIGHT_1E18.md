# No Erdős #850 pair with larger start below 4·10¹⁸

27 December 2026 · Erdős #850 · Computer-assisted result

Write $R(n)=\operatorname{rad}(n(n+1)(n+2))$.

**Theorem.** $R(n)\ge n$ for every integer $1\le n\le4\cdot10^{18}$. Consequently every pair $x<y$ with $\operatorname{rad}(x+i)=\operatorname{rad}(y+i)$ for $i=0,1,2$ has
$$
y>4\cdot10^{18}.
$$

The previous bounds on the larger start were $y>2\cdot10^{12}$ in this repository ([PARTNER_HEIGHT_SCAN.md](PARTNER_HEIGHT_SCAN.md) and the eighteenth result of [RESEARCH.md](RESEARCH.md)) and $y>5.88\cdot10^{12}$ by [Chowdhury](RELATED_WORK.md). The bound on the smaller start, $x>1.4\cdot10^8$ for every partner, is a different kind of statement and is unchanged. The problem remains open: the effective upper bound $y+1<2^{2^{2^{102}+1}}$ of [EFFECTIVE_FINITENESS.md](EFFECTIVE_FINITENESS.md) is far beyond any computation.

## 1. Reduction

For a pair $x<y$, every prime of $y+i$ divides $x+i$ and hence $y-x$. So $R(y)\mid y-x$ and $R(y)\le y-x<y$ ([PARTNER_HEIGHT_SCAN.md](PARTNER_HEIGHT_SCAN.md), Section 1). The theorem therefore gives $y>4\cdot10^{18}$.

In abc terms, $n$ with $R(n)<n$ would give the triple $(n(n+2),1,(n+1)^2)$ with quality $2\log(n+1)/\log R(n)>2$. No abc triple of quality above 2 is known.

## 2. Only very powerful numbers need to be examined

**Lemma.** Let $C\ge1$. If $R(n)<Cn$, some $m\in\{n,n+1,n+2\}$ satisfies
$$
\operatorname{rad}(m)^3<2Cm. \tag{1}
$$

*Proof.* Among $n,n+1,n+2$ only $n$ and $n+2$ can share a prime, and only the prime 2. So $\operatorname{rad}(n)\operatorname{rad}(n+1)\operatorname{rad}(n+2)=gR(n)$ with $g=2$ for even $n$ and $g=1$ for odd $n$. The smallest of the three radicals, $r=\operatorname{rad}(m)$, satisfies $r^3\le gR(n)<2Cn\le2Cm$. ∎

Write $m=ru$ with $r=\operatorname{rad}(m)$. Then $u$ is a positive integer with $\operatorname{rad}(u)\mid r$, and (1) becomes $r^2<2Cu$. Every $m$ has exactly one such representation. Hence the set of $m\le X+2$ satisfying (1) is
$$
\{ru:\ r\text{ squarefree},\ r^3<2C(X+2),\ \operatorname{rad}(u)\mid r,\ r^2<2Cu,\ ru\le X+2\}.
$$
These numbers are close to cubes on average, and there are few of them. For $C=1$ there are 582,972 below $10^{12}$, 221,160,926 below $10^{18}$ and a further 174,906,281 between $10^{18}$ and $4\cdot10^{18}$.

## 3. The computation

[radical-enumeration/radical_enum.c](radical-enumeration/radical_enum.c) does the following.

1. It lists every squarefree $r\le r_{\max}$, where $r_{\max}$ is the largest integer with $r^3<2C(X+2)$, by depth-first search over primes.
2. For each $r$ it lists every $u\le(X+2)/r$ built from the primes of $r$, and keeps those with $r^2<2Cu$.
3. For each resulting $m$ and each $n\in\{m-2,m-1,m\}$ with $1\le n\le X$, it decides $R(n)<Cn$ exactly. The radicals of the other two members are found by complete factorisation. It uses trial division by the primes below 1000, then the strong probable-prime test to the first twelve prime bases, which is deterministic below $3.18\cdot10^{23}$ ([Sorenson and Webster](https://arxiv.org/abs/1509.00864)). Composite cofactors are split by Pollard–Brent in Montgomery form. A cofactor below $1009^2$ with no prime factor below 1000 is prime.
4. A second factor is computed only if the radicals found so far still allow $R(n)<Cn$. All comparisons use 128-bit integers.
5. A hit is reported only from the smallest member of $\{n,n+1,n+2\}$ satisfying (1), so each $n$ is reported once.

Before it starts, the program checks its factorisation against trial division for every integer up to 200,000, and on five large test values. Optional arguments split the squarefree radicals between processes by their position in the search order. A further argument $X_{\rm lo}$ restricts the test to starts $X_{\rm lo}<n\le X$; candidates $m\le X_{\rm lo}$ are skipped, since $n\le m$. The run to $10^{18}$ and the run on $(10^{18},4\cdot10^{18}]$ together cover every $n\le4\cdot10^{18}$. In each run the two parts together processed exactly the radicals and candidates that [count_candidates.c](radical-enumeration/count_candidates.c) finds for the whole set without factoring anything: 765,925 and 221,160,926 for the first, and 1,215,877 and 174,906,281 for the second ([log](radical-enumeration/count_candidates.log)). The first run's logs were made before the $X_{\rm lo}$ option and an overflow guard were added. Neither change affects the computation for these parameters; only the header line differs.

| $X$ | $C$ | squarefree $r$ | candidates $m$ | starts $n$ | factorisations | hits | time |
| ---: | ---: | ---: | ---: | ---: | ---: | --- | ---: |
| $10^{12}$ | 20 | 20,793 | 1,471,152 | 4,413,453 | 2,986,114 | the 14 known values | 6.5 s |
| $10^{12}$ | 1 | 7,657 | 582,972 | 1,748,914 | 1,169,027 | none | 2.6 s |
| $10^{14}$ | 1 | 35,550 | 4,347,189 | 13,041,565 | 8,701,440 | none | 29 s |
| $10^{18}$ | 1 | 765,925 | 221,160,926 | 663,482,776 | 442,354,305 | **none** | 41.5 min |
| $(10^{18},4\cdot10^{18}]$ | 1 | 1,215,877 | 174,906,281 | 524,718,843 | 349,820,312 | **none** | 55.2 min |

Times are for one core, except the last two rows, which ran on two cores, one part each. Between $10^{14}$ and $10^{18}$ the number of candidates grew like $X^{0.43}$ and the computing time like $X^{0.56}$. A full sieve grows like $X$: the earlier one took 80 minutes on four cores for $10^{12}$.

Logs: [part 0](radical-enumeration/height_1e18_part0.log) and [part 1](radical-enumeration/height_1e18_part1.log) of the run to $10^{18}$; [part 0](radical-enumeration/height_1e18_4e18_part0.log) and [part 1](radical-enumeration/height_1e18_4e18_part1.log) of the run on $(10^{18},4\cdot10^{18}]$; [C=20 regression](radical-enumeration/regression_c20_1e12.log).

## 4. Checks

* **Against an independent method.** With $C=20$ and $X=10^{12}$ the program finds exactly $n=1,2,3,4,6,7,8,14,16,24,25,48,80,242$. That is the list in [radical_ratio_1e12.log](radical_ratio_1e12.log), which a segmented sieve over all $n\le10^{12}$ produced with different code.
* **Against brute force.** [brute_check.py](radical-enumeration/brute_check.py) computes every radical up to $X+2$ with a sieve. For $X=10^6$, $C=20$ it gives the same 2,723 candidates and the same 14 values.
* **Against a second implementation.** [indep_enum.py](radical-enumeration/indep_enum.py) shares no code with the C program. It builds the candidates prime by prime with all exponents at once and factors with SymPy. It gives identical counts of candidates and starts, and identical hits with their radicals, for $X=10^{10}$, $C=20$ and for $X=10^{12}$, $C=1$ ([log](radical-enumeration/crosscheck.log)).

To reproduce:

~~~sh
cd radical-enumeration
gcc -O3 -march=native -o radical_enum radical_enum.c
./radical_enum 1000000000000000000 1 2 0 > p0.log & ./radical_enum 1000000000000000000 1 2 1 > p1.log & wait
diff <(tail -n +2 height_1e18_part0.log) <(tail -n +2 p0.log)
diff <(tail -n +2 height_1e18_part1.log) <(tail -n +2 p1.log)
./radical_enum 4000000000000000000 1 2 0 1000000000000000000 > q0.log & ./radical_enum 4000000000000000000 1 2 1 1000000000000000000 > q1.log & wait
diff height_1e18_4e18_part0.log q0.log && diff height_1e18_4e18_part1.log q1.log
python3 indep_enum.py 1000000000000 1
python3 brute_check.py 1000000 20
~~~

## 5. Scope

* The method needs nothing about #850 beyond Section 1, and it bounds only the larger start.
* The program is limited to $X\le4\cdot10^{18}$ by its 64-bit Montgomery arithmetic, and that limit is now reached. By the observed growth, $10^{20}$ would take about 15 core-hours at the same speed; it needs 128-bit arithmetic, which is slower.
* No computation of this kind can approach the effective bound. To finish #850 this way, one would need an explicit abc constant $K$ with $c\le K\operatorname{rad}(abc)^{3/2}$ and $K\le2\cdot10^9$, against the tower constants proved so far. See [EFFECTIVE_FINITENESS.md](EFFECTIVE_FINITENESS.md), Section 5, item 4, with $4\cdot10^{18}$ in place of $2\cdot10^{12}$.

Claude (Anthropic, Claude Opus 5.5) developed this argument and ran the computations under Mateo Cebrián Fraile's direction. Independent human review is pending.
