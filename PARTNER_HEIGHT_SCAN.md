# Verification of erdos850-criterion and a larger-start bound y > 10^12

Mateo Cebrian Fraile · 22 December 2026 · Computer-assisted partial result

This note checks and extends J. Alejandro Arana's repository [aranaalejandro/erdos850-criterion](https://github.com/aranaalejandro/erdos850-criterion) (commit `c134372`, MIT licence). In that work $R(n)=\operatorname{rad}(n(n+1)(n+2))$.

## 1. The reduction (Arana, criterion (2))

Let $x<y$ satisfy $\operatorname{rad}(x+i)=\operatorname{rad}(y+i)$ for $i=0,1,2$. Every prime of $y+i$ divides $x+i$, so it divides $y-x$. Hence $R(y)\mid y-x$, and

$$R(y)=R(x)\le y-x<y .$$

So if $R(n)\ge n$ for all $n\le Y$, every solution has $y>Y$. This bounds the **larger** start. All earlier bounds in this project ($x>\dots$) bound the **smaller** start and leave $y$ free, so the two kinds of bound complement each other. Arana attributes the reduction to an earlier report of his. We checked the one-line proof above.

## 2. What we verified in Arana's repository

* `checks/850_scan.py --self-test` (with `CC=gcc`): the control run exits 0, the planted violation exits 10, and the Python cross-check passes.
* `checks/850_criterion.py --limit 200000 --density`: `RESULT OK`. Minimum of $R(n)/n$ for $n\ge3$ is $3.75$ at $n=8$.
* Proofs checked by hand: Lemma 1 (corrected, with $g_i$), Lemma B ($R(2u)=\operatorname{rad}(u)\operatorname{rad}(u+1)\operatorname{rad}(2u+1)$), Theorem 2 for $n$ odd and $n\equiv2,4\pmod 8$, and the density $(11/16)\prod_{p>2}(1-3/p^4)$. We found no errors. We did not re-derive Proposition 3, the $O(X^{2/3})$ count of exceptions.
* His reported scan through $10^{10}$ was reproduced by a **different** method (section 3): the same list $\{2,8,48\}$ of $n$ with $R(n)<6n$, and no $n$ with $R(n)<n$. We did not rerun his own 10^10 binary.
* We **close his open gap H1**. If $n,n+1,n+2$ are fourth-power-free then $R(n)>n$ for **every** residue of $n$. See [FOURTH_POWER_FREE_THEOREM.md](FOURTH_POWER_FREE_THEOREM.md).

## 3. Independent scan to $10^{12}$

`radical_ratio_scan.cpp` does not compute radicals in the main loop. For each integer $m$ it accumulates

$$w(m)=\log\frac{m}{\operatorname{rad}(m)}=\sum_{p^k\mid m,\;k\ge2}\log p$$

with a segmented sieve over the prime powers $p^k$, $k\ge2$, $p\le\sqrt{X+2}$. Then

$$\log\frac{R(n)}{n}=\log\big((n+1)(n+2)\big)-w(n)-w(n+1)-w(n+2)-[2\mid n]\log2 .$$

Here the $\log 2$ term corrects for the shared factor 2 of $n$ and $n+2$. Any $n$ whose estimate is below $\log C+10^{-3}$ is flagged and decided exactly: its radicals are computed by trial division and compared in 128-bit integers. The single-precision accumulation error is below $2.5\cdot10^{-4}$: each of the three accumulators takes at most about 40 additions, with partial sums below 28 and relative rounding $6\cdot10^{-8}$ per step. That is safely inside the margin; the exact sample audit can only cause a false abort, never a false pass. The program also recomputes the estimate exactly at about 10,000 evenly spaced unflagged $n$ and aborts on any deviation above $10^{-4}$.

| $X$ | $C$ | flagged | $n$ with $R(n)<Cn$ | $R(n)<n$ | time (4 cores) |
| ---: | ---: | ---: | --- | ---: | ---: |
| $10^{10}$ | 6 | 5 | 2, 8, 48 | 0 | 48 s |
| $10^{12}$ | 20 | 14 | 1, 2, 3, 4, 6, 7, 8, 14, 16, 24, 25, 48, 80, 242 | **0** | 80 min |

Logs: [radical_ratio_1e10.log](radical_ratio_1e10.log), [radical_ratio_1e12.log](radical_ratio_1e12.log).

**Theorem.** $R(n)\ge n$ for every $1\le n\le10^{12}$. Indeed $R(n)\ge20n$ for every $243\le n\le10^{12}$. Consequently every solution of #850 has

$$y>10^{12}.$$

Moreover, if $x\le10^{12}$ then $y\ge x+R(x)\ge21x$, because $x>242$ by the smaller-start theorem.

## 4. Combined state for a putative solution $x<y$

* $x>100{,}000{,}000$, with no bound on $y$ ([README](README.md); interval runs through 100M).
* $y>10^{12}$ (this note), and $y-x\ge R(x)$.
* $D(x),D(y)>10^8$ ([QUARTIC_100M.md](QUARTIC_100M.md)). This also gives $y-x\ge R(y)\ge D(y)>10^8$.
* Some $y+i$ is divisible by the fourth power of a prime ([FOURTH_POWER_FREE_THEOREM.md](FOURTH_POWER_FREE_THEOREM.md)).

Arana cites a bound $y<1.4\cdot10^{12}$ derived from Hercher's classification of two-term pairs (arXiv:2506.01099). Neither he nor we re-derived it, so we do not use it.

## 5. Credit and scope

The reduction, the exact criterion and the scan to $10^{10}$ are Arana's. The independent sieve, its extension to $10^{12}$ and the proof closing H1 are new in this project. None of this is externally reviewed, and the general problem remains open.
