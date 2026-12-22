# Global squarefree-product obstruction for Erdős problem 850

Mateo Cebrian Fraile · 22 December 2026 · Computer-assisted partial results

**Theorem.** Let $1\le x<y$ be integers with $\operatorname{rad}(x+i)=\operatorname{rad}(y+i)$ for $i=0,1,2$. Define $D(t)=\operatorname{sf}(t(t+1)(t+2))$, where $\operatorname{sf}(m)$ is the product of primes occurring to odd exponent in $m$. Then

$$D(x)>5,000,000,\qquad D(y)>5,000,000.$$

Moreover these are distinct composite squarefree congruent numbers. The proof does not impose **any** upper bound on either $x$ or $y$, and does not rely on the previous smaller-start theorem through 13 million. As a further consequence of the new filter and a new one-million-start run, $x>14,000,000$.

This supplement develops the residual patterns exposed by [MULTI_LINKED_SIEVE.md](MULTI_LINKED_SIEVE.md), building on Luis Cebrian Fraile's [exact-residue and linked-exponent contributions](https://github.com/mateocebrian2-afk/erdos-850-research/tree/ae0dcc1b21991c919981b4e6f5fea8bfddb9a168). Its main arithmetic input is Michael A. Bennett, [Lucas' square pyramid problem revisited](https://www.math.ubc.ca/~bennett/paper21.pdf), Acta Arithmetica 105 (2002), 341–347, Theorem 2.2, Corollary 2.3 and Proposition 3.1. The quartic method itself is classical (including the earlier results of Cohn and Bennett–Walsh cited there). No priority claim is made for this method or the underlying elliptic-curve classification. The application-specific result is the exclusion of every enumerated anchor from an equal-radical triple pair.

## 1. Complete enumeration by the squarefree product

For any positive integer $t$, write

$$t+1=b u^2,\qquad t(t+2)=d v^2,$$

with $b,d$ positive squarefree and $u,v>0$. Because the middle coordinate is coprime to the other two, $\gcd(b,d)=1$ and $D(t)=bd$. The endpoint product lies strictly between $t^2$ and $(t+1)^2$, hence $d>1$. Consequently

$$b^2 u^4-dv^2=1.$$

This is the Pell-quartic reduction for the congruent-number curve $V^2=Z^3-D(t)^2 Z$, with $(Z,V)=(D(t)(t+1),D(t)^2uv)$.

Let $T+U\sqrt d$ be the fundamental positive integral solution to $T^2-dU^2=1$, and write

$$T_k+U_k\sqrt d=(T+U\sqrt d)^k.$$

Bennett's Theorem 2.2 bounds the possible first components of a positive quartic solution: when $b=1$ the first component is $T_1$ or $T_2$; when $b>1$ it is $T_{\alpha(b)}$, with $\alpha(b)$ the first positive index such that $b\mid T_{\alpha(b)}$. If no such index exists, there is no solution. The exceptional two-solution case $(b,d)=(1,1785)$ is included: the two square first components are 169 and 57121, precisely $T_1,T_2$. We use the theorem as a published input, not a heuristic bound on Pell indices.

For any finite $N$, enumerate every coprime squarefree pair $b,d$ with $bd\le N$ and $d>1$. Compute the fundamental unit by continued fractions and the above one or two possible first components $X$. If and only if $X/b$ is a positive integer square, retain $t=X-1$. Indeed the corresponding Pell coordinate gives $t(t+1)(t+2)=bd(uv)^2$. Conversely every positive $t$ with $D(t)\le N$ occurs by the reduction and Theorem 2.2. The loop bound concerns $bd$, not $t$ or the Pell coordinate's size.

## 2. Computing the first admissible Pell index

Let $p$ be an odd prime dividing $b$; then $p\nmid d$. Work in $\mathbf F_p[s]/(s^2-d)$ with the norm-one element $\epsilon=T+Us$. Since conjugation inverts $\epsilon$,

$$T_k\equiv0\pmod p\quad\Longleftrightarrow\quad (\epsilon^2)^k=-1.$$

The order $h$ of $\epsilon^2$ divides $p-(d/p)$, where the parenthesized expression is the Legendre symbol: in the split case the norm-one group is isomorphic to $\mathbf F_p^\times$, and in the nonsplit case it is the kernel of the norm from $\mathbf F_{p^2}^\times$. The implementation checks the multiple and strips prime factors until the exact order is obtained. If $h$ is odd, or the element to power $h/2$ is not $-1$, no such index exists. Otherwise $r_p=h/2$, and the admissible indices are exactly $k\equiv r_p\pmod{2r_p}$.

For $p=2$ and odd $d$, the Pell norm implies $T,U$ have opposite parity. If $T$ is even then $T_k$ is even exactly at odd $k$; otherwise $T_k$ is always odd. Thus the admissible indices are the odd multiples of $r_2=1$, or none.

Because $b$ is squarefree, its admissible index must be an odd multiple of each $r_p$. This is possible exactly when all ranks exist and have equal 2-adic valuation. In that case the least positive index is their least common multiple: each quotient is odd. This proves the index calculation in quartic_squarefree.py.

For efficiency, before calculating the full integer $T_{\alpha(b)}$ for $b>1$, compute it modulo $bM$, with $M$ the product of the fixed test moduli in the source. Its least residue is divisible by $b$; after exact division the residue of $T_{\alpha(b)}/b$ is known modulo $M$. A nonsquare at any tested modulus rules out that candidate. Every remaining test constructs the full integer and uses an exact integer square root. No iteration or height budget is used in this enumeration.

## 3. Exclude every anchor in both directions

The output points are records $(D,t,b)$. For every recorded $t$, factor all three coordinates by exact trial division. Apply the earlier [singleton-support exclusion and Størmer parity and Pell reduction](SMALLER_START_BOUND.md), but regard $t$ as an arbitrary anchor, not necessarily the smaller start. Singleton supports exclude a collision after ordering the two starts. Otherwise let $z$ denote a distinct potential partner, in either direction.

The quotient squareclasses $w_i=\operatorname{sf}((t+i)(z+i))$ must be pairwise distinct by Størmer uniqueness for each pair of supports. The congruence at an odd prime $q$ of another coordinate, $(t+i)(z+i)\equiv(i-j)^2\pmod q$, and the local square-residue tests are both symmetric necessary conditions. Enumerate the subset parity kernels exactly using the factorized support of $t$. For any surviving $F_i=\operatorname{sf}(z+i)$, the earlier Pell test computes a necessary unique fundamental Pell solution for the target pair's prescribed radical and squarefree part; it rejects only a proved prime support or modular inconsistency. It never uses an assumed order or upper bound for $z$.

The driver quartic_anchor_check.py separately counts all anchors and all surviving parity triples, and refuses success on a Pell budget exit. Thus the result applies to **both** starts of any solution. It does not depend on the previously checked interval up to 13 million.

## 4. Computation and checks

| Maximum $D$ | Distinct realized $D$ | Positive starts | Greatest start |
| ---: | ---: | ---: | ---: |
| 100,000 | 281 | 294 | 9,841,094 |
| 1,000,000 | 671 | 688 | 2,239,277,040 |
| 5,000,000 | 1,221 | 1,238 | 2,239,277,040 |

Bennett's paper reports 280 realized parameters through 100,000; [OEIS A335785](https://oeis.org/A335785) records the correction to 281 with his agreement, and lists 671 values (matching the one-million count). The eleven multiple-solution parameters through 100,000 agree exactly with Bennett's list and multiplicities. These are comparison controls, not assumptions of the proof.

The five-million run comprises 3,039,632 squarefree endpoint parameters $d>1$, 6,079,264 tests for $b=1$, and 20,268,942 coprime squarefree pairs $b>1,d>1$. Of the latter, 16,905,117 have no rank, 3,362,480 fail a modular square test, and 1,345 require the exact square test (250 fail). The final exact records contain 1,238 starts without duplicates.

| Decisive exclusion of anchors | Count |
| --- | ---: |
| Empty or singleton prime support | 499 |
| No parity candidate | 701 |
| All parity candidates excluded by Pell | 38 |
| Unresolved | 0 |

All 50 surviving parity candidates at these 38 anchors are rejected (10 by a prime outside the support, 39 by the modular rank screen, one by a square pair). Ten starts exceed 13 million; the largest is 2,239,277,040, and none is omitted. In particular at $t=128961799$ two parity candidates remain. For $F=(6871,146,1)$ the pair (1,2) has squarefree radicand 146 and fundamental unit (145,12). Direct modular iteration gives rank indices 1,2,5,17,22 for the primes dividing the squarefree coefficient's lift, with least common multiple 1870. The forced partner is 135 modulo 137 instead of 0. For $F=(6871,803,1)$ the pair (1,2) has radicand 803 and fundamental unit (7226,255); 17 divides the second component but is outside the required pair support.

## 5. Further global corollaries and the thirteen patterns

By Bennett's Proposition 3.1, $D(t)$ is a congruent number. His Corollary 2.3 implies the only prime squarefree products are 5 and 29. Both fall in the excluded range, so no $D(t)$ of a solution pair is prime. Finally, if $D(x)=D(y)$ then $w_0w_1w_2$ is a square. Any odd prime lies in at most one $w_i$, and the middle support is disjoint from both endpoints; the only shared prime can be 2 between the endpoints. Hence $w_1=1$ and $w_0=w_2\in\{1,2\}$, contradicting pairwise distinction by Størmer. Thus the two parameters are different.

The 13 residual squarefree triples from the controlled sample (43 instances) are now classified without a start-height bound: each has exactly one positive start. The respective unique starts are 8, 7, 48, 6, 3, 24, 5, 22, 9, 134, 49, 30 and 4 in the order of multi_survivors.log. For the few $D$ admitting more than one start, their individual squarefree triples differ; quartic_control.py checks this explicitly. Thus none of those 43 candidates could be a valid partner. This transforms the previous empirical observation into an exact classification of the thirteen patterns. It is not a classification of all surviving patterns outside the sample.

## 6. An additional million starts, with no final Pell tests

For a parity candidate $F=(F_0,F_1,F_2)$ of the partner, its squarefree product is $F_0F_1F_2/\gcd(F_0,F_2)^2$. Consequently all candidates with this value at most five million may be rejected using the theorem just proved. In extend_quartic_bound.py apply this filter just after the baseline parity generator of extend_multi_bound.py, then run all other previous tests unchanged.

On the exact interval 13,000,001–14,000,000 there are 121,898 baseline candidates. The new quartic filter excludes 12,486 of them and completely clears 2,161 starts. The exact support-residue sieve leaves 32,287 candidates; single-prime coupling leaves 3,087; simultaneous coupling excludes **every one** of those. No final Pell test is needed and no budget is exhausted. This interval extends the [prior smaller-start theorem through 13M](MULTI_LINKED_SIEVE.md) to 14M, with no partner height cutoff. The squarefree-product theorem itself does not rely on either smaller-start bound.

### Reproduction and adversarial audit

Run in the repository root with Python 3.10+ and assertions enabled, on Linux with multiprocessing fork. Recorded Python 3.12.16; standard library only.

~~~sh
python3 quartic_squarefree.py --max-D 100000 > rerun100k.log
diff -u quartic_100k.log rerun100k.log
python3 quartic_squarefree.py --max-D 1000000 --block-size 20000 > rerun1m.log
diff -u quartic_1m.log rerun1m.log
python3 quartic_squarefree.py --max-D 5000000 --block-size 100000 > rerun5m.log
diff -u quartic_5m.log rerun5m.log
python3 quartic_anchor_check.py quartic_5m.log > anchors.log
diff -u quartic_anchor_5m.log anchors.log
python3 quartic_control.py
python3 quartic_audit.py
python3 extend_quartic_bound.py > extension.log
diff -u quartic_extension.log extension.log
~~~

Controls compare 5,351 prime ranks with direct modular-period traversal, 3,388 combined ranks with direct period intersections, and all starts through one million against the one-million-parameter enumeration (674 records). The independent adversarial AI reviewer verified the exact statement of Bennett's theorem, arithmetic coverage for all 50 blocks, identity of the 100k and 1M sublists, regenerated the five-million anchor log byte-for-byte, and checked all parity candidates by direct subset enumeration rather than a binary kernel. The independent enumeration of the two remaining candidates at the anchor above also checked the modular rank and excluded prime. The reviewer verified the new filter and all 10 blocks of the smaller-start extension. Full parameter and interval sweeps were not independently rerun. Human independent verification and priority assessment remain pending. The unrestricted problem is still open.
