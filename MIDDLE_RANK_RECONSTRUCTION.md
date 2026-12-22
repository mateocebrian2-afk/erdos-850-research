# Synchronized Pell ranks and exact central reconstruction for Erdős problem 850

Mateo Cebrian Fraile · 22 December 2026 · Analytic criteria and computer-assisted partial result

Let $t>0$, $d=\operatorname{sf}(t(t+2))>1$, and $R=\operatorname{rad}(t+1)$. Write $T_j+U_j\sqrt d=(T_1+U_1\sqrt d)^j$ for the positive powers of the fundamental integral Pell unit. We derive an explicit index and valuation signature, giving an exact decision procedure for the whole fibre of $(d,R)$ **without any height cutoff**. A hypothetical solution of #850 must additionally synchronize this index with the endpoint Størmer index. Combining the new filter with the preceding sieves gives **$x>16,000,000$** for the full three-coordinate problem, still with no bound on $y$.

The injectivity of $(d,R)$ was already obtained by our earlier Pell squareclass noninclusion result (see RESEARCH.md, sixth result), which credits classical primitive-divisor and Pell arguments. We do not claim new injectivity or priority for Lucas valuation identities. The application here is the explicit first-component rank signature, its synchronization with the endpoint rank, exact reconstruction from valuations (not from the gigantic full Pell power), and the controlled computational extension. This also continues [Bennett's quartic reduction](QUARTIC_SQUAREFREE_BOUND.md) and Luis Cebrian Fraile's preceding [support-residue and linked-exponent contributions](https://github.com/mateocebrian2-afk/erdos-850-research/tree/ae0dcc1b21991c919981b4e6f5fea8bfddb9a168).

## 1. Least middle index

For any prime $p\mid R$, let $r_p$ be the first positive index such that $p\mid T_{r_p}$. For an odd $p\nmid d$, in $\mathbf F_p[s]/(s^2-d)$ the norm-one element $\epsilon=T_1+U_1s$ satisfies

$$T_j\equiv0\pmod p\iff(\epsilon^2)^j=-1.$$

If solvable, the order $h$ of $\epsilon^2$ is even, $r_p=h/2$, and the solution indices are exactly the odd multiples of $r_p$. If unsolvable, no genuine point with that central support exists. Since $p\mid T_j$ implies $dU_j^2\equiv-1\pmod p$, such primes cannot divide $d$. For $p=2$, $T_j$ is even exactly at odd $j$ if $T_1$ is even, and never otherwise. Hence $r_2=1$ in the first case.

It follows that there is an index with $R\mid T_j$ precisely when every rank exists and their 2-adic valuations coincide. In that case the least such index is

$$r=\alpha_d(R)=\operatorname{lcm}_{p\mid R}r_p,$$

and all indices with $R\mid T_j$ are the odd multiples of $r$.

**Lemma (exact valuation lifting).** If $p\mid T_a$ and $m$ is positive odd, then $v_p(T_{am})=v_p(T_a)+v_p(m)$. Expand

$$T_{am}=\sum_{j\text{ odd}}\binom mj T_a^j(dU_a^2)^{(m-j)/2}.$$

Here $p\nmid dU_a^2$ by the Pell norm and $e=v_p(T_a)\ge1$. The term $j=1$ has valuation $v_p(m)+e$. For $j\ge3$, use $j\binom mj=m\binom{m-1}{j-1}$, so the valuation is at least $v_p(m)+je-v_p(j)>v_p(m)+e$. The strict inequality follows from $v_p(j)<j-1$ for odd $j\ge3$. This works at $p=2$ as well. This is a case of classical Lucas-sequence lifting, compare C. Sanna, [The p-adic valuation of Lucas sequences](https://fq.math.ca/Papers1/54-2/Sanna02242016.pdf), Fibonacci Quarterly 54 (2016).

Suppose now that $T_k=t+1$ and $R=\operatorname{rad}(T_k)$. Since $R\mid T_k$, $k=rm$ with odd $m$. By the binomial formula $T_r\mid T_{rm}$, so $R\mid T_r$ and $\operatorname{rad}(T_r)=R$. The lifting formula implies $T_k/T_r\mid m$ (all its prime factors are in $R$). But for $m\ge3$, the positive binomial expansion gives $T_k/T_r\ge T_r^{m-1}\ge2^{m-1}>m$. Contradiction. Thus

$$\boxed{k=\alpha_d(R).}$$

This is an elementary reformulation of the earlier middle noninclusion argument. It does not depend on Bennett. Uniqueness for $(d,R)$ follows at once.

## 2. Synchronization and predicted squareclasses

Put $P=\operatorname{rad}(t(t+2))$ and $C=P/d$. The earlier [endpoint Størmer reduction](SMALLER_START_BOUND.md) implies $k$ equals the least positive index with $C\mid U_k$. For $p\mid C$, let $\lambda_d(p)$ be the order of $\epsilon^2$ modulo $p$ for odd $p$, or 1 or 2 as in the earlier verifier for $p=2$. This gives the synchronization identity

$$\boxed{\operatorname{lcm}_{p\mid R} r_p=\operatorname{lcm}_{p\mid C}\lambda_d(p).}$$

The empty endpoint lcm is 1. Moreover all central prime exponents are determined by the common index:

$$e_p=v_p(T_{r_p})+v_p(k/r_p),\qquad b=\operatorname{sf}(t+1)=\prod_{p\mid R,\ e_p\text{ odd}}p.$$

Thus a candidate parity of the middle coordinate must be exactly the predicted one. Compute the valuations by modular powers at $p,p^2,\ldots$ until the first nonzero residue; this needs no full power $T_{r_p}$. This process terminates since the integer is positive. Separately, M. A. Bennett, [Lucas' square pyramid problem revisited](https://www.math.ubc.ca/~bennett/paper21.pdf), Theorem 2.2, adds a useful exclusion: if $b>1$, $k=\alpha_d(b)$, so the primes of odd central valuation must cover every maximal prime-power factor of $k$ in the middle rank lcm. If $b=1$, then $k\in\{1,2\}$, including the exception $(b,d)=(1,1785)$.

There is also a parameter-only bound for the index. For odd $q\mid R$, $(d/q)=(-1/q)$ by $dU_k^2\equiv-1\pmod q$. The norm-one group has order $q-(-1/q)$, so the order of $\epsilon^2$ divides half that order. Therefore $r_q\mid(q-(-1/q))/4$. With the empty lcm convention,

$$k\mid L(R):=\operatorname{lcm}_{\substack{q\mid R\\q\text{ odd}}}\left(\frac{q-(-1/q)}{4}\right).$$

For odd $p\mid C$, $\lambda_d(p)\mid(p-(d/p))/2$ by the same norm-one group argument, giving a second bound from the endpoints. In particular $r_p<p$ for odd central primes and $r_2=1$, so $e_p=v_p(T_{r_p})+v_p(k)$. The largest central prime cannot divide $L(R)$, hence its exponent is exactly its base rank valuation. More generally, if $\gcd(R,L(R))=1$, two distinct starts with common $R$ must differ in at least one base rank valuation (thus at least one is at least 2). These are necessary restrictions, not a proof of global impossibility.

## 3. Canonical endpoint classes and exact reconstruction

For the parity of the index, write $T=T_1$. For odd $k=2m+1$ the Chebyshev identities give

$$
T_{2m+1}-1=(T-1)(C_m+C_{m-1})^2,\quad
T_{2m+1}+1=(T+1)(C_m-C_{m-1})^2,
$$

where $C_{-1}=0,C_0=1,C_m=2TC_{m-1}-C_{m-2}$. These identities follow by expressing $C_m=(\epsilon^{m+1}-\epsilon^{-(m+1)})/(\epsilon-\epsilon^{-1})$ and squaring the resulting half-power expressions. At even $k=2m$, the double-angle formulas give $T_{2m}-1=2d U_m^2$ and $T_{2m}+1=2T_m^2$. Thus for a fixed $d$ the endpoint squarefree pair belongs to just the canonical odd-index pair $(\operatorname{sf}(T-1),\operatorname{sf}(T+1))$ or the even pair $(\operatorname{sf}(2d),2)$. In fact $\operatorname{sf}(T_k+1)=2$ iff $k$ is even: if $T+1=2a^2$ then $a^2-1=d(U_1/(2a))^2$, hence $U_1/(2a)$ is an integer (since $d$ is squarefree), and $1<a<T$, contradicting fundamental minimality.

**Exact fibre decision.** Given any squarefree $d>1$ and any finite nonempty prime set defining $R$, calculate the ranks and their common index as above. If they do not exist or are incompatible, the fibre is empty. Otherwise reconstruct only the central smooth part:

$$M=\prod_{p\mid R}p^{v_p(T_{r_p})+v_p(k/r_p)},\qquad z=M-1.$$

Every possible $t$ in the fibre must equal $z$, with no remaining possible larger value. Test $d\mid z(z+2)$ and whether $z(z+2)/d$ is an exact integer square. If so $z$ is indeed the unique member of the fibre; if not, the fibre is empty. These equivalences do not require Bennett or Størmer. The unbudgeted algorithm terminates by Pell continued fractions, finite local orders, and positive-integer valuations. No full $T_k$ is constructed in the reconstruction. A finite fundamental-unit budget is allowed for efficiency, but an exhausted budget gives an undecided result, never a rejection.

For the #850 candidate test, take $d=\operatorname{sf}(F_0F_2)$, where $F_i$ are partner squarefree candidates, and $R$ the prescribed middle radical. After the preceding rank and parity screens, reconstruct the only possible $z$. If $z=x$ there is no distinct partner. Otherwise check the exact supports and squarefree parts by division by the known support primes; an actual match would be reported as a counterexample, not discarded.

## 4. Controlled comparisons and strict witnesses

The first 100,000-start comparison retains the earlier baseline candidates and sieve stages exactly; the middle-rank screen uses 1,500 continued-fraction steps per fundamental unit. It rejects 7,793 of 7,815 baseline candidates, leaving 22 budgets (no accepted candidate); 2,381 of 2,385 exact-support survivors, leaving four budgets; and all 213 singly linked and 43 simultaneously linked candidates. This comparison intentionally omits the prior $D>5M$ cutoff. The canonical endpoint class screen alone excludes 1,904 of the same baseline candidates, plus 25 square pairs, leaving 5,864 possible and 22 budgets.

Strict witness relative to the old **endpoint-only** modular screen: $x=2649$, supports $((3,883),(2,5,53),(11,241))$, $F=(1,10,11)$. Here $d=11$, fundamental unit $(10,3)$. The middle ranks are $(1,1,13)$, their lcm 13; $b=10$ selects only ranks 1 and 1, contradicting Bennett. The old endpoint ranks at 3,883,241 are 1,221,121, lcm 26741; its tested modular support conditions pass. Thus the new rank restriction is strict against that screen, though this example is also covered by the preceding $D\le5M$ theorem. This is not a claim that the full earlier method failed.

A farther witness **outside the prior cutoff** is $x=14506960$, $S=((2,5,13,29,37),(7,2072423),(2,3,2417827))$, $F=(27898,14506961,2)$. It gives $d=13949$ and total squarefree product $202357598989$. Its fundamental unit is $(511814700398534614079049,4333524122974165117660)$. Both index calculations give $k=172702$, and the two middle ranks are 2 and 172702 with valuations both 1. All middle-rank and canonical endpoint tests pass, but exact reconstruction gives $z=7\cdot2072423-1=x$. There is no distinct partner. In fact exact fibre decision gives an empty fibre for $(13949,7\cdot2072423)$: the endpoint product divided by 13949 is 15087240480, strictly between the squares of 122830 and 122831.

## 5. Two million additional smaller starts

Run the new middle-rank stage after the exact-support filter of the existing full-problem driver (with the prior partner-squarefree cutoff intact). Any budget or candidate still possible is passed to the existing linked-prime and eventual exact Pell stages. In the first interval the reconstruction witness above was located separately; the second run uses the sharper reconstruction driver directly.

| Interval | Fixed-sieve candidates | Middle-stage exclusions | Retained for linked sieve | Single-linked survivors | Simultaneous survivors |
| --- | ---: | ---: | ---: | ---: | ---: |
| 14,000,001–15,000,000 | 32,342 | 21,973 | 10,369 | 750 | 0 |
| 15,000,001–16,000,000 | 32,745 | 22,091 | 10,654 | 868 | 0 |

All 65,087 fixed-sieve candidates were **outside** the prior $D\le5M$ cutoff. The intermediate survivors comprise 21,022 middle CF budgets and one possible candidate in the first interval. All are handled by the subsequent sieves; no final Pell test is needed and no candidate remains unresolved. In the second interval all candidates for which the middle fundamental unit is found are rejected before the reconstruction substage, so we do not attribute an additional numerical elimination there to reconstruction. Its strict effect is shown by the first-interval witness. Together with [the preceding bound through 14M](QUARTIC_SQUAREFREE_BOUND.md), this proves $x>16,000,000$.

## 6. Reproduction and review

Run in the repository root with Python 3.10+ and assertions enabled, on Linux with multiprocessing fork (recorded Python 3.12.16; standard library only).

~~~sh
python3 middle_rank_controls.py
python3 middle_rank_experiment.py > rank_control.log
diff -u middle_rank_experiment.log rank_control.log
python3 endpoint_class_control.py
python3 middle_reconstruct.py
python3 middle_recover_control.py
python3 extend_middle_rank.py > rank_extension.log
diff -u middle_rank_extension.log rank_extension.log
python3 extend_middle_reconstruct.py > reconstruction_extension.log
diff -u middle_reconstruct_extension.log reconstruction_extension.log
~~~

Controls cover 10,000 genuine consecutive triples, 1,980 direct integer valuation-lifting checks, 2,420 direct Pell-index Chebyshev checks, and 949 small fibres compared with direct modular-period traversal plus full exact powers (26 points and 923 empty). All 1,238 exact quartic anchors with total squarefree product at most five million are recovered, including exceptional Bennett points and largest start 2,239,277,040. The independent adversarial AI reviewer checked proofs including the elementary least-index identity, reproduced controls and the first comparison, independently reproduced the two witnesses using direct modular iteration, checked all genuine quartic anchors, canonical endpoint classes and the accounting and coverage of both ten-block extension logs. Full million-start sweeps were not independently rerun. No human peer review, priority or resolution of the full problem is claimed.
