# Simultaneous external-prime constraints for Erdős problem 850

Mateo Cebrian Fraile · 22 December 2026 · Computer-assisted partial result

This supplement builds directly on Luis Cebrian Fraile's [exact support-residue and linked-exponent contributions](https://github.com/mateocebrian2-afk/erdos-850-research/tree/ae0dcc1b21991c919981b4e6f5fea8bfddb9a168), especially the explicitly proposed multi-prime linkage, and our preceding [two-prime odd-endpoint supplement](https://github.com/mateocebrian2-afk/erdos-850-research/tree/137ad3d7afcca6f97fc67d1b98f91516e25d01fb). General simultaneous modular sieving of S-unit exponent lattices is established mathematics; compare Alvarado, Koutsianas, Malmskog, Rasmussen, Vincent and West, [*A robust implementation for solving the S-unit equation and several applications*](https://arxiv.org/abs/1903.00977), section 6.2. No general novelty or priority claim is made.

**Result.** For positive integers $x<y$ satisfying $\operatorname{rad}(x+i)=\operatorname{rad}(y+i)$ at all $i=0,1,2$, no such $x$ belongs to the interval $10,000,001\le x\le13,000,000$. Combined with [the preceding independently reviewed smaller-start result](SMALLER_START_BOUND.md), this gives **$x>13,000,000$**, with no assumed bound on $y$. This is not a solution to the unrestricted problem.

## 1. Necessary simultaneous conditions

Let $S_i$ be the prime support of $x+i$, and let $F_i$ be a candidate squarefree part of $y+i$ as in the earlier [parity enumeration and Pell verifier](SMALLER_START_BOUND.md). For $p\in S_i$, put $z_{i,p}=v_p(y+i)-v_p(x+i)$ and let $w_{i,p}\in\{0,1\}$ be its prescribed parity. Write $z_i=w_i+2u_i$ for an integer vector $u_i$; allowing negative entries is necessary and harmless.

At an odd prime $q$ coprime to every member of a given support, let $k_q=v_2(q-1)$ and $L_q$ be the additive discrete logarithm into the cyclic group of order $2^{k_q}$ after projection to its 2-primary component. If $q\in S_j$, $j\ne i$, then $(y+i)/(x+i)=1$ modulo $q$, so the support constraints are the affine congruences

$$ (2L_q(p))_{p\in S_i}\cdot u_i\equiv -\sum_{p\in S_i}L_q(p)w_{i,p}\pmod{2^{k_q}}. $$

Write these rows as $R_i$. The original affine solver normalizes rows by dividing out common factors of 2 (rejecting an incompatible right-hand side), then chooses a unit coefficient in a row of maximal remaining modulus and eliminates that variable from every other row. This is equivalent to substitution since every other modulus divides the chosen modulus. Repeating gives exact solvability over integers. For a finite system, it suffices to find a residue vector modulo the largest power of 2.

For each external prime $q\notin S_0\cup S_1\cup S_2$, let $A_{i,q}$ be the exact possible residues of positive integers with support $S_i$ and squarefree part $F_i$. Compute these by multiplying finite sets of powers with prescribed parity, as in [SUPPORT_RESIDUE_SIEVE.md](SUPPORT_RESIDUE_SIEVE.md). The common start residue $t$ must satisfy $(t+i)\bmod q\in A_{i,q}$ for all $i$. For a given such $t$, the **same** $u_i$ must additionally satisfy

$$ (2L_q(p))_{p\in S_i}\cdot u_i\equiv L_q((t+i)/(x+i))-\sum_{p\in S_i}L_q(p)w_{i,p}\pmod{2^{k_q}}.$$

The single-prime method first projects the solution set of $R_i$ to each external character, then retains all $t$ compatible with each projection. This is a safe necessary filter. Our extension retains the whole tuple of three target character values associated with a common $t$, and imposes the rows at **every chosen external prime simultaneously**. Identical character tuples are merged without losing any solutions.

An actual partner $y$ supplies $t=y\bmod q$ at every external prime and hence a consistent branch in the product of target-tuple sets. Search these choices recursively, appending all three corresponding rows to their respective systems. If a prefix is inconsistent in any coordinate, no continuation is possible. If every branch is inconsistent, that parity candidate is impossible, irrespective of how large $y$ is. If a branch satisfies every affine system, it remains a candidate only; we have not required existence of a single genuine integer partner. A budget exit also remains a candidate. The code never treats a skipped, unfinished or merely feasible branch as a contradiction.

## 2. Controlled comparison and a strict three-prime witness

The sample is exactly $1\le x\le100,000$ with the same baseline, exact support moduli and external-prime list as Luis's [LINKED_EXPONENT_SIEVE.md](LINKED_EXPONENT_SIEVE.md). Pair tests are limited to products of target set sizes at most 256; the final DFS considers all external primes in the list and at most 10,000 target branches. Counts are separate for candidate squarefree triples and distinct starts.

| Stage | Candidate triples | Distinct starts |
| --- | ---: | ---: |
| Baseline parity and local sieve | 7,815 | 4,687 |
| Exact support residues | 2,385 | 1,799 |
| Previous single-external linkage | 213 | 186 |
| Tested two-prime constraints | 55 | 51 |
| Simultaneous all-prime DFS | 43 | 43 |

The last comparison excludes an additional 170 candidates (79.81% of 213) and 143 starts (76.88% of 186). The 12 eliminations after the tested-pair stage are not automatically strict three-prime witnesses, because the pair stage skips large sets.

For an explicit strict witness use $x=5760$, $S=((2,3,5),(7,823),(2,43,67))$ and $F=(6,5761,2)$. The three external primes are 17, 193 and 97. The projected character target sets have sizes 1, 13 and 14. Direct enumeration using **modular powers rather than discrete logarithms or affine elimination** gives the following numbers of compatible target combinations:

| External prime set | Compatible combinations |
| --- | ---: |
| 17 | 1 |
| 193 | 13 |
| 97 | 14 |
| 17,193 | 13 |
| 17,97 | 9 |
| 193,97 | 39 |
| 17,193,97 | 0 |

For this computation take the maximum 2-part of the orders $q-1$ of the support and tested primes. At most 64 here, it is a common period for the projected characters. Enumerate each positive exponent with its required parity modulo this period. For every coordinate retain its character signatures satisfying all odd other-support-prime conditions $y+i\equiv i-j$ after projection. Independently enumerate exact allowed start residues at each external prime using exponents 1 through $q-1$ of the prescribed parity. A positive integer solution would supply a projected target combination in the intersection of the coordinate signature sets. The final row is zero. This finite witness proves strict improvement over all pair tests **on these three primes**.

## 3. Reproducible interval computation

All dependencies are from the preceding full-problem verifier and Luis's contributions; only the additional simultaneous test and driver are new. Run in the repository root on Linux, CPython 3.10+ without -O (recorded version 3.12.16).

~~~sh
python3 multi_linked.py --controls > control.reproduced.log
diff -u multi_linked_control.log control.reproduced.log
python3 multi_linked_witness.py > witness.reproduced.log
diff -u multi_linked_witness.log witness.reproduced.log
python3 extend_multi_bound.py --lo 12000001 --hi 13000000 > extension.reproduced.log
diff -u multi_extension.log extension.reproduced.log
python3 extend_multi_bound.py --lo 10000001 --hi 12000000 > previous.reproduced.log
diff -u multi_reverify.log previous.reproduced.log
python3 multi_linked_audit.py
python3 multi_survivors.py
~~~

The driver sieves smallest prime factors through the last start plus two, excludes the known singleton-support cases, checks all parity candidates, and applies exact support, single-prime and simultaneous-prime constraints. It then uses the earlier Størmer/Pell test on **every** remaining candidate. It asserts contiguous coverage and complete accounting; any candidate unresolved after the Pell budgets prevents successful completion.

| Interval | Fixed-sieve candidates | Single-linked | Simultaneous | Unresolved starts after Pell |
| --- | ---: | ---: | ---: | ---: |
| 10,000,001–12,000,000 (reverification) | 74,728 | 6,543 | 215 | 0 |
| 12,000,001–13,000,000 (new) | 37,955 | 3,187 | 105 | 0 |

All 320 remaining candidates fail the exact Pell rank/modular test. The new interval has exactly ten blocks of 100,000 starts. In this interval joint linkage reduces the candidates requiring Pell by 96.71% (about 30 times fewer). The 20-block rerun over Luis's preceding two million starts reconfirms that interval, now by the stronger method. No search budget expired at the simultaneous or Pell stages in either run.

## 4. Residual patterns and next step

The 43 candidates left by the simultaneous local test in the 100,000-start comparison fall into just 13 distinct squarefree triples. All 13 also occur as the squarefree parts of an actual small consecutive triple, with least observed representatives between 3 and 134. See multi_survivors.py and its log. This is only a finite observation, not an assertion of uniqueness or a uniform bound for all possible squarefree triples. For fixed $F$ let $D=\mathrm{sf}(F_0F_1F_2)$. A partner would satisfy $y(y+1)(y+2)=Dk^2$ and hence give an integral point $(Z,V)=(D(y+1),D^2k)$ on $V^2=Z^3-D^2Z$. A possible next route is an exact integral-point analysis of these residual squarefree patterns, or stronger coupled odd-primary characters. Neither is used in the theorem.

The adversarial AI reviewer examined the reduction, recursive solver, witness, and log accounting. The reviewer reran the 2,000 realized-start controls and the direct witness independently, checked 300 random support systems and 137 simultaneous systems by exhaustive enumeration plus 548 low-budget checks, and checked contiguous coverage and arithmetic of both interval logs. The full three-million-start run was not repeated by the reviewer. Human independent review and any priority assessment remain pending.
