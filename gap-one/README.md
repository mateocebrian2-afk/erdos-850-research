# Erdős #850 | An exclusion for pairs of fundamental Pell units

27 December 2026 · Proposed computer-assisted partial result for public review

Mateo Cebrián Fraile directed the research. OpenAI ChatGPT (Codex, GPT-6) developed the arguments, implemented the programs and ran the checks. Independent mathematical review is pending.

## 1. A finite result without an abc hypothesis

For a center $C\ge3$ let its entries be $C-1,C,C+1$. For any two of these entries $l<l+h$, $h=1,2$, put
$$
D=\operatorname{sf}(l(l+h)),\qquad
\theta=\frac{2l+h+2\sqrt{l(l+h)}}h=u+v\sqrt D .
$$
Here $\operatorname{sf}$ keeps precisely the primes of odd exponent. We have $D>1$, since $l(l+h)$ lies strictly between consecutive squares. Both $u,v$ are positive integers and $u^2-Dv^2=1$. The pair has **index one** when $\theta$ is the least totally positive unit greater than one at this real embedding of the full quadratic integer ring.

**Theorem.** Suppose $M>N\ge3$ match at all three shifts, meaning
$$
\operatorname{rad}(M+j)=\operatorname{rad}(N+j)\qquad(j=-1,0,1).
$$
It is impossible for **each** center to have even one pair satisfying
$$
D\le2^{20}=1\,048\,576,\qquad
\left(\text{the pair has index one}\quad\text{or}\quad C<2^{256}\right). \tag{1}
$$
The choices of pair and of alternative are independent at the two centers. In fact the computation admits any least positive solution in $\mathbb Z[\sqrt D]$, which can cover more cases than index one in the full ring.

Two consequences are useful for the branch left open by [PR 109](../gap-joint/README.md).

* For any chosen pair of shifts at which $r_X=r_Y=1$, the larger of the two squarefree parts exceeds $2^{20}$, **without any height cutoff**.
* If all six indices equal one, then one of the two triples must have **all three** pairwise squarefree parts above $2^{20}$. The same conclusion holds for arbitrary indices when $M<2^{256}$. In either case that triple has $\operatorname{sf}(C^3-C)>2^{29}$. Indeed the square root of the product of the three pairwise squarefree parts counts each prime of odd valuation at exactly one entry once, and can additionally count 2 once if it has odd valuation at both endpoints. No other prime can occur at two entries.

This does not exclude triples with large squarefree parts. In particular the bit limit in (1) does not give a search of every center up to $2^{256}$.

## 2. A complete list containing all candidates

For each squarefree $2\le D\le2^{20}$ let $u_1+v_1\sqrt D$ be the least solution of $u^2-Dv^2=1$ with $u,v$ positive integers. Its positive powers give all positive solutions in this ring. Indeed one can divide by a power to obtain a unit in the half-open interval from 1 to the least solution. Its conjugate is its inverse, so if it exceeded 1 it would have positive integer coefficients and contradict minimality.

The program [pell_screen.cpp](pell_screen.cpp) generates $u_1$ by the simple continued fraction of $\sqrt D$. To recall completeness, every solution satisfies
$$
0<u/v-\sqrt D=\frac{1}{v^2(u/v+\sqrt D)}<\frac1{2v^2}
$$
and is reduced. Thus it is a convergent by Legendre's criterion (see [these notes on Pell's equation](https://www.math.ntnu.no/emner/MA1301/2008h/pell.pdf)). The numerators increase strictly. Starting with $m=0,q=1,a=\lfloor\sqrt D\rfloor$, the next complete quotient has data
$$
m'=aq-m,\qquad q'=(D-m'^2)/q,\qquad a'=\lfloor(\lfloor\sqrt D\rfloor+m')/q'\rfloor .
$$
The convergent $u_j/v_j$ at step $j$ starting at **zero** here has signed norm $(-1)^{j+1}q'$. This follows by substituting the next complete quotient $(\sqrt D+m')/q'$ into the continued-fraction identity and using the determinant of consecutive convergents. The code stops at the first positive sign with $q'=1$ and checks the norm in arbitrary precision. In the rest of the note subscripts again refer to powers of the least solution.

Keep $u_1$ regardless of size. Generate subsequent real parts by $u_0=1$, $u_{r+1}=2u_1 u_r-u_{r-1}$, stopping when $u_r\ge2^{257}$ for $r>1$. These real parts increase strictly. For every retained $u$ include all centers at least 3 among the following.

| Chosen pair | Real part | Center to include |
|---|---:|---:|
| $C-1,C+1$ | $C$ | $u$ |
| $C,C+1$ | $2C+1$ | $(u-1)/2$ for odd $u$ |
| $C-1,C$ | $2C-1$ | $(u+1)/2$ for odd $u$ |

If an original pair has index one, it must be the least solution in the integer subring, since a smaller one there would also be a smaller totally positive unit of the full ring. In the other alternative of (1), $u\le2C+1<2^{257}$. Hence each center covered by (1) occurs in the list. We allow all the indicated centers, even when the generating pair is different at the other center.

## 3. Comparing prime supports

For each prime $p\le509$ the first run records whether $C\bmod p$ is $0,1,-1$ or none of these. For $p=2$ the two endpoint classes coincide and get a common code. Equality of prime supports implies identical records. To reduce storage we use a 64-bit hash of the nonempty records in increasing prime order, doing unsigned arithmetic modulo $2^{64}$. All equal keys stay together, including any hash collisions, which can only add comparisons. Repeated copies of an identical center are removed.

Within each bucket the program examines every pair of distinct centers. To test entries $a,b\ge2$ let $g=\gcd(a,b)$. The support condition is equivalent to every prime of $a/g$ and $b/g$ dividing $g$. Repeatedly divide each quotient by its gcd with $g$. Reaching 1 succeeds and encountering gcd 1 before that fails. The running gcd can replace $g$ since no new prime enters the quotient. This gives an exact test without integer factorization.

A second implementation [audit_pell.cpp](audit_pell.cpp) uses cyclic reduction (Chakravala) with norm checks, binary Chebyshev evaluation of the powers, a different key using primes through 2003, and a different order of comparison. It tests entry supports by checking
$$
ab\mid\gcd(a,b)^{\operatorname{bitlength}(ab)}
$$
by modular exponentiation. The exponent dominates the multiplicity of each prime in $ab$. The continued-fraction run supplies the completeness argument. The second run checks the result independently using the same GMP integer library.

## 4. Results

Both runs generated **1,311,228 Pell solutions** from **637,460** squarefree values. They produced 3,490,458 center records with sum $616\,767\,712$ modulo $1\,000\,000\,007$, and **3,473,400 distinct centers**. The largest fundamental real part had 8,805 bits. These counts and the modular sum are diagnostics. The exclusion follows from the exhaustive comparisons.

| Stage | [First run](pell_screen.log) | [Second run](audit_pell.log) |
|---|---:|---:|
| Pairs left by the respective filters | 14,847,063 | 3,763,813 |
| After first exact test | 14,513 (middle) | 1,053 (right) |
| After second exact test | 2 (middle and left) | 0 (both endpoints) |
| Matching triples | **0** | **0** |

The two pairs surviving the first two exact tests of the first run, **after its three-position filter**, are
$$
(N,M)=(65535,4294836225),\qquad(2097151,4398042316801).
$$
Both have $N=2^a-1$ with $a=16,21$ and $M=N^2$. The middle supports agree, and $M-1=(N-1)(N+1)$ adds only the prime 2 already in $N-1$. But $M+1\equiv2\bmod4$ and $M+1>2$, whereas $N+1$ is a power of two. This explains the final rejection without any assumption about the factorization of the odd cofactor.

## 5. Separate results and dependencies

The finite theorem above is independent of the following notes. Neither note uses the proposed $5/3$ valuation-product estimate.

* [The mixed quadratic field](MIXED.md) uses the crossed products $X_iY_j,X_jY_i$. At the earlier limiting coefficient $11/112$, even with both indices one, the log of the least totally positive unit of the third quadratic field is at least $(\log M)^{11/14-o(1)}$. The argument uses a rank-two lattice and the residue order in the local logarithm bound.
* [External primes](EXTERNAL.md) constructs disjoint sets of primes outside both triples in an auxiliary progression. It uses the $8/3$ product estimate from [Pastén, Theorem 2.5](https://arxiv.org/pdf/2312.03566#page=4). The estimates are asymptotic and give no effective height threshold.
* [The short verifier](verify.py) responds to the [public review of PR 109](https://erdosproblemaday.com/submission/13rtww). It independently rechecks only the finite interval exclusion used there. The analytic assumptions of PR 109 are unchanged.

## 6. Reproduction

Run in this directory with a 64-bit Linux C++17 toolchain, GMP with C++ bindings, Python 3.9 or later and Bash. The two main runs can be performed sequentially.

```sh
set -eo pipefail
g++ -O3 -std=c++17 pell_screen.cpp -lgmpxx -lgmp -o /tmp/pell_screen
/tmp/pell_screen | diff -u pell_screen.log -
g++ -O3 -std=c++17 audit_pell.cpp -lgmpxx -lgmp -o /tmp/audit_pell
/tmp/audit_pell | diff -u audit_pell.log -
python3 check_mixed.py | diff -u check_mixed.log -
python3 check_external.py | diff -u check_external.log -
python3 verify.py | diff -u verify.log -
```

The short verifier sorts weights within each group of equal multiplicities. It covers the resulting simplex by exact bisection. For a uniformly random divisor the covariance of the two affine quantities $T,L$ from PR 109 is nonnegative, as both increase in every independent divisor exponent. Jensen's inequality for the squared positive part gives
$$
\mathbb E F(T,L)\ge F(\mathbb E T,\mathbb E L)+2\operatorname{Cov}(T,L).
$$
The code bounds the two means at vertices and the covariance by its coordinatewise minima. This reduces the 98 patterns to 1,093 terminal simplices. See the [log](verify.log) and the formulas in the source.
