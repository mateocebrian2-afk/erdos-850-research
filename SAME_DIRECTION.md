# Two large rises or two large falls in matching triples

26 December 2026 · Erdős #850 · Computer-assisted partial results for review

Use $N=x+1$, $M=y+1$, $X_i=N+i$, $Y_i=M+i$ for $i=-1,0,1$. Assume $M>N\ge2^{27}$ and matching prime supports at each position. Put $t=\log_N M$. At a common prime write $r=\nu_p(X_i)$ and $s=\nu_p(Y_i)$. A rise beyond $k$ means $s>kr$, a fall beyond $k$ means $r>ks$. Let $U$ and $D$ be the sets of **positions** with a rise and a fall beyond three, respectively. They can intersect.

## 1. Proposed conclusions

**Two rises.** Suppose $|U|=2$ and $D$ is empty. Both positions in $U$ must have a rise beyond $13/3$. The following additional restrictions depend on the pair.

| Positions in $U$ | At least one rise beyond | Necessary range of $t$ |
| --- | ---: | --- |
| Adjacent | $7$ | $7/6<t<51/20$ |
| Both endpoints | $8$ | $7/6<t<7/3+1/81$ |

Thus if the only changes beyond three are two rises at distinct positions, even changes $1\to4$ and $1\to100$ cannot suffice. In the adjacent case the two upper entries must contain at least a fifth and an eighth prime power, in some order. For the two endpoints replace eighth by ninth. The two primes are distinct. An odd prime occurs at most once in a triple, and 2 cannot rise beyond three at both endpoints because one upper endpoint then has valuation one.

**Two falls.** If $|D|\le2$, some rise exceeds $13/4$. If the center is outside $D$, some rise exceeds $10/3$. If any position is outside $U\cup D$, one of the other two positions has a rise beyond $17/5$. These assertions allow arbitrarily large falls at the two designated positions.

Equivalently, if every rise is at most $13/4$, **all three lower entries contain fourth powers of three distinct primes**, coming from falls beyond three. Distinctness follows by the same argument with lower and upper exchanged. The conclusion that all three positions lie in $D$ is stronger than just fourth-power divisibility.

**At most one position with a large rise.** If $U$ is contained in the indicated singleton, then the following strict bounds hold.

| Only allowed position of a rise beyond three | Without restrictions on falls | If that position is outside $D$ |
| --- | ---: | ---: |
| Either endpoint | $t<13/8$ | $t<143/100$ |
| Center | $t<169/100$ | $t<11/8$ |

Consequently $M\ge N^{169/100}$ forces rises beyond three in at least two positions, with no restriction on decreases. In particular, if there are two falls beyond three at different positions and all rises beyond three are confined to the remaining position, the last column applies provided that remaining position has no fall beyond three.

These are restrictions on potential matches. They do not exclude every pair of rises or falls. Their application to all of #850 uses the earlier [exclusion of starts through 140 million](README.md) ([last interval](middle_reconstruct_100_140M.log)), which was not rerun here.

## 2. A separate argument for two endpoint rises

Assume $U=\{-1,1\}$ and $D=\varnothing$. The center gives $M\mid N^3$, so $c=N^3/M$ is a positive integer. If $c=1$, the factors $N^2-N+1$ and $N^2+N+1$ of $M+1$ and $M-1$ must have all their primes in $N+1$ and $N-1$, respectively. Both factors exceed one. Reduction modulo $N+1$ and $N-1$ shows their primes can only be 3. This requires 3 to divide both $N+1$ and $N-1$, impossible.

For $i=\pm1$ the absence of a fall beyond three implies $N+i\mid(M+i)^3$. Since $c(M+i)=N^3+ci\equiv i(c-1)\pmod{N+i}$, we obtain
$$
\operatorname{lcm}(N-1,N+1)\mid(c-1)^3.
$$
Now $c>1$ and $(c-1)^3\ge(N^2-1)/2$, hence $c^3>N^2/2$. Therefore $M<2^{1/3}N^{7/3}$ and $t<7/3+1/81$.

## 3. Certified exclusions

A pair $(K,L)$ at position $i$ requires $r\le Ks$ and $s\le Lr$ there. A dash omits the corresponding inequality. All the patterns below are in position order, and reversals are included.

* B means $(3,3)$, R means $(3,-)$, F means $(-,3)$ and X means $(-,-)$, except for the two explicitly marked rows.
* H has the thresholds listed in the table. In the marked rows replace 3 in the **rise** threshold of both F and B by the indicated $L$. The fall threshold of B stays 3.

Each row rules out the entire closed interval of $t$ shown for the given simultaneous bounds. Decimal endpoints are exact rationals.

| Patterns | Thresholds at H or marked change | Excluded $t$ | Intervals by pattern |
| --- | --- | --- | --- |
| RRB, RBR | | $[1,1.1667]$ | 1, 1 |
| RRB | | $[2.55,3.001]$ | 1 |
| RHB, RBH, HRB | $(3,13/3)$ | $[1.1666,2.55]$ | 6, 5, 7 |
| HHB | $(3,7)$ | $[1,3.001]$ | 5 |
| HBH | $(3,8)$ | $[1,3.001]$ | 4 |
| FFB | marked $L=13/4$ | $[1,3.501]$ | 2 |
| FBF | marked $L=10/3$ | $[1,3.501]$ | 3 |
| HHB, HBH | $(-,17/5)$ | $[1,3.001]$ | 2, 2 |
| FFX | | $[1.625,3.001]$ | 1 |
| FXF | | $[1.69,3.001]$ | 1 |
| RFF | | $[1.43,3.001]$ | 3 |
| FRF | | $[1.375,3.001]$ | 2 |

To see sufficiency, any active rise threshold $L\le4$ gives $M\le1+(N+1)^L$, so $t\le L+0.001$ by the estimate in [EXTREME_POSITIONS.md](EXTREME_POSITIONS.md), section 3. Use the smallest such threshold.

For two rises without large falls the ordinary position B gives $t\le3.001$. The first two rows and section 2 give the required height ranges. If either designated position lacked a rise beyond $13/3$, call it H and the other R. The third row and its reversals cover all six placements. The following two rows force the larger individual rise. For the falls assertion, select a position outside $D$ as B. If it is the center use FBF, otherwise use FFB up to reversal. If B has neither type of extreme change, use the two H positions with unrestricted falls. For a single allowed rise position use X there, or R if it has no fall beyond three.

## 4. Verification method

Use the translated-polynomial criterion of [EXTREME_POSITIONS.md](EXTREME_POSITIONS.md), section 3, with $d=0$ on each indicated interval. Here is the specialization. For every nonzero term $T^u V^v$ of $G(T-i,V-i)$ check
$$
K_i u+v\ge n,\qquad u+L_i v\ge m
$$
for the active directions only. For two active directions take $a_i,b_i\ge0$ solving $K_i a_i+b_i=n$, $a_i+L_i b_i=m$. For just the first use $(n/K_i,0)$, for just the second $(0,m/L_i)$, and for neither $(0,0)$. Check $a_i\le m$, $b_i\le n$. Taking nonnegative linear combinations on the cone between $(K_i,1)$ and $(1,L_i)$ gives valuation at least $a_i r+b_i s$ under the assumed bounds. The single-direction versions follow directly from the corresponding inequality.

Write $A=\sum a_i$, $C=\sum b_i$. The only repeated prime can be 2 at both endpoints. In general its loss is at most $\lambda=\min(n,m)$ since one endpoint has $r=1$ and one has $s=1$ when both contribute. Two sharper estimates matter here.

* FFX has no overlap, since only adjacent positions contribute. Take $\lambda=0$.
* FXF has only the weights $b_{-1}=b_1=m/3$ at its endpoints. At one even endpoint $s=1$ if both are even. Counting just the larger contribution loses at most $\lambda=m/3$.

If $G(N,M)\ne0$, its absolute value is therefore at least
$$
2^{-\lambda-(A+C)/1000} N^{A+tC},
$$
using $(1-1/N)^{1000}>1/2$. For the terms $g_{ij} Z^i W^j$ of $G$ check at both ends of each interval that $\delta_{ij}=i+tj-A-tC<0$ and
$$
\sum_{i,j}|g_{ij}|\,2^{27\delta_{ij}+\lambda+(A+C)/1000}<1.
$$
Linearity and convexity extend these tests throughout the interval, forcing $G(N,M)=0$. Each interval has either the nonvanishing witness $Z-W$ or two polynomials with nonzero resultant in $W$ having no integer root of absolute value at least two. The root check includes negative integers so that substitution of $(-Z,-W)$ handles the reversed patterns.

## 5. Reproduction

Use Python 3 with python-flint (tested with 0.9.0) and assertions enabled.

~~~sh
python3 check_same_direction.py > /tmp/check_same_direction.out
diff -u check_same_direction.log /tmp/check_same_direction.out
python3 audit_same_direction.py > /tmp/audit_same_direction.out
diff -u audit_same_direction.log /tmp/audit_same_direction.out
~~~

[Coefficients](same_direction.json) · [Verifier](check_same_direction.py) · [Log](check_same_direction.log) · [Cross-check](audit_same_direction.py) · [Second log](audit_same_direction.log)

There are 16 groups covering 46 intervals, with 35 polynomial pairs and 11 single witnesses. Parameters are $[\mathrm{pattern},K,L,\mathrm{start},\mathrm{stop}]$. The thresholds specify H if present, otherwise the ordinary thresholds before omitting directions. Zero denotes an omitted threshold. Endpoints are integers in units of $10^{-4}$. Each row gives two endpoints and two polynomial records, with a null second record for a single witness. Each record gives $n,m$ followed by the triples $[i,j,g_{ij}]$.

The main calculation reuses the translation routine of [check_extreme_positions.py](check_extreme_positions.py) and the upper bounds and interpolation routine of [check_seven.py](check_seven.py). The cross-check uses explicit binomial sums, alternative rational upper bounds and direct multivariate resultants. Both use the same coefficient file and FLINT. Neither verifies the separate argument in section 2 or the deductions from the table automatically.

OpenAI ChatGPT (Codex, GPT-6) developed this proposed argument and ran the computations under Mateo Cebrián Fraile's direction. Independent mathematical review is pending.
