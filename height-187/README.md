# Three consecutive supports above the exponent 3.70

**Erdős #850 · Proposed conditional result for independent review · 28 December 2026**

Let $3\le N<M$ be integers. For $i=-1,0,1$ put $X_i=N+i$, $Y_i=M+i$ and suppose every prime of $Y_i$ divides $X_i$. Write $H=\log_2 N$, $h=\log_N M$.

**Claim subject to the external inequality in §1.** If $h\ge 3.70$, then

$$ N<2^{187},\qquad M<2^{708}. $$

There are no restrictions on the changes in multiplicity. There is no lower bound on $Z$, divisibility of $Y_i$ by $X_i$ is unnecessary, and there is no upper cutoff on $h$. In particular the entire former range $H\ge195$, $3.70\le h\le3.78$ is excluded under that input. Smaller heights or smaller exponents may still contain matches. No solution of #850 is claimed.

The new step is to bound both the product of primes of high exponent and the cost of the other factors in all three ratios. This leaves pairs of products of powers that would approximate rationals with small numerator times denominator too closely. The last step uses integer arithmetic only.

[INTERPOLATION.md](INTERPOLATION.md) separately extends the two-polynomial method to arbitrary multiplicities in the original strip, with equal supports. It gives simultaneous restrictions on rises independently of the spectral comparison. It does not by itself give the bound above.

## 1. External input and scope

We assume Proposition 4 with the constants defined in §§6 and 9–17 of [Hexagon 2612.04228v2](https://hexagonmath.org/pdf/2612.04228v2), contributed by justin, 19 Dec 2026, [source and provenance](https://hexagonmath.org/2612.04228v2), [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). We specialize its inequalities and recompute the required bounds. We have not verified the spectral derivation of the proposition. This dependence is essential for the small numerical bounds. The four-integer conclusion of that preprint alone would not imply our claim.

Use $y=M-1$ and the four integers starting at $y$. Only the two rows for $t=1/M^2$ and $t=-1/(M^2-1)$ are used, with $u=(0,0,1/2,1/2,0,0)$. The fourth integer has coefficient zero. We require no support information at that position. Use the profile $(50,25,9/10,72)$. We may take $M\ge2^{76}$, since smaller $M$ satisfies both conclusions. On all six rows $|t|\le3/y<2^{-72}$ and the reduced denominator is at least $y/3>e^{28}$.

Write $\mathcal H$ for the source's $H$ and use $\ln$ for natural logarithms. We have $u\cdot\kappa=2$ and $\max_i u\cdot B_i=1/2$. Consequently the input takes the form

$$
2\mathcal H\ln(M-1)\le K+J/2+\sum_{p=2,3}W_p\ln p+
\sum_i\sum_{p\mid Y_i,\ p\ge5} F_i(w)\ln p ,
$$

where $w=\nu_p(Y_i)$ and $W_p$ is the average of the two small-prime losses. The outer and center costs respectively are

$$ F_{\pm1}(w)=(L_w+V_w)/2,\qquad F_0(w)=(V_{2w}+L_{2w})/2. $$

## 2. A joint inequality for arbitrary multiplicities

Sum over occurrences $(i,p)$ with $p\mid X_i$, writing $r=\nu_p(X_i)$ and allowing $w=0$. Define

$$
 P=\prod_{w\ge12}p,\qquad R=\sum_{1\le w<12}(w-1)\log_2p+
 \sum_{r\ge1}(r-\mathbf1_{w\ge1})\log_2p .
$$

Primes absent from $Y_i$ contribute their whole lower power to the second sum. We prove

$$
\boxed{.003928 H + .038(h-3.70)H + .0395\log_2 P + .0037 R < 1.319.} \tag{1}
$$

All decimal inequalities use rational endpoints. Put $A=.04707971$ at an outer position and $B=.04300852$ at the center. Let $d(w)=.0037(w-1)$ for $1\le w<12$, and $d(w)=.0395$ thereafter. For each ordinary prime, $F_i(w)+d(w)$ is at most the corresponding $A$ or $B$. The functions $L_e,V_e$ are nonincreasing, so the checks stop at $w=12$. With $a=5.1,b=6.9,m=1/a-1/b$, integrating §13 gives

$$
 V_e=m(1-e/12)_+,\quad L_1=(\ln(36/(ab))+a m)/6,
$$

$$
 L_e=e L_1-(e-1)m\ (1\le e\le6),\qquad
 L_e=(e/6)\ln(e^2/(e^2-1))\ (e\ge7).
$$

For $p=2,3$ use the same baseline once for each occurrence in the upper triple. Take the measured cost from the table in §14 of the source. Average it with $m(b_0-e/12)_+$ from §13. At the center use $e=2w$. On the outside use $e=w$ for 3 and $e=w+1$ for 2, where $w$ is the larger of the two outer valuations at 2. One valuation is then 1, with $d(1)=0$. Use $b_0=3/2$ at 3 and $b_0=1,2$ at 2 for the center and outside respectively. After adding $d(w)$ and subtracting the baselines, the following upper bounds include the factor $\log_2 p$.

| Prime | Center | Outside |
|---|---:|---:|
| 2 | .196957 | .169250 |
| 3 | .180977 | .194793 |

The two outer occurrences of 2 use two baselines but a single combined spectral loss. The small-prime checks stop at 24, by which point the unmeasured loss is zero and all other terms have stabilized. Going from a single baseline to $r$ copies pays for $.0037(r-1)$ when $w>0$. When $w=0$ all $r$ copies are available to pay for $.0037r$.

Thus after dividing by $\ln 2$ and adding the two multiplicity costs on the left, the prime terms are bounded by

$$ A\log_2(N^2-1)+B\log_2 N+.1971+.195. $$

The directed checks give $\mathcal H>.0190670439$ and $K+J/2<.6415$. Replace $\mathcal H$ by its lower bound first. Replacing $\log_2(M-1)$ by $\log_2 M$ now costs less than $.001$ on the right. Finally

$$
 2(.0190670439)(3.70)-2A-B>.003928,\quad
 .6415/\ln2+.1971+.195+.001<1.319,
$$

which proves (1).

**How to audit the comparison constants.** The files [spectral.py](spectral.py) and [credit.py](credit.py) implement §§10, 13–17 of the source. The first computes $\mathcal H$, $G$, the interval fees $\Phi$ and $A_\infty$. In the initial band the two extra cut points have reciprocal frequencies $1/a,1/b$. The two archimedean kernels use endpoint differences of $s\ln s$. The second file computes the small-prime common factors by translating the primitive polynomials and the gains by Laurent coefficient comparison modulo each eligible prime. It takes the union separately for each prime, column and band. The extra condition $q>2i+1$ applies only to $J_+$. In particular

$$ K+J/2=\Phi+A_\infty+10^{-10}G-(J_0+J_+)/2. $$

Logarithms use rational enclosures. After range reduction to $[1,2]$, put $z=(x-1)/(x+1)$. The odd series for $2\operatorname{arctanh}z$ through degree 51 has tail below $10^{-23}$. In units of $10^{-23}$, flooring successive powers loses less than 2 units per power by the recursion with $z^2\le1/9$. Each of the 26 terms loses less than 5 units, so 131 units suffice including the tail. The lower bound for Euler's constant uses $H_{10000}-\ln(10001)$ with $H_n$ the harmonic sum.

## 3. From the joint inequality to two products

The rest of the exclusion uses only (1) and the support inclusion. Suppose $H\ge187$. First $P<28500$ and $R<158$. Write

$$
 A_i=\prod_{p\mid Y_i,\ w\ge12}p^{w-1},\qquad
 b_i=\prod_{p\mid Y_i,\ w<12}p^{w-1},\qquad
 c_i=X_i/\operatorname{rad}(Y_i).
$$

Then $Y_i/X_i=A_i b_i/c_i$ and $\prod_i b_i c_i=2^R$. Each ratio exceeds $2^{(h-1)H-1}$, so all three $A_i$ are greater than 1. No high prime repeats. Only 2 could repeat and one outer exponent would be 1. The six smallest primes have product 30030. Consequently $P$ has three to five distinct prime factors.

Select two positions as follows.

* With three singletons take the two smallest bases $p<q$. The third is at least $q+1$.
* If there are exactly two singletons take both. For the other position at least the two smallest primes distinct from $p,q$ are required.
* Otherwise the counts are $1,2,2$. Take the singleton $p$ and the smaller product $qr$ of the two remaining pairs of bases. The other product must be at least $qr$ and disjoint from $p,q,r$.

In the first two cases use the smaller of the two resulting lower bounds, raised to 30 if necessary. In the last case [pairs.py](pairs.py) uses the least eligible other product among the first 25 primes when every omitted pair would be at least as large. Otherwise it uses $qr$. Let $P_0$ denote this lower bound on $P$. The program lists primes through $\lfloor28500/6\rfloor+1$ since at least two other bases are present. A separate recursion in [check_pairs.py](check_pairs.py) visits every squarefree product of three to five primes up to 28500 and checks the coverage and direction of each bound.

## 4. Integer bounds on all powers

In millionths, let

$$
 T=1319000-\left\lfloor39500\,\lfloor1000\log_2 P_0\rfloor/1000\right\rfloor.
$$

The inner floor is computed by the bit length of $P_0^{1000}$. By (1),

$$ 3928H+38000(h-3.70)H+3700R\le T. $$

Discard $T<3928\cdot187$ and put $r_*=\lceil(T-3928\cdot187)/3700\rceil$. Then $R\le r_*\le106$ and

$$
 2^{\lfloor 2.7\cdot187\rfloor-r_*-1}\le A_i
 \le 2^{\lceil27 T/39280\rceil+1}.
$$

Indeed $|\log_2(Y_i/X_i)-(h-1)H|<1$ and $(h-1)H+R\le 27T/39280$ by comparing all three coefficients. The upper exponent is at most 775. The powers used in the program start at exponent 11 and are generated below $2^{780}$. In the two-base case, the program divides the range by one of the powers with outward rounding. An extra lower boundary value from flooring is harmless.

For distinct $i,j$,

$$
 \left|\frac{Y_i X_j}{Y_j X_i}-1\right|
 =\frac{|i-j|(M-N)}{Y_j X_i}<4/N.
$$

Take $L=A_i\ge S=A_j$, $V=b_i c_j$ and $U=b_j c_i$. We have

$$ \left|V L/S-U\right|<4U/N,\qquad UV\le2^{r_*}. $$

Thus $L/S\le2^{r_*+1}$, as used in the final range restriction. Also $V^2\le(1+4/N)2^{r_*}$, so $V\le D=2^{\lfloor(r_*+2)/2\rfloor}$. Necessarily

$$
 \min_{1\le v\le D,\ u\in\mathbb Z}|v L-u S| < S\,2^{r_*+2-187}. \tag{2}
$$

## 5. Exclusion by Euclidean division

Start with remainders $S,L\bmod S$ and denominators $0,1$. For each Euclidean quotient $a$, the next denominator is the older one plus $a$ times the current one. Stop before exceeding $D$. The current remainder is exactly the minimum in (2). In fact the current and next convergent vectors have determinant of modulus one and errors of opposite signs, allowing a zero error. Any integer vector of denominator between 1 and $D$ is a multiple of the current one or has opposite nonzero coefficients in that basis, since the next denominator exceeds $D$. Its error has modulus at least the current remainder. If the current remainder itself is zero the minimum is immediate.

The integer test compares the remainder times $2^{187-r_*-2}$ with $S$ and stops with an error on equality or a smaller value.

| Bases in the selected positions | Support pairs generated | Power pairs tested | Surviving tests |
|---|---:|---:|---:|
| 1 and 1 | 1,005 | 371,707 | 0 |
| 1 and 2 | 215 | 29,288,962 | 0 |

This contradicts (2). Hence $H<187$. For $M\ge2^{76}$ we can now discard the multiplicity terms of (1) and obtain

$$
 \log_2 M <3.70 H+(1.319-.003928H)/.038
 < 3.70\cdot187+(1.319-.003928\cdot187)/.038 <708.
$$

This proves the stated conditional bounds, including the small-$M$ case already disposed of. The finite box below the cutoffs has not been searched.

## 6. Reproduction and prior finiteness

From this directory use Python 3.10 or later with assertions enabled. All dependencies are in the standard library. The second command uses five processes.

```sh
python3 check_cost.py | diff -u cost.log -
python3 check_pairs.py | diff -u pairs.log -
python3 check_interpolation.py
```

The first two outputs are recorded in [cost.log](cost.log) and [pairs.log](pairs.log). The third checks numerical margins in the separate interpolation argument. None of these commands verifies the spectral theorem.

**Prior work.** Finiteness alone is already available by other means. For instance, see [A. V. Sutherland's checks of Sernau's Lean proofs](https://math.mit.edu/~drew/abc-lean/) for the statements named `abc_explicit` and `erdos_woods_finite`. Directly applying the former with $n=0$ to $1+(M^2-1)=M^2$ yields $M^2\le\exp(2^{2^{89}})\operatorname{rad}(M^3-M)^2$. Support inclusion makes the radical at most $N^3-N$. Hence $(2h-6)\ln N<2^{2^{89}}$. This separate, much larger bound does not require the spectral input of §1. We claim no priority for general finiteness. See also [Hexagon 2612.05329v1](https://hexagonmath.org/pdf/2612.05329v1) for a different threshold without our lower bound on $h$.

**Attribution.** Mateo Cebrián Fraile directed the research. OpenAI ChatGPT (Codex, GPT-6) developed this application, wrote the arguments and code and ran the checks. Independent mathematical review is pending.
