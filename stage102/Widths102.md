# Separation of the multiplicities with any number of primes

This result uses the original hypotheses of [Erdős #850](https://www.erdosproblems.com/850) for positive integers. All three positions are covered. In particular there is no six-prime condition, no rank-six assumption, no height restriction and no hypothesis about perfect powers.

## Statement

Let $0<x<y$ be a match. Put $g_i=\gcd(x+i,y+i)$ and
$$
 M_0=M_2=g_1,\qquad M_1=\operatorname{lcm}(g_0,g_2).
$$
Fix $i\in\{0,1,2\}$, put $X=x+i,\ Y=y+i,\ M=M_i$ and take $S$ to be the common prime support in this position. For any positive integer $k$ use the same integer weights as in [Stage 99](../stage99/README_ETAPA99.md),
$$
 w_p=1+\lfloor\log_2(p^k)\rfloor,\quad
 L_i=1+\lfloor\log_2(M_i^k)\rfloor.
$$
Write $\alpha_p=\nu_p(X),\ \beta_p=\nu_p(Y)$ and
$$
 A=\sum_p w_p\alpha_p,\qquad B=\sum_p w_p\beta_p,\qquad
 W_i=\sum_p w_p\max(0,A\beta_p-B\alpha_p).
$$
Thus $W_i/(AB)$ is the total variation distance between the two normalized distributions of the weighted prime factors. In particular, if the position has just two primes $P,Q$ and exponent vectors $(a,b),(c,d)$, then $W_i=w_Pw_Q|ad-bc|$.

**Theorem.** For every such $k$ one has

$$
 \boxed{L_0^2\le4W_0,\qquad L_1^2\le4W_1,\qquad L_2^2\le2W_2.}
$$

The previous bound for these quantities was $L_i^2<24W_i$. The new proof uses that $X$ and $Y$ are the *same* square root of unity modulo $M$, an extra property that holds in all three applications. On the right they are both $1$.

| Result | Lean declaration |
|---|---|
| Common square root, arbitrary support and integer majorants $p^k\le2^{w_p}$ | [spreadFour102](Spread102.lean) |
| Common residue 1 | [spreadTwo102](Right102.lean) |
| Application to matches | [windowBound102](Spread102.lean), [rightBound102](Right102.lean) |
| Prime outside the gap upon a strict violation | [windowEscape102](Spread102.lean), [rightEscape102](Right102.lean) |

To state the last line precisely, let $R=\operatorname{rad}(y(y+1)(y+2))$, suppose $y-x=mR$, and write
$$
 T=\prod_{j=0}^2\frac{x+j}{g_j}.
$$
Compute each width using the primes of $y+i$ as in Stage 99. If any displayed inequality fails, then some prime $p\mid T$ satisfies $p\nmid mR$. Indeed, absent such a prime the [support criterion](../stage96/Heavy96.lean) gives a match. The inequalities are necessary conditions. It remains to force a violation, or find some other obstruction, for all candidates.

## Proof

The elementary constraints $X\equiv Y$ and $X^2\equiv1\bmod M$ follow from the gcd definitions. In the center the two gcds both divide $y-x$ and $x(x+2)$. At the endpoints the residues are respectively $-1,1$. Independence of the two entries at each position follows from [Stage 98](../stage98/GapRank98.lean).

Take $r>0,s\ge0$ of the same parity. Then $Y^r\equiv X^s\bmod M$. Write $Y^r/X^s=U/V$ in lowest terms. We can cancel the common factor modulo $M$ because both entries are units. Independence implies $U\ne V$, so $M\le|U-V|<\max(U,V)$. If $H(Z)=\sum_p w_p\nu_p(Z)$, this gives $L\le\max(H(U),H(V))$, with $L=L_i$.

[Weight99.lean](../stage99/Weight99.lean) bounds the right side after multiplying by $A$, using
$$
 A(r\beta_p-s\alpha_p)=r(A\beta_p-B\alpha_p)+(rB-sA)\alpha_p.
$$
In particular [EqualMass102.lean](EqualMass102.lean) gives $AL\le rW+A|rB-sA|$ with $W=W_i$. The reverse triangle inequality allows signed coefficients after taking absolute values. For $r=0$ the nonzero even coefficient has magnitude at least 2 and $L\le2A$ since $M<X^2$. Thus [BoxNat102.lean](BoxNat102.lean) yields
$$
 AL\le |r|W + A|rB-sA|
$$
for every nonzero integer pair with $r\equiv s\bmod2$.

### Integer counting step

Assume $L^2>4W$. We have $A,W>0$, with positivity of $W$ also following from the earlier separation bound. Assign each of the $(AL)^2$ points $0\le u,v<AL$ the two residues
$$
 (u-v)\bmod 2W,\qquad
 \left(v-\left\lfloor\frac{u-v}{2W}\right\rfloor(AB-A^2-W)\right)\bmod 2A^2.
$$
There are only $4A^2W$ possible outputs. Two distinct points give the same residues. Taking their difference gives integers $r,t$ such that
$$
 \Delta u-\Delta v=2rW,\qquad
 \Delta v=r(AB-A^2-W)+2tA^2.
$$
With $s=r-2t$, the two differences are $A(rB-sA)\pm rW$. Both have absolute value strictly below $AL$, contradicting the preceding bound. [Box102.lean](Box102.lean) proves this directly, including negative quotients.

### The right endpoint

If $X\equiv Y\equiv1\bmod M$, no parity restriction is needed and $L\le\min(A,B)$. The same count uses $(v-\lfloor(u-v)/(2W)\rfloor(AB-W))\bmod A^2$ in the second coordinate. The output count drops to $2A^2W$. Equivalently [unitBox102](Right102.lean) reuses the first count with $(A,B,W,L)$ replaced by $(A,2B+A,2W,2L)$, which parametrizes the unrestricted coefficients by $s=r+2t$. This proves $L^2\le2W$.

## Interpretation for two prime divisors

Dividing by $k^2$ and taking $k\to\infty$ in the integer bounds yields
$$
 |ad-bc|\ge
 \frac{(\log M_i)^2}{C_i\log P\log Q},\qquad (C_0,C_1,C_2)=(4,4,2).
$$
This last limit is a written consequence. Lean verifies the finite integer inequalities for every precision. They can also be used directly, avoiding real logarithms entirely.

## A pair of primes in every position

There is a useful written corollary for **arbitrary** support size. Let $t_p=\beta_p/\alpha_p$ and $H=\{p\in S:t_p>B/A\}$. Define $A_H=\sum_{p\in H}w_p\alpha_p$. The definition of $W_i$ gives the exact identity
$$
 W_i=\sum_{p\in H,\ q\in S\setminus H}
   w_pw_q(\beta_p\alpha_q-\beta_q\alpha_p).
$$
Indeed, on expanding $A\beta_p-B\alpha_p$ and summing over $p\in H$, the terms with both indices in $H$ cancel by antisymmetry. Hence
$$
 W_i\le(\max t_p-\min t_p)A_H(A-A_H)
     \le(\max t_p-\min t_p)A^2/4.
$$
Since $W_i>0$, there are two distinct primes in this position with
$$
 \frac{\nu_p(Y)}{\nu_p(X)}-\frac{\nu_q(Y)}{\nu_q(X)}
 \ \ge\ \frac{4L_i^2}{C_i A^2}.
$$
The extreme ratios are independent of $k$. Passing to the limit gives a lower bound $(4/C_i)(\log M_i/\log X)^2$ for their difference. This separates two ratios even if all the multiplicities increase. A ratio below one is not implied. The finite width inequalities and escaping-prime criteria are the Lean results. The expansion and limit in this section are elementary deductions from them.
