# Stage 103 — Common intervals of multiplicity ratios

**Partial results on [Erdős #850](https://www.erdosproblems.com/850).** For positive integers $x<y$ write $a_i=x+i$, $b_i=y+i$ for $0\le i\le2$. A match means that $a_i,b_i$ have the same set of prime divisors at each position. We do not know whether a match exists.

## 1. An unconditional obstruction

**Theorem.** For any integers $n\ge0$ and $r\ge1$ it is impossible to have all three chains
$$
 a_i^n \mid b_i^r \mid a_i^{n+3}\qquad (i=0,1,2).
$$
There is no assumption on supports, heights or the number of primes. See [absoluteBand103](Local103.lean).

In a match let $\alpha_{ip}=\nu_p(a_i)$, $\beta_{ip}=\nu_p(b_i)$ and $\rho_{ip}=\beta_{ip}/\alpha_{ip}$ on the common support. Thus for **each** $n,r$ there is some occurrence with $r\rho_{ip}$ outside $[n,n+3]$. The endpoints of this interval are integers. This does not exclude every translate by a real number. [outside103](Growth103.lean) uses integer arithmetic throughout.

There are two more specific conclusions.

* Some prime has $\beta_{ip}>3\alpha_{ip}$. Even the inclusion from the upper support into the lower one is enough. See [upperJump103](Local103.lean).
* Two **distinct** primes occur with $\rho_{ip}-\rho_{jq}>2$. If $x+1\mid y+1$, both can be taken on the right. Otherwise the smaller ratio can be taken in the center. See [pair103](Pair103.lean).

### Proof of the theorem

**The cube case.** Suppose $b_i\mid a_i^3$ for all $i$. With $\Delta=y-x$, every $b_i$ divides $\Delta^3$. For odd $y$ these entries are pairwise coprime and their product exceeds $\Delta^3$. For even $y$ halve the endpoint congruent to 2 modulo 4. The resulting three factors are pairwise coprime, their product divides $\Delta^3$ and twice their product exceeds $\Delta^3$. Their product must equal $\Delta^3$. Hence all three factors are cubes, including the center and the unhalved endpoint, two consecutive positive integers. This proves [noCube103](NoCube103.lean).

In the theorem, $n<r$ gives $n+3\le3r$, so the cube case suffices. For $n\ge r$ the chains imply a match and $x+1\mid y+1$. We only need the following local argument.

**The right endpoint.** Put $P=x+2$, $Q=y+2$, $M=\gcd(x+1,y+1)$ and $t=(x+1)/M$. Then $P=tM+1$, $Q\equiv1\bmod M$. If $P^n\mid Q^r\mid P^{n+3}$, let
$$
 U=Q^r/P^n,\qquad V=P^{n+3}/Q^r.
$$
Both factors are 1 modulo $M$, and $UV=P^3$. By multiplicative independence neither can equal 1 or $P$. The match supplies this independence by [rankTwo98](../stage98/GapRank98.lean). In fact the upper inclusion suffices, as shown below.

Write the two factors in increasing order as $jM+1,kM+1$ with $0<j\le k$. Then
$$
 jkM+j+k=t^3 M^2+3t^2 M+3t .
$$
If $j+k\le3t$ then $jk\le9t^2/4$, which contradicts this identity. Thus $j+k\ge M+3t$ and $jk<t^3 M+3t^2$. Since $2k\ge M+3t$, we get $j<2t^3$. When $t=1$ we must have $j=1$, contrary to the exclusion of the factor $P$. This finishes the proof. See [CubeFactors103](CubeFactors103.lean), [CubeGap103](CubeGap103.lean) and [rightFree103](Growth103.lean).

To get the two distinct primes when $t=1$, take $n$ to be the floor of the minimum right ratio and $r=1$. The upper divisibility must fail. Some ratio exceeds $n+3$ and the minimum is less than $n+1$. When $t>1$, take a center prime with ratio less than one and the prime with ratio greater than three from the cube case. A center prime cannot occur at either neighboring position.

## 2. A prime outside the common difference

Let $R=\operatorname{rad}(y(y+1)(y+2))$, $g_i=\gcd(a_i,b_i)$, $d_i=a_i/g_i$, $D=d_0d_1d_2$. Assume $R\mid\Delta$. Then each upper prime divides its lower counterpart by [upperInclusion95](../stage95/RadicalTest95.lean). A prime in a lower entry missing from its upper counterpart necessarily divides $D$ and misses $\Delta$.

[localEscape103](Local103.lean) proves the following test using only multiplicities of primes **present in the upper entries**.

| Position | Sufficient hypotheses, required together |
|---|---|
| Center | Every prime of $y+1$ has $\beta_{1p}\ge\alpha_{1p}$ |
| Right | For some common $n\ge0,r\ge1$, every prime of $y+2$ has $n\le r\rho_{2p}\le n+3$ |

Then some prime dividing $D$ and missing $\Delta$ occurs at the center or the right. If both positions had identical supports in the two blocks, the hypotheses would give $t=1$ and the forbidden right decomposition. The left entry enters only through the upper inclusion.

For that argument we need independence even when a lower prime is missing on the left. If $P,Q$ are dependent, write $P=z^a,Q=z^b$ with $0<a<b$. Upper inclusion at the center and [squareIndex98](../stage98/GapPower98.lean) imply $b=2a$. Thus $y=x(x+4)+2$. Every prime of $y$ divides $x$ and hence 2, forcing $x$ even. But $y+1=(x+1)(x+3)$ forces each prime of $x+3$ to divide $x+1$ and hence 2, impossible for odd $x+3>1$. This is [upperRightRank103](Local103.lean).

For an interval imposed on the three upper supports, [bandEscape103](Growth103.lean) gives a prime dividing $D$ outside $\Delta=mR$ without having to prescribe its position.

## 3. Quantitative constraints when intervals differ

A width $w$ at position $i$ means $a_i^n\mid b_i^r\mid a_i^{n+w}$ for some $n\ge0,r\ge1$. In this section assume a match. Put $K=\operatorname{lcm}(g_0,g_2)$, $M=g_1$, $t=d_1$.

| Interval hypothesis | Necessary conclusion | Lean |
|---|---|---|
| Width 3 on the right | $1<t$ and $x+1<4t^7$ | [rightLoss103](RightLoss103.lean) |
| Width 3 at the center | $1<d_0$ and $x<4d_0^7$ | [centerLoss103](RightLoss103.lean) |
| Width 2 on the right | $M+2t\le t^2$ | [squareFactors103](SquareFactors103.lean), [rightLoss103](RightLoss103.lean) |
| Width 2 on the left | $M\le t^2+2t$ | [leftBand103](Minus103.lean) |
| Width 2 at the center | $K<x+1$ and $2d_0d_2\ge x+2$ | [centerBand103, endpointsLoss103](SpanBand103.lean) |
| Width 2 at the center and on the right, with independent choices of $n,r$ | $(2D)^3>(x+1)(x+2)^3$ | [simultaneous103](SpanBand103.lean) |

For width 3 on the right, $jM+1\mid P^3$ and $jP-t(jM+1)=j-t$. Thus $jM+1$ divides $|j-t|^3$, which is nonzero. If $j<t$ then $M<t^3$. If $j>t$ then $M<j^2<4t^6$. See [cubeRemainder103](Remainder103.lean). Moving the argument one step left gives the center version.

For width 2 at the center set $P=x+1$, $Q=y+1$. The modulus $K$ divides $P^2-1$ and $P-Q$. As before, factor $P^2=UV$ using the two divisibilities. Both factors are congruent to 1 or both are congruent to $P$ modulo $K$. The smaller one lies strictly between 1 and $P$, so $K<P$. Since $g_0g_2\le2K$, this gives $x+2\le2d_0d_2$. Width 2 on the right gives $x+1=tM<t^3$, proving the last row. This is a lower bound for $D$ under two interval hypotheses. Neither hypothesis follows from a match alone by the arguments here.

## 4. Simultaneous inequalities for arbitrary exponents

For $1\le r\le s$ write $f_i=b_i^r/a_i^s=A_i/B_i$ in lowest terms and put $N=\prod_i A_i$, $D_{r,s}=\prod_i B_i$. Thus $D_{1,1}=D$. Set $X=x+1$ and $Y=y+1$. The three [mixed bounds](Mixed103.lean) hold for every $0<x<y$.
$$
\begin{aligned}
 X^2 &< s A_0 B_1^2 A_2,\\
 X^2 &< s(s+1) A_0 B_1 B_2,\\
 (x+2)^2 &< s^2 A_0 A_1 B_2 \qquad (r<s).
\end{aligned}
$$

To see why these mix the three positions, put $u=f_1/f_0$, $v=f_2/f_1$. Then $0<u<v<1$. After division by $f_0$, the second difference of $f_i$ is $(1-u)^2+u(v-u)$. The analogous expression for the reciprocal, normalized by $1/f_2$, is $(1-v)^2-v(v-u)$, strictly positive when $r<s$. Clearing the denominators gives positive integers. [Curvature103](Curvature103.lean) and [Convex103](Convex103.lean) prove the estimates used to bound these integers, including strict positivity.

In particular, when $4s\le x+2$, [mixedShort103](Mixed103.lean) gives
$$
 X^4\max(X^s,Y^r)<2s^2(s+1)^2 N D_{r,s}\min(X^s,Y^r).
$$
The version [mixedProduct103](Mixed103.lean) valid for every $s\ge r$ replaces the factor 2 by $(x+2)^s y^r/(x^s(y+2)^r)$. These statements by themselves cannot separate a match from other pairs.

One consequence in a match is [jumps103](Jumps103.lean). For $n\ge2$ in the range
$$
 (n+2)^2(x+2)^n\le y+2,\qquad (n-1)n\,y\le (x+1)^2x^{n-1}
$$
some ratio exceeds $n+2$ and some ratio is less than $n-1$. The two occurrences here need not be at different positions. This gives a separation greater than three throughout those height ranges.

## 5. What the previous width estimates contribute

With the weights, mass $A$ and bit length $L_i$ of [Stage 102](../stage102/Widths102.md), [uniformSlopes103](Uniform103.lean) proves that each position has one fixed pair of extremal primes $p,q$ working for every precision $k>0$.
$$
 \rho_{ip}-\rho_{iq}\ \ge\ \frac{4 L_i^2}{C_i A^2},\qquad (C_0,C_1,C_2)=(4,4,2).
$$
The integer proof uses [Slopes103](Slopes103.lean). A separate issue is whether the support inclusions and the identities for the common difference force incompatible estimates across positions. [Two tests of the limits of this approach](Relaxation103.md) give an integer construction with just one inclusion and an abstract model for finitely many gcd tests. Neither construction is a counterexample to #850.

## 6. Scope and reproducibility

The next obstruction to address is a decrease at the center together with a large increase elsewhere, or a center with no decrease and a widely spread right support. The local test does not handle these alternatives in full. An external result relevant to this split is [Xiru An, Theorem 1 and Proposition 2](https://hexagonmath.org/pdf/2612.10968v1). The restricted triple classification there would give a prime of multiplicity one at least 5 in each block of a match. The exceptional starts 1, 2 and 48 are excluded by [twoPrimes98](../stage98/GapIndependent98.lean), using the entry 49 in the last case. A simple prime in the upper block can have multiplicity one in the lower block as well. This observation alone does not force a decrease. No result from that manuscript is used by this Lean development.

Run the following from the repository root with Python 3.10+ and Lean 4.24.0, with Mathlib v4.24.0 and its packages on LEAN_PATH.

~~~sh
python3 stage103/verify103.py
python3 stage103/relax103.py
~~~

[verify103.py](verify103.py) builds 43 earlier modules and 17 new modules in a temporary directory, tests the types of 21 statements and audits all 46 public theorems in the new modules. The allowed axioms are propext, Classical.choice and Quot.sound. See the [Lean log](verification.log) and [integer example log](relax103.log). The written constructions in [Relaxation103.md](Relaxation103.md) are separate from the Lean proofs.
