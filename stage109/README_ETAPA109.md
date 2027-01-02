# Stage 109 — An unchanged central prime for every rank-five match with termwise divisibility

**Partial results for [Erdős #850](https://www.erdosproblems.com/850).** We close the remaining cases of the unchanged central prime assertion in [Stage 108](../stage108/README_ETAPA108.md). A separate result replaces a cubic divisibility by a square in a criterion that works in every rank. The general problem remains open.

Write $0<x<y$, $X=x+1$, $Y=y+1$, $P=X^3-X$, $H=X^2-1$. A match means that $x+i$ and $y+i$ have the same prime divisors for $i=0,1,2$. Initially assume **termwise divisibility**, meaning that each $x+i$ divides $y+i$. This is $D=1$ in [Stage 106](../stage106/README_ETAPA106.md). For a match in this branch, $2(y-x)=TP$ with integral $T>2$. Put

$$
A=y/x,\quad B=Y/X,\quad C=(y+2)/(x+2),\quad E=T+1,\quad
g=\gcd(T,2),\quad J=T/g,\quad K=(T-2)/g,\quad s=2/g.
$$

We use $sB+K=(K+s)X^2$, $2A=2+TX(X+1)$ and $2C=2+TX(X-1)$. The rank is the multiplicative rank of $(A,C,E,B,K,J)$. By [Stage 107](../stage107/Five107.lean), a dependence in a match with termwise divisibility forces rank five.

## 1. The central result

[fixed109](Fixed109.lean) proves that a dependence in such a match forces

$$
\boxed{\exists\,p\text{ prime}:\quad p\mid X,\quad p\nmid K,\quad \nu_p(Y)=\nu_p(X).}
$$

There is no restriction on the power of 3 dividing $K$, the parity of $T$, or the prime multiplicities. At the same time [noLoss106](../stage106/README_ETAPA106.md) supplies a different prime $q$ with $\nu_q(Y)>6\nu_q(X)>0$. Thus the central entry contains both an unchanged and a strongly increasing multiplicity.

In particular, suppose the step identity and termwise divisibility hold and the six numbers are dependent. If $\operatorname{rad}(X)\mid K$, [newPrime109](Fixed109.lean) produces a prime dividing an upper multiplier and absent from **all** of $P$. The implication needs no prior assumption of matching supports. The earlier criterion $X^2\mid Y$ implies $X\mid B$, hence $X\mid K$. The new hypothesis asks only for prime support containment.

For instance $X=8,T=26,y=6559$ gives $(A,C,E,B,K,J)=(937,729,27,820,12,13)$. Here $C=E^2$ and $\operatorname{rad}(8)\mid12$, while $8\nmid820$. The prime 5 divides $B$ and is absent from $7\cdot8\cdot9$.

### Proof when 3 divides K exactly once

If $3\nmid X$ use [fixedSmallK108](../stage108/FixedSmallK108.lean). If $3\mid X$ but $3\nmid K$, use $p=3$. For any $p\mid X$ with $p\nmid K$ the central equation rules out $p\mid B$.

Suppose $3\mid X$, $3\mid K$, $9\nmid K$. The central equation gives $\nu_3(B)=1$. A high central prime has its square dividing $K$ so it differs from 3. Vanishing valuation minors outside 3 give a common power base after removing 3 from $K,B$. Using [threshold107](../stage107/Threshold107.lean) at the high prime gives

$$
K=3q^a,\qquad B=3q^{a+n},\qquad 3\nmid q,\qquad q>1,\quad a>0,\quad 2n>3a.
$$

Here $q$ can be composite. Since $\gcd(K,J)=1$, the equation implies $s q^n+1=(3q^a+s)U$ and $X^2=3q^aU$. The factors $q^a$ and $3U$ are coprime. Consequently $q^a=w^2\equiv1\bmod3$ and $U=3Z^2>1$. See [Base109](Base109.lean), [Shape109](Shape109.lean) and [Square109](Square109.lean).

**Odd $T$ is impossible in this case.** Write $M=q^a+1=E/3$. The [endpoint argument](Link109.lean) extends the first lift of Stage 108 to $3\nmid M$, yielding $M\mid H$. Now $q$ is odd, $M\equiv2\bmod4$, and $X$ is odd. Hence $2M\mid H$. From $2(B-1)=TH$ we get $B\equiv1\bmod M$. Raising to $a$ gives $1\equiv3^a(-1)^{a+n}\bmod M$, impossible because $1<3^a<q^a$. See [singleEven109](OddSingle109.lean).

**Even $T$.** Suppose all primes of $X$ divide $K$. Every prime of $U$ then divides $3q^a$ and is coprime to $q$, so $U=3^k$. From $q^n+1=(3q^a+1)U$ we have $q\equiv-1\bmod3$, $n$ odd and $a\ge2$, hence $n\ge5$. Even $q$ would imply $1\equiv3Z^2\bmod4$, so $q\ge5$. Lifting the exponent at 3 gives $U\le(q+1)n$. Also $q^a\mid U-1$ since $n>a$. For $q,n\ge5$ induction gives

$$
q^n>\big(3(q+1)n+1\big)(q+1)n\ge(3q^a+1)U=q^n+1.
$$

This proves the assertion. See [EvenBound109](EvenBound109.lean) and [EvenSingle109](EvenSingle109.lean).

### Proof when $3\mid X$ and $9\mid K$

Assume again every prime of $X$ divides $K$. With $M=E/3\equiv1\bmod3$, each prime of $X$ divides $M-1$. If $2\mid X$, then $4\mid M-1$. Stage 108 gives $K<X$ and a splitting $M=UV$ with $A^m=U^d$, $C^n=V^d$ and $d>0$. Letters used for the blocks are local to this argument.

The useful extra step is to take a valuation at **one** prime of each endpoint. From $A^m=U^d$ choose $p\mid A$, put $a=\nu_p(A)$ and $u=\nu_p(U)$. Then $ma=du$ and $U^a=A^u$, with $2^a\le A$. Likewise $V^c=C^v$ with $2^c\le C$. Here $A,C\equiv1\bmod X$, since either $T$ or $x$ is even. Therefore
$$
 M^{ac}\equiv1\pmod X,\qquad X\mid2(M-1)ac.
$$
The second assertion follows prime by prime by lifting the exponent. With $j=\max(a,c)$ we have $X\le2Mj^2$, $2^j\le8X^3$. For $M\ge3538$ the fifth-order lift of Stage 108 gives $M^5<27X^2$, hence $M^3<108j^4$. Combining the bounds gives $j<120$, $M<3538$ and $X<102000000$. See [BlocksThree109](BlocksThree109.lean), [BoundThree109](BoundThree109.lean) and [finiteThree109](MainThree109.lean).

The remaining test is
$$
\begin{gathered}
10\le M<3538,\quad M\equiv1\pmod3,\quad 0<X<102000000,\quad 3\mid X,\\
\operatorname{rad}(X)\mid M-1,\qquad 3(X^2-1)\equiv12M+40M^2\pmod{M^3}.
\end{gathered}
$$
There is **no** such pair. The [Lean checker](KernelThree109.lean) starts at 3 and enumerates products of prime factors of $M-1$ below the bound. [SupportThree109](SupportThree109.lean) proves coverage by the factor list and [WalkThree109](WalkThree109.lean) proves coverage by the recursion. [BatchThree109](BatchThree109.lean) joins 98 blocks of 12 rows, reduced in the kernel with `decide +kernel`. The final [unchangedThree109](CheckedThree109.lean) discharges the finite hypothesis of [fixedThree109](FixedThree109.lean).

[checkThree109.py](checkThree109.py) checks this independently in both directions. Starting with the support condition gives 571,046 pairs. Starting with the lifted congruence gives 420,332 pairs. Their intersection is empty. Neither count is a proof input.

## 2. A prime outside the lower triple in any rank

Suppose $2(y-x)=TP$, $X^2\mid2Y$, $L>0$ and $E\mid LAC$. Under **any one** of the following conditions [newPrimeFree109](MainFree109.lean) produces a prime dividing an upper multiplier and absent from $P$.

- $L=1$.
- $9L^2\le X$ and at least one of $3\mid X$ or $3\nmid E$ holds.
- There is $Q\mid X$ with $Q\ge3L$ and $QX^2\mid 2Y$.

In the Lean statement the cofactor is named D. The minimum $L$ is $E/\gcd(E,AC)$. For $L=1$ this replaces $X^3\mid 2Y$ in [newPrimeProduct108](../stage108/Main108.lean) by $X^2\mid 2Y$.

To see the constraint on $Q$, assume a match and set $G=\gcd(E,H)$, $U=E/G$, $V=H/G$. The central square gives $U+3V=mX$. Each admissible $Q$ divides $m$, as does the full prime power $q^{\nu_q(X)}$ for every central prime with $\nu_q(Y)>6\nu_q(X)>0$. With $d=(T-2)/X$ we have
$$
GU=dX+3,\qquad Gm=3X+d,\qquad dmX+3m=3UX+dU.
$$
[SplitFree109](SplitFree109.lean) gives $U\le L$ or a correction factor $W$ supported at 3 dividing $X-2$ or $X+2$. [BoundFree109](BoundFree109.lean) handles both cases, obtaining $L>1$ and $Q<3L$ for the indicated prime powers or divisors. When $U\le L$ and $9L^2\le X$, the last identity forces $d=3$, $m=U$, and the high prime power is 3. [ExceptionFree109](ExceptionFree109.lean) rules this out using $2(y+2)=(x+2)^2(3x^2+2x+1)$.

For example $(X,T,y,L)=(7,9,1518,1)$ and $(41,4471,153981280,2)$ have rank six and fail the cubic divisibility. The first has $11\mid A$ and the second $43\mid A$, each absent from $P$.

## 3. What the rational step can and cannot prove

For **any** matching pair reduce $2(y-x)/P=t/D$ to lowest terms. Here $D$ denotes that denominator and may differ from the product of denominators in Stage 106. Define
$$
R=\frac{X^2}{\gcd(X^2,2DY)},\qquad U=\frac{t+D}{\gcd(t+D,H)}.
$$
[universal109](Pair109.lean) gives
$$
 X<\max\{9D^2R^3U,\;6DR^3U^2\}.
$$
The [general comparison](Rational109.lean) works even for unreduced steps and arbitrary positive factors satisfying $X^2\mid 2DRY$ and $t+D\mid UH$.

There is an important limitation. For a reduced nonintegral step this estimate already follows from the integer identities without using equality of supports. It gives **no additional exclusion for that region**. Indeed put $F=\gcd(X,R)$, $Z=X/F$. The center gives $Z\mid t-2D$ in the integers. If the bound fails then $Z>2D$, so either $t=2D$ or $t-2D=dZ>0$. In the second case set $E'=dZ+3D$. Polynomial division gives
$$
 E'\mid U(3DF^2Z+d),\qquad Ud^2\equiv U(3DF)^2\pmod{E'}.
$$
From $Z\ge2U$ the divisibility gives $d<6DF^2U$. Both residues are smaller than $E'$ under the assumed failure of the bound, so $d=3DF$. The only possible steps are therefore 2 and $3X+2$. Both are integral. The first would give $Y=X^3$. For the second, the step gives termwise divisibility, and a high central prime must be 3. The same endpoint contradiction as in Section 2 applies. See [Scaled109](Scaled109.lean). A useful next test for mixed multiplicities must exploit more than the two raw divisibilities in this comparison.

## 4. An additional endpoint computation

For odd $T$ with $K$ a prime power, or odd $T$ with $3\nmid K$ and a dependence, a separate argument gives an unchanged odd prime in at least one endpoint. The [Lean reduction](FixedOdd109.lean) leaves an explicit second disjunct. The [external sieve](checkOdd109.py) eliminates it by exhausting exponent classes, with two implementations agreeing on 107,821 local tests. See [the argument](Odd109.md) and [the output](checkOdd109.log). **This last elimination is outside Lean.** The central result and Sections 2–3 do not depend on it.

## Reproduction and scope

With Lean and Mathlib v4.24.0, leanc, Python 3.10+ and Mathlib and its packages on LEAN_PATH, run from stage109

~~~sh
python3 verify109.py
python3 check109.py
python3 checkThree109.py
python3 checkOdd109.py
~~~

The [verifier](verify109.py) traverses 236 earlier modules and 42 new ones by default. The [recorded run](verification.log) used `--prebuilt` for the older modules and rebuilt every new module in an isolated directory. The 47 Stage 108 modules were also rebuilt separately. Fifteen example signatures and all 58 public theorem dependencies passed the audit. Only propext, Classical.choice and Quot.sound, or subsets, occur.

[check109.py](check109.py) tests the two prime criteria on integer examples with $7\le X\le256$, $1\le d\le256$. For $T=2+d\,\operatorname{rad}(X)$ it filters for integral quotients and $\operatorname{rad}(X)\mid K$. Of 48,000 cases, 11,784 lack $X^2\mid Y$, and ten of those have rank five. For $T=2+dX$ the cofactor criterion applies in 375 cases, including 372 without $X^3\mid2Y$. Every qualifying case tested had an outside prime. The script also checks the exceptional steps of Section 3 on 483,834 rational representations, counting repetitions. See [check109.log](check109.log) and [checkThree109.log](checkThree109.log).

The central result still allows a rank-five match with one unchanged central prime and a different high prime. Rank six outside the cofactor criteria and the general branch with losses of multiplicity also remain open.
