# Stage 108 — A prime outside the lower triple

**Partial results for [Erdős #850](https://www.erdosproblems.com/850).** We prove two sufficient conditions for a prime to appear in an upper multiplier and be absent from **all three** lower entries. The first uses a multiplicative relation. The second allows full rank. Neither condition is known to be necessary for a match.

Let $0<x<y$ and write $X=x+1$, $Y=y+1$, $P=X^3-X$, $H=X^2-1=x(x+2)$. A match means termwise equality of prime supports between the triples starting at $x$ and $y$. The branch $D=1$ of [Stage 106](../stage106/README_ETAPA106.md) requires $x+i\mid y+i$ for $i=0,1,2$.

Assume $2(y-x)=TP$ with integral $T>2$. Such a $T$ exists for every match in this branch. Use the notation of [Stage 107](../stage107/README_ETAPA107.md),

$$
 A=\frac yx,\quad B=\frac YX,\quad C=\frac{y+2}{x+2},\quad
 E=T+1,\quad g=\gcd(T,2),\quad K=\frac{T-2}{g},\quad J=\frac T g,\quad s=\frac 2g .
$$

The step identity ensures the endpoint quotients are integers. The center is integral in each criterion below. The basic equations are

$$
 2A=2+TX(X+1),\qquad sB+K=JX^2,\qquad 2C=2+TX(X-1).
$$

## Two prime-production criteria

Under **either** of the following hypotheses there exist $i\in\{0,1,2\}$ and a prime $p$ such that

$$
\boxed{p\mid (y+i)/(x+i),\quad p\mid y+i,\quad p\nmid x(x+1)(x+2).}
$$

1. **Central square and a dependence.** $X^2\mid Y$ and the six numbers $(A,C,E,B,K,J)$ are multiplicatively dependent. This means two monomials with different nonnegative exponent vectors coincide. See [newPrime108](Main108.lean) and [squareRank108](Rank108.lean).
2. **Central cubic and a small cofactor.** $X^3\mid 2Y$. For some integer $L>0$, $E\mid LAC$, and either $2L(X+2)\le X^2$ or both $2L\le X^2$ and ($3\mid X$ or $3\nmid E$). The smallest possible $L$ is $E/\gcd(E,AC)$. See [newPrimeCost108](Cost108.lean). The parameter called D in this Lean lemma denotes the cofactor $L$ only.

The conclusions require no prior prime-support hypothesis. Indeed if all three lower entries divide the corresponding upper entries, then every prime of $P$ divides $y-x$. If a prime of $y+i$ is missing from $x+i$, it therefore cannot divide $P$. The proof [outside108](Main108.lean) implements this step and the two criteria supply the contradiction to a match.

### Examples testing the hypotheses

| $X$ | $T$ | $y$ | Rank | $L$ | Witness |
|---:|---:|---:|---:|---:|---|
| 8 | 34 | 8575 | 5 | 1 | $A=35^2=E^2$ and $5\mid A$, $5\nmid P$ |
| 9 | 38 | 13688 | 5 | 39 | $B=39^2=E^2$ and $13\mid B$, $13\nmid P$ |
| 12 | 40754 | 34966943 | 6 | 57 | $2L=114<144$ and $5\mid C$, $5\nmid P$ |
| 9 | 4619 | 1662848 | 6 | 3 | $2L(X+2)=66<81$ and $7\mid C$, $7\nmid P$ |

These are nonmatches. The last two examples show why permitting a cofactor matters.

## Proof of the central square criterion

Assume a match, $X^2\mid Y$, and a dependence. [Stage 107](../stage107/Five107.lean) implies the rank is exactly five. The central equation gives $X\mid K$. The proof splits into three exhaustive cases.

**If $9\nmid K$**, a prime $q$ with $\nu_q(Y)>6\nu_q(X)>0$ exists by Stage 106. Its square divides $K$, so $q\ne3$. The [rank-five propagation lemma](../stage107/Threshold107.lean) gives $\nu_p(K)=2\nu_p(X)$ for all primes $p\mid K$ outside 3. Thus $K=X^2$, $K=3X^2$ or $3K=X^2$. Writing $uK=vX^2$ with $u,v\in\{1,3\}$, the central equation at $q$ forces $v\equiv us\bmod q^2$. These small values force equality, even for $q=2$. Then $K=sX^2$, giving $Y=X^5$, excluded by [rankTwo98](../stage98/GapRank98.lean). See [fullSmallK108](MainSmallK108.lean).

**If $9\mid K$ and $3\nmid X$**, put $M=E/3$. We have $M\equiv1\bmod3$. Exactly one of $A,C$ contains 3 and its valuation is one. Removing this factor gives two coprime integers larger than $M$. A dependence forces a product of powers of these reduced endpoints to equal a positive power of $M$. Splitting into coprime blocks shows $M$ divides their product and hence $E\mid AC$. This contradicts [fullRankEdge108](RankEdge108.lean). The argument also gives $E\mid H$ under rank five without the square divisibility. See [BridgeStrip108](BridgeStrip108.lean) and [FullStrip108](FullStrip108.lean).

**If $9\mid K$ and $3\mid X$**, the simultaneous endpoint lift below gives $K<X$. This contradicts $X\mid K$. See [nineRank108](Large108.lean).

### How the lift starts

Assume the third case and rank five, temporarily dropping $X^2\mid Y$. Then $3\nmid AC$. The central pair $B,K$ is independent by the [negative Pell obstruction](../stage107/Center107.lean) for even $T$. For odd $T$, a common base $B=q^b,K=q^a$, $b>a$, would give
$$
K(2q^{b-a}+1)=(K+2)X^2.
$$
After division by $K+2$ the two coprime factors of $X^2$ are squares. Writing $2q^{b-a}+1=(K+2)z^2$ gives $1\equiv2z^2\bmod3$, impossible. See [OddBase108](OddBase108.lean).

With $E=3M$, separating the primes of $M$ from those of $BKJ$ forces
$$
 A^m C^n=M^d,\qquad d>0.
$$
In fact $M=UV$ with $U,V>1$ coprime, $A^m=U^d$ and $C^n=V^d$. For every $k$, $U^k\le A$ implies $U^k\mid A$, by raising both sides to $d$ and comparing exponents. The other block works in the same way. Since $A>C$ this gives
$$
 \boxed{M^k\le2^k C\quad\Longrightarrow\quad M^k\mid AC.}
$$
See [Isolate108](Isolate108.lean) and [Block108](Block108.lean). The block letters are local to this argument.

The polynomial identity
$$
4AC+3H=12M+(9M^2+6M)H+(3M-1)^2H^2
$$
now starts a recurrence. First $M\mid AC$ forces $M\mid H(H-3)$. Every prime of $M$ divides $H$ and $3\nmid M$, so $M\mid H$. Since $C>MH$, we get $M^2\mid AC$. This implies $H/M\equiv4\bmod M$. Equality $H/M=4$ is impossible modulo 3. Thus $H>M^2$ and $M^3\mid AC$. This initialization is proved in [Start108](Start108.lean) and [Seed108](Seed108.lean).

[The next lift](HeightThree108.lean) yields $3H\equiv 12M+40M^2\bmod M^3$. Together with the [small cases](SmallThree108.lean) it gives
$$
 3H\ge 12M+40M^2+2M^3.
$$
As $K<3M$, this implies $K<X$. The [general recurrence](LiftThree108.lean) is conditional on the corresponding power dividing $AC$. [large108](Large108.lean) connects the rank assumption to the explicit lifts through order ten. For example $M\ge224532838$ implies $M^{10}\mid AC$ and $M^{10}<6561H$, so $X>M^5/81$. No unrestricted iteration to a contradiction is claimed.

## A rank-free obstruction

For a match with $D=1$ write $G=\gcd(E,H)$ and now use $U=E/G$, $V=H/G$. These are the reduced numerator and denominator of $E/H$. Define $F=4U-3V$ and $R=U+3V$. The integer $Z=4AC/G$ satisfies
$$
Z=F+GV(2U+V)+G^2V(U^2-2UV)+G^3U^2V^2,
\qquad 2VB=R-(2U+V)X^2+UX^4.
$$
In particular $\gcd(Z,G)=\gcd(F,G)$ and $\gcd(2B,X^2)=\gcd(R,X^2)$. Every prime of $AC/\gcd(G,AC)$ divides $F$, and every prime of $B$ divides $R$.

For the simultaneous high primes $p,q,r$ supplied by Stage 106 write $\alpha=\nu_p(x)$, $\beta=\nu_r(x+2)$ and $\gamma=\nu_q(X)$. Then [compressEdge108](CompressEdge108.lean) gives
$$
 p^\alpha r^\beta\mid F,\qquad
 p^{2\alpha}r^{2\beta}\mid 2F+H(8U-V),\qquad
 q^{2\gamma}\mid R,\qquad
 R\equiv X^2(2U+V)\pmod{q^{4\gamma}} .
$$
Both endpoint expressions are nonzero. The same reduced pair $U,V$ controls all three positions.

For $E\mid LAC$, reduction modulo $E$ gives $E\mid H L(H-3)$. Therefore $U\mid L(H-3)$ and $W=U/\gcd(U,L)$ divides both $H-3$ and $AC$. Every prime of $AC$ divides $G$, so all primes of $W$ divide $H$ and $H-3$ together. Thus $W$ is a power of 3 dividing $(x-1)(x+3)$. Since 3 cannot divide both factors, $W\le x+3$. If $3\mid X$ or $3\nmid E$, then $W=1$. This proves [residual108](Cofactor108.lean).

If $X^3\mid2Y$, then $X^2\mid 2B$ and hence $X^2\mid U+3V$. Two distinct endpoint primes give $G\ge6$, so $3V\le H/2$ and $2U>X^2$. Since $U\le LW$, the cofactor bounds of [cost108](Cost108.lean) follow. This proof applies at every rank.

## Further restrictions and scope

- Any remaining rank-five match in this branch has **different** central primes $p,q$ with $1\le\nu_p(Y)/\nu_p(X)<2$ and $\nu_q(Y)/\nu_q(X)>6$. See [splitCenter108](Rank108.lean). If $3\nmid X$, one can choose a prime with unchanged multiplicity and $p\nmid K$ by [fixedSmallK108](FixedSmallK108.lean).
- For odd $T$, assume either that $K$ is a prime power or that the six numbers are dependent and $3\nmid K$. Then $T\equiv3\bmod48$, $K=w^2$, $X=wZ_0$ with $\gcd(w,Z_0)=1$, and every prime of $K$ is $\pm1\bmod8$. For **every** $n$ with $2^{n+2}\le K$ one has $K^{n+1}<B$, $K^n<X^2$ and $(2T+2)^n<C$. Writing $K=q^a$, $B=q^b$ in a common base, the nonzero integer $(-2)^k-q^{ak-b}$ is divisible by $T$ for $k=\lceil b/a\rceil$. Its size yields the bounds. See [MainOdd108](MainOdd108.lean) and [RisesOdd108](RisesOdd108.lean).
- The conditions above do not exclude every match. In particular there is no general proof that $X^2\mid Y$, that the six integers are dependent, or that the cofactor is small enough. The branch with a decrease in a prime multiplicity is separate.

## Reproduction

Use Lean and Mathlib v4.24.0, leanc and Python 3.10+ with Mathlib and its packages on LEAN_PATH. From the stage108 directory run

~~~sh
python3 verify108.py
python3 check108.py
~~~

The [verifier](verify108.py) traverses 189 earlier modules and 47 new modules by default. The [recorded run](verification.log) used --prebuilt for earlier stages and rebuilt the 47 new modules in an isolated directory. The audit checks 31 statement types and all 82 public theorems. Only propext, Classical.choice and Quot.sound or subsets occur. The prior 36 Stage 107 modules were also rebuilt separately.

The [independent integer checks](check108.py) use exact rational rank calculations and gcd tests. For $7\le X\le192$ the square test uses $T=2+dX$ for $1\le d\le512$ where $X\mid K$. Of 71,424 cases, 188 had a dependence, including two with $Y\ne X^5$. The cubic test uses $T=2+dX^2$ for $1\le d\le256$. Of 47,616 cases, 783 satisfied the cofactor criterion, all with $L>1$. Every qualifying case in both tests had a prime outside $P$. The families can overlap. See [check108.log](check108.log). These computations supply no Lean proof input.

