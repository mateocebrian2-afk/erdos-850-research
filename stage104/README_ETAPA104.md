# Stage 104 — Two distinct primes with multiplicity ratios more than three apart

**Partial result on [Erdős #850](https://www.erdosproblems.com/850).** Let $0<x<y$ be integers. For $i=0,1,2$ write $a_i=x+i$, $b_i=y+i$, $\alpha_{ip}=\nu_p(a_i)$ and $\beta_{ip}=\nu_p(b_i)$. A match means that $a_i$ and $b_i$ have the same prime divisors at each position. On this common support put $\rho_{ip}=\beta_{ip}/\alpha_{ip}$.

## Main theorem

**Every match has two occurrences with distinct primes $p\ne q$ such that**
$$
 \boxed{\rho_{ip}>\rho_{jq}+3.}
$$
The positions may coincide. There is no restriction on the height, the number of primes or their multiplicities. See [distinct104](Distinct104.lean) and its [integer formulation](OddBand104.lean).

A related theorem holds even without a match. For every $r\ge1$ and $n\ge0$, it is impossible to have all three chains
$$
 a_i^n \mid b_i^r \mid a_i^{n+3r}\qquad (i=0,1,2).
$$
[Stage 103](../stage103/README_ETAPA103.md) treated $n+3$ in the last exponent. The factor $r$ in [absolute104](Width104.lean) permits every rational translate of an interval of length three. Since the minimum of the ratios of a match is rational, this rules out containment in **any real interval of length three**. [Section 5](#5-excluding-every-translate-of-width-three) explains the argument.

**Test for a missing prime.** Suppose every prime of $b_i$ divides $a_i$ at each position. Compute the ratios only at the primes of the upper entries. If their maximum minus their minimum is at most 3, then some prime divides the product $D$ of the reduced denominators but misses $y-x=mR$. Indeed, take the minimum as $n/r$ in [widthEscape104](Width104.lean). A missing prime is a witness that this pair fails the match condition. The theorem does not show that every candidate passes the hypothesis of the test.

## 1. Localization of large rises and drops

**Theorem.** Every match satisfies at least one of the following conditions.

1. Some occurrence has $3\beta_{ip}>10\alpha_{ip}$.
2. **At every position** $i$ there is a prime $p$ with $\alpha_{ip}>2\beta_{ip}$.

The second alternative requires three distinct primes. Only 2 could be shared by two positions, and a drop of this kind would make both endpoints divisible by 8. The alternatives can overlap. [all104](All104.lean) proves the disjunction with no height, rank or support-size hypotheses.

There is also a localization result independent of any upper bound on the center increases. If no center prime drops beyond a factor of two, then some **endpoint** has $\beta_{ip}>3\alpha_{ip}$. See [forcedEndpoint104](Main104.lean). The prime giving the ten-thirds bound could be at the center. These conclusions need not use the same prime.

### What changes in the search for a missing prime

Put $X=x+1$, $Y=y+1$, $P=X^3-X$, $Q=Y^3-Y$, $\Delta=y-x$, $R=\operatorname{rad}(Q)$. For the tests below assume $\Delta=mR$. This is equivalent to inclusion of every upper support in its lower counterpart by [upperInclusion95](../stage95/RadicalTest95.lean). Set
$$
 g_i=\gcd(a_i,b_i),\quad d_i=a_i/g_i,\quad n_i=b_i/g_i,\quad D=d_0d_1d_2.
$$
A prime of $a_j$ absent from $b_j$ divides $D$ and misses $mR$.

[oneRowEscape104](All104.lean) uses only conditions at primes present in the **upper** block. Suppose $3\beta_{ip}\le10\alpha_{ip}$ throughout that block. Pick any one position $i$ at which every upper prime satisfies $\alpha_{ip}\le2\beta_{ip}$. Then a prime dividing $D$ outside $\Delta$ is found at $i$ or at the center. When $i=1$ the missing prime is necessarily at the center.

The other test [endpointEscape104](Main104.lean) needs the same drop condition at upper center primes together with $y\mid x^3$ and $y+2\mid(x+2)^3$. Here the center increases are completely unrestricted. The missing prime is at the center.

## 2. A quadratic congruence using both endpoints

Write $G=g_1$, $d=d_1$, $n=n_1$, so $X=Gd$, $Y=Gn$, $d<n$ and $\gcd(d,n)=1$. Take any $E>0$ with
$$
 y\mid Ex^3,\qquad y+2\mid E(x+2)^3 .
$$
The least such $E$ is the lcm of the two endpoint excesses $b_i/\gcd(b_i,a_i^3)$. Put $T=Y^2-1$ and $C=2E$. As $y,y+2$ both divide $E\Delta^3$, their gcd divides 2 and $T$ is coprime to $G$, we get
$$
 T\mid C(n-d)^3 .
$$
The factor 2 covers the shared endpoint prime. See [stepMultiple104](Endpoint104.lean), valid at all exponents.

The useful identity is
$$
 n^2 A=(3n+d)(n-d)^3-d^4 T,
 \qquad A=3n^2-8nd+6d^2-G^2d^4 .
$$
Thus $T\mid CA$. Both cancellations are essential, first $G^3$ in the common difference, then $n^2$ in the identity. [bridgeResidue104](Bridge104.lean) uses a congruence of nonnegative integers.

**Why the remainder cannot vanish.** Every prime of $n$ divides $G$ by upper inclusion. If $A=0$, then $d\mid3$ by coprimality. Even $n$ forces even $G$, impossible modulo 4. Every prime of $n$ divides 6, so $n$ is a power of 3 and $d=1$. Reduction modulo 9 rules out $9\mid n$. This leaves exactly $(G,d,n)=(3,1,3)$, or $(x,y)=(2,8)$. The prime 5 divides 10 and misses 4. See [vanishing104](Nonzero104.lean) and [centralNonzero104](Bridge104.lean).

If $A>0$, use $8nd-6d^2\ge2$ in $T\le CA$. If $A<0$, use $3n^2-8nd+6d^2=(n-2d)^2+2(n-d)^2\ge2$ in $T\le-C A$. This yields
$$
 \boxed{G^2<6E\quad\text{or}\quad n^2<2Ed^4.}
$$
In the original variables [centerBridge104](Bridge104.lean) gives $X^2<6Ed^2$ or $Y^2<2EX^2d^2$. If a positive $B$ covers all center drops on the upper support, meaning $\alpha_{1p}\le\beta_{1p}+\nu_p(B)$ for $p\mid Y$, absence of a missing center prime implies $d\mid B$. Consequently
$$
 6EB^2\le X^2,\qquad 2EX^2B^2\le Y^2
$$
together force a missing prime specifically at the center. See [quantitativeEscape104](Main104.lean).

The same first divisibility gives $G^3<2EY$. Hence the second alternative implies $G^4<8E^3d^4$. If $X\mid Y^2$ then $d\mid G$. A prime $p\mid n$ exists, divides $G$ and misses $d$, so $2d\le pd\le G$. For $E=1$ this excludes $G^4<8d^4$. The other possibility $G^2<6$ forces $G=2,d=1,x=1$, contrary to upper inclusion. This proves the claimed endpoint localization. See [Balance104](Balance104.lean).

## 3. Simultaneous inequalities for rises and drops

Define
$$
 e_i=\frac{b_i}{\gcd(b_i,a_i^3)},\quad
 S_j=\prod_{i=0}^2\frac{b_i}{\gcd(b_i,a_i^j)},\quad S=S_3,\quad
 N=S_1,\quad Z=\frac X{\gcd(X,Y^2)} .
$$
Here $e_i$ records the part beyond the cubic power in row $i$. Use $\epsilon=\gcd(x,2)$, $s=\epsilon D$ and the positive integer $t$ determined by $s\Delta=tP$. Equivalently $t=\Delta/\operatorname{lcm}(g_0,g_1,g_2)$, since the only possible common factor between distinct gcds is the shared 2 at the endpoints. Also $\epsilon N\Delta=tQ$.

For $H_k=\gcd(\Delta,d^k)$, [mixedDiv104](Three104.lean) gives, for any $k,a\ge0$,
$$
 H_k^a t^{a+1} Q\mid\epsilon S_{a+1}\Delta^{a+1}.
$$
Indeed $H_k t\mid\Delta$ and $\gcd(H_k t,N)=1$. Combine these with $S_{a+1}\gcd(N,\Delta^a)=N$. At $a=2$ let $M=H_k^2t^3$ and $C'=\epsilon S$. The positive integer $J=C'\Delta^3/Q$ is a multiple of $M$ and $0<(C'-J)Y<3C'X$. Thus
$$
 M<C',\qquad \big(1+((C'-1)\bmod M)\big)Y<3C'X .
$$
In particular **any prime** $p\mid d$ with $p^2t^3\ge\epsilon S$ must be missing from the upper center. Otherwise $p\mid H_1$. This is [costEscape104](Three104.lean).

Take $E=e_0e_2$. The positive determinant
$$
 F=(x+2)^3 y-x^3(y+2)=(6X^2+2)Y-2X(X^2+3)
$$
satisfies $G\mid F$ and $T\mid EF$, so $GT\mid EF$. Using $FY<(6X^2+2)T$ gives $GY<E(6X^2+2)$. Combine this with $G^3<2EY$ to get $X<4Ed^2$ in [Geom104](Geom104.lean). Substituting $d=ZH_1$ and writing $W=SZ$ gives
$$
 Xt^3<4\epsilon ESZ^2\le8W^2 .
$$
Combining the bound on $H_1^2t^3$ with the quadratic congruence in Section 2 yields
$$
 X^2t^3<12W^2\qquad\text{or}\qquad Y^2t^3<4X^2W^2 .
$$
See [Joint104](Joint104.lean) and [global104](Main104.lean).

There is an even-power version of the endpoint argument. If $k$ is even and $b_i\mid E a_i^k$ for both endpoints, $J_k=2E(n-d)^k/T$ is integral and
$$
 n^2\mid (kn+d)J_k+2Ed^{k+1}.
$$
The right side is strictly positive. [Even104](Even104.lean) uses $F_j=(jn+d)(n-d)^j$ and $F_{j+1}+dF_j=(j+1)n^2(n-d)^j$.

## 4. Why ten thirds forces three separate drops

Assume $3\beta_{ip}\le10\alpha_{ip}$ at all primes present above. Then $e_i^{10}\mid b_i$, since $10\max(\beta_{ip}-3\alpha_{ip},0)\le\beta_{ip}$. We will use the actual spacing of the three upper integers.

**Center.** If $X\mid Y^2$, then $Z=1$. The preceding inequalities give $X<4\epsilon(e_0e_2)S$ and $Y<3\epsilon SX$, hence
$$
 Y<48(e_0e_2)^3e_1^2 .
$$
For $u=\max_i e_i$, this gives $u^{10}\le Y+1\le48u^8$, so $u\le6$. No two excesses can coincide at a value above 1, as their tenth power would divide 1 or 2. Checking the inequality $u^{10}\le48(e_0e_2)^3e_1^2$ with these restrictions among the $6^3$ triples leaves only $(1,1,1)$. This contradicts [noCube103](../stage103/NoCube103.lean). Thus $X\nmid Y^2$ by [strict104](Strict104.lean).

**One endpoint.** Suppose $a_i\mid b_i^2$ at $i=0$ or $2$. In this paragraph set $E=\prod_{j\ne i} e_j$. For the two remaining rows take their difference
$$
 \frac{(a+1)^3}{b+1}-\frac{a^3}{b},\qquad
 (a,b)=\begin{cases}(x+1,y+1)& i=0,\\(x,y)&i=2.\end{cases}
$$
Subtract 3 for $i=0$ and add 3 for $i=2$. The numerator over $b(b+1)$ is divisible by $g_i$. In the subtraction case a zero would make $9x^4+42x^3+69x^2+36x+4$ a square. For $x\ge4$ it lies strictly between the squares of $3x^2+7x+3$ and its successor. The remaining three positive values are checked directly. The addition case is positive.

The estimates from [Side104](Side104.lean) and [SideCost104](SideCost104.lean) are
$$
 g_i Y\le12E(X^2+Y),\qquad g_i^3<8EY,\qquad d_i^2<8S.
$$
For the last bound $d_i\mid\Delta$ and $\gcd(d_i,N)\mid2$, so $d_i^2\gcd(N,\Delta^2)\le4\Delta^2$. Use $S\gcd(N,\Delta^2)=N$ and $Q/N\le2\Delta$. Keeping the possible shared factor of 2 gives the stated constant. Combining the three estimates yields
$$
 X<126ES,\qquad Y<756ES^2.
$$

Order the excesses as $u\ge b\ge c\ge1$. The upper integer corresponding to $u$ equals $w=k u^{10}$ with $k\ge1$. Then
$$
 k u^{10}\le Y+1\le756(ub)(ubc)^2\le756u^3 b^5 ,
 \qquad k u^7\le756 b^5,\qquad u\le27 .
$$
For $b\ge2$ the integer $b^{10}$ must divide one of $w\pm1,w\pm2$. There are 568 possible triples $(u,b,k)$ under these bounds and every one of the 2,272 remainders is nonzero. [Check104](Check104.lean) proves this by kernel reduction. Therefore $b=c=1$, $u^7\le756$, and $S\le2$. See [Tenth104](Tenth104.lean).

The center argument already gives $d>1$. Any prime $p\mid d$ now satisfies $p^2t^3\ge4\ge\epsilon S$, forcing a missing center prime. Consequently in a match **none** of the three divisibilities $a_i\mid b_i^2$ can hold under the ten-thirds bound. This proves the disjunction in Section 1. For the localized test, if the selected divisibility fails but every upper prime there satisfies $\alpha_{ip}\le2\beta_{ip}$, the prime witnessing failure is itself missing at that position.

## 5. Excluding every translate of width three

Suppose $a_i^n\mid b_i^r\mid a_i^{3r+n}$ in all rows. For $n=0$, cancel the $r$th powers to contradict [noCube103](../stage103/NoCube103.lean). For $n>0$ the two divisibilities already give a match. Put $\delta=n/r$.

### A bound using every decrease

Write $H=\gcd(D,\Delta)$. In contrast to $H_k$ from Section 3, this gcd uses **all three positions**. We have
$$
 \boxed{H^2<8S},\qquad \boxed{Y^2<648DS^3}.
$$
For the first inequality, $\gcd(H,N)\mid2$. A prime dividing $D,N,\Delta$ must occur in a denominator and a numerator at different positions. Thus it is 2 at the two endpoints. The corresponding lower and upper entries respectively are divisible by 4, at opposite endpoints, so $4\nmid\Delta$. As in Section 4, $H^2\gcd(N,\Delta^2)\le4\Delta^2$ gives the result. For the second, combine $Y<6SX$ from Section 3 with $X^3\le3DY$, which follows from $P=Dg_0g_1g_2\le2D\Delta$ and $2X^3\le3P$. See [AllCost104](AllCost104.lean) and [Spread104](Spread104.lean).

When $2n\le r$, [PowerBand104](PowerBand104.lean) gives
$$
 D^n\le H^{r-n},\qquad S^{3r+n}\le Q^n<Y^{3n}.
$$
To check the first inequality at a decrease write $u=\alpha-\beta>0$. The contribution to $H$ has exponent $\min(u,\beta)$ since $\nu_p(\Delta)=\beta$. The desired $nu\le(r-n)\min(u,\beta)$ follows from $2n\le r$ and $n\alpha\le r\beta$. The reduced denominators are pairwise coprime by the endpoint parity argument of [Collapse95](../stage95/Collapse95.lean). For the second inequality use $(3r+n)(\beta-3\alpha)_+\le n\beta$ at each occurrence. In particular $S^r\le Y^n$.

### The four ranges

1. **$0<\delta\le1/3$.** Section 4 applies. A prime with $\alpha>2\beta$ at each position contributes its square to $D$ and divides $\Delta$. The three primes are distinct. Their product $B\ge30$ satisfies $B^2\mid D$ and $B\mid H$ by [threePowers104](ThreeDrop104.lean). Thus $S\ge113$, so $H^4\le64S^2\le S^3$. The preceding power inequalities give $D^4S^3\le Y^3$ and $S^3\le Y$. Raise $Y^2<648DS^3$ to the fourth power to obtain $Y^8<648^4Y^6$. This contradicts $Y\ge113^3>648^2$. See [low104](Translated104.lean).

2. **$1/3\le\delta\le1/2$.** Here $r-n\le2n$, so $D^{2n}S^n\le 8^{r-n}S^r\le64^nY^n$. Also $S^7\le Y^3$ since $3r+n\ge7n$. Put $C=648^2\cdot64$. Squaring the size inequality gives $Y^3<CS^5$, hence $S^2<C$. From $x^3\le2DY$ we get $x^6 S\le256Y^3<256C^3 S$. Thus $x<13063$. The fifth-power bound $b_i\mid a_i^5$ holds in every row, so [belowFive95](../stage95/Either95.lean) requires $x\ge7573500$. See [MidBand104](MidBand104.lean) and [Middle104](Middle104.lean).

3. **$1/2\le\delta\le1$.** Every occurrence satisfies both $\alpha\le2\beta$ and $\beta\le4\alpha$. This contradicts [either95](../stage95/Either95.lean).

4. **$\delta\ge1$.** Both endpoints satisfy $a_i\mid b_i$. Set $k=\lfloor\delta\rfloor$. At the center $X^k\mid Y\mid X^{k+4}$. The following argument excludes this case without a sieve.

### The center when both endpoints divide

In fact [centerScaledFour104](CenterFour104.lean) excludes $X^k\mid Y^h\mid X^{k+4}$ for any $k\ge0$, $h>0$ in a match with $x\mid y$ and $x+2\mid y+2$. Set $K=\operatorname{lcm}(x,x+2)$. Then $X\equiv Y\bmod K$, $X^2\equiv1\bmod K$, and $X^2-1\mid2K$.

The two quotients $Y^h/X^k$ and $X^{k+4}/Y^h$ multiply to $X^4$. Each is congruent to either 1 or $X$ modulo $K$. Neither equals $1,X$ or $X^2$ by [rankTwo98](../stage98/GapRank98.lean). The smaller quotient $A$ satisfies $1<A<X^2$. If $A\equiv R_0\bmod K$ with $R_0=1$ or $X$, then $X^2-1\mid 2(A-R_0)$. The difference cannot be negative because $2(X-1)<X^2-1$. Thus $2A=X^2-1+2R_0$. Every prime of $A$ divides $X$, while the right side is $1$ or $-1$ modulo such a prime. This is impossible.

### Two distinct primes

Choose the minimum ratio by [min104](Min104.lean) and apply the interval exclusion with that left endpoint. This gives a separation greater than three by [width104](Width104.lean). Suppose no such separation is possible at distinct primes. The two witnesses must then be the same prime, necessarily 2 shared at the endpoints. Write $i$ for its higher-ratio endpoint and $j$ for the other. The high valuation gives $4\mid b_i$, so $\beta_{j2}=1$. At least one of $\alpha_{i2},\alpha_{j2}$ is 1. Consequently $\rho_{i2}\ge4$ and $\rho_{j2}\le1$. Comparing any odd prime to each endpoint forces its ratio into $[1,4]$. In particular $a_i\mid b_i$, $X\mid Y$ and $Y\mid X^4$.

* If $\alpha_{j2}=1$, then $a_j\mid b_j$ as well. Use the center argument above with $k=0$.
* Otherwise $\alpha_{i2}=1$. If $\beta_{i2}\le5$, every ratio is at most 5. Thus $Y<X^2$ by [belowFive95](../stage95/Either95.lean). But $X a_i\mid\Delta$ implies $Y\ge X+X(X-1)=X^2$.
* If $\beta_{i2}\ge6$ with $\alpha_{i2}=1$, every odd prime has ratio at least 3. Therefore $Y=X^3 Z_0$ with $Z_0\mid X$. Multiplicative independence gives $1<Z_0<X$. Since $X\equiv Y\bmod a_i$ and $X^2\equiv1\bmod a_i$, one gets $Z_0\equiv1\bmod a_i$, impossible for $a_i\ge X-1$.

See [SamePrime104](SamePrime104.lean), [OddBand104](OddBand104.lean), [CrossCase104](CrossCase104.lean) and [Distinct104](Distinct104.lean).

## 6. Congruences at a rise and a simultaneous drop

At an endpoint $i\in\{0,2\}$ let $p$ satisfy $\beta_{ip}>3\alpha_{ip}$. Write $P_p=p^{\alpha_{ip}}$ and $e=\beta_{ip}-3\alpha_{ip}$. [Lift104](Lift104.lean) gives one **nonzero signed integer** $v$ satisfying
$$
 \begin{aligned}
 P_p^2 v &=s+2t+3(i-1)t\Delta,\\
 P_p^2 v &\equiv 2t\pmod{H},\\
 v &\equiv -t(\Delta/P_p)^2\pmod{p^e}.
 \end{aligned}
$$
This follows by retaining the quadratic term in $n_i\mid s+2t+3(i-1)t\Delta+t\Delta^2$. A zero linear part would force $n_i\mid t\Delta^2$ and hence $n_i\mid\Delta^2$ by coprimality, contradicting the rise.

At any center drop prime $q$ we have $q^{\min(\alpha_{1q}-\beta_{1q},\beta_{1q})}\mid H$. If $X\mid Y^2$, the whole center denominator $d$ divides $H$ and Section 2 supplies a rising endpoint. Thus [coupling104](Coupling104.lean) gives both congruences for the same $v$, with modulus $d$ in the first. [Shift104](Shift104.lean) also gives
$$
 L=\left|(s-t)^2-9t^2X^2\right|>0,\qquad
 y(y+2)\mid g_0g_2 e_0e_2 L .
$$

## 7. Scope and verification

The width and localization theorems are necessary conditions. We do not exclude every match with widely separated ratios. In particular the congruences in Section 6 give restrictions on simultaneous increases and decreases, without proving that the common cofactor is always impossible. No bound on the number of primes is imposed.

An external [preprint on a height threshold](https://hexagonmath.org/pdf/2612.05329v1) treats the size of the upper center using a fixed-parameter length comparison. The proof here uses neither that comparison nor its height bound.

Use Python 3.10+, Lean 4.24.0, leanc and Mathlib v4.24.0 with its packages on LEAN_PATH. From the repository root run

~~~sh
python3 stage104/verify104.py
python3 stage104/check104.py
python3 stage95/check_step95.py
~~~

[verify104.py](verify104.py) builds 93 earlier modules and 32 Stage 104 modules, checks 39 statement types and audits 86 public theorems. Of these, 82 use only the standard axioms (propext, Classical.choice and Quot.sound, or a subset). Four final results — absolute104, width104, widthEscape104 and distinct104 — also use Lean.ofReduceBool and Lean.trustCompiler through the [Stage 95 finite computation](../stage95/FinStep95.lean). The ten-thirds dichotomy, the localized tests in Section 1, the bounds on $H$, the low and high ranges, and the bound $x<13063$ in the middle range do not require compiler trust. The [build and audit log](verification.log) shows the initial clean build and the final rebuild of all 32 modules against the 93 earlier modules from that clean build. The default command does both parts in one run.

The independent integer tests in [check104.py](check104.py) cover 2,272 remainders, the unsorted excess triples and 130,816 pairs $0<x<y\le512$ for the endpoint identities at degrees 2, 3, 4 and 6. The [separate Python sieve](../stage95/check_step95.py) reproduces the older check on 11,553,733 candidates. See [check104.log](check104.log) and [sieve104.log](sieve104.log). Neither Python computation supplies an input to a Lean proof.
