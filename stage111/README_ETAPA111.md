# Stage 111 — A sieve on the normalized difference for arbitrary matches

**Partial results for [Erdős #850](https://www.erdosproblems.com/850).** We obtain a test on a rational number that applies to all matches, including simultaneous rises and losses. The test excludes at least 83% of reduced positive fractions by height density. This density counts fractions. It gives no estimate of the probability of a match or of the fraction of the problem solved.

There is also a separate result on the concentration left open in [Stage 110](../stage110/README_ETAPA110.md). In rank five with termwise divisibility, the excess central multiplier is a single perfect power with a base dividing the lower center. The general problem remains open.

## 1. The test without a rank assumption

A match means integers $0<x<y$ for which $x+i$ and $y+i$ have the same prime divisors separately for $i=0,1,2$. Set

$$
X=x+1,\quad Y=y+1,\quad P=X^3-X,\quad
\frac{u}{v}=\frac{y-x}{P},\qquad \gcd(u,v)=1.
$$

Here $u,v$ are positive. [global111](Global111.lean) proves $u\ne v$ and the following alternative.

* **Finite case.** For some integer $31\le k<v/u$,
  $$
  X^2=\frac{k(v-u)}{v-ku},\qquad Y=X^3/k.
  $$
  For a given fraction, each $k$ produces at most one pair. Test integrality, order and the three supports directly.
* **Local case.** There is a prime $p$ with $\nu_p(|u-v|)=2a>0$, $X=p^a z$, $p\nmid z$ and
  $$
  u z^2\equiv (u-v)/p^{2a}\pmod p.
  $$
  Consequently $u(u-v)/p^{2a}$ must be a nonzero square modulo $p$. At $p=2$ this last test is automatic. The signed difference on the right matters for odd primes.

This is a finite **necessary** test for every fraction. For $v\le31u$ only the second case is available. For example $7/3$ passes the local test at 2, whereas $10/1$ passes at 3 and $1/10$ fails at 3. No existence assertion follows from passing.

### Proof

If $Y\mid X^3$, write $X^3=kY$. The case $k=1$ contradicts [noBase98](../stage98/GapIndependent98.lean). Every prime of $x(x+2)$ divides $k-1$, because it divides $P$ and $y-x$, is prime to $Y$, and
$$
P-(y-x)=(k-1)Y.
$$
Each endpoint has at least two distinct primes by Stage 98. At most the prime 2 is shared. Thus $k-1$ has at least three distinct prime factors and $k\ge31$ by [smallCenter111](Center111.lean). Substitution gives $vX^2=ku(X^2-1)+kv$, whence $ku<v$ and the first formula.

Otherwise some $p\mid X$ satisfies $\nu_p(Y)>3\nu_p(X)$ by the match at the center. Set $a=\nu_p(X)$ and $Z=u(X^2-1)+v$. Then $XZ=vY$, so $p^{2a+1}\mid Z$. The prime cannot divide $u$, since it would also divide $v$. Now $u-v=uX^2-Z$ gives the exact valuation and the stated congruence by [even111](Even111.lean) and [local111](Local111.lean).

### How many fractions does this exclude?

The following density argument is written mathematics. The Lean files prove the arithmetic test. Count reduced ordered pairs $1\le u,v\le H$ with $u\ne v$. The finite case has density zero even if we only ask for the displayed square to be integral. For $k>\sqrt H$ there are $O(H^{3/2})$ possible pairs since $u<\sqrt H$. For $k\le\sqrt H$ we have $X^2\le kH$. Each $(k,X)$ determines $u/v$ uniquely from $Y=X^3/k$ and $X>1$. This gives $O(H^{5/4})$ further pairs. The total number of reduced pairs is asymptotic to $6H^2/\pi^2$.

For a fixed prime $p$, condition on the pair being primitive at $p$. For $j\ge1$ the probability of $\nu_p(|u-v|)=j$ in the limiting residue distribution is

$$
\frac{(1-1/p)^2 p^{-j}}{1-1/p^2}.
$$

Indeed $u$ must be a unit and $v-u$ must have exact valuation $j$. Summing over positive even $j$ gives $1/(p+1)^2$. Given such a valuation, the unit $(u-v)/p^j$ is uniform over the nonzero residues independently of the unit $u\bmod p$. Exactly half the residues pass for odd $p$, and all pass for 2.

These events are independent for any fixed finite list of primes in the limit. To justify this, truncate the valuations at a fixed level and impose primitivity up to a finite prime cutoff. Apply the Chinese remainder theorem and count lattice points in each fixed residue class. The omitted nonprimitive pairs at primes above $L$ number at most $H^2\sum_{n>L}n^{-2}$. The tails of the finitely many valuations go to zero by counting multiples of prime powers in $u-v$. Finally the number of off-diagonal pairs with $p^2\mid u-v$ for some $p>L$ is at most $2H^2\sum_{n>L} n^{-2}$, by summing over nonzero differences. This also justifies the infinite product.

The limiting fraction failing every local test is therefore

$$
\delta=\frac89\prod_{p>2}\left(1-\frac{1}{2(p+1)^2}\right).
$$

It is also the limiting fraction excluded by the combined test, since the finite exception has density zero. The [rational calculation](check111.py) gives $0.830979<\delta<0.831022$. It takes primes through 10,000 and bounds the remaining product below by $1-1/(2\cdot10001)$. Consequently the upper density of normalized differences of genuine matches is at most $1-\delta$.

### Integer enumeration

[check111.py](check111.py) enumerates the fractions and tests the finite case even when the local case succeeds. Here survivors count fractions passing at least one test. No bound on $x$ is imposed for the exclusions.

| $H$ | Reduced fractions | Survivors | Excluded |
|---:|---:|---:|---:|
| 128 | 10,042 | 1,638 | 8,404 |
| 1,024 | 637,926 | 106,382 | 531,544 |
| 4,096 | 10,200,038 | 1,714,278 | 8,485,760 |

For $H=4096$, the finite alternative requires 23,190,137 trials of $k$ and produces 4,984 integral ordered pairs, none matching. A second enumeration at $H=128$ checks the local test by searching the residues directly in the region $v\le31u$. The totals are checked by Euler's totient sum. The [log](check111.log) also records checks on 6,373 central pairs with equal supports, $2\le X\le512$, $X<Y\le20000$, $Y\ne X^3$. Of these, 1,629 have $X\nmid Y$.

## 2. A height bound for a fixed rational difference

[cube111](Cube111.lean) applies even to an unreduced representation $u/v$. For every match there are positive integers $c,r$ such that

$$
uX^2+v-u=c r^3,\qquad c\mid v\,|u-v|^2,\qquad u\ne v.
$$

To see this, remove cubes from $Z$ as above. If $p\mid Z$ and $p\nmid u-v$, then $p\nmid X$ and hence $p\nmid Y$. Thus $\nu_p(Z)\le\nu_p(v)$ by $XZ=vY$. At primes dividing $u-v$, the cube-free part uses exponents at most two.

Use [Bérczes, Evertse and Győry, *Effective results for hyper- and superelliptic equations over number fields*, 2013, p. 730, Theorem 2.1](https://publi.math.unideb.hu/paper/1797/download/10_5486_PMD_2013_5748.pdf#page=4). The polynomial $uZ^2+v-u$ in a new variable $Z$ has two distinct roots. Over $\mathbb Q$ with only the infinite place, $n=2$, $m=3$, $s=d=1$, and the discriminant of the field and the finite-place factors equal one. The joint logarithmic height of the coefficients and $c$ is at most $\log L$ for
$$
L=\max\{u,v,v|u-v|^2\}.
$$
Hence $\log X\le12^{3024} L^{576}$ with natural logarithms. This is effective but enormous. It gives finiteness at each fixed rational difference. It does not bound $u,v$.

[Effective111](Effective111.lean) gives the consequence for the integer base-two logarithm with the factor 2 from $1/\log 2<2$. The specialization of the published theorem is an explicit hypothesis named `heightInput111`. The external theorem itself has not been formalized here.

## 3. Concentration in rank five

Now suppose $x+i\mid y+i$ for $i=0,1,2$. By [Stage 106](../stage106/README_ETAPA106.md) write $T=2(y-x)/P>2$ integral. Set

$$
g=\gcd(T,2),\quad s=2/g,\quad J=T/g,\quad K=(T-2)/g,\quad E=T+1,
$$
$$
A=y/x,\qquad B=Y/X,\qquad C=(y+2)/(x+2).
$$

Then $J=K+s$ and $sB+K=JX^2$. Rank five here means a multiplicative dependence of $(A,C,E,B,K,J)$, since [Stage 107](../stage107/Five107.lean) gives rank at least five.

### A single base for the excess

Put $G=\gcd(B,K)$, $N=B/G$ and $H=\gcd(X,N)$. [power111](Power111.lean) proves that for **every** such rank-five match there are integers $R>1$, $a>0$, $b>3a$ with
$$
H=R^a,\qquad N=R^b,\qquad H^2\mid K .
$$
For each $p\mid N$ one has $\nu_p(K)=2\nu_p(X)$ and $\nu_p(Y)>6\nu_p(X)$. If $3\mid N$ then $N$ is a power of 3.

Here is why the prime 3 matters. Every prime of $B$ divides $X$ by the match and then divides $K$ by the central equation. If $p\mid K$ then $p$ divides neither $J$ nor $s$. Comparing valuations shows that $\nu_p(B)>\nu_p(K)$ forces $\nu_p(K)=2\nu_p(X)$. For primes of $K$ away from 3, the determinant of [Stage 107](../stage107/MinorSymbol107.lean) makes the ratios $\nu_p(B)/\nu_p(K)$ equal. The only possible interference with that rule on the support of $N$ occurs when $3\mid N$, forcing $3\mid X$ and $9\mid K$.

### Why the exceptional prime cannot mix with the others

In this exceptional region $3\mid X$, $9\mid K$, let $M=(T+1)/3$, $W=\gcd(X,K^X)$ and $L_0=\lfloor\log_2(8X^3)\rfloor$. The conclusions are

$$
W=\gcd(X,K),\quad G=W^2,\quad W<3\lfloor\log_2 M\rfloor L_0,
\quad W^3<3K,\quad K\nmid W^3.
$$

Moreover all primes of $K$ other than 3 have the same strict sign of $\nu_p(B)-\nu_p(K)$, opposite to the sign at 3. On the negative side $\nu_p(K)>3\nu_p(X)$ and $\nu_p(B)=2\nu_p(X)$, also allowing $\nu_p(X)=0$. Thus $B/W^2$ or $K/W^2$ is a positive power of 3.

1. [SquareGap111](SquareGap111.lean) rules out simultaneous endpoint squares for $8<T\le2X$ and uses the earlier higher-power obstruction to get coprime endpoint exponents. These size assumptions follow in this region from Stage 108. In the factorization $M=UV$ of Stage 109, $U,V>1$ are distinct. There are coprime $a_0,c_0$ with $U^{a_0}\equiv V^{c_0}\equiv1\bmod X$. Modulo $D_0=\gcd(X,M-1)$ we have $UV\equiv1$, so each factor is 1 modulo $D_0$. This gives $M-1>2D_0^2$ by [SplitGap111](SplitGap111.lean).
2. If $K\mid X^2$ then $M-1\mid2X^2$, hence $M-1\mid2D_0^2$, impossible. Some prime of $K$ therefore has $\nu_p(K)>2\nu_p(X)$, giving the negative sign. Stage 106 gives a positive sign at a prime with $\nu_p(Y)>6\nu_p(X)$. The determinant separates the two signs at 3. Now $\min(\nu_p(B),\nu_p(K))=2\nu_p(X)$ at every prime of $K$. This proves the gcd formulas and extends the logarithmic bound from [Stage 110](../stage110/SizeThree110.lean) to the whole of $W$. See [Balance111](Balance111.lean) and [Cross111](Cross111.lean).
3. Since $W^2\mid K$, $3\mid W$ and $3(M-1)=gK$, write $U=1+iW$, $V=1+jW$ with $W\mid3(i+j)$. The resulting cubic estimate and its divisibility refinement appear in [CubicGap111](CubicGap111.lean) and [StrictGap111](StrictGap111.lean). [SharpGap111](SharpGap111.lean) propagates the strict valuation bound to the entire negative side.
4. This proves that primes of $N$ cannot mix 3 with another prime. [Ratio111](Ratio111.lean) now gives a common ratio $\nu_p(N)/\nu_p(X)>3$ for all $p\mid N$ in every rank-five branch. Taking the common power base gives the assertion.

### An effective exponent bound in rank five

[model111](Effective111.lean) produces
$$
JX^2-K=cR^b,\qquad c=sG\le2K,\quad J\le2K,\quad R^2\le K,\quad b\ge4 .
$$
The polynomial has distinct roots, and the integer $R>1$ is neither zero nor a root of unity. By [Theorem 2.3 of the same paper](https://publi.math.unideb.hu/paper/1797/download/10_5486_PMD_2013_5748.pdf#page=4), with $n=2$ and joint height at most $\log(2K)$, put $L=40^{80}(2K)^{22}$. Then
$$
 b\le L,\qquad X^4<B^2\le K^{L+2}.
$$
In particular $\nu_p(B)\le (L+2)\log K/(2\log p)$ for every prime. In [rankHeight111](Effective111.lean) this uses the explicit external hypothesis `exponentInput111`. The bound grows with $K$. Neither of the two published inequalities is needed to verify the local sieve or the single-base result.

## 4. Two additional tests

* **Lifting at 3.** In the exceptional region write $X=3^w z$, $3\nmid z$. [SieveVal111](SieveVal111.lean) gives $A=q^a$, $q>1$, $q\mid M$, $0<a\le L_0$. Suppose $\nu_3(B)\ge2w+1$. For any $k>0$, [LiftVal111](LiftVal111.lean) gives a root $Z<3^{w+k}$ with $TZ^2+2\equiv T\bmod 3^{2w+k}$ and $\nu_3(X+Z)=w$. For $3^k>L_0$, the condition $\nu_3(B)\ge2w+k$ holds exactly when the solutions of $2q^j\equiv T+TZ\bmod 3^{w+k}$ with $0\le j\le L_0$ form the singleton $\{a\}$. This does not exclude that singleton at a given level.
* **Odd steps.** Suppose $T$ is odd and either $3\nmid K$ with rank five or $K$ is a prime power. [MainBudgetOdd111](MainBudgetOdd111.lean) gives $K=q^a$, $B=q^b$ with $0<a<b$, and an odd prime $p\mid E$ with $20p\le E$, $\gcd(b,p-1)>1$ and $p\mid q^{\gcd(b,p-1)}-1$. Thus $40\,\mathrm{minFac}(b)<E$, with $b\mid p-1$ if $b$ is prime. For $F_z=z/\gcd(z,E^z)$, any $F_x\le q^\ell$ and $F_{x+2}\le q^r$ give
$$
 (b-2a-4\ell)_+(b-2a-4r)_+\le128E .
$$
Here $h_+=\max(0,h)$. [PeriodBudgetOdd111](PeriodBudgetOdd111.lean) controls the product of the two periods. Large unchanged endpoint factors can still make the estimate vacuous.

## Verification and remaining question

Use Lean and Mathlib v4.24.0, leanc and Python 3.10+ with Mathlib and its packages on LEAN_PATH. From stage111 run

~~~sh
python3 verify111.py
python3 check111.py
~~~

By default the [verifier](verify111.py) follows 248 earlier modules plus 21 new modules. The [recorded run](verification.log) used --prebuilt for earlier stages and rebuilt all 21 new modules in an isolated directory. It checks 21 statement signatures and audits all 41 public theorems. Only propext, Classical.choice and Quot.sound, or subsets, occur. The two external inputs are propositions passed as arguments. The Python counts and the density calculation supply no Lean input.

**Next question.** A surviving fraction gives a prime at which the center rises above three, or an explicit finite list. In the local case both endpoint multipliers after clearing denominators have prime support constrained by the *same* number $2u+v$. Indeed a prime dividing $uX(X+1)+v$ or $uX(X-1)+v$ and missing $v$ divides the corresponding lower endpoint by the match. Substitution gives $p\mid2u+v$. Since $\gcd(u-v,2u+v)\mid3$, the two sets of primes outside 3 are disjoint. The next obstruction should enforce both endpoint conditions on the same $X$ as the central congruence, including fractions with mixed changes.
