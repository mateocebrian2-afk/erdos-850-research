# Stage 112 — A simultaneous sieve for the three positions

Partial results on [Erdős #850](https://www.erdosproblems.com/850). The sieve applies to every match. No condition on multiplicative rank, termwise divisibility, or the number of prime divisors is used. The general question remains open.

A match consists of $0<x<y$ such that $x+i$ and $y+i$ have the same prime divisors separately for $i=0,1,2$. Put
$$
X=x+1,\quad Y=y+1,\quad P=X^3-X,\quad
\frac uv=\frac{y-x}{P},\qquad \gcd(u,v)=1,\quad D=|u-v|,\quad E=2u+v.
$$
Both $u,v$ are positive. The height in this note is $\max(u,v)$. It places no upper bound on $x$ in the sieve. The case $u=v$ would give $Y=X^3$ and is excluded by Stage 98.

## Main computational result

For every match the combined argument and computation give

$$
\boxed{\max(u,v)>4096.}
$$

The [Stage 111](../stage111/README_ETAPA111.md) test left 1,714,278 fractions through this height. The simultaneous test below leaves none, including in the region with decreases in prime multiplicity.

| Height | Reduced fractions other than 1 | Pass central local test | Pass initial endpoint test too | Survivors of either branch | Interrupted |
|---:|---:|---:|---:|---:|---:|
| 1,024 | 637,926 | 56,476 | 34,269 | 0 | 0 |
| 2,048 | 2,551,170 | 228,541 | 147,557 | 0 | 0 |
| 4,096 | 10,200,038 | 918,001 | 622,008 | 0 | 0 |

In particular, if $Y\le X^3$ then $u\le v$, so $v\ge4097$. The product of the three reduced denominators introduced below is therefore at least **2049**. For termwise divisibility $v\le2$, so the integer step $T=2u/v$ satisfies $T\ge4097$, and $T\ge8194$ if even.

The exact scope of the computation and the separate Lean verification are given in Section 5.

## 1. Which primes can be used?

[Step112](Step112.lean) gives $\gcd(D,E)\mid3$ by subtracting or adding $u-v$ to $E$ and using $\gcd(u,v)=1$. For each $i$ reduce the corresponding quotient
$$
\frac{y+i}{x+i}=\frac{n_i}{d_i},\quad
n_i=\frac{y+i}{\gcd(x+i,y+i)},\quad d_i=\frac{x+i}{\gcd(x+i,y+i)}.
$$

[Rows112](Rows112.lean), [Supports112](Supports112.lean) and [Step112](Step112.lean) prove the following properties.

* Each $n_i>d_i\ge1$ and $d_i\mid v$. The three numerators are pairwise coprime. The three denominators are pairwise coprime. A prime of a numerator is exactly a rise in that row. A prime of a denominator is a loss. The prime 2 can occur in two lower endpoints, but two rises or two losses there would make two numbers at distance 2 both divisible by 4.
* The product $d_0d_1d_2$ equals $v$ or $v/2$. Indeed it divides $v$ by coprimality. The product of the three row gcds divides $2(y-x)$ by Stage 95, giving the reverse divisibility up to 2.
* Every prime of $n_1$ divides $D$. Every prime of $n_0$ or $n_2$ divides $E$. Even when $3\mid D,E$, only one numerator may use 3.
* At every position $n_i\equiv d_i\bmod u$. If an odd prime divides $n_jd_j$, then $n_i\equiv d_i$ modulo that prime for both $i\ne j$. See [crossRow112](Joint112.lean).

To see the support restrictions, put $Z_i=(v/d_i)n_i$. Clearing denominators gives
$$
Z_0=uX(X+1)+v,\qquad Z_1=u(X^2-1)+v,\qquad Z_2=uX(X-1)+v .
$$
A prime of $n_i$ divides $x+i$ by the match. Substitute the corresponding value $X=1,0,-1$ modulo that prime.

## 2. Simultaneous local conditions

[main112](Main112.lean) combines the following alternatives.

### A finite list

If $Y\mid4X^3$, put $k=4X^3/Y$. Then
$$
124\le k<4v/u,\quad (4v-ku)X^2=k(v-u),\quad 4\mid k\ \text{or}\ k\ge1159 .
$$
When $4\mid k$, this follows from [Stage 111](../stage111/Center111.lean). Otherwise $X$ is even. Each odd endpoint has two distinct prime divisors, and their four distinct primes all divide $k-4$. Their product is at least $3\cdot5\cdot7\cdot11$. This gives the second threshold. See [SlowThree112](SlowThree112.lean). Every $k$ gives at most one pair, which can be tested directly.

### A central prime acting on both endpoints

If $Y\nmid4X^3$, [FastThree112](FastThree112.lean) together with [main112](Main112.lean) gives a prime $q\mid n_1$, $X=q^az$ with $a>0$, $q\nmid z$, and
$$
 \nu_q(D)=2a,\qquad u z^2\equiv\frac{u-v}{q^{2a}}\pmod{q^{1+\nu_q(4)}}.
$$
This strengthens the binary test from modulus 2 to 8. In particular for $q=2$ the odd unit square is 1 modulo 8. For odd $q$, test whether $u(u-v)/q^{2a}$ is a square modulo $q$.

Both endpoint values have to realize that same $q^a$. [digits112](Joint112.lean) proves
$$
 Z_0\equiv v+uX,\quad Z_2\equiv v-uX\pmod{q^{2a}},\qquad
 \nu_q(Z_0-v)=\nu_q(Z_2-v)=a .
$$
[Witness112](Witness112.lean) implies that each support $n_i d_i$ for $i=0,2$ must contain a prime $l_i\mid vE$ satisfying
$$
 l_i^{q-1}\not\equiv1\pmod{q^{a+1}} .
$$
Indeed $q\nmid uv$, so raising $Z_i$ and $v$ to the exponent $q-1$ preserves the exact valuation of their difference. If every prime of $n_i d_i$ failed the displayed test, the equation $d_iZ_i=vn_i$ would contradict this. The two witnesses can coincide only at 2 with $2\mid v$.

Independently, [pairOuter112](PairOuter112.lean) forces distinct primes $p\mid n_0$, $r\mid n_2$ with $pr\mid E$, both different from $q$. If one of the chosen primes is 3, then
$$
9\mid E,\qquad c^2+4uv\equiv u^2\pmod{729}
$$
for some $c$. The stronger modulus $3^{k+1}$ works when $3^k(x+2)<y$. The condition concerns a choice of witnesses. It does not forbid an additional factor 3 when both endpoints already have witnesses away from 3.

## 3. Testing all three positions at one residue

Use positive exponent representatives $e\in\{1,\ldots,t\}$, with $t$ representing the zero class modulo $t$. Write $R_i$ for the product at position $i$ with these exponents in place of the true ones. For every auxiliary prime $l$ with $l-1\mid t$, we have $R_i\equiv n_i\bmod l$ even if $l\mid n_i$. [finiteRows112](Period112.lean) gives, for the same $x,y$ in all rows,
$$
 (v/d_i)R_i\equiv Z_i\pmod l,\qquad (x+i)R_i\equiv(y+i)d_i\pmod l,\qquad
 l\mid x+i\ \Longleftrightarrow\ l\mid y+i.
$$
The last condition means equality of the zero patterns. Two rows can be checked before the third has been assigned by eliminating $X$ from the following identities.
$$
 (Z_i-Z_1-u)^2=u(Z_1+u-v)\quad(i=0,2),\qquad
 (Z_0-Z_2)^2=2u(Z_0+Z_2-2v).
$$
For a complete assignment, also require $Z_0+Z_2=2(Z_1+u)$. If $2u$ is invertible, $Z_0-Z_2=2uX$ determines $X\bmod l$. Otherwise the code tests the degenerate case directly or uses $Y\equiv X$ when $l\mid u$ and $l\nmid v$.

There are two further filters before the three-row test.

1. For the individual congruences $n_i\equiv d_i\bmod m$, use the prime powers of $u$ and the odd primes supported at other positions. If there is a single base, its successive powers modulo $m$ give an exponent class. Require compatibility of these classes and the partial assignment by the generalized Chinese remainder theorem. With several bases, put $k=\varphi(m)/\gcd(\varphi(m),t)$. By [residue112](Period112.lean), $R_i^k\equiv d_i^k\bmod m$ is necessary.
2. At an eligible central prime $q$, set $f=(q-1)/\gcd(q-1,t)$. Whenever each endpoint base $b$ satisfies $b^{tf}\equiv1\bmod q^{a+1}$ at that row, [project112](Lift112.lean) forces
$$
\nu_q\big(((v/d_i)R_i)^f-v^f\big)=a
$$
in the sense of divisibility by $q^a$ and failure at $q^{a+1}$. The code compares residues, so negative differences are allowed. The test is deferred if the powers are not yet fixed. At the final level the period is enlarged to $\operatorname{lcm}(5040,q^a)$ separately for each eligible $q$. Both endpoints must then use the same choice.

The sieve first enumerates the nonempty disjoint numerator supports and the prime-power assignments of the denominators. Interchanging the endpoints sends $(X,Y)$ to $(-X,-Y)$ in the modular equations. The code uses this reflection only on the necessary conditions after the finite case has been tested. It then lifts periods through $2,4,12,60,180,360,720,5040$ and the final adaptive level. Exponent classes at a child always reduce to their parent. A resource limit conservatively retains a fraction if the search is interrupted. The recorded complete runs have zero such cases.

## 4. An independent test in the other direction

[SupportAlt112](SupportAlt112.lean) and [DualAlt112](DualAlt112.lean) start from the central row. Write $X=dg$, $Y=ng$ with $\gcd(d,n)=1$, so $d=d_1$ and $n=n_1$. Then there are positive integers $L,H,Q$ with
$$
 v=dL,\quad \gcd(d,L)=1,\quad n=d+uH,\quad X^2-1=LH,\quad Y^2-1=QH,
$$
$$
 Q=L+u(n+d)g^2,\qquad d^2Q=Ln^2+u(n+d).
$$
Every prime of $Q$ divides both $H$ and $E$. Since $Q>H$, some prime $r$ satisfies $\nu_r(Q)>b=\nu_r(H)>0$. For this prime $r\nmid d$, $r^b\mid E$, and $r^{b+1}\mid E$ exactly when $r=3$. The central numerator must satisfy
$$
 n\equiv d\pmod{ur^b},\quad n\not\equiv d\pmod{r^{b+1}},\quad
 (2v+u)n+ud\equiv vd\pmod{r^{b+1}}.
$$

[finiteAlt112](FiniteAlt112.lean) turns these constraints into another finite necessary test. With
$$
 M=u r^{b+1}\operatorname{rad}(L)(d\operatorname{rad}d)^2,
$$
there must be a positive $t\mid D^{\varphi(M)}$ obeying the three congruences above in place of $n$ and
$$
 t\equiv d\pmod{u\operatorname{rad}(L)},\quad
 Lt+u\equiv v\pmod{(d\operatorname{rad}d)^2}.
$$
The bound is on a representative. It places no size restriction on $n$. The C++ run does not need this additional filter.

## 5. What was checked

The general necessary conditions, the projection lemmas and the independent reverse test are formalized in Lean. The exclusion at height 4096 uses a separate C++ computation. The C++ search, its coverage and the final height claim have not been verified by the Lean kernel.

[verify112.py](verify112.py) follows 253 earlier modules and 23 new modules by default. The [recorded run](verification.log) used Lean 4.24.0 and prebuilt dependencies from the earlier stages. All 23 new modules were rebuilt in isolation, 23 signatures were checked and all 33 public theorems were audited. Only propext, Classical.choice and Quot.sound, or subsets, occur. No external height bounds are used.

[sieve112.cpp](sieve112.cpp) uses C++17. The [recorded counts](sieve112.log) were produced with GCC 14.2.0. At height 4096 the search examined 58,345,277 candidate values of $k$ and tested all 5,207 resulting integral pairs. The central local condition retained 918,001 fractions. The first endpoint prime test retained 622,008. The search examined 44,258,043 assignments of supports and denominators before the individual congruence filters. The two columns after each period count full exponent vectors entering and passing the modular test, after the row and pair filters. They count nodes in a branching search, so they need not decrease. Four full vectors entered the adaptive test and none passed. A separate undefined-behavior sanitizer run through height 1024 gave identical output to the ordinary run.

[check112.py](check112.py) independently counts the initial filters and the entire finite case at 4096. Its second implementation of the modular search directly enumerates the allowed residues for every $X$ at each test prime. It keeps both orientations and omits the individual order, exact valuation and pair shortcuts. It independently eliminates all 9,422 support and denominator patterns at height 128. See [check112.log](check112.log). Only the C++ implementation runs the full modular search at 4096.

Run from stage112 with Python 3.10+, Lean and Mathlib v4.24.0, leanc, Mathlib and its packages on LEAN_PATH, and a C++17 compiler.

~~~sh
python3 verify112.py
g++ -std=c++17 -O3 -Wall -Wextra sieve112.cpp -o sieve112
./sieve112 1024
./sieve112 2048
./sieve112 4096
python3 check112.py
~~~

**Remaining question.** A proof for all heights must also address the finite alternative as $v/u$ grows. For the other branch, the simultaneous conditions force endpoint residues at a prime of $D$ and central residues at a prime of $E$. A useful next test is to combine the two projections for the same prime supports before any auxiliary-prime search. A uniform contradiction between them is still missing.
