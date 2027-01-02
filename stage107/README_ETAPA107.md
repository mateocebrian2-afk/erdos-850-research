# Stage 107 — Five independent factors in the branch without a decrease

**Partial result for [Erdős #850](https://www.erdosproblems.com/850).** A match consists of integers $0<x<y$ such that $a_i=x+i$ and $b_i=y+i$ have the same prime divisors for $i=0,1,2$. This stage treats the branch $D=1$ of [Stage 106](../stage106/README_ETAPA106.md), meaning $a_i\mid b_i$ in all three positions. Write

$$
X=x+1,\quad Y=y+1,\quad P=X^3-X,\quad
A=y/x,\quad B=Y/X,\quad C=(y+2)/(x+2).
$$

The integer $T=2(y-x)/P$ exceeds two. Set $g=\gcd(T,2)$, $J=T/g$, $K=(T-2)/g$, $s=2/g$, $E=T+1$. Then

$$
2A=2+TX(X+1),\qquad sB+K=JX^2,\qquad 2C=2+TX(X-1).
$$

The Lean predicate [reduced107](StepPrime107.lean) encodes the two cases $J=K+1$ for even $T$ and $J=K+2$ for odd $T$.

## Main results

1. **Every such match requires the five integers $A,C,E,K,J$ to be multiplicatively independent.** In particular, if two monomials in these integers with nonnegative exponents are equal, each pair of corresponding exponents is equal. This criterion also detects relations with signed integer exponents by moving factors to the opposite side. See [main107](Main107.lean) and [five107](Five107.lean).
2. $E$ has at least three distinct prime divisors. Two can be chosen from $A$ and $C$ respectively. If both $A$ and $C$ are prime powers, at least one prime of $E$ misses $x(x+2)$ altogether. There is always a prime of $K$ outside $E$. Since $J>1$ is coprime to $EK$, the product $EKJ$ needs at least five distinct prime divisors. See [ExternalFixed107](ExternalFixed107.lean) and [StepPrime107](StepPrime107.lean).
3. **For even $T$, $K$ has at least two distinct prime divisors** and $B,K$ are multiplicatively independent. If also $3\nmid E$, all six integers $A,C,E,B,K,J$ are independent. If $3\mid E$, [fiveSymbol107](FiveSymbol107.lean) gives a second independent set of five containing $A,C,B,J$ and either $K$ when $3\mid B$ or $E$ otherwise. See [Center107](Center107.lean), [CentralSymbol107](CentralSymbol107.lean) and [JoinSymbol107](JoinSymbol107.lean).
4. **For odd $T$ with $K=p^n$**, $p$ prime and $n>0$, one must have $p\equiv 1,7\pmod 8$, $n=2\nu_p(X)$ and $B=p^b$ with $b>5\nu_p(X)$. This case remains open. See [oddCenter107](OddCenter107.lean).
5. **For either parity**, a nontrivial relation on all six numbers forces
$$
\nu_p(B)\nu_q(K)=\nu_q(B)\nu_p(K)
\qquad (p,q\mid K\text{ prime},\ p,q\ne 3).
$$
If some $q\ne3$ satisfies $q\mid X$ and $\nu_q(Y)>6\nu_q(X)$, then under such a relation **every** prime $p\mid K$, $p\ne3$, satisfies
$$
p\mid X,\qquad \nu_p(K)=2\nu_p(X),\qquad \nu_p(Y)>6\nu_p(X).
$$
Thus the part of $K$ away from 3 is a square whose square root divides $X$. Stage 106 gives at least one high central prime, which could be 3. See [minorSymbol107](MinorSymbol107.lean) and [threshold107](Threshold107.lean).

Here “rank” refers throughout to the six displayed integers. An earlier rank problem involving a different list of integers would require a separate comparison.

## Why the endpoint factors are independent

Every prime of $A$ divides $x$ and $E$, and every prime of $C$ divides $x+2$ and $E$. For the prime 2, if $2\mid A$ then $4\mid y$ and $4\nmid y+2$, hence $4\mid x$ by the opposite divisibility. This supplies the factor of 2 lost in the formula for $2A$. The other endpoint is symmetric. Also $\gcd(A,C)=1$, since a shared prime could only be 2 and would make both upper endpoints divisible by 4.

A dependence of $A,C,E$ reduces by coprimality to $A^mC^n=E^k$ with $m,n,k>0$. Splitting into coprime parts and taking common bases gives $A=p^u$, $C=r^v$, $E=p^a r^b$ for coprime integers $p,r>1$, possibly composite, with positive exponents. The formal rank proof uses [Symbol107](Symbol107.lean) and [RankSymbol107](RankSymbol107.lean), with the spacing argument in [PairSymbol107](PairSymbol107.lean).

A separate proof of the obstruction after splitting is [compositeFixed107](CompositeFixed107.lean). Put $U=p^a$, $V=r^b$. Since $UV=T+1$ and $A,C\equiv1\bmod T$, both $U,V$ have a common period $h=\gcd(u,v)$ modulo $T$. For $U<V$, $U^2<T$. If $U^3-1=kT$ then $1\le k<U$ and $k\equiv1\bmod U$, forcing $k=1$ and $V=U^2$. Coprimality therefore implies $h\ge4$. Also $A,C>E$ gives $E\mid AC$ in this factorization.

In fact if $A=(z+w)^h$, $C=z^h$ with $h\ge3$, then
$$
(x+1)(A-C)=A+C-2,\qquad hwx<2z.
$$
For $3\le h\le5$, direct expansion bounds the positive integer $hw(x+1)-(2z+w)$ strictly above by $(h-1)w^2/z$. Thus $z<(h-1)w^2$ and $z>x^2$. For $h\ge6$ the first bound $hwx<2z$ already gives $z>x$. In either case $C>x^6$, forcing $T>(x-1)x(x+2)(x+3)$ for $x\ge6$. Reducing $4AC$ modulo $E$ gives the opposite bound if $E\mid AC$, by $E\mid(x-1)x(x+2)(x+3)$. See [GapFixed107](GapFixed107.lean), [CommonFixed107](CommonFixed107.lean) and [ObstructionFixed107](ObstructionFixed107.lean).

## A negative Pell obstruction at the center

[minusPell107](MinusPell107.lean) proves an auxiliary result independent of the match. If $0<w<N$, $w\mid N$ and $N^2+1=(w^2+1)z^2$, some prime of $N$ does not divide $w$.

Put $c=2w^2+1$, $G=c^2-1$ and write $(c+\sqrt{G})^k=C_k+S_k\sqrt{G}$. Then
$$
(2N^2+1)^2=1+G(Nz/w)^2.
$$
The [Stage 96 Pell parametrization](../stage96/Pell96.lean) gives $2N^2+1=C_k$. Here $k>1$ is odd, since an even index would make $N^2+1$ a square. For a prime $\ell=2j+1\mid k$ put $F=C_j+(c+1)S_j$. The [index identities](PellIndex107.lean) give
$$
C_\ell-1=2(wF)^2,\quad C_\ell-1\mid C_k-1,\quad
F>\ell,\quad F\equiv\ell\pmod{w^2}.
$$
Hence $F\mid N$. If all of its prime divisors divided $w$, each would equal $\ell$. Then $\ell^2\mid F$ and $\ell^2\mid w^2$, impossible by the congruence.

Now let $T$ be even. A common base $K=q^a$, $B=q^b$ would imply $q^a+1\mid q^b-1$ and $2a\mid b$ by the gcd of powers minus one. Thus $B=K^{2n}$ and
$$
X^2=K\frac{K^{2n-1}+1}{K+1}.
$$
The two factors are coprime positive integers, so $K=w^2$ and the quotient is $z^2$. For $n>1$ apply the lemma to $N=w^{2n-1}$. For $n=1$, $X^2=K$ gives $Y=X^5$, excluded by [rankTwo98](../stage98/GapRank98.lean). This proves the obstruction for composite bases too. Every prime of $B$ divides $X$ and then $K$, ruling out a prime power $K$. See [PlusPowers107](PlusPowers107.lean).

## The local calculation and the rank test

At any high central prime $q$ write $a=\nu_q(X)>0$. Since $\nu_q(Y)>6a$, $B=q^{5a+1}V$. Also $q\nmid s$ by the central equation and the parity of $K$. Cancelling $q^{2a}$ gives
$$
X=q^a Z,\quad K=q^{2a}M,\qquad s q^{3a+1} V+M=JZ^2,\qquad q\nmid MZ.
$$
For odd $T$ and prime power $K$ this forces $M=1$, so $2Z^2\equiv1\bmod q$ and $2$ is a square modulo $q$. See [LiftCenter107](LiftCenter107.lean) and [OddCenter107](OddCenter107.lean).

All primes of $A,C$ divide $E$. Since $\gcd(K,E)\mid3$, the prime of $K$ outside 3 guaranteed above separates $K$ from $A,C,E$. A prime of $J$ separates it from those four. For the sixth number $B$, two valuations at primes of $K$ outside 3 eliminate all other columns except $B,K$. If their two-by-two determinant is nonzero, the relation is trivial by rank five. Otherwise one high prime $q\ne3$ gives $2\nu_q(B)>5\nu_q(K)$ and propagates this strict inequality to every prime of $K$ outside 3. The central equation then forces the exact valuations in result 5.

## A second interpolation test

Write $r/L=(T+3X^2-2)/P$ in lowest terms with $L>0$. [normalizedHermite107](LocalHermite107.lean) gives $L\mid P$ and
$$
L(2Y+3X^5)=rP^2+5LX^3.
$$
Define $(c_0,c_1,c_2)=(4r-15L,r,4r+15L)$ and $(j_0,j_1,j_2)=(12r-25L,5L,-12r-25L)$. Expansion at each position yields integers $u_i$ with
$$
2Lb_i=a_i^2(c_i+a_i j_i+a_i^2u_i).
$$
For each odd divisor $d\mid a_i$ one has
$$
d\mid b_i/\gcd(b_i,a_i^2)\quad\Longleftrightarrow\quad d\mid c_i.
$$
In addition, if $\nu_p(b_i)>4\alpha$ with $\alpha=\nu_p(a_i)$, then $p^\alpha\mid c_i$ and $p^{2\alpha}\mid c_i+a_i j_i$, including at 2. Thus [liftsHermite107](LiftsHermite107.lean) applies at all three high primes supplied by Stage 106. The possible zero $4r=15L$ is excluded separately in [ResonanceHermite107](ResonanceHermite107.lean). In that case the three integers $8b_i/a_i^{k_i}$ for $(k_0,k_1,k_2)=(3,2,2)$ exceed 40. At a position where $3\nmid a_i$ and $4\nmid b_i$, the support and coefficient constraints force that integer to divide 40.

If all three $a_i^2\mid b_i$, then $L=1$, $8\mid X$, $r$ is even with $r\ge6$, and **$Y>(X+1)^6$**. Every prime of $b_i/a_i^2$ divides $c_i$. See [HeightHermite107](HeightHermite107.lean). This height bound uses the three square divisibilities.

## Why rank and large rises alone cannot finish the argument

The following elementary construction is separate from the Lean proofs. Set $x=20$, $T=2J$, $y=20+20\cdot21\cdot22J$ and for any nonnegative integer $h$ take
$$
J=6350011651180853727+15478106954403843750h.
$$
Then $A=1+462J$, $B=1+440J$, $C=1+420J$. We have $5^6\mid A$, $7^6\mid B$, $11^4\mid C$ and $5\cdot11\cdot13\mid E$, $2\cdot7^2\mid K$. The six numbers in the order $(A,C,E,K,B,J)$ have a lower triangular valuation matrix using the primes $(73,101,13,2,7,3)$ as rows, with every diagonal entry positive. This follows by reduction modulo each prime. All the indicated moduli divide the progression difference, as checked by [check107.py](check107.py).

These triples satisfy the three lower divisibilities, the large rises of Stage 106 and full rank six. **They fail the prime support test**, for example $73\mid A$ while $73\nmid20$. This construction shows the limitation of using the rank and rise conditions in isolation. It is not a counterexample to #850.

## Verification and remaining question

With Lean and Mathlib v4.24.0, leanc and Python 3.10+ available, set LEAN_PATH to the Mathlib build and its dependencies. From this directory use

~~~sh
python3 verify107.py
python3 check107.py
~~~

The default [verifier](verify107.py) traverses 153 earlier source modules plus 36 new ones. The [recorded run](verification.log) used the option --prebuilt with earlier modules available on LEAN_PATH. It compiled the 36 new modules in an isolated directory and checked 23 statement types. All 52 public theorems use only the standard axioms propext, Classical.choice and Quot.sound or a subset. None requires compiler trust. The [integer checks](check107.log) cover 8,192 noninitial Pell solutions, 316,800 common-base triples, 368,640 interpolation rows and the progression above. They supply no input to the proofs.

The open issue in this branch is whether all of $\operatorname{rad}(A)\mid x$, $\operatorname{rad}(B)\mid X$ and $\operatorname{rad}(C)\mid x+2$ can hold at once. One target is to use the exact central valuations together with the two endpoint interpolation congruences to force a prime outside its prescribed position. A complete solution would also have to handle matches with $D>1$.

