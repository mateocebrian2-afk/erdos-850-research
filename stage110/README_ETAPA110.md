# Stage 110 — How much of the lower center must stay unchanged?

**Partial results for [Erdős #850](https://www.erdosproblems.com/850).** We strengthen the central prime theorem of [Stage 109](../stage109/README_ETAPA109.md), find simultaneous unchanged primes at all three positions in one branch, and prove a descent independent of the rank. The general question remains open.

## Setting and main theorem

For $0<x<y$ a *match* means that $x+i$ and $y+i$ have the same prime divisors for $i=0,1,2$. We study the branch with $x+i\mid y+i$ for all three positions. Write

$$
X=x+1,\quad Y=y+1,\quad P=X^3-X,\quad
A=y/x,\quad B=Y/X,\quad C=(y+2)/(x+2).
$$

For a match in this branch [Stage 106](../stage106/README_ETAPA106.md) gives an integer $T>2$ with $2(y-x)=TP$. Set $g=\gcd(T,2)$, $s=2/g$, $J=T/g$, $K=(T-2)/g$ and $E=T+1$. Then
$$
2A=2+TX(X+1),\qquad sB+K=(K+s)X^2,\qquad 2C=2+TX(X-1).
$$
A multiplicative dependence of $(A,C,E,B,K,J)$ means rank five for these matches by [Stage 107](../stage107/Five107.lean).

Let $W$ be the full part of $X$ on primes of $K$, and let $F$ be the complementary divisor,
$$
W=\gcd(X,K^X),\qquad F=X/W.
$$

**Theorem.** In rank five, if $3\nmid X$ or $9\nmid K$ or $X\ge2^{96}$, then
$$
\boxed{W^2<X<F^2,\quad \gcd(F,K)=1,\quad
  \nu_p(Y)=\nu_p(X)\ \text{for every prime }p\mid F.}
$$

Thus more than half of $\log X$ comes from primes whose multiplicities are unchanged. This says nothing about the fraction of *distinct* primes. The only possible exception to the size bound is $3\mid X,\ 9\mid K,\ X<2^{96}$. The existence of at least one unchanged central prime still holds there by Stage 109. The theorem is [half110](Half110.lean).

**Prime production.** Under the same size or congruence alternatives, assume termwise divisibility, the step equation, a dependence and $W^2\ge X$. Then [outside110](Half110.lean) gives an $i\le2$ and a prime $p$ dividing $(y+i)/(x+i)$ and missing from $P$. This implication does not assume a match. Stage 109 required $W=X$ for its corresponding criterion.

For instance $X=18,T=8,y=23273$ gives $(A,C,E,B,K,J)=(1369,1225,9,1293,3,4)$. Here $E=K^2$, $W=9$, $F=2$, and the criterion applies even though $2\mid X$ and $2\nmid K$. The prime $37\mid A$ is absent from $17\cdot18\cdot19$.

## How the proof splits

### 1. When 3 is absent from X or K

A high central prime $q$ with $\nu_q(Y)>6\nu_q(X)>0$ divides $K$, so $q\ne3$. [Threshold107](../stage107/Threshold107.lean) propagates the high multiplicity to every prime of $K$ except 3 and fixes $\nu_p(K)=2\nu_p(X)$ there. Thus with $D=3^{\nu_3(K)}$ we have
$$
K=DW^2,\qquad W^4\mid B,\qquad sF^2\equiv D\pmod{W^2}.
$$
The last statement follows by dividing the central equation by $W^2$. See [Away110](Away110.lean).

If $F\le W$ then $D<W^2$. Otherwise $9\mid K$, $3\nmid X$ and [fullStrip108](../stage108/FullStrip108.lean) gives $E\mid X^2-1$ despite $E>K\ge W^4\ge X^2$. Now $sF^2$ equals $D$ or $D+W^2$. If $3\mid K$ the first is impossible modulo 3. The second requires $s=2$, and is again impossible modulo 3 since both $F^2,W^2$ are 1 modulo 3. If $3\nmid K$, $D=1$. The even step contradicts $1<F\le W$. For the odd step [exceptionalOdd108](../stage108/MainOdd108.lean) gives $K\equiv1\bmod48$ and $K^2<X^2$, impossible as $K=W^2\ge X$. See [Compare110](Compare110.lean).

### 2. When 3 divides X and divides K exactly once

Stage 109 proves that the step is even and there are $q,a,n,U$ satisfying
$$
 K=3q^a,\quad B=3q^{a+n},\quad
 q^n+1=(3q^a+1)U,\qquad X^2=3q^a U,
$$
with $3\nmid q$, $a\ge2$, $n$ odd, $2n>3a$, $3\mid q+1$, $U$ three times a square. [Single110](Single110.lean) rules out $q<11$.

Write $n=ak+r$, $0\le r<a$. Reducing modulo $3q^a+1$ gives $(-1)^k q^r\equiv-3^k$. The difference cannot vanish since $k>0$ and $3\nmid q$. Hence $3q^a+1\le 3^k+q^r$, which forces $k\ge6$. [Order110](Order110.lean) then gives
$$
 2\big(3q^a(q+1)n\big)^2<q^n.
$$
No prime of $q$ divides $U$. By lifting the exponent at 3, $3^{\nu_3(U)}\le(q+1)n$. Consequently $W^2\le3q^a(q+1)n<X$ since $q^n+1=X^2+U\le2X^2$.

### 3. When $3\mid X$ and $9\mid K$

Put $M=E/3$, $L=\lfloor\log_2(8X^3)\rfloor$. Stage 109 supplies endpoint blocks $M=UV$ and short exponents
$$
 U^a=A^u,\quad V^c=C^v,\quad a,c\le L,\quad 2^{u+v}\le M.
$$
This time we use **both** exponents from each block. The equality $uc=va$ would make $AC$ and $M$ powers of the same integer. As $AC>M^2$ and $\gcd(A,C)=1$, both endpoints would be perfect powers of the same degree at least three, excluded by the spacing bound of Stage 107. Thus
$$
 A^{uc}C^{va}=M^{ac},\qquad uc\ne va .
$$
See [EqualThree110](EqualThree110.lean) and [PeriodThree110](PeriodThree110.lean).

Every divisor $G\mid X$ supported on primes with $\nu_p(Y)\ge3\nu_p(X)$ satisfies $G\mid3(uc-va)$ by the endpoint congruence at the center. In particular **all the full high prime powers together** satisfy
$$
 G<3\lfloor\log_2 M\rfloor L.
$$
If any prime outside 3 has $\nu_q(Y)>6\nu_q(X)>0$, then $K=3^{\nu_3(K)}G^2$ for such a $G>1$ by [ThinThree110](ThinThree110.lean). This logarithmic bound concerns the high part. Other primes dividing $W$ need separate treatment.

Since $M^{ac}\equiv1\bmod X$, lifting the exponent on $W$ gives $W\mid 2(M-1)ac$ and $X\le2(M-1)L^2F$. For $M\ge224532838$ the tenth-order bound of Stage 108 gives $M^5<81X$. Therefore
$$
 X^4<81(2FL^2)^5.
$$
For $X\ge2^{96}$, $L\ge288$. The assumption $F^2\le X$ bounds $X^3$ above by the larger of $(2\cdot224532838)^6 L^{12}$ and $81^2\,2^{10} L^{20}$, according to the size of $M$. Induction from $L=288$ shows that eight times the sum is below $2^L$, contradicting $2^L\le8X^3$. See [SizeThree110](SizeThree110.lean), [MassThree110](MassThree110.lean) and [MainThree110](MainThree110.lean).

## Three primes that avoid every multiplier

There is a second conclusion **without a height restriction**. If $3\mid X$ and $3\mid K$ in a rank-five match with termwise divisibility, [triple110](Triple110.lean) gives distinct primes
$$
 p\mid x,\quad q\mid X,\quad r\mid x+2,\qquad
 p,r\nmid E,\quad q\nmid K,\qquad \gcd(pqr,ABC)=1 .
$$
In particular each position has an unchanged multiplicity. These three primes are distinct from the three primes with strong increases from Stage 106.

To see why, write $E=3^fM$, $3\nmid M$. Removing the entire power of 3 in the rank relation gives $A^m C^n=M^d$, $d>0$, by [Relation110](Relation110.lean). Since $A,C>M$, both $m,n<d$. The endpoint multipliers are coprime and avoid 3. Thus every prime of $A$ occurs in $A$ to a higher power than in $E$, and likewise for $C$. Use
$$
 2A=2E+Tx(x+3),\qquad 2C=2E+T(x+2)(x-1).
$$
For any prime of $A$, its full power in $x$ divides $2E$ by comparison of valuations. The analogous statement holds for $C$. For $z=x,x+2$ define $R_z=z/\gcd(z,2E)$. Both $R_z$ are coprime to $E$. In particular, if $2\mid R_z$ then $4\mid z$, which handles the possible overlap at 2. See [Local110](Local110.lean) and [Outer110](Outer110.lean).

In both branches [Height110](Height110.lean) gives $E=3^bN$ with $2N<x$. For $9\mid K$, take $N=E/3$ and use the height inequality of Stage 108. Otherwise take $N=E/9$ and use $q^a\mid U-1$ in the single-factor case above. Since neither endpoint is divisible by 3, both $R_z$ exceed one. Picking a prime from each gives distinct primes, since 4 cannot divide both endpoints. Stage 109 supplies the third prime at the center.

## An independent descent for two squares

Suppose $T$ is even, $K=S^2$ and $B=N^2$. No rank condition is needed for [pairEnd110](PairEnd110.lean), which proves that $S/\gcd(S,X)$ must have at least **two distinct prime divisors**. In the corresponding Lean files the square root $S$ is called W.

Put $w=\gcd(S,X)$, $d=S/w$, $Z=X/w$, $r=N/w$. A common prime of $S,X$ exists by central support and $w\mid N$ follows from the equation. For $Z>d$, put $\ell=r-dwZ$. Then
$$
 r^2+d^2=((dw)^2+1)Z^2,\quad
 Z'=Z-2dw\ell=\frac{\ell^2+d^2}{Z},\qquad r'=|dwZ'-\ell|.
$$
This [descent](DescentEnd110.lean) preserves the equation and $Z$ modulo $d$, with $0<Z'<Z$. For $d$ an odd prime power the terminal case has $Z<d$, $r\equiv\pm Z\bmod d^2$. Substitution puts a square strictly between consecutive squares. For a power of 2 the corresponding modulus is $d^2/2$ and the remaining possibility $d=2w$ forces $S$ to be a power of 2, excluded by [multipleCenter107](../stage107/Center107.lean). The case $d=1$ uses the negative Pell obstruction and the prescribed prime supports. See [GcdEnd110](GcdEnd110.lean), [TwoEnd110](TwoEnd110.lean) and [SupportEnd110](SupportEnd110.lean).

One of the two primes must differ from 3 and has $\nu_p(K)>2\nu_p(X)$. By [MainEnd110](MainEnd110.lean), any central rise above six at a prime other than 3 forces rank six in this case. In particular the square branch with $3\nmid X$ cannot have rank five.

## The odd endpoint sieve now checked by the kernel

[fixedEndpointOdd110](MainOdd110.lean) completes the external enumeration of [Stage 109](../stage109/Odd109.md) in Lean. Suppose $T$ is odd and either $K$ is a prime power or there is a dependence with $3\nmid K$. Then some **odd** prime of an endpoint misses $E$ and keeps its multiplicity there.

In the residual branch of Stage 109, $K=q^a,\ B=q^b,\ q=3\cdot2^u+1$. The conditions at 5 force $5\mid 2B+K$. As $5\nmid K+2$, the central equation gives $5\mid X$ and hence $25\mid2B+K$. The lift to 25 cuts the period from 40,320 to 360. [LocalOdd110](LocalOdd110.lean) proves the lift, [PeriodOdd110](PeriodOdd110.lean) proves coverage, and [TreeOdd110](TreeOdd110.lean) computes the result by kernel reduction. The rows use residues of $(u,a-1,b-1)$ so positive exponents stay positive even for nonunits.

| Period | Moduli added | Rows before filtering | Survivors |
|---:|---|---:|---:|
| 4 | 5 | 64 | 8 |
| 12 | 9, 7, 13 | 216 | 14 |
| 60 | 25, 11, 31, 61 | 1,750 | 4 |
| 180 | 19, 37, 181 | 108 | 4 |
| 360 | 41, 73 | 32 | 0 |

## Reproduction

Run from stage110 with Lean and Mathlib v4.24.0, leanc, Python 3.10+ and Mathlib and its packages on LEAN_PATH.

~~~sh
python3 verify110.py
python3 check110.py
~~~

By default the [verifier](verify110.py) follows 269 earlier modules plus 29 new ones. The [recorded run](verification.log) used `--prebuilt` for earlier stages and rebuilt all 29 new modules in an isolated directory. The audit checks 20 statement signatures and all 56 public theorem dependencies. Only propext, Classical.choice and Quot.sound, or subsets, occur. In particular the empty sieve tree has no axiom dependencies.

The [independent checks](check110.py) reproduce the odd sieve counts by solving for a square modulo each prime. They also test $7\le X\le256$, $3\le T\le2048$ with integral multipliers. Of 34,247 cases meeting the size and range tests, 20,003 had $F>1$ and so lay outside the previous support criterion. Twenty of these had rank below six. All twenty had a prime outside $P$. The script also checks 19 nontrivial square solutions with $2\le S\le256$, $2\le X\le3000$, at least two distinct primes dividing $S$, $\gcd(S,X)>1$ and $S\nmid X$. See [check110.log](check110.log). These computations supply no Lean input.

**Remaining issue.** A large unchanged divisor is compatible with a different, small prime power carrying a very large exponent in $Y$. The determinant bound controls the high prime powers in $X$. Their exponents in $B$ remain unrestricted by that bound. Excluding that concentration would give a way forward in rank five. Rank six and the branch with a loss of multiplicity require further arguments.
