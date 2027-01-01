# Stage 96 — Primes in the denominator product outside the common difference

**Partial result for [Erdős #850](https://www.erdosproblems.com/850).** We prove existence of the requested prime under several sufficient conditions with no absolute height bound. The general assertion is still open. [Target96.lean](Target96.lean) gives one statement collecting the necessary conditions that survive.

## Setup and results

Write $0<x<y$, $X=x+1$, $Y=y+1$, $P=X^3-X$, $Q=Y^3-Y$, $R=\operatorname{rad}(Q)$, and assume $\Delta=y-x=mR$. Set

$$
g_i=\gcd(x+i,y+i),\quad d_i=(x+i)/g_i,\quad n_i=(y+i)/g_i,\quad
D=\prod_{i=0}^2 d_i,\quad N=\prod_{i=0}^2 n_i .
$$

Since $R\mid\Delta$, every prime in the upper triple divides its lower counterpart. The target is a prime $p\mid D$ such that $p\nmid\Delta$. Such a prime occurs in a lower entry and is absent from its upper counterpart. Conversely any prime witnessing this failure divides $D$ and misses $\Delta$. Thus absence of the requested prime is exactly a match under this setup. See [Stage 95](../stage95/RadicalTest95.lean) and [matchOfNoEscape96](Heavy96.lean).

Define $\epsilon=\gcd(x,2)$, $A=P/(\epsilon R)$, $U=Q/R$, $s=\epsilon D$ and $t=m/\gcd(A,m)$. These are integers. Here $A$ is a new quotient and $s,t$ are global coefficients.

| Sufficient condition for a prime $p\mid D$, $p\nmid mR$ | Lean |
|---|---|
| $m\equiv2\pmod4$ | [twoModFour96](Target96.lean) |
| The residue alternatives in section 2 all fail | [residueMissing96](Residue96.lean) |
| Each odd prime $q\mid y+i$ satisfies $\nu_q(y+i)\ge2(1+\nu_q(m))$, and either $Y\le X^3$ or $t\le x$ | [cubeMissing96](Cube96.lean) |
| $m=1$ and every odd prime of the upper triple occurs at least twice in its entry | [firstMissing96](Cube96.lean) |
| The integer $K$ in section 4 is a square times a divisor of 210 | [squareMissing96](Sieve96.lean) |

The third row includes the simpler condition $m\le x$ in place of $t\le x$. The exponent condition concerns **odd primes**, with no constraint at the prime 2. None of the tests requires an absolute upper bound on the exponents.

## 1. From the upper bound to an exact test

The bounds in [Stage 95](../stage95/Upper95.lean) have the form $P/(2\Delta)\le D\le P/H$, where $H\mid\Delta$. Thus comparing the two endpoints alone cannot give a contradiction. To retain more information we use the exact common factor. Put $G=\prod_i g_i$. At equal parity

$$
G=\gcd(P,\epsilon\Delta).
$$

Indeed $g_i=\gcd(x+i,\Delta)$. The middle entry is coprime to both endpoints, and the endpoints have common divisor $\epsilon$. For the even endpoints the formula retains the extra factor of two. Since $\epsilon R\mid P$, substitution and cancellation give [multiplier96](Multiplier96.lean)

$$
\boxed{D=\frac{A}{\gcd(A,m)}},\qquad s\Delta=tP .
$$

The following sieve depends only on the upper block and $m$.

$$
C_m=\gcd(y+1,U+m)\,\gcd(y(y+2),U-2m).
$$

Here $U>2m$ follows from $mR<y$ and $Q>2y$. By [missingPrime96](Multiplier96.lean), for **every** prime $p$,

$$
(p\mid D,\ p\nmid\Delta)\quad\Longleftrightarrow\quad(p\mid A,\ p\nmid C_m).
$$

The key expansion is $U=\epsilon A+m(X^2+XY+Y^2-1)$. At a prime of $\Delta$ dividing $A$, the coefficient of $m$ reduces to $-1$ on the middle entry and $2$ on the endpoints. Conversely a prime of both $A$ and $C_m$ divides the difference, by the congruence in the corresponding gcd and the support of $Q$. Any contribution removed by $\gcd(A,m)$ already divides $\Delta$.

In particular [missingScreen96](Multiplier96.lean) gives the exact decision test $A\nmid C_m^{\lfloor\log_2 A\rfloor}$. This avoids factoring the lower block once $R$ is available. The logical equivalence does not prove that the test always succeeds.

For $m\le n$ and $2n\le U$, [screenIntersection96](Multiplier96.lean) also gives
$\gcd(C_m,C_n)=\gcd(C_m,\gcd(y,2)(n-m))$. An odd prime common to two screens must divide the distance between their multipliers.

## 2. Residues and the cubic threshold

[Residue96](Residue96.lean) formalizes the crossed Jacobi-symbol argument of the earlier [reciprocity note](../RECIPROCITY.md). Under a match the possibilities are

* $4\mid m$ and $x\equiv y\pmod8$,
* $m$ odd and $(x,y)\equiv(0,6)$ or $(6,0)\pmod8$.

This uses $R\equiv2\pmod4$. In particular the entire class $m\equiv2\pmod4$ is excluded at every height.

Now suppose the odd-prime condition of the third row holds, and assume for contradiction that there is no requested prime. At an odd prime dividing a lower entry put $r=\nu_q(x+i)$, $v=\nu_q(\Delta)$ and $u=\nu_q(y+i)$. Matching implies $v=1+\nu_q(m)>0$. Since $u\ge2v>v$, subtraction gives $r=v$, so $2r\le u$. Every odd lower entry therefore has its square dividing its upper counterpart and $D$ is a power of two, possibly one. See [Heavy96](Heavy96.lean).

From $s\Delta=tP$, [riseCongruences96](RiseMultiplier96.lean) obtains

$$
 \gcd(n_0,\Delta)\gcd(n_2,\Delta)\mid s+2t,\qquad
 s\equiv t\pmod{\gcd(n_1,\Delta^2)} .
$$

The nontriviality of each numerator and upper-to-lower support inclusion also give $s\ne t$. Indeed $s=t$ would force $\Delta=P$. Reapplying the congruence with coefficients $1,1$ would give two distinct endpoint primes dividing 3.

* **Even $x$.** Only the endpoint divisible by four can contribute to $D$. [evenD96](EvenD96.lean) gives $s=2D\le x+1$. The boundary $2D=x+2$ would leave the right endpoint gcd equal to two, with its numerator and denominator both even. The odd middle gives $X\mid s-t$ in the integer sense. Hence $t\ge X+s$ by [evenThreshold96](Threshold96.lean).
* **Odd $x$.** Both endpoints are odd. Their square divisibilities give $x(x+2)\mid s+2t$, and $s=D\le x+1$. The case $x=1$ cannot match. For $x\ge3$ these inequalities force both $t>s$ and $t>x$.

Thus $t>x$ and $\Delta>P$ in either case. Since $X+P=X^3$, we get $Y>X^3$. This proves the claimed conditional exclusions.


## 3. Three distinct square classes

For $z>0$ let $\mathrm{sf}(z)$ be the squarefree integer $w$ with $z=wu^2$. This records the primes with **odd** valuation. The earlier [smaller start](../SMALLER_START_BOUND.md) and [pairwise support](../PAIRWISE_SUPPORT_RANK.md) notes discuss related square classes.

The classical ingredient is Størmer's Pell argument, as in [M. Klazar, Theorem 2](https://kam.mff.cuni.cz/~klazar/stormer.pdf). We give an elementary Lean proof of the form needed here. Suppose $1<L<T$, $L^2=B+1$, $T^2=E+1$, and $BE$ is a square. Then **some prime divides $E$ but does not divide $B$**.

* [Split96](Split96.lean) writes $B=ga^2$, $E=gb^2$ with $g=\gcd(B,E)$ and $\gcd(a,b)=1$.
* [Pell96](Pell96.lean) uses subtraction of Pell solutions and descent on the coefficients to obtain $W^2=g+1$. Both solutions are powers of $W+\sqrt g$.
* The larger solution has index greater than one. Its coefficient $b$ of $\sqrt g$ has a prime outside $g$ by [freshPell96](Inter96.lean). Coprimality excludes this prime from $a$ as well.

For a pair of positions at distance $h=1,2$ take $\ell h=2$ and use $(\ell z+1)^2=1+\ell^2z(z+h)$. Equal square classes at the two positions would supply a prime of the upper pair missing from the lower pair. That contradicts $R\mid\Delta$. Hence the following three numbers are pairwise distinct even under one-sided inclusion, by [distinctClasses96 and reducedClasses96](Inter96.lean).

$$
w_i=\mathrm{sf}((x+i)(y+i))=\mathrm{sf}(d_i n_i),\qquad i=0,1,2.
$$

Two auxiliary quantitative statements are available independently of the finite sieve.

* For $W>1$, $W^2=g+1$ and $T$ the rational coordinate of $(W+\sqrt g)^k$, [index96](Index96.lean) gives $k\le\prod_{p\mid T^2-1,\ p\nmid g}p$ for $k\ge 1$. Each prime step of the index supplies a new prime at least as large as that step, by the rank bound and composition of solutions.
* Under the square hypothesis on $BE$ above, [centerCube96](External96.lean) gives $\gcd(T,L^k)^3<9T$ for every natural $k$, using the recurrence at odd multiples of the first common index.

## 4. A parity obstruction on the shared primes

Suppose no prime at most 7 witnesses failure and $R\mid\Delta$. If each $(x+i)(y+i)$ has even valuation at every prime at least 11, then $w_i\mid210$. There are 16 choices per position. Distinctness leaves 3,360 ordered triples.

[Filter96](Filter96.lean) tests each triple modulo $n=3,5,7,16$ independently. For the corresponding prime $q=3,5,7,2$, require a common pair of residues $x,y$ for the three positions, satisfying for each $i$

$$
q\mid x+i\ \Longleftrightarrow\ q\mid y+i,\qquad
(x+i)(y+i)\equiv w_i u_i^2\pmod n
$$

for some residue $u_i$. The successive counts of remaining triples are **456, 60, 6, 0**. [Kernel96](Kernel96.lean) certifies rejection of every distinct triple by `decide +kernel`. The intermediate counts come from the independent Python check.

Thus **any match has a shared prime at least 11 with an odd change of multiplicity**. A prime of this size can occur in just one position of each block, so the parity change is also visible in $PQ$. See [Odd96](Odd96.lean) and [Block96](Block96.lean).

To turn this into a sufficient condition for the desired prime, define

$$
J=\gcd(D,C_m^{\lfloor\log_2 D\rfloor}),\qquad K=JN.
$$

For every prime $q\mid Q$, a contribution from $D$ at $q$ is retained in full in $J$ by section 1. Since $PQ=G^2DN$, [testVal96](Sieve96.lean) gives

$$
\nu_q(K)\equiv\nu_q(PQ)\pmod 2\qquad(q\mid Q).
$$

If all $q\ge11$ dividing $Q$ have even valuation in $K$, the odd change forced by the local sieve cannot come from a shared prime. Consequently there is a prime $p\mid D$, $p\nmid mR$ with **either** $p\le7$ **or** $\nu_p(D)$ odd. In particular $K=dz^2$ with $d\mid210$ suffices. See [parityMissing96 and squareMissing96](Sieve96.lean).

## 5. What remains

[target96](Target96.lean) proves that either the requested prime exists or **all three** of the following necessary conditions hold.

1. The residues are among the alternatives in section 2.
2. Some prime $q\ge11$ of $Q$ has odd valuation in $K$.
3. Either $Y>X^3$ and $t>x$, or some odd prime $r\mid y+i$ satisfies $\nu_r(y+i)<2(1+\nu_r(m))$.

In particular, at $m=1$ a surviving match must have opposite residues 0 and 6 modulo 8, an odd prime of exponent exactly one in the upper block, and a shared prime at least 11 with odd change. The two prime witnesses need not be identified with one another. We have no contradiction between the three conditions and $A\mid C_m^{\lfloor\log_2 A\rfloor}$. This is the remaining gap in this approach.

For context, [Hexagon 2612.05329v1, Corollary 2](https://hexagonmath.org/pdf/2612.05329v1) reports $\log Y<2^{31\,403\,743}$ using the length comparison in its Section 5. Neither that comparison nor an abc hypothesis is used in the proofs here.

## 6. Reproduction

Use Lean and Mathlib v4.24.0 with Mathlib and its dependencies on `LEAN_PATH`, and Python 3.10 or later. From the repository root run

```sh
python3 -B stage96/verify96.py
python3 -B stage96/check96.py
```

[verify96.py](verify96.py) rebuilds the 18 new modules and four Stage 95 dependencies from source in a temporary directory. It checks seven example statements and the axiom reports of all 76 public Stage 96 theorems. Only `propext`, `Classical.choice` and `Quot.sound` are allowed. See [verification.log](verification.log).

[check96.py](check96.py) repeats the finite sieve independently, checks the formula for $G$ on all 359,400 positive equal-parity pairs $x<y\le1200$, and checks 69,853 pairwise screen intersections. These are arithmetic tests of the identities. The pair counts do not count matches of prime supports. See [checks96.log](checks96.log).
