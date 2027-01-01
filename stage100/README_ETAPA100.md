# Stage 100 — Endpoint divisibility, exact periods and the two unit cases

**Partial results for [Erdős #850](https://www.erdosproblems.com/850).** We consider $0<x<y$ with equal sets of prime divisors at $x+i,y+i$ for each $0\le i\le2$. Call this a match. Rank five denotes a match with a multiplicative relation among the six entries, as characterized in [Stage 99](../stage99/README_ETAPA99.md). Rank six denotes the independent case.

The main elementary conclusion is about the original integers. **Every rank-five match satisfies one of the following two conditions** for some $e\ge2$.

$$
\begin{aligned}
&x\mid y,\qquad &&x+2=2^e\gcd(x+2,y+2),\\
&x+2\mid y+2,\qquad &&x=2^e\gcd(x,y).
\end{aligned}
$$

In particular no odd prime can lose multiplicity at either endpoint. At the center there is no such conclusion. The [Lean proof](Main100.lean) of `endpointRank100` uses no external Diophantine theorem. It takes $y-x=mR$ explicitly, where $R=\mathrm{rad}(y(y+1)(y+2))$. Such an $m$ exists in every match, since each prime of $R$ divides the difference. With $D=\prod_{i=0}^2(x+i)/\gcd(x+i,y+i)$, failure of both conditions under $y-x=mR$ and a multiplicative relation yields a prime $p\mid D$, $p\nmid mR$ by `endpointEscape100`.

## What has been checked

| Result | Scope | Verification |
|---|---|---|
| Endpoint divisibility and exact periods | Rank five, no height limit | Lean, no additional input |
| $d\ge3$ | Rank five, no height limit | Lean, no additional input |
| $a\ge3$ | Rank five, no height limit | Lean reduction using Størmer–Ljunggren and Laurent–Mignotte–Nesterenko |
| $c$ odd, $g$ odd, $\gcd(ad,bc)=1$, and $d$ even implies $b=1$ | Rank five | Lean implications from the cited Diophantine results |
| $ua>128$ **and** $vd>128$ | Rank five, each product tested independently | Exact Python certificates plus elementary reductions |
| Upper and lower bounds on the valuation difference $W$ | Both ranks, all three positions | Lean, no additional input |

No argument in this stage eliminates all remaining systems of rank five or proves impossibility in rank six.

## 1. Periods of the odd bases

Use the residue ordering of Stage 99. The pair $(X,Y)$ is either $(x,y)$ or $(y,x)$ with $X\equiv6$ and $Y\equiv0\bmod8$. We have

$$
X=2A^a,\quad Y=2^{u+1}A^b,\quad X+2=2^{v+1}B^c,\quad Y+2=2B^d.
$$

Here $A,B>1$ are coprime, $A\equiv3$ and $B\equiv1\bmod4$, $a,b$ are odd, $a,b,c,d>0$, $u,v\ge2$ and $\gcd(a,b)=\gcd(c,d)=1$. The endpoints give

$$
A^a+1=2^vB^c,\qquad B^d=2^uA^b+1.
$$

Put $\alpha=\min(a,b)$ and $\gamma=\min(c,d)$. The exact orders are

$$
\boxed{\operatorname{ord}_{A}(2^v)=\operatorname{ord}_{A^\alpha}(2^v)=d,\qquad
\operatorname{ord}_{B}(2^u)=\operatorname{ord}_{B^\gamma}(2^u)=a.}
$$

The [proof](Period100.lean) uses two [period lemmas](Lift100.lean).

* If $A\mid B^r-1$ with $r>0$, all primes of $B^d-1$ divide $B^r-1$. Put $h=\gcd(d,r)$. If $h<d$, Stage 98 forces $d=2h$. Then $(B^h+1)/2$ is odd and greater than 1. Any prime dividing it must divide $B^h-1$, which is impossible.
* If $B\mid A^r-1$ with $r$ positive and even, write $h=\gcd(a,r/2)$, $z=A^h$, $j=a/h$. All primes of $z^j+1$ divide $z^2-1$. Lifting valuations gives $z^j+1\mid j(z^2-1)$, impossible for $z,j\ge3$. Thus $j=1$ and $2a\mid r$.

Consequently $d\mid\varphi(A)$ and $2a\mid\varphi(B)$. Moreover, $2^{vr}\equiv1\bmod A$ implies $B^{cr}\equiv1\bmod A$, and $2^{ur}\equiv1\bmod B$ implies $A^{2br}\equiv1\bmod B$. Cancel $c$ against $d$ and $b$ against $a$. The converse directions, even at the higher moduli, follow from Stage 99.

A second consequence is the strict gap

$$
ad-bc>\max(\alpha,\gamma).
$$

For the first part, $d<A$ gives $(A^a+1)^d\le4A^{ad}$ by the [elementary power estimate](Bounds100.lean). Also $2^{uc}\ge4$, $B^d>2^u A^b$ and $2^{vd}>A^\alpha$. Combining them gives $4A^{ad}>4A^{bc+\alpha}$. For the other part, $(B^d)^a>2^{ua}A^{ab}>B^{\gamma+bc}$ since $B^c\le A^a$.

## 2. Exclusion of $d=1$

[noOne100](FlipOne100.lean) needs only the endpoint equations, the stated base conditions, $u,v\ge2$, positive $c$ and odd $a,b$. The center does not enter.

For $d=1$, $A\mid2^v-1$ and $\nu_2(A+1)=v$ imply $A=2^v-1$. Then $a>1$. Substitute $B=1+2^u A^b$ and expand $B^c$ modulo $A^2$. The linear term forces $b=1$ and $A\mid2^u c+1$. Comparing the 2-adic valuations of $A(A^{a-1}-1)=2^v(B^c-1)$ gives $2^u\mid a-1$. See [LiftOne100](LiftOne100.lean).

Reducing $2^u c\equiv-1\bmod A$ by a power of 2 with exponent at most $v-1$ gives $A\le2c+1$. Also $a>c+1$ and $B\le aA$. For $c<64$ the [size estimate](FlipGrowth100.lean) at 64 gives $a\le4096$, so $u<12$ and $v<8$. [FlipFinite100](FlipFinite100.lean) checks that $A^{\max(c+2,5)}$ never divides $2^vB^c-1$ in this box. The finite check is by kernel reduction.

For $c\ge64$ the size estimate gives $a\le c^2$ and $2B\le c^3$. If $B$ were composite let $q$ be its least prime divisor. Then $q^2\le B$ and $h=\gcd(a,(q-1)/2)$ satisfies $2h<q$. Lifting at $q$ gives $q^c\le a(A^h+1)$. Since $B\le aA<2a^2$, we have $h<a$, hence $3h\le a$. See [FlipFactor100](FlipFactor100.lean).

* For $q\le c$, use $c^q\le q^c$, $(A^h)^4\le(c^q)^3$ and $(2c^2)^4<2^c\le q^c$. This contradicts $q^c\le2c^2 A^h$.
* For $q>c$, cubing the last bound gives $q^{3c}\le(2c^2)^3(A+1)B^c<2^cB^c\le c^{3c}$.

Therefore $B$ is prime. Now $2a\mid B-1=2^u A$ forces $a\mid A$. As $A\le2c+1<2a$, we have $a=A$. This contradicts $a\equiv1$ and $A\equiv3\bmod4$.

## 3. Why the endpoints align

Write $t=2^v$. We know $t\mid A+1$ and $t=A+1$ would give order one at $A$. Thus $t<A$. Write $t^d-1=q A^\alpha$. As $\alpha$ is odd, $\nu_2(A^\alpha+1)=v$, so $q\ne1$ for $d\ge2$. Reducing modulo $t$ gives $q\equiv1\bmod t$, hence $q>t$. Therefore

$$
t^d>q A^\alpha>t^{\alpha+1},\qquad \alpha+1<d.
$$

In particular $d\ge3$. When $d$ is odd and $a\ge3$, there is also $\gamma+1<a$. Indeed $2^u\mid B-1$, so $B\ge2^u+1$. The cofactor of $B^\gamma$ in $2^{ua}-1$ is at least $2^u-1$. Setting $z=2^u$, we have $(z+1)^{a-1}(z-1)>z^a$ for $z\ge4$, $a\ge3$. See [Opposite100](Opposite100.lean).

To establish alignment, $a\le b$ immediately gives $X<Y$ and $c<d$. Suppose $b<a$. Since both are odd, $b+1\le a-1$. The relations $u=\nu_2(B-1)+\nu_2(d)$ and $2^u\le d(B-1)$ give $B^{d-1}\le d A^b$ by [SmallBase100](SmallBase100.lean). If $c<d$, then

$$
A^{a-1}<B^c\le B^{d-1}\le d A^b < A^{b+1}\le A^{a-1}.
$$

The first inequality uses $2^v<A$. Since $\gcd(c,d)=1$ and $d>1$, equality $c=d$ is impossible. Hence $d<c$ and $Y<X$. Substituting into the [endpoint gcd formulas](../stage99/RankDet99.lean) proves the stated result in [Align100](Align100.lean).

## 4. Exclusion of $a=1$ via two classical results

[noUnitLeft100](Unit100.lean) takes exactly two external mathematical inputs in addition to the arithmetic hypotheses. Each is a proposition passed as an argument. Neither classical theorem has been proved in this repository.

1. [Størmer–Ljunggren, as stated in Terai, Lemma 2.1](https://www.auemath.aichi-edu.ac.jp/teacher/ykishi/FSNT/23/10-Terai.pdf#page=3). For $x,y>1$ and odd $b\ge3$, $x^2+1=2y^b$ is impossible. The listed exceptional exponent 4 is even.
2. [Laurent, Mignotte and Nesterenko, Corollary 2](https://www.sciencedirect.com/science/article/pii/S0022314X85711419), in the form of [Ddamulira and Luca, Theorem 3, pp. 162–163](https://pure.mpg.de/pubman/item/item_3181483_3/component/file_3181485/Ddamulira-Luca_On%2Bthe%2Bx-coordinates%2Bof%2BPell%2Bequations_2020.pdf#page=7). For our application the bases $2,B$ are multiplicatively independent since $B>1$ is odd. Over the rationals use degree 1 and logarithmic height bounds $1,\log B$, valid for $B\ge5$.

### A large power of two in $d$

For $a=1$ we have $bc<d$, so $J=B^c$ divides $2^u-1$. Let $s=\nu_2(B-1)$ and $e=\nu_2(d)$, so $u=s+e$. As $B\equiv1\bmod 2^s$, the cofactor $(2^u-1)/B$ is $-1\bmod 2^s$. Comparing with $(2^s+1)(2^s-1)$ yields $2s\le u$, so $e\ge s\ge2$ and $2^u\le d^2$. See [Even100](Even100.lean).

With $x_0=B^{d/4}$, the odd integer $(x_0^2+1)/2$ is coprime to $2(x_0^2-1)$. Their product is $2^u A^b$, so the former factor is a full $b$-th power greater than 1. The first classical result gives $b=1$ by [Stormer100](Stormer100.lean).

### A uniform height bound

Set $N=u+v$, $k=d-c>0$. The exact identity is

$$
2^N B^c=B^d+2^u-1,\qquad
\frac{2^N}{B^k}-1=\frac{2^u-1}{B^d}>0.
$$

We have $2^N\le B^d$ since $2^u<B^d$ and $B^c\ge2$. Put $\Gamma=N\log 2-k\log B>0$. The second classical input is precisely the following specialization in [LogInput100](LogInput100.lean), with natural logarithms.

$$
\log\Gamma>-24.34\max\{21,\log(N/\log B+k)+0.14\}^2\log B.
$$

Let $n=\lfloor\log_2 d\rfloor$. We have $N/\log B+k\le3d$ and $\Gamma\le(2^N-B^k)/B^k$. For $F=25\max(21,n+4)^2$ the Lean conversion gives $B^k<B^F(2^N-B^k)$. Multiplying by $B^c$ gives

$$
B^d<B^F(2^u-1)\le B^F d^2\le B^{F+2(n+1)}.
$$

For every $n\ge14$, $F+2(n+1)<2^n$ by induction. This contradicts $2^n\le d$. Hence $d<2^{14}$, $e\le13$ and $u\le27$. See [Height100](Height100.lean).

### Kernel-checked end of the argument

Stage 99 gives $g=\gcd(|(u+1)a-b|,|(v+1)d-c|)\ge8$. Now $a=b=1$, so $g\mid u$. As $d$ is even and $c$ odd, $g$ is odd. The constraint $s\ge u-13$ gives $J\equiv1\bmod 2^{\max(2,u-13)}$. Set $m_0=2^{\max(2,u-13)}$. The two factors of $2^u-1$ have the form $m_0 i+1$ and $m_0 j-1$. Since $2^u<(64m_0)^2$, at least one of $i,j$ is less than 64. [Candidates100](Candidates100.lean) enumerates both possibilities by kernel reduction.

| Range | Possible $J$ after the divisor test |
|---|---|
| $u=9$ | 73 |
| $u=11$ | 89 |
| $15\le u\le27$ | 4681, 1057, 217, 4161, 513, 2049, 8193 |

There are no other cases. For any odd prime $p$ with $p-1\mid d$, either $p\mid J$ or $B^d\equiv1\bmod p$. The latter gives $p\mid A$ and $2^v J\equiv1\bmod p$. Use $3,5,17$ in all rows and also $257$ in the last row since $e\ge\lceil u/2\rceil$. Each prime divides $2^{16}-1$, so the sixteen residues of $v$ suffice. [Fermat100](Fermat100.lean) proves that no residue survives. This proof uses neither the Python searches nor the factorization file.

## 5. Remaining exponents and the external inputs

[remaining100](Main100.lean) connects the original triple to all of the following restrictions. In addition to the two classical inputs above, it uses three explicit propositions.

* [OddRight100](OddRight100.lean) uses [Zhu, Le and Togbé, Lemma 2.7](https://doi.org/10.1017/S000497271200010X). If $c$ is even and $v$ is even then Stage 99 forces $a=1$. If $c$ is even and $v$ odd, $A^a+1=2(2^{(v-1)/2}B^{c/2})^2$. The classification for $a>2$ gives $(23,78,3)$. The odd part 39 of 78 cannot equal a power of $B\equiv1\bmod4$. Thus $c$ is odd. Stage 99 then gives $g$ odd and $g\ge9$.
* [Coprime100](Coprime100.lean) uses the absence of solutions $Z^p\pm1=2^m T^p$ for odd primes $p$, $Z>1$, $T>0$, $m\ge2$. To see this, reduce $m$ modulo $p$ by absorbing powers of 2 into $T$. Remainder 0 is Fermat's Last Theorem. Remainders $2,\ldots,p-1$ are covered by [Ribet, Theorem 3](https://arxiv.org/pdf/math/9508208#page=3). For remainder 1 the new $T$ is even, also covered by that theorem. The signed equations are primitive since one term is 1. Applying this to a prime common to $a,c$ or to $b,d$ gives $\gcd(a,c)=\gcd(b,d)=1$. Together with the original coprimalities this gives $\gcd(ad,bc)=1$.
* [EvenIndex100](EvenIndex100.lean) takes the minus case $Z^n-1\ne2^m T^n$ for odd $n\ge3$, $m>0$. For $m\ge2$ reduce to an odd prime dividing $n$ as above. For $m=1$ use [Darmon–Merel, Main Theorem 1](https://perso.imj-prg.fr/wp-content/uploads/merel-pub/winding.pdf#page=1) with the signed power $(-1)^n$. When $d$ is even, $U=B^{d/2}\equiv1\bmod4$ and $u\ge3$. Coprimality of the odd parts in $(U-1)(U+1)=2^u A^b$ gives $U+1=2Z^b$, $U-1=2^{u-1}T^b$, hence $Z^b-1=2^{u-2}T^b$. It follows that $b=1$.

The following two orientations remain, with $a,d\ge3$, $a,b,c,g$ odd and $\gcd(ad,bc)=1$. The argument in [Direction100](Direction100.lean) gives

| Orientation | Constraints |
|---|---|
| $X<Y$ | $a<b$, $c+1<a$, $a+1<d$, $d$ odd |
| $Y<X$ | $b<a$, $d<c$, $b+1<d$. For odd $d$ we have $d+1<a$. For even $d$ we have $b=1$. |

## 6. Two independent product cutoffs

The [Stage 99 search](../stage99/check99.py) assumed **both** $ua,vd\le128$. Here each of the two regions $vd\le128$ and $ua\le128$ is excluded with the other product unrestricted. The [first program](check100.py) and [second program](right100.py) use the checked factorizations of $2^j-1$ for $2\le j\le128$ from Stage 99. Their common input verifier checks 389 recursive Lucas primality certificates. All computations are integer operations. The enumeration is separate from Lean.

### Bounding only $vd$

The case $d=1$ was proved impossible in Section 2. Enumerate $A\mid2^{vd}-1$ with $A>d$, $v=\nu_2(A+1)$ and the exact period $d$ of $2^v$ modulo $A$. For each odd $j$ such that $A^j\mid2^{vd}-1$ take $j=\min(a,b)$.

* If $b=j$, $B^{d-1}\le d A^b$ and $2^u\le d(B-1)$ imply $(2^u)^{d-1}\le d^d A^b$. Try every such $u\ge2$ and recover $B$ as an exact root of $2^u A^b+1$. Then $a$ is the exact period of $2^u$ modulo $B$ and $B^c=(A^a+1)/2^v$.
* If $a=j<b$, enumerate every possible $c$ and exact base $B$ of $(A^a+1)/2^v$. Strip the powers of two from $B^d-1$ and test for a power of $A$.

There are 63,518 initial triples $(v,d,A)$. The only surviving endpoint tuple is $(A,B,a,b,c,d,u,v)=(39,5,1,1,1,4,4,3)$. Its centers are coprime, as checked in [Controls99](../stage99/Controls99.lean).

### Bounding only $ua$

For $a\ge3$, enumerate $B\mid2^{ua}-1$ with $2a<B$, $B\equiv1\bmod4$, $\nu_2(B-1)\le u$ and period $a$ of $2^u$. Enumerate $j=\min(c,d)$ with $B^j\mid2^{ua}-1$.

* If $c=j$, use $2^v\le A+1$ and $A^a+1=2^v B^c$ to get $(2^v-1)^{a-1}\le A^{a-1}\le2B^c$. Try every $v$ in this range, take the exact $a$-th root and recover $d$ from the period of $2^v$ modulo $A$.
* If $d=j<c$, recover $A^b$ from $B^d-1$ and enumerate every odd $b$. Test $A^a+1$ against the required power of $B$ after removing its exact power of 2.

There are 203,353 initial triples $(u,a,B)$ and no survivors. See [checks100.log](checks100.log).

For $a=1$, the separate program [right100.py](right100.py) avoids the two classical inputs of Section 4. We have $J=B^c\mid2^u-1$ and $D_0=2^{u-\nu_2(B-1)}\mid d$, with $4\mid D_0$. For any known $D_0\mid d$, a prime $p>2$ with $B^{D_0}\equiv1\bmod p$ forces $2^v J\equiv1\bmod p$. Intersect the progressions for $v$ by direct modular multiplication over one full period. The 75,107 triples $(B,c,u)$ give 549 after the first five Fermat primes and 11 after all odd primes up to 2000.

For these 11, the largest odd divisor of $u$ is less than 8, ruling out $b=1$ by the condition on $g$. If $b\ge3$ and $p\mid B^{D_0}-1$ but $p^3\nmid B^{D_0}-1$, then $p^3\mid B^d-1$ forces $p$ to divide the geometric sum, which is $d/D_0$ modulo $p$. Multiply $D_0$ by the product of these distinct primes and repeat the congruence test. All 11 fail. See [right100.log](right100.log) for the witnesses.

## 7. Both ranks and the upper bound on $W$

For the notation of [Stage 99, Section 2](../stage99/README_ETAPA99.md), take $P=x+i$, $Q=y+i$ and $H(z)=\sum_{p\in S}w_p\nu_p(z)$. Here $S$ contains the supports of both entries. Choose integer weights with $p^k\le2^{w_p}$ for $k\ge1$. Write

$$
W(P,Q)=\sum_{p\in S}w_p\max(0,H(P)\nu_p(Q)-H(Q)\nu_p(P)).
$$

Let $G=\gcd(x+1,y+1)$ and $K=\mathrm{lcm}(\gcd(x,y),\gcd(x+2,y+2))$. Put $(M_0,M_1,M_2)=(G,K,G)$, $(h_0,h_1,h_2)=(2,2,1)$ and $L_i=1+\lfloor\log_2(M_i^k)\rfloor$. With the usual weights $1+\lfloor\log_2(p^k)\rfloor$ and $S$ the upper support, [windowBound100](UpperWindow100.lean) gives

$$
\boxed{L_i^2\le2h_i W(P,Q).}
$$

The previous bound was strict with constant 24. The new constants are 4, 4 and 2, with a weak inequality. [spreadStep100](UpperSpread100.lean) gives the underlying result with arbitrary admissible weights under independence, $Q\equiv P\bmod M$ and $P^h\equiv1\bmod M$.

**Proof of the lower bound.** Order the two entries so that $A=H(P)\le H(Q)=B$. For $r>0,q\ge0$, compare $Q^r$ to $P^{r+hq}$. Their residues coincide even after canceling the common factor, which is coprime to $M$. By independence the two reduced integers are distinct. Their maximum exceeds $M$. The corresponding estimate for the weighted sums gives

$$
AL\le rW+|rC-qJ|,\qquad C=A(B-A),\quad J=hA^2.
$$

Put $H_0=AL\le J$. We have $W>0$ by taking $r=hA,q=B-A$. For $0\le i,j<H_0$ let $f=\lfloor(i+j)/(2W)\rfloor$. Map $(i,j)$ to

$$
\big((i+j)\bmod 2W,\ (i+H_0-fW+fC)\bmod J\big).
$$

A collision with distinct inputs gives $r>0$ equal to the difference of the two quotients $f$ after ordering them. The coordinate differences then have the form $rW\pm(qJ-rC)$ for some $q\ge0$. Both are strictly less than $H_0$, violating the preceding estimate. Equality of the quotients would give the same input since $H_0\le J$. Thus $H_0^2\le2WJ$. See [UpperSquare100](UpperSquare100.lean).

**Upper bound.** For arbitrary positive $s,r$ take $U=P^s,V=Q^r$, interchanging $U,V$ if necessary to give $A=H(U)\le B=H(V)$. Put $N=V/\gcd(U,V)$. Then

$$
\boxed{srW(P,Q)\le A H(N)-\min(A,B-A)H(\gcd(U,N)).}
$$

Indeed $W(U,V)=srW(P,Q)$ by homogeneity and symmetry. At a prime write $a=\nu_p(U), b=\nu_p(V)$ and $j=\max(0,b-a)$. In the positive part of $Ab-Ba$ one can subtract at least $\min(A,B-A)\min(a,j)$ from $Aj$. Summation proves [upperOriented100](UpperMass100.lean).

Combining the bounds, any strict failure of $srL_i^2\le2h_i\big(A H(N)-\min(A,B-A)H(\gcd(U,N))\big)$ with the upper-support convention supplies an escaping prime by [powerEscape100](UpperWindow100.lean). This does not yet force failure. The upper estimate is valid for arbitrary positive integers, and the lower estimate uses only independence and congruences once both supports are covered. Further information about the simultaneous multiplicities is necessary.

## 8. Reproduction and next question

Use Lean 4.24.0 with Mathlib v4.24.0 on the Lean search path, and Python 3.10 or later. Run from the repository root.

```sh
python3 stage100/verify100.py
python3 stage100/check100.py
python3 stage100/right100.py
```

[verification.log](verification.log) records the source build, the audit of the statements and the axiom report. In particular, standard axioms in the audit do not discharge the explicit hypotheses of [remaining100](Main100.lean). The finite checks for $a=1$ after the two classical inputs are kernel-checked. The independent 128 cutoffs in Section 6 are Python results.

A concrete next question is whether the center can have matching support when one endpoint divides its partner and the other loses only a power of 2. In rank five we now know this simultaneously with the period and exponent constraints. For example, when $X<Y$ the center modulus $K$ equals $XB^c$, and when $Y<X$ it equals $(Y+2)A^b$. Both follow immediately from the endpoint gcd formulas and coprimality. In particular $K>x+1$ in both orientations. Applying the new center bound with this larger explicit modulus is a way to test a proposed description of the center multiplicities. An argument for arbitrary rank six would still require an additional step.
