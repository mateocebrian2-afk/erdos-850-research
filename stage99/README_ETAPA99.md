# Stage 99 — Multiplicative independence and consecutive determinants

**Partial results for [Erdős #850](https://www.erdosproblems.com/850).** We obtain a quantitative obstruction with no bound on the number of primes, an exact description of the rank-five case, and a finite exclusion for that case. Neither the general rank-six case nor the entire rank-five case is settled.

## 1. A check on the proposed strategy

Let $0<x<y$, $a_i=x+i$, $b_i=y+i$ and $g_i=\gcd(a_i,b_i)$ for $0\le i\le2$. A match means equality of the prime supports in each pair. With $\Delta=y-x$, write

$$
d_i=a_i/g_i,\quad n_i=b_i/g_i,\quad
C=n_0d_1-d_0n_1,\quad E=n_1d_2-d_1n_2,\quad t=\gcd(C,E).
$$

The identities $C g_0g_1=E g_1g_2=\Delta$ hold for **every** $x<y$. In particular they are compatible with multiplicative independence. The Lean control [Controls99](Controls99.lean) gives $x=5,y=425$ with six independent entries and $(C,E)=(14,10)$. The prime 17 divides 425 and misses 5. This example tests only the proposed incompatibility of rank and the identities. It fails the upper radical condition.

Set $R=\mathrm{rad}(y(y+1)(y+2))$, $D=d_0d_1d_2$ and $\epsilon=\gcd(x,2)$. When $\Delta=mR$, absence of a match is equivalent to an escaping prime $p\mid D$, $p\nmid mR$. Put

$$
K=\mathrm{lcm}(g_0,g_2),\qquad t^2K=\epsilon C E.
$$

The second identity follows from [Span99](Span99.lean) and [detCommon98](../stage98/GapCommon98.lean). Write $M_1=K$ and $M_0=M_2=g_1$. At every position $a_i^2\equiv b_i^2\equiv1\pmod{M_i}$. These simultaneous congruences make a small multiplicative discrepancy between the aligned entries impossible.

## 2. A bound for arbitrary prime support

Fix one row and write $X=a_i$, $Y=b_i$, $M=M_i$. Let $S$ contain the prime supports of both entries. For an integer precision $k\ge1$, take nonnegative integer weights $w_p$ satisfying $p^k\le2^{w_p}$. Write

$$
\alpha_p=\nu_p(X),\quad\beta_p=\nu_p(Y),\quad
A=\sum_{p\in S}w_p\alpha_p,\quad B=\sum_{p\in S}w_p\beta_p,\quad
L=1+\lfloor\log_2(M^k)\rfloor .
$$

Define the integer measuring the difference between the two weighted profiles by

$$
W=\sum_{p\in S} w_p\max(0,A\beta_p-B\alpha_p).
$$

[Weight99](Weight99.lean) proves that interchanging the entries leaves $W$ unchanged. It is half the weighted sum of the absolute differences. Our main inequality is

$$
\boxed{L^2<24 W.}
$$

[spread99](Spread99.lean) needs only two multiplicatively independent integers greater than 1 whose squares are 1 modulo $M$. A match supplies independence by [rankTwo98](../stage98/GapRank98.lean). For the application take $S=\mathrm{supp}(Y)$ and $w_p=1+\lfloor\log_2(p^k)\rfloor$. [windowEscape99](Window99.lean) proves that, under $\Delta=mR$, a violation at any one row and any positive precision gives an escaping prime. The restriction to $S=\mathrm{supp}(Y)$ is justified by contradiction under a hypothetical match.

### Proof of the inequality

For $r>0,s\ge0$ write $Y^r/X^s=U/V$ in lowest terms. Then $U\ne V$, including when $s=0$. The canceled common factor is coprime to $M$, hence $U^2\equiv V^2\pmod M$. Consequently $M<\max(U,V)^2$.

Let $H(z)=\sum w_p\nu_p(z)$, so that $z^k\le2^{H(z)}$ for positive $z$ supported on $S$. We have $L\le2\max(H(U),H(V))$ and $L\le2A$. For any $e\ge |rB-sA|$ the pointwise comparison of positive and negative parts of

$$
A(r\beta_p-s\alpha_p)=r(A\beta_p-B\alpha_p)+(rB-sA)\alpha_p
$$

gives $A\max(H(U),H(V))\le rW+eA$. Choose $N=\lfloor4A/L\rfloor+1$. The pigeonhole argument [Approx99](Approx99.lean) supplies $1\le r\le N$ and $s\ge0$ with $Ne<A$. Thus $4e<L$ and

$$
AL\le2(rW+eA),\qquad AL<4NW,\qquad NL\le6A.
$$

Multiplying the middle inequality by $L$ and canceling $A>0$ proves the bound. See [Optimize99](Optimize99.lean).

A real-valued interpretation follows by dividing by $k^2$ and taking the limit with the specified weights. If $P_X(p)=\alpha_p\log p/\log X$ and $P_Y$ is defined likewise, then

$$
(\log M)^2\le24\log X\log Y\cdot\frac12\sum_p|P_X(p)-P_Y(p)|.
$$

The Lean theorem uses the exact integer inequality at every precision. The limiting interpretation is given here as a mathematical corollary.

## 3. Two bases at the center

A different constraint applies when $x+1=P^aQ^b$ and $y+1=P^cQ^d$ with $a,b,c>0$ and $d\ge0$. The bases need not be primes. For a match, $\delta=|ad-bc|>0$ by independence. For **every** finite set $T$ of distinct positive integers $z=P^iQ^j<K$ with $i,j\ge0$,

$$
\boxed{|T|\le 2\delta.}
$$

Here the cardinality counts the distinct values in the chosen set. At the center both $(x+1)^2$ and $(x+1)(y+1)$ are 1 modulo $K$. Thus the two relations of the units $P,Q$ have exponent vectors $(2a,2b)$ and $(a+c,b+d)$ of determinant $2(ad-bc)$. In general, if the two relation vectors are $(l,m)$ and $(n,r)$, let $h=\gcd(l,n)$. Bézout gives $P^h$ as a power of $Q$. Elimination gives $Q^{|lr-mn|/h}=1$. Reduction of both exponents leaves at most $|lr-mn|$ residues. Distinct integers below $K$ remain distinct modulo $K$.

See [Index99](Index99.lean) and [centerEscape99](Center99.lean). For example, with distinct bases $P,Q>1$ and $\delta=1$, the three values $1,P,Q$ cannot all be below $K$ in a match.

## 4. Exact normal form for rank five

By [Stage 98](../stage98/RankProduct98.lean) the multiplicative rank of the six entries in a match is at least five. A nontrivial relation therefore means rank five. [RankEquiv99](RankEquiv99.lean) proves that a relation exists precisely when the two odd parts in each endpoint pair are powers of a common base. The bases may be different at the two ends. Necessity follows by taking odd parts and using disjoint odd supports. For sufficiency, both power equalities lift to equalities up to powers of 2. Eliminating 2 gives the relation. See [RankOdd99](RankOdd99.lean) and [RankBases99](RankBases99.lean).

In this section $X,Y$ denote the **starts in residue order**. Either $(X,Y)=(x,y)$ or $(X,Y)=(y,x)$. Arrange $X\equiv2$ and $Y\equiv0\pmod4$. The equivalence [normalIff99](RankNormal99.lean) gives

$$
\begin{aligned}
X&=2A^a,&Y&=2^{u+1}A^b,\\
X+2&=2^{v+1}B^c,&Y+2&=2B^d.
\end{aligned}
$$

The bases $A,B>1$ are odd and coprime. All six exponents are positive with $\gcd(a,b)=\gcd(c,d)=1$. What remains in this equivalence is the single support equality at $X+1,Y+1$. The endpoints give

$$
 A^a+1=2^vB^c,\qquad B^d=2^uA^b+1,\qquad bc<ad .
$$

Indeed $B^c\le A^a$ and $A^b<B^d$. For $G=\gcd(X+1,Y+1)$, [RankDet99](RankDet99.lean) proves

$$
 C=tB^{\min(c,d)},\qquad E=tA^{\min(a,b)},\qquad
 \Delta=2tG A^{\min(a,b)}B^{\min(c,d)}.
$$

### Signs, orders and a common subgroup

Quadratic reciprocity applied to an entire odd part and the opposite center yields the residues $3,3,1,1\bmod4$ for the odd parts of $X,Y,X+2,Y+2$ respectively. It follows that

$$
 A\equiv3,\quad B\equiv1\pmod4,\quad a,b\text{ odd},\quad u,v\ge2.
$$

The multiplier $t$ is odd, $C\equiv t$, $E\equiv-t$ and $CE\equiv3\bmod4$. Failure of the determinant conditions forces rank six in a match. See [DetJacobi99](DetJacobi99.lean), [DetGcd99](DetGcd99.lean), [DetSign99](DetSign99.lean), [DetPowers99](DetPowers99.lean) and [DetNormal99](DetNormal99.lean).

Define

$$
g=\gcd\bigl(|(u+1)a-b|,|(v+1)d-c|\bigr).
$$

Eliminating $A,B$ in the two endpoint equations and at the common center gives [FlipElim99](FlipElim99.lean) and [FlipOrder99](FlipOrder99.lean)

$$
 A^{\min(a,b)}\mid2^{vd}-1,\qquad
 B^{\min(c,d)}\mid2^{ua}-1,\qquad
 G\mid2^g-1.
$$

Moreover $A^2$ and $B$ are both powers of 2 modulo $G$. For the first base, square the congruences $2A^a\equiv2^{u+1}A^b\equiv-1\pmod G$ and use $\gcd(a,b)=1$. For the second use $2^{v+1}B^c\equiv2B^d\equiv1\pmod G$ and $\gcd(c,d)=1$. Thus at most $g$ **distinct integers** below $G$ can be written as $2^i A^{2j} B^l$ with nonnegative exponents. This is [Orbit99](Orbit99.lean). The combined statement is [reducedFive99](Cross99.lean).

There are further restrictions.

* [FlipSmall99](FlipSmall99.lean) gives $g\ge8$. For $g=4,6$ the even branch below makes $X+2=W^2$ with $8\mid W$ and $W>8$. The coprime factors $W-1,W+1$ and the support of $Y+1$ contradict $G\mid15$ or $G\mid63$.
* For even $g$, $u,c$ are even, $v,d$ are odd and $3h\le v+1$ for every even $h\mid\gcd(v+1,c)$. In particular $v\ge5$. See [FlipRoot99](FlipRoot99.lean) and [FlipParity99](FlipParity99.lean).
* If $5\nmid\Delta$, then $3\mid A$, $u$ is odd, $v$ is even and $B\equiv1\pmod{12}$. If $v,c$ are both even then $a=1$. See [DetFive99](DetFive99.lean) and [DetSquare99](DetSquare99.lean).

## 5. A finite exclusion for the rank-five case

**Computational result.** A rank-five match in the above normal form must satisfy

$$
\boxed{\max(ua,vd)>128.}
$$

There is no input cutoff on $x,y,A,B$. The condition on the two cross-products itself implies finite bounds. [crossBounds99](Cross99.lean) proves that $ua,vd\le N$ imply $A,B<2^N$ and $4bc<4ad\le N^2$. The finite search below is an exact Python computation. Its completeness uses the proved restrictions, elementary arithmetic described here and the checked factorizations. The enumeration itself has not been formalized in Lean.

### Two search directions

Both searches use [factors99.json](factors99.json). It lists complete factorizations of $2^n-1$ for $2\le n\le128$. Starting with the prime 2, the verifier checks 389 recursive Lucas primality certificates. For each proposed prime $p$, it verifies a complete factorization of $p-1$ into previously certified primes and a witness $z$ with $z^{p-1}\equiv1\bmod p$ and $\gcd(z^{(p-1)/q}-1,p)=1$ for every prime $q\mid p-1$. Any prime divisor of $p$ must then be at least $p$. All 127 factorizations are checked by multiplication. The two programs share this input and its verifier.

1. [check99.py](check99.py) starts from $B\mid2^{ua}-1$. There are 70,307 distinct allowed bases $B>1$ with $B\equiv1\bmod4$ in the union of divisor lists. For each $1\le d\le64$ compute $u=\nu_2(B-1)+\nu_2(d)$ by lifting, checking it directly on retained rows. If $o$ is the first index at which $B$ occurs, then $o\mid ua$. Hence $a$ runs over odd multiples of $o/\gcd(o,u)$ up to $128/u$, with no choices when the step is even. Set $Z=(B^d-1)/2^u=A^b$. Since $a,b$ are odd, $v=\nu_2(Z+1)$. Test $vd\le128$ and that all primes of $Z$ occur in $2^{vd}-1$. Enumerate the possible $A$ among its divisors, recover $b$ by division and test whether $(A^a+1)/2^v=B^c$.
2. [reverse99.py](reverse99.py) starts from $A\mid2^{vd}-1$ and $\nu_2(A+1)=v$. There are 68,093 triples $(v,d,A)$ before choosing $a$. It enumerates odd $a$ and all $u\ge2$ under the other cross-product bound. It constructs $T=(A^a+1)/2^v$, checks its support against $2^{ua}-1$, and enumerates possible $B$ dividing their gcd. It uses binary searches for the exact exponents $c,b$. This direction avoids both the order step and the lifting formula for $d$.

The filters used here are a subset of the necessary conditions. Both searches leave the same unique solution of the tested endpoint equations

$$
(A,B,a,b,c,d,u,v)=(39,5,1,1,1,4,4,3).
$$

It gives $X=78$ and $Y=1248$. The endpoint supports coincide. The relation $78^{15}80^{16}=1248^{15}1250^4$ holds, but $\gcd(79,1249)=1$. [near99](Controls99.lean) verifies the relation and the failure at the center in Lean.

## 6. Reproduction and open questions

Use Lean 4.24.0 with Mathlib v4.24.0 on `LEAN_PATH` and Python 3.10 or later. No third-party Python packages are needed.

```sh
python3 stage99/verify99.py
python3 stage99/check99.py
python3 stage99/reverse99.py
```

The Lean verifier rebuilds the local dependency graph from source in a temporary directory, tests the exported statements together and checks the axioms of every public theorem in this stage. See [verification.log](verification.log), [checks99.log](checks99.log) and [reverse99.log](reverse99.log).

The large-height approach in the [Hexagon preprint, version 1](https://hexagonmath.org/pdf/2612.05329v1) uses the length comparison in its section 5. This stage does not invoke that comparison or its height threshold.

A global proof would need to exclude the remaining rank-five systems with at least one large cross-product and the independent rank-six systems. The determinant identities alone cannot do this. One concrete target for the latter is an upper bound on the weighted difference in section 2 forcing a violation at one of the three positions. Any such bound must use additional information, since the rank and congruence arguments in `spread99` are themselves compatible.
