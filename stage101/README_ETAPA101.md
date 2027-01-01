# Stage 101 — Multiplicative rank six for matching triples

**Partial result for [Erdős #850](https://www.erdosproblems.com/850).** Suppose $0<x<y$ and the sets of prime divisors of $x+i$ and $y+i$ agree for each $i=0,1,2$. Call this a match.

**Theorem.** In any match the six integers
$$
 x,\quad y,\quad x+1,\quad y+1,\quad x+2,\quad y+2
$$
are multiplicatively independent. In particular $\omega(x(x+1)(x+2))\ge6$. At one or both endpoints, the odd parts of the two entries are themselves multiplicatively independent.

This excludes the exceptional rank-five case of [Stage 99](../stage99/README_ETAPA99.md) with no bound on either start, the number of primes, or the exponents. The existence of a match of rank six remains open here.

## Proof status

| Statement | Evidence |
|---|---|
| The endpoint equations force $a=1$ | [Forced101.lean](Forced101.lean), unconditional |
| The case $a=1$ is impossible with $g\ge8$ | [Stage 100](../stage100/Unit100.lean) with two published results, or the independent [finite determinant proof](Algebraic101.md) with [Python certificate](AlgebraicCheck101.py) |
| Rank six, at least six primes and an escaping prime under dependence | [Main101.lean](Main101.lean) with the two explicit inputs of Stage 100 |
| Reduction to a 2-adic estimate for all odd $b$ when $a=1$ | [LongLift101.lean](LongLift101.lean) with a [written proof](Interpolation101.md) of the estimate |
| A simultaneous constraint for one fixed endpoint | [TwoModuli101.lean](TwoModuli101.lean), unconditional given independence of its odd parts |

The main Lean theorem is an implication. Its arguments `stormerOdd100` and `lmn100` are explicit propositions. The repository does not yet contain a complete Lean proof of the rank-six conclusion from the match hypotheses alone. The alternative determinant proofs and their finite checks are separate from that formal implication.

## 1. Reduction to endpoint equations

An integral relation can be written as equality of two distinct monomials with nonnegative exponents. Assume such a relation. By [reducedFive99](../stage99/Cross99.lean), order the two starts as $X,Y$ by their residues, so $X\equiv6$ and $Y\equiv0\bmod8$. This may reverse their order by size. Then

$$
 X=2A^a,\quad Y=2^{u+1}A^b,\quad X+2=2^{v+1}B^c,\quad Y+2=2B^d.
$$

Here $A,B>1$ are coprime, $A\equiv3$ and $B\equiv1\bmod4$, $a,b,c,d>0$, $a,b$ are odd, $u,v\ge2$ and $\gcd(a,b)=\gcd(c,d)=1$. The endpoints give

$$
 A^a+1=2^vB^c,\qquad B^d=2^uA^b+1,\qquad bc<ad.
 \tag{1}
$$

The center gives
$$
 g=\gcd\bigl(|(u+1)a-b|,|(v+1)d-c|\bigr)\ge8.
 \tag{2}
$$

The radical divisibility used in Stage 99 follows from the match by [upperInclusion95](../stage95/RadicalTest95.lean). No extra condition on the common gap is needed.

In fact (1) with the indicated base, parity and positivity conditions and $\gcd(c,d)=1$ suffices for $a=1$. The proof does not use (2), $\gcd(a,b)=1$ or equality of the center supports.

[Stage 100](../stage100/README_ETAPA100.md) excludes $d=1$ by `noOne100`. By `minusIndex100`, $d\mid\varphi(A)$, so $d<A$. The elementary estimates `oppositeLeft100` and `smallBase100` give
$$
 2^v<A,\qquad \min(a,b)+1<d,\qquad
 2^u\le d(B-1),\qquad B^{d-1}\le d A^b.
$$
Write $s=\nu_2(B-1)$ and $e=\nu_2(d)$. Then $u=s+e$ and $\nu_2(A+1)=v$ by lifting. Suppose $a>1$, hence $a\ge3$. We have
$$
 B^c>A^{a-1}+A.
 \tag{3}
$$
Indeed $(2^v+1)A^{a-1}\le A^a$ and $2^v A<A^2\le A^{a-1}$.

## 2. Increasing right exponent, $c\le d$

Choose $0\le k<a$ with $b+k=aq$. Modulo $B^c$, (1) gives
$$
 2^u(-1)^q\equiv-A^k .
$$
If $2^u<B^c$, both $2^u$ and $A^k$ lie strictly between zero and the modulus by (3). For odd $q$ they would be equal, impossible by parity. For even $q$ their sum must equal $B^c$. But $k$ is then odd, and the sum is $3\bmod4$, whereas $B^c$ is $1\bmod4$. See [OddShort101](OddShort101.lean).

Suppose instead $B^c\le2^u$. By (3),
$$
 A^2<B^c\le d(B-1)<AB.
$$
Thus $A<B$ and $c=1$. Put $B-1=2^s T$ and $Z=2^e$. Then $0<T<Z\le d<A$. Reducing $2^u A^b+1=B^d$ after multiplying by $T$ gives $Z A^b\equiv T\bmod B$. Hence
$$
 Z(-1)^q\equiv T A^k\pmod B.
$$

For $k\le a-2$ the two positive numbers $Z$ and $T A^k$ sum to less than $B$ by (3), and they are unequal since $T<Z<A$. For $k=a-1$ multiply by $A$ and reduce $A^a$ to $-1$. Now $ZA$ and $T$ are unequal and $ZA+T<A^2<B$. Both signs are impossible. See [CenterFermat101](CenterFermat101.lean).

## 3. Decreasing right exponent, $d<c$

By $bc<ad$ we have $b<a$, so $b+1<d$. Take $0\le k<d$ with $d\mid c+k$. Modulo $A^b$ we have
$$
 2^v B^c\equiv 1,\qquad B^d\equiv1,\qquad B^k\equiv2^v.
 \tag{4}
$$
If $d$ is odd, $2^u\mid B-1$, so $B^{d-1}\le A^b$ by (1). The positive representatives $2^v$ and $B^k$ are at most $A^b$ and have different parity, contradicting (4). See [Center101](Center101.lean).

### Even $d$. An upper bound for $2^u$

Here $d\ge4$ and $c$ is odd. From (4) and $2^v<A\le A^b$, write $B^k=tA^b+2^v$, where $t>0$ by parity. Since $B^{k+1}\le B^d$, we have $tB<2^u$ and $t<2^e$.

The odd integer $(B+1)/2$ divides $A^b$ and hence $A^a$. Reducing the first equation in (1) modulo this integer gives $(B+1)/2\mid 2^v+1$ since $c$ is odd. Thus $2^{s-1}\le(B-1)/2\le2^v$. Reducing the equation for $B^k$ modulo $2^{s-1}$ now gives $t\equiv-1$, since $A^b\equiv-1$. Consequently $2^{s-1}\le t+1\le 2^e$, and [EvenUpper101](EvenUpper101.lean) yields

$$
 2^u=2^{s+e}\le2^{2e+1}\le2d^2.
 \tag{5}
$$

### Even $d$. A conflicting lower bound

We have $B^{d-1}\le dA^b<A^{b+1}\le A^{d-1}$, so $B<A$ and $a\le c$ by (3). Take any prime $p$ of $(A+1)/2^v$, which is odd and greater than one. This prime divides $B$ by (1). Put $z=\nu_p(A+1)$. Lifting with odd $a$ gives
$$
 c\le \nu_p(A^a+1)=z+\nu_p(a).
$$
Also $p^z\mid A^b+1$ since $b$ is odd, and $p^d\mid B^d$. Subtracting $B^d$ from $2^u(A^b+1)$ gives $p^{\min(d,z)}\mid2^u-1$. Therefore
$$
 3^d<2^u\quad\text{or}\quad 3^c<a\,2^u.
 \tag{6}
$$
Indeed if $z<d$ use $p^c\le a p^z$. For $d\ge4$, $3^d\ge2d^2$ and $3^{d+1}\ge(d+1)2d^2$ by induction. As $c\ge d+1$, $3^c\ge c\cdot2d^2$. Both alternatives in (6) contradict (5). See [Trap101](Trap101.lean).

This completes the proof of `forcedUnit101`.

## 4. The unit case and the rank conclusion

When $a=1$, the equations become $A+1=2^v B^c$ and $B^d=1+2^u A^b$. We give three ways to finish.

1. The formal implication in [Main101](Main101.lean) applies [unitIndices100](../stage100/Unit100.lean), which yields $3\le a$ from (2) and the two classical inputs. The odd-exponent theorem on $x^2+1=2y^b$ appears in [Størmer (1899), p. 168](https://www.numdam.org/article/BSMF_1899__27__160_1.pdf#page=10). For the two-logarithm bound, see [Ddamulira and Luca, Theorem 3, pp. 162–163](https://pure.mpg.de/rest/items/item_3181483_3/component/file_3181485/content#page=7), citing Laurent, Mignotte and Nesterenko. In that statement take degree one, bases $2,B$, logarithmic height bounds $1,\log B$ and coefficients $N,-k$. This gives exactly the parameters in [LogInput100](../stage100/LogInput100.lean). The odd base $B>1$ is multiplicatively independent of $2$.
2. The [finite algebraic proof](Algebraic101.md) works for all odd $b$. It gives $d<2^{22}$ by estimating a nonzero integer determinant through a weighted binomial expansion. Hence $u\le42$. The [standalone certificate](AlgebraicCheck101.py) checks all 688 pairs $(B^c,u)$ passing the divisor and residue restrictions. Nine pass the Fermat prime tests. For these, $b=1$ contradicts (2), and $b\ge3$ forces a larger divisor of $d$ and fails at 7 or 13. See the [output](algebraic.log). Neither classical input is needed in this argument.
3. The [2-adic proof](Interpolation101.md) gives $d<2^{36}$ and $u\le70$. It uses the congruence $B^d\equiv1-2^u\bmod 2^{u+v}$ for every odd $b$. The arithmetic reduction, including $3^b\le d^3$, is in [SmallExponent101](SmallExponent101.lean) and [LongLift101](LongLift101.lean). The estimate `interpolation101` is proved in the note and passed as a hypothesis to `boundedUnit101`. The independently reproducible [Stage 100 certificate](../stage100/right100.py) covers the entire remaining range up to $u=128$.

Each argument leads to the same contradiction. Thus every match has multiplicative rank six. By [rankIff99](../stage99/RankEquiv99.lean), at least one endpoint has independent odd parts. That endpoint has at least two odd primes, disjoint from the other endpoint. The other endpoint and the center each have at least two primes by [twoPrimes98](../stage98/GapIndependent98.lean). This proves the claimed support bound in [Count101](Count101.lean).

Finally, suppose $y-x=mR$ with $R=\operatorname{rad}(y(y+1)(y+2))$, and let $D=\prod_{i=0}^2 (x+i)/\gcd(x+i,y+i)$. If the six integers are multiplicatively dependent, there exists a prime $p\mid D$ with $p\nmid mR$. Otherwise [matchOfNoEscape96](../stage96/Heavy96.lean) would give a match. See `escape101`.

## 5. A test using both other positions

Put $g_t=\gcd(x+t,y+t)$. [simultaneous101](TwoModuli101.lean) gives one fixed $i\in\{0,2\}$ for which the following holds for all choices. Write $h=2-i$, take odd $M\mid g_1$, $N\mid g_h$, and choose $j,k\ge0$, $s,r\ge1$ with
$$
 \begin{aligned}
 2^j(i-1)^s&\equiv 2^k(i-1)^r\pmod M,\\
 2^j(i-h)^s&\equiv 2^k(i-h)^r\pmod N.
 \end{aligned}
$$
Put $U=2^j(x+i)^s$, $V=2^k(y+i)^r$. Then
$$
 MN<\frac{\max(U,V)}{\gcd(U,V)}.
$$
Indeed $U\equiv V$ modulo both coprime moduli by substitution. They remain congruent after cancellation since $U$ is coprime to $MN$. Their odd parts differ by independence, so the positive reduced integers differ by at least $MN$. By [detEnds98](../stage98/GapCommon98.lean) the opposite gcd $g_h$ equals the corresponding consecutive determinant times $\gcd(x,2)$ divided by the common step, when $y-x=mR$.

**Limitation.** With unrestricted parameters this test is equivalent to independence of the two odd parts at the chosen endpoint. For the converse, set $M=N=1$ and equalize the powers of two in any purported equality of odd powers. A contradiction in rank six needs additional arithmetic information. One concrete next question is whether the matching prime supports force an impossible pattern of valuations across the two endpoints and the center when the six primes in the lower bound are all the available primes.

## Reproduction

Use Lean 4.24.0 with Mathlib v4.24.0 on `LEAN_PATH` and Python 3.10 or later. Run from the repository root.

```sh
python3 stage101/verify101.py
python3 stage101/AlgebraicCheck101.py
python3 stage100/right100.py
```

The [build log](verification.log) records the source build, checks of the main statements and an axiom audit of all public Stage 101 theorems. The audit checks for unexpected axioms, while the statement checks expose the additional hypotheses. The two Python computations are outside the Lean kernel.
