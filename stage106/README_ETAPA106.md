# Stage 106 — A cubic rise and an actual drop at different positions and primes

**Partial result for [Erdős #850](https://www.erdosproblems.com/850).** Let $0<x<y$ be integers. For $i=0,1,2$ put $a_i=x+i$, $b_i=y+i$. A match means that the two entries at each position have the same prime divisors. Use the notation

$$
\alpha_{ip}=\nu_p(a_i),\quad \beta_{ip}=\nu_p(b_i),\quad
\rho_{ip}=\beta_{ip}/\alpha_{ip},\qquad
D=\prod_i\frac{a_i}{\gcd(a_i,b_i)},\quad S=\prod_i\frac{b_i}{\gcd(b_i,a_i^3)}.
$$

Ratios are used only on the common support. Write $X=x+1$, $Y=y+1$, $P=x(x+1)(x+2)$ and $\Delta=y-x$.

## Main result

For every match the following are equivalent.

1. At least one prime multiplicity decreases.
2. $D>1$.
3. There exist **different positions and different primes** with
$$
\boxed{ i\ne j,\quad p\ne q,\quad \rho_{ip}>3,\quad \rho_{jq}<1. }
$$

Moreover $p\mid S$, $q\mid D$ and $pq\mid\Delta$. See [cross106](Cross106.lean), [pivot106 and simultaneous106](Denominator106.lean). Neither the location of the first known drop nor any upper bound on the exponents is required. The witnesses can differ from the original drop.

If $D=1$, all three divisibilities $a_i\mid b_i$ hold. There must then be **three pairwise distinct primes** $p,q,r$ satisfying

$$
\boxed{\rho_{0p}>4,\quad \rho_{1q}>6,\quad \rho_{2r}>4,\qquad
\max(\rho_{0p},\rho_{2r})>6.}
$$

In this branch the positive integer $T=2\Delta/P$ satisfies, for the **same** primes,

$$
T>2,\quad pr\mid T+1,\quad
p^{\alpha_{0p}}r^{\alpha_{2r}}\mid 2(T+1),\qquad
q^{2\alpha_{1q}}\mid T-2.
$$

In particular $T+1$ has two distinct prime factors and $T-2$ has a square factor. See [alternatives106 and noLoss106](Main106.lean) and [step106](Step106.lean).

**Scope.** The existence of a drop for every match is still open. [goalIff106](Main106.lean) identifies the exact remaining subproblem for unconditional coexistence. One must rule out matches with all three lower entries dividing their upper partners. Even after that, a contradiction in the mixed branch would still be needed to solve #850.

## 1. Why the rise and drop can be separated

A failure of $b_i\mid a_i^3$ is exactly a rise above three at that position, and failure of $a_j\mid b_j$ is a drop. The center shares no prime with either endpoint.

**When the center loses multiplicity**, a cubic rise at either endpoint gives the conclusion at once. If both endpoints satisfy the cubic upper divisibility, [noCube103](../stage103/NoCube103.lean) forces a cubic rise at the center. At least one endpoint must then lose multiplicity. Indeed if both $x\mid y$ and $x+2\mid y+2$, [SingleEdges106](SingleEdges106.lean) rules out each endpoint cubic upper divisibility separately.

For the last assertion put $g=\gcd(X,Y)$. The two distinct primes in each row from [Stage 98](../stage98/GapIndependent98.lean) give $x,g\ge6$. The inequality $x(x+2)g\le2\Delta$ gives small complementary factors. If $v=x^3/y$ is integral, $2v<x$ and $2v\equiv8\bmod(x+2)$ force $v=4$, hence $g\mid3$. If $z=(x+2)^3/(y+2)$ is integral, $2z<x+8$ and $2z\equiv8\bmod x$ give $z\le4$ (for small $x$ use the same inequalities directly). Now $z\equiv1\bmod g$ forces $z=1$, violating multiplicative independence.

**When the center loses nothing**, $X\mid Y$. If the center has a cubic rise, pair it with any endpoint drop. Otherwise $Y\mid X^3$, so [endpointCenterFour105](../stage105/ParityOne105.lean) forces drops at both endpoints. Both endpoints also have cubic rises. This follows on the right from [rightFree103](../stage103/Growth103.lean) with $n=0$, and on the left from [leftFree106](Parity106.lean) proved below. Choose a left rise and a right drop. If they use the same prime, it is 2. Reverse the roles. A second coincidence would require the same 2 to rise and drop at the same position, which is impossible.

**Escape test.** Let $R=\operatorname{rad}(y(y+1)(y+2))$. Suppose $R\mid\Delta$ and $D>1$. If there is no pair as in item 3 when testing just the primes of the upper entries, then some prime divides $D$ and misses $\Delta$. Without such a prime [matchOfNoEscape96](../stage96/Heavy96.lean) would give a match and item 3 would apply. See [escape106](Denominator106.lean).

## 2. Complementary cubes on the left

Suppose $x^3=uv$, $u>x$, $v>1$ and $u\equiv-1\bmod X$. Then $v\equiv1\bmod X$. Writing $u=kX-1$ and $v=lX+1$ gives

$$
 klX+k+3X=X^2+3+l.
$$

[The coefficient calculation](Parity106.lean) gives $k<X$ and $l+3<X$. Reducing modulo $X$ gives $k=l+3$ and hence $X=kl+3$. For $a=l+1$ this yields $x=a(a+1)$, $u=(a+1)^3$ and $v=a^3$.

If $X\mid Y$ and $y\mid x^3$, apply the factorization to $u=y$. The excluded case $v=1$ would give $y=x^3$. Otherwise a prime of $a$ misses $y$, contradicting the match. If also $x\mid y$, even $y\mid x^4$ is impossible. Apply the factorization with $u=x^4/y$ and $v=y/x$. This time $y=xa^3$. An odd prime common to $x+2,y+2$ would give $a^3\equiv1$ and $a^3\equiv2-a$ since $a^2+a+2\equiv0$. Then $a\equiv1$, making that prime divide 4. A match has at least two primes on the right. See [leftFour106](FourParity106.lean).

More generally assume $X\mid Y$ and $x^n\mid y^s\mid x^{n+3}$ with $s>0$. [leftBand106](BandParity106.lean) gives $n>s$ and an integer $b$ with $x=b(b+1)$ and $(-y)^s=(-x)^n b^3$. The choice of sign accounts for both orders of the two quotients. Put $k=n-s$. [leftNorm106](NormParity106.lean) gives

$$
 \gcd(X,Y/X)\mid n^2+3n+3,\qquad
 d\mid 8\cdot4^k-5\cdot2^k+1
$$

for every odd $d\mid\gcd(x+2,y+2)$. These follow by reducing the signed equation modulo $X\gcd(X,Y/X)$ and modulo $d$, respectively.

## 3. Keeping a gap above three

[Stage 105](../stage105/README_ETAPA105.md) establishes a gap above 3 between occurrences at different positions and primes. It allows the smaller ratio to be at least one. [gapDrop106](GapDrop106.lean) adds the following conclusion whenever $D>1$.

$$
 i\ne j,\quad \rho_{ip}>3+\rho_{jq},\quad \rho_{jq}<1.
$$

The primes can also be taken distinct except possibly when **all** the following hold.

* Both endpoints have a drop and the center has none.
* $(x,y)$ is $(0,6)$ or $(6,0)$ modulo 8.
* The chosen gap uses 2 at both endpoints.

Even there, Section 1 still gives different primes and positions for the rise above 3 and the drop, possibly with a smaller gap. The stronger assertion for this exception remains open.

To see the refinement, use the Stage 105 pair if its smaller ratio is below one. Otherwise there is a ratio strictly above 4. If the center has a drop, use an endpoint rise above 4 when available. If only a center rise above 4 is known, use an endpoint drop, or the fourth power obstruction below when neither endpoint drops. If $X\mid Y$ and the center has a ratio above 4, use any endpoint drop. In the remaining case $X\mid Y\mid X^4$, so both endpoints have drops. Pair an endpoint rise above 4 with an opposite drop. Repeating the prime would give a 2-adic drop to exponent one and thus $x\not\equiv y\bmod4$. The [Stage 96 residue test](../stage96/Residue96.lean) leaves just the two residue patterns stated above.

### Fourth power obstruction

Assume $x\mid y$, $x+2\mid y+2$, $x\ge6$ and $g=\gcd(X,Y)\ge6$. Suppose $v=x^4/y$ and $z=(x+2)^4/(y+2)$ are integers. Put $H=x(x+2)$ and $K=2\Delta/H$. There is an integer $d\ge7$ dividing both $16X$ and $K$. For $g\ge7$ use $d=g$ by the product of the three gcds. When $g=6$, $x$ is odd, so $gH\mid\Delta$ and we may use $d=12$.

Set $W=(x+2)z-xv-16X$. Substitution gives

$$
2W=H(16X-K(z-v)).
$$

Thus $M=dH$ divides $2W$ and $M\le2\Delta$. If $W<0$, then $z\ge v$ gives $-2W\le32X<M$. If $W>0$, then $M^2\le4yW<4((x+2)^5-x^5)<(7H)^2$, also impossible. If $W=0$, clearing denominators gives

$$
5KX^2+8X=4K^2X+K.
$$

This forces $K=mX$, hence $5mX^2+8=4m^2X^2+m$. Neither $m\le1$ nor $m\ge2$ works for $X\ge7$. See [Roots106](Roots106.lean), [NonzeroEdges106](NonzeroEdges106.lean) and [fourthEdges106](Quartic106.lean).

## 4. Three rises in the absence of a drop

Suppose $a_i\mid b_i$ in all three positions. [leftFour106](FourParity106.lean) and [rightFree103](../stage103/Growth103.lean) exclude the fourth power upper divisibility separately at each endpoint. [centerFive105](../stage105/CenterFive105.lean) with $k=1$ excludes $Y\mid X^6$. We now show that at least one endpoint also exceeds the sixth power in some multiplicity. This step uses only the three lower divisibilities and $x\ge6$.

Suppose $U=x^6/y$ and $V=(x+2)^6/(y+2)$ are integers. We have $X\mid U+1$ and $x+2\mid2U+64$. If $U<6x$, write $U+1=kX$, $1\le k\le6$. Then $x+2\mid62-2k$ and $x\le62$. [FinitePure106](FinitePure106.lean) checks this small range by kernel reduction. Thus $U\ge6x$. Since $x<y$ gives $(x+2)^5U\le x^5V$, expansion gives $(x+2)V-xU>64X$. The identity

$$
2((x+2)V-xU-64X)=P(8(3X^2+13)-T(V-U))
$$

has a positive integer in parentheses on the right, with $T=2\Delta/P$. Therefore $TP^2<4((x+2)^7-x^7)<69P^2$, hence $T\le68$. See [LeftPure106](LeftPure106.lean) and [HeightPure106](HeightPure106.lean).

For $n_i=b_i/a_i$ the endpoint multipliers divide $a_i^5$ and hence $\gcd(n_i,\Delta)^5$. The [Stage 96 congruences](../stage96/RiseMultiplier96.lean) give

$$
 \gcd(n_0,\Delta)\gcd(n_2,\Delta)\mid 2+2T,\qquad
 \gcd(n_1,\Delta^2)\mid T-2.
$$

Consequently $n_0n_2\mid(2+2T)^5$. Since $Tx^2\le2n_i$ for both endpoints, $x^4\le4096T^3$ and $x\le199$. The final test excludes the two simultaneous divisibilities

$$
 2+T(x+1)(x+2)\mid2x^5,\qquad 2+Tx(x+1)\mid2(x+2)^5
$$

for $6\le x\le199$, $1\le T\le68$. See [sixthPure106](Pure106.lean). These bounds apply only inside the contradiction argument with both upper sixth power divisibilities.

Any two rises in different positions use different primes. A repeated prime would be 2, making both upper endpoints divisible by 4. [noLoss106](Main106.lean) therefore selects the three primes in the main result. Since $p^{\alpha_{0p}}\mid\gcd(n_0,\Delta)$, $r^{\alpha_{2r}}\mid\gcd(n_2,\Delta)$ and $q^{2\alpha_{1q}}\mid\gcd(n_1,\Delta^2)$, the displayed congruences give the stated divisibilities for $T$. If an endpoint prime is 2 then its lower exponent is at least two, as the opposite endpoint is nondecreasing. This extra factor of 2 gives $pr\mid T+1$ even in that case. These are simultaneous restrictions with the same witnesses that give the large rises.

## 5. Verification and limitations

Run from the root with Lean 4.24.0, leanc, Mathlib v4.24.0 and its packages on LEAN_PATH, and Python 3.10+.

~~~sh
python3 stage106/verify106.py
python3 stage106/check106.py
~~~

[verify106.py](verify106.py) follows imports from [Step106](Step106.lean). The default build uses 135 earlier modules and 18 new ones. The [recorded run](verification.log) rebuilt all 18 modules in an isolated directory with previous stages on LEAN_PATH. It checks 24 statement types and audits 43 public theorems. Only gapDrop106 relies on Lean.ofReduceBool and Lean.trustCompiler via the [Stage 95 finite computation](../stage95/FinStep95.lean) used in Stage 105. The main equivalence, the simultaneous witnesses, all results in Section 4 and the fourth power obstruction use only the standard axioms or a subset. The new finite tests in Lean use ordinary kernel reduction.

[check106.py](check106.py) independently repeats the 342 and 13,192 integer checks, tests the fourth power identities on 391,424 pairs with lower endpoint divisibilities and the sixth power and multiplier identities on 191,104 pairs with the three lower divisibilities. See [check106.log](check106.log). The samples need not be matches and supply no proof input.

The next obstruction is global. Writing $2n_0=2+TX(X+1)$, $2n_1=2+T(X^2-1)$ and $2n_2=2+TX(X-1)$, one must show that at least one $n_i$ acquires a prime outside the corresponding $a_i$. The restrictions on $T-2$ and $T+1$ alone do not prove this.
