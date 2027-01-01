# Stage 97 — Odd changes, common divisors and a test before choosing the multiplier

**Partial results for [Erdős #850](https://www.erdosproblems.com/850).** We give sufficient conditions for a prime of the denominator product outside the difference. We have not proved that they exhaust the possible triples. The main entry points are [Uniform97](Uniform97.lean) for a test on the upper block, [Target97](Target97.lean) for a given multiplier and [PairThird97](PairThird97.lean) for opposite changes at the center.

## Setup

Take $0<x<y$ and write $a_i=x+i$, $b_i=y+i$ for $i=0,1,2$. Let $P=\prod a_i$, $Q=\prod b_i$, $R=\operatorname{rad}(Q)$ and $\Delta=y-x=mR$. Put

$$
g_i=\gcd(a_i,b_i),\quad d_i=a_i/g_i,\quad n_i=b_i/g_i,\quad
M_i=n_i-d_i,\quad D=\prod d_i,\quad N=\prod n_i .
$$

Every prime dividing $b_i$ already divides $a_i$ because $R\mid\Delta$. If no prime $p\mid D$ misses $\Delta$, the supports coincide at all three positions. Call this a match. See [Stage 96](../stage96/README_ETAPA96.md) for the converse and for the theorem forcing a prime $q\ge11$ of odd change in any match. We use

$$
k_{i,q}=\left|\nu_q(b_i)-\nu_q(a_i)\right|,\qquad
\epsilon=\gcd(x,2),\quad s=\epsilon D,\quad u=\epsilon N,\quad
t=\frac{m}{\gcd(m,P/(\epsilon R))}.
$$

An odd change means $k_{i,q}$ is odd. The shared prime $q$ is a constraint on a hypothetical match. A prime $p\mid D$ with $p\nmid\Delta$ would rule out that match.

## 1. When an odd change must occur in another position

[spreadOdd97](Uniform97.lean) forces two distinct positions with odd changes at distinct odd primes, one at least 11, whenever **either** of these hypotheses holds.

* $t$ has a prime divisor outside the classes $1,7\bmod8$.
* None of the three upper entries is divisible by 24 or 30.

There is a more precise restriction. If all odd changes at odd primes occur at just one position $k$, **every** prime of $t$ is $1$ or $7\bmod8$. In addition the following table is necessary.

| Multiplier | Position $k$ | Required upper entry |
|---|---|---|
| Odd | Center | One endpoint is divisible by 30 |
| Multiple of 4 | Center | One endpoint is divisible by 120 |
| Multiple of 4 | Endpoint | The other endpoint is divisible by 24 or the center by 120 |

The class $m\equiv2\bmod4$ is already impossible by [twoModFour96](../stage96/Target96.lean).

### Proof

Let $w_i$ be the squarefree part of $a_i b_i$. By the Størmer argument in [Inter96](../stage96/Inter96.lean) the three $w_i$ are distinct. At two positions with no odd changes at odd primes their values must therefore be 1 and 2. At the position $i$ with $w_i=2$, every prime $p\equiv3,5\bmod8$ of $\Delta$ divides $a_i$. Otherwise $a_i b_i\equiv a_i^2\bmod p$ would make 2 a square. In particular $3\mid a_i$.

[SplitGap97](SplitGap97.lean) applies this argument again **after cancelling the gcd**. Now $d_i n_i$ is twice a square and $d_i,n_i$ are coprime. Hence $M_i$ is odd and all its primes are $1,7\bmod8$. The identity $t=\gcd(M_0,M_1,M_2)$ proved in section 2 gives the restriction on $t$.

For $4\mid m$ the two starts agree modulo 8, so the odd difference of the valuations at 2 in position $i$ forces both entries there to be divisible by 8. For odd $m$, the start residues must be 0 and 6 modulo 8 in some order. The middle product is then 7 modulo 8, forcing $k=1$. Finally, if a class-1 position is an endpoint, $5\mid\Delta$. Indeed otherwise matching forces the starts to be 1 and 2 modulo 5 in some order, and both endpoint products would be 2 modulo 5. Thus 5 must also divide the class-2 position. This proves the table. See [Pair97](Pair97.lean) and [oneSpotNecessary97](SplitGap97.lean).

### Opposite changes in the first progression

For odd $m$ and no odd changes at odd endpoint primes, [centerSigns97](PairDirection97.lean) proves $d_1\equiv t$ and $n_1\equiv-t\bmod4$. In fact $g_0\equiv6$ and $g_2\equiv2\bmod8$ by considering the endpoint with a single factor of 2 in each pair. Use $2(n_1-d_1)=t g_0g_2$ and $8\mid n_1+d_1$. The central factor that is 3 modulo 4 supplies an odd change at some prime $7\bmod8$, since $3\bmod8$ primes in the gap are confined to the class-2 endpoint. This is a rise for $t\equiv1\bmod4$ and a drop for $t\equiv3\bmod4$.

For $m=1$ the gap is squarefree and $t=1$. Therefore the rise is from 1 to a positive even exponent by [firstRise97](PairFirst97.lean). Suppose also that the endpoint containing 3 has upper entry divisible by 4 and its multiplicity at 3 changes. Then [thirdBoth97](PairThird97.lean) proves that the center has **both**

* a prime $p\equiv7\bmod8$ rising from 1 to a positive even exponent,
* a different prime $q\equiv17,23\bmod24$ dropping from a positive even exponent to 1.

Indeed, at the class-2 endpoint $i$ the numerator is even. For the other endpoint $j$ the class is 1. Reducing the endpoint equation modulo 3 gives $(n_i-d_i)d_1d_j\equiv1$. The endpoint square classes and the change at 3 give $n_i-d_i\equiv2$ and $d_j\equiv1$, hence $d_1\equiv2\bmod3$. A prime $2\bmod3$ must occur there to odd order, and its residue modulo 8 must be 1 or 7.

## 2. Simultaneous divisibility at all three positions

[ScaleCommon97](ScaleCommon97.lean) gives

$$
t=\gcd(M_0,M_1,M_2),\qquad \gcd(t,DN)=1 .
$$

Indeed $M_i=\Delta/g_i$ and $\operatorname{lcm}(g_0,g_1,g_2)=g_0g_1g_2/\epsilon$. Dividing $\Delta$ by this lcm gives $t$ by the scale equation $s\Delta=tP$. Every prime of $t$ thus has unchanged valuation at each of the three positions, possibly zero throughout.

Let $Z$ be the product of $g_i/\gcd(g_i,d_i n_i)$ as in [Stage 95](../stage95/README_ETAPA95.md). Put $f=(s+2t)|s-t|$. Combining the mass identity with the congruences on rises gives [Scale97](Scale97.lean)

$$
\gcd(N,\Delta)\mid f,\qquad
P\mid D Z \gcd(D,\Delta) f,\qquad
\epsilon\Delta\mid t Z\gcd(D,\Delta) f.
$$

[ScaleRecover97](ScaleRecover97.lean) recovers the central part exactly as $\gcd(n_1,\Delta^2)=\gcd((x+1)^2,|s-t|)$. For every odd divisor $v$ of $x(x+2)$, one has $v\mid s+2t$ if and only if $v\mid\gcd(N,\Delta)$.

There is also a lift involving **both** scales. Write $X=x+1$, $Y=y+1$, $C=u+t-s=t(X^2+XY+Y^2)$. Using $u\Delta=tQ$ and $s\Delta=tP$, [ScaleDual97](ScaleDual97.lean) proves

$$
\Delta^2\mid C(C-3t)^2 .
$$

In fact the expansion modulo $\Delta^2$ is $27t^3P^2+27t^3\Delta P(3X^2-1)$, divisible by $\Delta^2$. Reducing the lift at divisors of $s$ and $u$ respectively yields

$$
\gcd(D,\Delta^2)\mid(u+t)(u-2t)^2,\qquad
\gcd(N,\Delta^2)\mid |s-t|(s+2t)^2 .
$$

By [oddScales97](ScaleOdd97.lean), unless a prime outside the difference is already found, some shared prime $q\ge11$ misses $t$ and satisfies one of two disjoint alternatives.

* It has odd valuation in $D$, misses $N$ and $f$, and divides $(u+t)(u-2t)$.
* It has odd valuation in $N$, misses $D$, and divides exactly one of $s+2t$ and $|s-t|$.

## 3. Finding a prime outside the difference at a fixed multiplier

Call a prime active at position $i$ if it divides $b_i$ and misses $M_i$. For a match, every changing prime is active. The quantities $n_i=b_i/\gcd(b_i,\Delta)$ and $M_i=\Delta/\gcd(b_i,\Delta)$ can be computed without factoring $a_i$.

[Jacobi97](Jacobi97.lean) uses any multiplicative map depending only on the residue modulo $M_i$ and squaring to 1 on active primes. As $n_i\equiv d_i\bmod M_i$, the product of the images of the odd-change primes must be 1. Thus detecting a prime of odd change forces **another detected prime of odd change in that position**. Separating a prime from every other active prime excludes that change.

[JacobiSieve97](JacobiSieve97.lean) permits Jacobi symbols and power maps at divisors of $M_i$. If all active primes at least 11 can be separated at their respective positions, an outside prime exists. Separating all active primes at any two positions also suffices by the distinct square classes. Compare the earlier [fixed-support rank criterion](../PAIRWISE_SUPPORT_RANK.md).

There is a direct test on denominators. Among the active primes keep only those $r\le d_i$ with $r\nmid n_i$. For an odd divisor $l$ of $M_i$, if each such prime has Jacobi symbol $+1$ modulo $l$ but $n_i$ has symbol $-1$, [jacobiEscape97](JacobiLoss97.lean) gives a prime $p\mid d_i$ missing $\Delta$ with odd valuation in $d_i$ and symbol $-1$. More generally any multiplicatively closed set of residues containing 1 and all the retained primes must contain $n_i$ in a match.

## 4. A test independent of the multiplier

Start with $F=R$. Under the match assumption suppose we have established $F\mid\Delta$. In one slot put $a=x+i$, $b=y+i$, and

$$
G=\gcd(F,b),\quad B=b/G,\quad L=F/G,\quad A=a/G.
$$

We know $A+L\le B$ and $d_i\equiv n_i\bmod L$. The second assertion follows from $F\mid g_i(n_i-d_i)$, $g_i\mid b$ and $\gcd(B,L)=1$. All tests below use only $F$ and $b$.

1. For each prime $p\mid b$ with $p\nmid L$, retain the positive integers $k$ with

   $$
   p^k\mid B\qquad\text{or}\qquad p^{k+\nu_p(B)}+L\le B.
   $$

   A rise by $k$ requires the first condition. A drop by $k$ requires the second because $\nu_p(A)=\nu_p(B)+k$. See [Moves97](Moves97.lean).
2. For any $l\mid L$ and any $e\ge1$, if $p^{ke}\not\equiv1\bmod l$, require a retained pair $(r,j)$ with $r\ne p$ and $r^{je}\not\equiv1\bmod l$. Otherwise remove $(p,k)$. This follows by raising $n_i\equiv d_i$ to the power $e$ and cancelling the contributions of all other changing prime powers that become 1. See [companion97](Peel97.lean). Repeat in simultaneous rounds.
3. For each $p\mid b$ let $h_p$ be the largest remaining $k$ with $p^k\mid B$, or zero if none. Then $p^{\nu_p(b)-h_p}$ divides $a$ and $b$, hence $\Delta$. Replace $F$ by its lcm with these powers from **all three positions**. Repeat. [forcedDvd97](Force97.lean) proves soundness for every finite derivation.

A failed test modulo $l$ in step 2 already fails at a prime power dividing $l$. For each such modulus it suffices to take the lcm of the orders of the other retained prime powers, as every exponent killing them all is a multiple of that lcm. Each local round either stops or removes a pair from a finite set. Every strict increase of $F$ at least doubles it.

[uniformEscape97](Uniform97.lean) proves that for **every** admissible $m$ there is a prime $p\mid D$, $p\nmid mR$ at this $y$ if any of the following occurs.

* $F\ge y$, or a position has no surviving possible rise.
* No odd $k$ survives for any $p\ge11$ in any position.
* For every surviving odd change at $p\ge11$, there is no surviving odd change at a different odd prime in another position, and the position of the first change fails the multiple-of-24, 30 or 120 test in section 1 for both multiplier parities.

The argument named `t` in `upperTest97` and `survives97` counts local rounds. The reduced multiplier in this note appears as `reducedStep96` in Lean. This is a sufficient test. [target97](Target97.lean) also uses $m$ to enforce the character conditions, the restriction on $t$ and the appropriate row of the table.

## 5. Checks and limits

For a nonvacuous check of the divisor propagation, [Example97](Example97.lean) treats just the **two** upper entries $5831=7^3\cdot17$ and $5832=2^3\cdot3^6$. The initial divisor is 714.

* At 5832 the reduced upper entry is 972. A rise by 5 at 3 fails modulo 7 with $e=3$ since $2^3\equiv1$ but $3^{15}\not\equiv1$. The rise is at most 4, so $9\mid\Delta$. The lcm is now 2142.
* At 5831 the new $L$ is 18. Modulo 9 with $e=2$, the base 17 disappears and neither possible rise of 7 passes. Hence $7^3\mid\Delta$. The new lcm is 104958, larger than 5831.

This example isolates the effect of exchanging information between positions. [check97.py](check97.py) implements the upper test and independently exercises the divisor propagation on adjacent **pairs** through upper start $10^6$. Of the 135 upper starts with pair radical below the start, 104 were rejected by divisor growth alone. All nine matching pairs found by direct search were kept. The other 22 survivors were false positives. At 1215 the divisor grows from 570 to 1140, consistent with the known lower start 75. At 4374 it stops at 1050 even though no partner exists. These counts are regression tests for two positions and give no estimate of the success rate on three positions.

For three positions the missing step is to prove that every admissible upper block fails a necessary test, or to eliminate a survivor by additional arithmetic. Local companions can be different for different rows. The test does not impose a common signed choice of exponents for all rows, with all three reduced lower entries arising from the same multiplier. See also the repository's [earlier limitation on local tests](../LOCAL_TRIPLE_BARRIER.md), whose quantifiers differ from the bounded tests here. The [external height preprint](https://hexagonmath.org/pdf/2612.05329v1) and the [recent overview](https://itsdavis.com/solved-conjectures/docs/erdos-woods-research/) provide context. No height cutoff or external abc result is assumed here.

## 6. Reproduction

With Lean 4.24.0, Mathlib v4.24.0 and its dependencies on `LEAN_PATH`, and Python 3.10 or later, run from the repository root

```sh
python3 -B stage97/verify97.py
python3 -B stage97/check97.py
```

[verify97.py](verify97.py) rebuilt the 19 Stage 97 modules and 20 earlier dependencies from source, checked seven example statements and audited 67 public Stage 97 theorems. Only `propext`, `Classical.choice` and `Quot.sound` are allowed. The Lean proofs take no input from Python. See [verification.log](verification.log) and [checks97.log](checks97.log).
