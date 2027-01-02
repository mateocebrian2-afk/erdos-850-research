# Stage 115 — Why the internal prime tests can persist

Partial results on [Erdős #850](https://www.erdosproblems.com/850). A match means $0<x<y$ with the same prime divisors of $x+i$ and $y+i$ separately for $i=0,1,2$. Use the notation

$$
X=x+1,\quad Y=y+1,\quad \Delta=y-x,\quad
\frac uv=\frac{\Delta}{X^3-X},\quad (u,v)=1,\quad
D=|u-v|,\quad E=2u+v,\quad P=uvDE .
$$

Write $n_i/d_i=(y+i)/(x+i)$ in lowest terms, $B_1=D$ and $B_0=B_2=E$. The [Stage 114](../stage114/README_ETAPA114.md) question was whether membership of the two complementary ratios and their product in the same multiplicative subgroup could force an incompatibility.

**The answer to that strategy is negative in two precise senses.**

1. On any odd divisor of one numerator, the other two ratios generate exactly the same subgroup. Testing both elements and their product for membership in a common subgroup adds nothing to testing either element.
2. With the prime supports kept separate, there are two fixed steps where the complete Stage 114 layer passes at **every precision on all primes of $P$ simultaneously**. Both steps are impossible. Adjoining the single auxiliary prime 3 rules out every lower residue, already at its first power.

A further unconditional bound gives a large period for an actual match. The general exclusion remains open. The new results here have no logarithmic hypothesis.

## 1. The group generated at an entire modulus

Let $i,j,k$ be distinct positions and let $m$ be any positive odd divisor of $n_i$. Set

$$
g=\gcd(m,\Delta),\qquad L=m/g,\qquad J=m/\gcd(m,B_i).
$$

Both $z=n_j/d_j$ and $w=n_k/d_k$ are units modulo $m$. In this group

$$
\langle z\rangle=\langle w\rangle=\{t:t\equiv1\bmod g\},\qquad
\operatorname{ord}(z)=\operatorname{ord}(w)=L,\qquad
\operatorname{ord}(zw)=J .
$$

There exists $0\le e<L$ with $\gcd(e,L)=1$, $z^e=w$ and $L/\gcd(L,e+1)=J$. For every subgroup $V$ of the units modulo $m$,

$$
 z\in V\ \Longleftrightarrow\ w\in V\
 \Longleftrightarrow\ \{z,w,zw\}\subseteq V .
$$

These statements use one common modulus, with no restriction on its number of prime factors. They apply to the vertical subgroup of Stage 114 when the target is this unit group. Restrictions to different subgroups for the two supports can carry more information.

**Proof.** Each $p\mid m$ divides both $x+i$ and $y+i$. It divides neither complementary lower position since it is odd. Using $(x+j)(n_j-d_j)=\Delta d_j$ gives $\gcd(m,n_j-d_j)=g$. Each prime of $m$ divides $g$. Lifting the exponent prime by prime gives

$$
n_j^f\equiv d_j^f\bmod m\quad\Longleftrightarrow\quad m\mid f\Delta.
$$

The first $L$ powers are distinct and all 1 modulo $g$. There are at most $L$ such residues, so these exhaust the subgroup. Apply the same proof to $k$. For the product use the Stage 114 identity $\gcd(m,n_jn_k-d_jd_k)=\gcd(m,B_i)$, cancelling the factor 2 at odd $m$. The order of $z^{e+1}$ now gives the claimed equality.

See [RowOrder115](RowOrder115.lean), [ExactOrder115](ExactOrder115.lean), [SameOrder115](SameOrder115.lean) and [MainOrder115](MainOrder115.lean). For an even modulus the individual generation theorem also holds when $4\mid\Delta$ and the complementary lower position in question is odd. We make no unconditional extension of the two-generator statement to even moduli.

## 2. Two fixed steps that survive every internal precision

Use $v=1$. At a candidate lower value $x$ put

$$
Z_0=1+uX(X+1),\qquad Z_1=1+u(X^2-1),\qquad Z_2=1+uX(X-1).
$$

The Stage 114 layer at modulus $M$ asks for each $Z_i$ to be represented by a positive integer supported on $B_i$, checks that the three gcds with $M$ exceed one and are pairwise coprime, and compares lower and upper divisibility by each prime of $M$. The same $x$ is used in all three rows. Here the upper value is $x+u(X^3-X)$.

| $u$ | $D$ | $E$ | Bases in row order |
|---:|---:|---:|---|
| $16777217=97\cdot257\cdot673$ | $2^{24}$ | $5\cdot6710887$ | $5,2,6710887$ |
| $34668545=5\cdot2377\cdot2917$ | $2^{16}23^2$ | $53\cdot1308247$ | $53,34668544,1308247$ |

**Exact classification.** For either row of the table, take $P\mid M$ with $M>0$ and all prime divisors of $M$ in $3P$. Then

$$
(\exists x,\ \mathrm{layer}_{114}(u,1,M,x))\quad\Longleftrightarrow\quad 3\nmid M .
$$

In fact every multiple of $3P$ fails even if it has additional primes. In particular neither step gives a match. See [classify115](Precision115.lean) and [main115](Main115.lean).

### Construction on the initial primes

For every $h,B\ge0$ there is a lower value $x$ and exponents $i,j,k\ge B$ whose three powers represent the targets modulo $P^h$. For $h\ge1$ choose positive exponents. The following table records the parameters used by [MainModel115](MainModel115.lean) and [MainWide115](MainWide115.lean). Here $b$ is the base of one row, $K$ is a fixed exponent and $m$ contains the complementary primes.

| $u$ | $b$ | $K$ | $m$ |
|---:|---:|---:|---|
| 16777217 | 5 | 858993408 | $u\cdot6710887\cdot2^{10}$ |
| 16777217 | 2 | 53687088 | $u\cdot5\cdot6710887$ |
| 16777217 | 6710887 | 5376 | $u\cdot5\cdot2^{11}$ |
| 34668545 | 53 | 4662588744 | $u\cdot1308247\cdot2^5\cdot23$ |
| 34668545 | 34668544 | 11338132 | $u\cdot53\cdot1308247$ |
| 34668545 | 1308247 | 277992 | $u\cdot53\cdot2^6\cdot23$ |

1. Take $H=24(h+1)$. Choose $x$ with $b^H\mid Z_i$ for each of the three bases. At the two endpoint primes the roots start at $x=0,-2$ respectively and lift by a unit derivative. In the center put $X=\sqrt D\,w$ and solve $uw^2\equiv1$ to sufficient precision. Powers of 9 give the required square units at 2. For the second example powers of $24^2$ work at 23. Combine by CRT. See [CrtModel115](CrtModel115.lean) and [CrtWide115](CrtWide115.lean).
2. These choices give $Z_i\equiv1\bmod m$ in each row. At each prime of $m$, $b^K-1$ has precisely the valuation in $m$. In particular the binary valuation, when present, exceeds one. By the lifting lemma of [Stage 113](../stage113/DigitProbe113.lean) and CRT on exponents, powers of $b^K$ realize every class equal to 1 modulo $m$ at precision $m^H$.
3. Increase each exponent by a suitable multiple of $Km^H$ to pass both its lower bound and $H$. Now the same power agrees with its target modulo $b^H$ and $m^H$, hence modulo $P^h$. The three bases are pairwise coprime. Every prime of a base divides the associated lower position. [Pass115](Pass115.lean) recovers the full layer, including the zero patterns. Every positive integer supported on $P$ divides a power of $P$, so the construction also handles unequal depths.

**Independence in the center.** In the second example replace $D^j$ with $D^j2^a$ for $j\ge h$ and $a=\varphi((uE)^h)$. This preserves the residue modulo $P^h$ and the support. The valuation vectors at 2 and 23 are $(16j+a,2j)$ and $(16,2)$ for the representative and $D$. They are independent. See [wideIndependent115](Independent115.lean). Thus the failure of the internal tests persists even when this particular multiplicative dependence is forbidden.

**Quantifiers matter.** The lower value and exponents may depend on the precision. For every positive passing $x$ at depth $h$, [escape115](Main115.lean) gives $2^h\le x+u(X^3-X)+2$. Thus a fixed positive integer cannot serve at arbitrarily large depths. This is compatible with the exact size cutoff of Stage 114. The first step also has an independent exclusion by the [Stage 107 central prime theorem](../stage107/Center107.lean).

## 3. Why adding 3 suffices

For any $u,v$ let $Z_0=uX(X+1)+v,\ Z_1=u(X^2-1)+v,\ Z_2=uX(X-1)+v$. They satisfy

$$
 Z_0+Z_2-2Z_1=2u .
$$

Since $Z_i=(v/d_i)n_i$ at a match, every modulus transmitting $n_i\equiv d_i$ for all three positions must divide $2u$. This is [common115](Aux115.lean). It allows an auxiliary modulus outside the primes of the step.

In both examples $3\nmid P$ and $v=1$. Suppose a layer passes modulo a multiple of $3P$. By [Stage 114](../stage114/Reduce114.lean) each representative is supported on $B_i$ and its support is exactly the support of the corresponding gcd with the modulus. The endpoints have nonempty disjoint supports on a set of two primes. Thus each is a power of one of them, in either order. The center can use any subset of the primes of $D$. Every representative is 1 modulo $u$.

* For $u=16777217$, reduce modulo $257\mid u$. As $2^8\equiv5^{128}\equiv-1\bmod257$, any power of 2 or 5 equal to 1 modulo 257 has even exponent. The other prime $6710887$ is 1 modulo 3.
* For $u=34668545$, reduce modulo $5\mid u$. The primes $2,23,53$ are all 2 modulo 3 and their squares are all $-1\bmod5$. A product of them equal to 1 modulo 5 must therefore be 1 modulo 3. The other endpoint prime $1308247$ is 1 modulo 3.

In each case all three representatives must be 1 modulo 3. This contradicts $3\nmid2u$. The proof uses all allocations, independently of the witnesses in Section 2. See [Transmit115](Transmit115.lean) and [Reject115](Reject115.lean).

### Transferring just the two endpoints

For any reduced step of a match, suppose $n_0\equiv d_0$ and $n_2\equiv d_2$ modulo $m>0$. Put $t=m/\gcd(m,2u)$. Then

$$
 t\mid X,\qquad Z_1+u\equiv v,\qquad
 Z_0+Z_2\equiv2v,\qquad Z_0 Z_2\equiv v^2\pmod{t^2}.
$$

Indeed $m\mid Z_0-Z_2=2uX$. The three differences in the conclusion are respectively $uX^2$, $2uX^2$ and $X^2(u^2(X^2-1)+2uv)$. This gives a second test when only two transfers are available. No cancellation of a possibly nonunit denominator is needed. See [Square115](Square115.lean).

## 4. A quantitative requirement on every match

Write $n=n_1,\ d=d_1,\ N=n_0n_2$. Put

$$
 F=\gcd(N,n-d),\quad C=\gcd(n,D),\quad
 R=N/F,\quad B=N/\gcd(N,E),\quad A=n/C .
$$

The central ratio is a unit modulo $N$. Let $k$ be its multiplicative order. Then

$$
\boxed{\operatorname{lcm}(B,k)=R>18u^2.}
$$

When $N$ is odd or $4\mid n-d$, we have $k=R$. This also holds if $\gcd(d_0d_2,N)=1$. Without any parity assumption, $B>6u^2$ unless $3\mid n-d$ but $9\nmid n-d$.

**Proof of the identity.** Every prime of $N$ divides $n-d$ and is coprime to $n$. The reverse gcd identity of Stage 114 gives

$$
 R=B\gcd(R,2n+d).
$$

Lifting powers gives $k\mid R$ and $R\mid k(n+d)$. At 2 the latter uses the difference of the squares. Therefore $R$ divides both $(2n+d)\operatorname{lcm}(B,k)$ and $(n+d)\operatorname{lcm}(B,k)$. Subtract and cancel $n$ to get equality. See [PeriodGap115](PeriodGap115.lean) and [JoinGap115](JoinGap115.lean).

**Size.** In the earlier parametrization $X=dg,\ Y=ng,\ n=d+uH$ we have $g\ge6$, $F=\gcd(N,H)$, $C=\gcd(n,g^2)$ and $2N>u(n+d)g^2$. Thus

$$
 2R>u^2g^2(H/F)\ge36u^2.
$$

Only 3 can divide $\gcd(R,2n+d)$, and if this gcd exceeds 3 then $3\parallel n-d$. The additional simultaneous estimates are

$$
4AB>u^2(g^2/C)(H/F),\qquad 2Ak>u^2(g^2/C)(H/F).
$$

See [MainGap115](MainGap115.lean) and [UnitGap115](UnitGap115.lean). A large value of $R$ alone does not contradict the order formula.

## 5. Verification and scope

With Lean 4.24.0, leanc, Mathlib v4.24.0 and its packages on LEAN_PATH, and Python 3.10+ run from this directory

~~~sh
python3 verify115.py
python3 check115.py
~~~

The [verifier](verify115.py) follows 339 prior modules and 36 new modules by default. The [recorded run](verification.log) used --prebuilt for earlier dependencies, rebuilt the 36 new modules in isolation and checked all 60 public theorem signatures and axiom reports. Only propext, Classical.choice and Quot.sound, or subsets, occurred. There were no warnings in the new modules. The entry point is [Main115.lean](Main115.lean).

The [independent checks](check115.log) use a binomial series and Newton lifts to reproduce the two models through depth 12. They test the actual exponent corrections on the whole modulus, the independent central modification, the two external exclusions, 2,028 principal subgroups, 3,063 lcm identities and 26,061 nontrivial squared-modulus transfers. These computations supply no input to Lean.

**Remaining question.** A universal argument must impose further information, for instance by finding auxiliary moduli that transfer constraints across separate supports or by controlling the height of representatives relative to the required precision. The examples concern the specified layer on the initial primes. They give no counterexample to Erdős #850 and say nothing about solvability at every auxiliary prime.
